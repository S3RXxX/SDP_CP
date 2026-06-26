#include <fstream>
#include <vector>
#include <gecode/int.hh>
#include <gecode/minimodel.hh>
#include <gecode/search.hh>
#include <array>
// #include <algorithm>  // max
//#include <bits/stdc++.h>

using namespace std;
using namespace Gecode;

typedef vector<int> VI;
typedef vector<array<int, 2>> TWS;

class StreetDirectionality : public Space {
private:
    int n;
    int n_twoways;
    int d_max; // max distance oa
    TWS tws; // for the print
    
    IntVarArray x;  // "distances" (w a new dim k for steps going or not through k)
    BoolVarArray y; // 2-ways changed (binary)
    IntVarArray z; // direction of what initially was a 2-way
    // for a pair i,j: 0:= i<->j ; 1:= i->j; 2:= j->i

public:
  StreetDirectionality(int n_, int max_dist_, const VI& t, const VI& thresholds, const TWS tws_) :  
    n(n_),
    n_twoways(tws_.size()),
    d_max(max_dist_),
    tws(tws_),
    x(*this, n_*n_*(n_+1), 0, d_max+1),  // third dim needs +1 as we want from [0..n] and that is n+1
    y(*this, n_twoways, 0, 1),
    z(*this, n_twoways, 0, 2)
  // vectors indexed as v[i*n+j]
  { 
    // I should try at least with IPL_VAL; IPL_BND; IPL_DOM for the constraints;
    
    
    // distance constraints (idk):
    int d_maxp1 = d_max+1;  // more than it can accept due to threshold (ergo infity)

    // distances do no increase more than p%
    // rel(*this, x, IRT_LQ, IntArgs(thresholds)) ////// need to change for the -1 (inf) and due to k
    for (int i = 0; i < n; ++i) {
      for (int j = 0; j < n; ++j){
        if (thresholds[i*n+j] != -1) {
            rel(*this, dstk(i,j,n) <= thresholds[i*n+j], IPL_DOM);
        }
      }
    }



    // triangular inequalities to kind of construct the path cost
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j)
        for (int k = 0; k < n; ++k)
          rel(*this, dstk(i, j, k+1) == min(dstk(i, j, k), dstk(i, k, k) + dstk(k, j, k)), IPL_BND);
          // tried w IPL_DOM; 

    
    // constraints to somehow initialize w info of matrix t that cannot be changed (0/1-ways and diagonals)
    for (int i = 0; i < n; ++i) {
      for (int j = 0; j < n; ++j) {
        if (i == j) rel(*this, dstk(i,j,0) == 0, IPL_DOM); // the diagonal must be 0
        else if (t[i*n+j] == -1) rel(*this, dstk(i,j,0) == d_maxp1, IPL_DOM);
        // else if (t[i*n+j] == -1) rel(*this, x[i*n+j] > 0);
        else if (t[i*n+j] != -1 and t[j*n+i]==-1) rel(*this, dstk(i,j,0) == t[i*n+j], IPL_DOM); // can go wo passing by any other node
        else if (t[i*n+j] == -1 or t[j*n+i]==-1) cerr << "Error in constraint of initialization of x: i=" << i << " j=" <<j;
        
      }
    }
    
    // link the rest of variables + ensure to not make 0-ways from 2-ways:
    
    // one-way iff changed (given that "s" are the initial 2-way)
    for (int s = 0; s < n_twoways; s++)
      // rel(*this, (z[s] == 1) || (z[s] == 2), eqv(y[s]));
      dom(*this, z[s], 1, 2, eqv(y[s]));
    
    
    // can not make a 2-way into a 0-way (meaning z)
    // Naive implications are too slow bcs of separated propagators
    // + the other direction of the implication may be useful
  
    // for (int s = 0; s < n_twoways; ++s) {
    //   int i_tmp = tws[s][0];
    //   int j_tmp = tws[s][1];
    //   int w = t[i_tmp*n+j_tmp];
      
    //   rel(*this, (z[s] == 0) >> (dstk(i_tmp, j_tmp, 0) == w));
    //   rel(*this, (z[s] == 1) >> (dstk(i_tmp, j_tmp, 0) == w));
    //   rel(*this, (z[s] == 2) >> (dstk(i_tmp, j_tmp, 0) ==d_maxp1));
    //   // rel(*this, (z[s] == 2) >> (x[i_tmp*n + j_tmp] > 0));
      
    //   rel(*this, (z[s] == 0) >> (dstk(j_tmp, i_tmp, 0) == w));
    //   rel(*this, (z[s] == 1) >> (dstk(j_tmp, i_tmp, 0) == d_maxp1));
    //   // rel(*this, (z[s] == 1) >> (x[j_tmp*n + i_tmp] > 0));
    //   rel(*this, (z[s] == 2) >> (dstk(j_tmp, i_tmp, 0) == w));
    //   //... other way around
    // }

    
    IntArgs ij_dist(3), ji_dist(3);  // can be outised of loop
    ij_dist[2] = d_maxp1;
    ji_dist[1] = d_maxp1;
    for (int s = 0; s < n_twoways; s++) {
      // create what is the dist at k=0 for every possible direction
      int ij_cost = t[tws[s][0]*n+tws[s][1]];
      ij_dist[0] = ij_cost;   
      ij_dist[1] = ij_cost;   
           
      ji_dist[0] = ij_cost;
      
      ji_dist[2] = ij_cost;
      
      // cannot make a 0-way from a 2-way (relate z and x)
      rel(*this, dstk(tws[s][0], tws[s][1], 0) == element(ij_dist, z[s]));
      rel(*this, dstk(tws[s][1], tws[s][0], 0) == element(ji_dist, z[s]));
    
    
    }


    // branch(*this, y, INT_VAR_DEGREE_SIZE_MAX(), INT_VAL_MAX());

    // branch(*this, z, INT_VAR_SIZE_MIN(), INT_VAL_MIN());
    // INT_VAR_SIZE_MIN -> some z may shrunk its domain faster so exploring those == fail-first

    // branch(*this, z, INT_VAR_SIZE_MIN(), INT_VAL_MAX());
    // INT_VAL_MAX because we want to make changes and 0 is no change

    // branch(*this, z, INT_VAR_SIZE_MIN(), INT_VAL_MED());

    // branch(*this, z, INT_VAR_DEGREE_SIZE_MIN(), INT_VAL_MED());
    branch(*this, z, INT_VAR_DEGREE_SIZE_MAX(), INT_VAL_MED());

    // branch(*this, z, INT_VAR_SIZE_MIN(), INT_VAL_SPLIT_MAX());
    // similar tp INT_VAL_MAX

    // branch(*this, z, INT_VAR_AFC_MAX(), INT_VAL_MAX());
    // INT_VAR_AFC_MAX:= largest accumulated failure count
    // branch(*this, z, INT_VAR_AFC_MIN(), INT_VAL_MAX());

    
    // TODO: make experiments here too (maybe custom, info from the Queens lab)
    // more:
    // INT_VAR_NONE -> first unassigned (variable selection)
    // INT_VAL_MAX -> largest value (value selection)
    // INT_VAL_MIN -> smallest value (value selection)

  }

  IntVar dstk(int i, int j, int k) const {
    return x[(i*n + j)*(n+1) + k];
  }

  StreetDirectionality(StreetDirectionality& s) : Space(s) {
    n = s.n;
    n_twoways = s.n_twoways;
    d_max = s.d_max;
    tws = s.tws;

    x.update(*this, s.x);
    y.update(*this, s.y);
    z.update(*this, s.z);
  }
  virtual Space* copy() {
    return new StreetDirectionality(*this);
  }
  void print() const {
    int num_changed = 0;
    for (int s = 0; s < n_twoways; ++s) {
      if (z[s].val() == 1) {
        cout << tws[s][0] << ' ' << tws[s][1] << '\n';
        ++num_changed;
      }
      else if (z[s].val() == 2) {
        cout << tws[s][1] << ' ' << tws[s][0] << '\n';
        ++num_changed;
      }
    }
    cout << num_changed << endl;

    /////////////// temp to check distance variables (x) behaviour
    // for (int i = 0; i < n; ++i) {
    //   for (int j = 0; j < n; ++j){
    //     cout << dstk(i, j, n);
    //     cout << "\t";
    //   }
    //   cout << endl;
    // }
  }



  virtual void constrain(const Space& _b) {
    const StreetDirectionality& b = static_cast<const StreetDirectionality&>(_b);
    int num_changed = 0;
    for (int u = 0; u < n_twoways; ++u)
	    num_changed += b.y[u].val();
    
    //  make it bigger (USA behaviour)
    linear(*this, y, IRT_GR, num_changed);
  }
};

VI floyd(vector<int> F, int n) {
  // adapted from checker.cc to work w flattened
  for (int x = 0; x < n; ++x) assert(F[x*n+x] == 0);
  for (int k = 0; k < n; ++ k)
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j) {
        if (F[i*n+k] != -1 and F[k*n+j] != -1) {
          if (F[i*n+j] != -1)
            F[i*n+j] = min(F[i*n+j], F[i*n+k] + F[k*n+j]);
          else
            F[i*n+j] = F[i*n+k] + F[k*n+j];
        }
      }

  return F;
}

int main(int argc, char* argv[]) {
  try{
    if (argc != 1) return 1;
    //ifstream in(argv[1]);
    int n;
    cin >> n;
    cout << n;
    cout << '\n';
    VI t(n*n);

    for (int i = 0; i < n; ++i) {
      for (int j = 0; j < n; ++j) {
        int k;
        cin >> k;
        t[i*n+j] = k;
        }
        
      }
    int p;
    cin >> p;
    
  
    for (int i = 0; i < n; ++i) {
      for (int j = 0; j < n; ++j){
        cout << t[i*n+j];
        cout << "\t";
      }
        
      cout << '\n'; //endl;
    }
    cout << p;
    cout << endl;

    // compute initial distance with Floyd-Warshall (wikipedia aproved) and because the checker do so
    auto initial_dist = floyd(t, n); //
    float pnp1 = 1+(p/100.0f); // stands for p normalized plus one
    vector<int> dist_threshold(n*n, -1); 
    
    for (int k = 0; k < n * n; k++) {
      if (initial_dist[k]!=-1)
        dist_threshold[k] = int(initial_dist[k]*pnp1);
        // to check distances I only need the int (truncated)
    }
    // I need a distance maximum for the domains of distances
    // max thresholds or sum of t_ij!=-1 
    // (idk which is better so the min)
    int max_dist = dist_threshold[0];
    for (int v : dist_threshold) {
        if (v > max_dist) max_dist = v;
    }
    if (max_dist == -1){ 
      // idk why I am worrying about this
      cout << 0 << endl;
      exit(0);
    }
    int sum_w=0;
    for (int k=0; k<n*n; k++){
      if (t[k] > 0) sum_w += t[k]; 
    }
    int min_max_dist = (sum_w < max_dist) ? sum_w : max_dist;
    

    // I only want to worry about the 2-way streets so...
    TWS two_way_streets;
    for (int i = 0; i < n; ++i)
      for (int j = i+1; j < n; ++j)  // i<j (diagonals cannot change + ij and ji are the same if 2-way)
        if (t[i*n+j] != -1 and t[j*n+i] != -1){
          if (t[i*n+j] == t[j*n+i]){
            two_way_streets.push_back({i, j});
          }else{
            cerr << "some t_ij diff from t_ji at i " << i << " j " << j;
          }

        }
      
    StreetDirectionality* model = new StreetDirectionality(n, min_max_dist, t, dist_threshold, two_way_streets);
    BAB<StreetDirectionality> e(model);
    delete model;
    StreetDirectionality* sant = e.next();
    StreetDirectionality* s    = e.next();
    while (s != NULL) {
      delete sant; 
      sant = s;
      s = e.next();
    }
    sant->print();
    delete sant;
  }
  catch (Exception e) {
    cerr << "Gecode exception: " << e.what() << endl;
    return 1;
  }
  return 0;
}
