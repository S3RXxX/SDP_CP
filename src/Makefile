CXX  = g++ -std=c++11
DIR  = /usr/local
LIBS = -lgecodedriver \
		-lgecodeflatzinc \
		-lgecodeminimodel \
		-lgecodesearch \
		-lgecodeset \
		-lgecodefloat \
		-lgecodeint \
		-lgecodekernel \
		-lgecodesupport

all: sdp checker

sdp: sdp.cpp
	$(CXX) -I$(DIR)/include -c sdp.cpp
	$(CXX) -L$(DIR)/lib -o sdp sdp.o $(LIBS)

checker: checker.cc
	$(CXX) checker.cc -o checker

clean:
	rm -f *.o sdp checker
