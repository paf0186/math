CXXFLAGS = -std=c++20 -O3 -Wall -Wextra -mpopcnt
PROGRAMS = census check_traps experiment refine test wider polish
all: $(PROGRAMS)
$(PROGRAMS): %: src/%.cpp src/matrix.hpp src/repair.hpp src/distance.hpp src/wide.hpp
	$(CXX) $(CXXFLAGS) $< -o $@
