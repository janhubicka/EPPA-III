CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -pedantic

# Optional native automorphism generators. Explicit NAUTY=1 requires libnauty.
# The default is auto-detection through pkg-config; NAUTY=0 is dependency-free.
NAUTY ?= $(shell pkg-config --exists nauty 2>/dev/null && echo 1 || echo 0)
ifeq ($(NAUTY),1)
NAUTY_CFLAGS ?= $(shell pkg-config --cflags nauty 2>/dev/null)
NAUTY_LIBS ?= $(shell pkg-config --libs nauty 2>/dev/null || echo -lnauty)
BACKEND = nauty_backend.cpp
BACKEND_FLAGS = -DEPPA_WITH_NAUTY $(NAUTY_CFLAGS)
BACKEND_LIBS = $(NAUTY_LIBS)
endif
BINARIES = eppa eppa_transversal
# Opt-in optimization for the machine compiling/running the solver.
# Do not use NATIVE=1 when distributing prebuilt binaries.
NATIVE ?= 0
ifeq ($(NATIVE),1)
ARCH_FLAGS = -march=native
endif
BACKEND_STAMP = .backend-$(NAUTY)-native-$(NATIVE)

$(BACKEND_STAMP):
	rm -f .backend-*
	touch $@

.DEFAULT_GOAL := all
.PHONY: all clean test figures figures-svg test-json pgo pgo-benchmark

all: $(BINARIES)

eppa: eppa.cpp eppa_common.h eppa_cli.h eppa_families.h $(BACKEND) $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(BACKEND_FLAGS) eppa.cpp $(BACKEND) -o $@ $(BACKEND_LIBS)

eppa_transversal: eppa_transversal.cpp eppa_common.h eppa_cli.h eppa_families.h $(BACKEND) $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(BACKEND_FLAGS) eppa_transversal.cpp $(BACKEND) -o $@ $(BACKEND_LIBS)

graph-index: graph_index.cpp nauty_backend.cpp $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(NAUTY_CFLAGS) graph_index.cpp nauty_backend.cpp -o $@ $(NAUTY_LIBS)

# Build a separate binary with a fresh GCC profile. The ordinary solver stays
# portable/unprofiled unless NATIVE=1 is explicitly selected.
pgo:
	python3 train_pgo.py --cxx "$(CXX)" --cxxflags "$(CXXFLAGS)" $(if $(filter 1,$(NATIVE)),--native,)

pgo-benchmark:
	python3 train_pgo.py --cxx "$(CXX)" --cxxflags "$(CXXFLAGS)" $(if $(filter 1,$(NATIVE)),--native,) --benchmark

obstacle-index: obstacle_index.cpp nauty_backend.cpp $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(NAUTY_CFLAGS) obstacle_index.cpp nauty_backend.cpp -o $@ $(NAUTY_LIBS)

test-json: all
	python3 tests/test_witness_json.py
	python3 tests/test_maximal_filter.py
	python3 tests/test_families.py

test: all test-json
	python3 tests/test_classify_eppa_witness.py
	python3 tests/test_rank3_pipeline.py
	python3 tests/test_rank3_screening.py
	python3 tests/run_regression_tests.py

figures-svg: all
	./cp-all.sh --svg-only

figures: all
	./cp-all.sh

clean:
	rm -f $(BINARIES) eppa-pgo graph-index .backend-*
	rm -f *_parsed.txt *_gens.txt *_time.err
	rm -f *_subgraph_*.svg *_subgraph_*.txt *_failure_*.svg *_failure_*.txt
	rm -f *_subgraphs.pdf *_failures.pdf
	rm -f uhgraphs-*.svg

