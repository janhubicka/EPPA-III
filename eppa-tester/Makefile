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
# Independent opt-in diagnostics. Release builds keep expensive checks off.
SANITY ?= 0
SANITIZE ?= 0
ifeq ($(SANITY),1)
CHECK_FLAGS = -DEPPA_SANITY -D_GLIBCXX_ASSERTIONS
endif
ifeq ($(SANITIZE),1)
# Put -O1 after CXXFLAGS; nonrecovering sanitizers must make a failure fatal.
SAN_FLAGS = -O1 -g -fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie
endif
DIAGNOSTIC_FLAGS = $(CHECK_FLAGS) $(SAN_FLAGS)
BACKEND_STAMP = .backend-$(NAUTY)-native-$(NATIVE)-sanity-$(SANITY)-sanitize-$(SANITIZE)

$(BACKEND_STAMP):
	rm -f .backend-*
	touch $@

.DEFAULT_GOAL := all
.PHONY: all clean test figures figures-svg test-json pgo pgo-benchmark

all: $(BINARIES)

eppa: eppa.cpp eppa_common.h eppa_cli.h eppa_families.h eppa_mask_cache.h eppa_small_group.h $(BACKEND) $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) $(BACKEND_FLAGS) eppa.cpp $(BACKEND) -o $@ $(BACKEND_LIBS)

eppa_transversal: eppa_transversal.cpp eppa_common.h eppa_cli.h eppa_families.h $(BACKEND) $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) $(BACKEND_FLAGS) eppa_transversal.cpp $(BACKEND) -o $@ $(BACKEND_LIBS)

graph-index: graph_index.cpp nauty_backend.cpp $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) $(NAUTY_CFLAGS) graph_index.cpp nauty_backend.cpp -o $@ $(NAUTY_LIBS)

# Build a separate binary with a fresh GCC profile. The ordinary solver stays
# portable/unprofiled unless NATIVE=1 is explicitly selected.
pgo:
	@test "$(SANITY)$(SANITIZE)" = 00 || { echo 'PGO and diagnostic builds are separate'; exit 1; }
	python3 train_pgo.py --cxx "$(CXX)" --cxxflags "$(CXXFLAGS)" $(if $(filter 1,$(NATIVE)),--native,)

pgo-benchmark:
	@test "$(SANITY)$(SANITIZE)" = 00 || { echo 'PGO and diagnostic builds are separate'; exit 1; }
	python3 train_pgo.py --cxx "$(CXX)" --cxxflags "$(CXXFLAGS)" $(if $(filter 1,$(NATIVE)),--native,) --benchmark

action-index: action_index.cpp $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) $(NAUTY_CFLAGS) action_index.cpp -o $@ $(NAUTY_LIBS)

obstacle-index: obstacle_index.cpp nauty_backend.cpp $(BACKEND_STAMP)
	$(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) $(NAUTY_CFLAGS) obstacle_index.cpp nauty_backend.cpp -o $@ $(NAUTY_LIBS)

test-json: all
	python3 tests/test_native_obstacles.py
	python3 tests/test_fail_closed.py
	python3 tests/test_witness_json.py
	python3 tests/test_maximal_filter.py
	python3 tests/test_families.py
	@tmp=$$(mktemp); trap 'rm -f "$$tmp"' EXIT; $(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) tests/test_extension_domains.cpp -o "$$tmp" && "$$tmp"
	@tmp=$$(mktemp); trap 'rm -f "$$tmp"' EXIT; $(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) tests/test_small_group.cpp -o "$$tmp" && "$$tmp"
	@tmp=$$(mktemp); trap 'rm -f "$$tmp"' EXIT; $(CXX) $(CXXFLAGS) $(ARCH_FLAGS) $(DIAGNOSTIC_FLAGS) tests/test_eppa_common.cpp -o "$$tmp" && "$$tmp"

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
	rm -f $(BINARIES) eppa-pgo graph-index obstacle-index action-index .backend-*
	rm -f *_parsed.txt *_gens.txt *_time.err
	rm -f *_subgraph_*.svg *_subgraph_*.txt *_failure_*.svg *_failure_*.txt
	rm -f *_subgraphs.pdf *_failures.pdf
	rm -f uhgraphs-*.svg

