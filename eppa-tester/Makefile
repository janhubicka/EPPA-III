CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -pedantic

BINARIES = eppa eppa_transversal

.PHONY: all clean test figures figures-svg

all: $(BINARIES)

eppa: eppa.cpp eppa_common.h
	$(CXX) $(CXXFLAGS) eppa.cpp -o $@

eppa_transversal: eppa_transversal.cpp eppa_common.h
	$(CXX) $(CXXFLAGS) eppa_transversal.cpp -o $@

test: all
	python3 tests/test_classify_eppa_witness.py
	python3 tests/test_rank3_pipeline.py
	python3 tests/test_rank3_screening.py
	python3 tests/run_regression_tests.py

figures-svg: all
	./cp-all.sh --svg-only

figures: all
	./cp-all.sh

clean:
	rm -f $(BINARIES)
	rm -f *_parsed.txt *_gens.txt *_time.err
	rm -f *_subgraph_*.svg *_subgraph_*.txt *_failure_*.svg *_failure_*.txt
	rm -f *_subgraphs.pdf *_failures.pdf
	rm -f uhgraphs-*.svg

