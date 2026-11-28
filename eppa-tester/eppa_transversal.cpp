/**
 * @file eppa_transversal.cpp
 * @brief CEGAR (Counterexample-Guided Abstraction Refinement) solver for finding
 *        maximal EPPA subgraphs via minimal-obstruction hypergraph transversals.
 *
 * Instead of running full BFS up to order n/2+ across large graphs, this solver:
 *  1. Seeds small minimal EPPA obstructions up to size 6 using orbit symmetry.
 *  2. Generates all inclusion-maximal independent sets (equivalently complements
 *     of minimal transversals) of the known obstruction hypergraph of size at
 *     least min_subgraph_size (ceil(n/2) when --half is given).
 *  3. Verifies each candidate independent set M by running a restricted BFS
 *     inside M to detect the smallest non-EPPA subset obs <= M.
 *  4. If a counterexample obs is found, expands its full Aut(G)-orbit into the
 *     obstruction hypergraph and repeats until every candidate passes.
 */

#include "eppa_cli.h"

namespace {

std::vector<subgraph> minimal_obstructions;
std::vector<subgraph> obstruction_hypergraph;
std::unordered_set<subgraph, SubgraphHash> obstruction_set;
std::vector<subgraph> maximal_transversals;
size_t transversal_nwill_extend = 0;

void add_obstruction_orbit(const subgraph &obs) {
  EPPA_REQUIRE(obs.count()>=2 && !obstruction_set.count(obs));
  minimal_obstructions.push_back(obs);
  for (const auto &img : expand_orbit(obs)) {
    if (obstruction_set.insert(img).second) {
      obstruction_hypergraph.push_back(img);
    }
  }
}

bool transversal_check_ext_rec(
    FixedVector<int, max_vertices> &H_vertices, vertex_map &m, int idx,
    const std::unordered_set<subgraph, SubgraphHash> &found) {
  bool extends = false;
  for (int i = idx - 1; i >= 0; i--) {
    int v = H_vertices[i];
    if (m.mapped[v])
      continue;
    for (int target : H_vertices) {
      if (m.used[target])
        continue;
      if (m.can_extend(v, target)) {
        m.add(v, target);
        extends = transversal_check_ext_rec(H_vertices, m, i, found);
        m.pop();
        if (!extends)
          return false;
      }
    }
    if (idx == static_cast<int>(H_vertices.size()))
      break;
  }
  if (!extends) {
    subgraph combined = m.mapped | m.used;
    if (optimization_willextend && found.find(combined) != found.end()) {
      transversal_nwill_extend++;
      return true;
    }
    return extends_to_automorphism(m);
  }
  return true;
}

bool transversal_check_ext(
    const subgraph &H, int new_vertex,
    const std::unordered_set<subgraph, SubgraphHash> &found) {
  FixedVector<int, max_vertices> H_vertices;
  for (int i = 0; i < g.nvertices; i++) {
    if (i != new_vertex && H[i]) {
      H_vertices.push_back(i);
    }
  }
  H_vertices.push_back(new_vertex);
  vertex_map current_map;
  return transversal_check_ext_rec(H_vertices, current_map,
                                   static_cast<int>(H_vertices.size()), found);
}

/// Restricted BFS inside candidate set M returning the smallest non-EPPA subset,
/// or the empty bitset if M satisfies EPPA.
subgraph find_minimal_obstruction_in_set(const subgraph &M) {
  std::vector<subgraph> candidates;
  std::unordered_set<subgraph, SubgraphHash> found;

  for (int i = 0; i < g.nvertices; i++) {
    if (M[i]) {
      subgraph initial;
      initial[i] = 1;
      candidates.push_back(initial);
      found.insert(initial);
    }
  }

  for (std::size_t i = 0; i < candidates.size(); i++) {
    subgraph current = candidates[i];
    int max_v = -1;
    for (int j = 0; j < g.nvertices; j++) {
      if (current[j])
        max_v = j;
    }

    for (int v = max_v + 1; v < g.nvertices; v++) {
      if (!M[v] || current[v])
        continue;
      subgraph next_sg = current;
      next_sg[v] = 1;

      if (found.find(next_sg) != found.end())
        continue;

      if (transversal_check_ext(next_sg, v, found)) {
        candidates.push_back(next_sg);
        found.insert(next_sg);
      } else {
        return next_sg;
      }
    }
  }
  return subgraph();
}

/// Recursively enumerates all inclusion-maximal sets >= min_size avoiding obstruction_hypergraph.
void search_transversals(const subgraph &current_set, int next_vertex,
                         int min_size) {
  if (next_vertex == g.nvertices) {
    if (static_cast<int>(current_set.count()) >= min_size) {
      bool is_maximal = true;
      for (int i = 0; i < g.nvertices; i++) {
        if (!current_set[i]) {
          subgraph test_set = current_set;
          test_set[i] = 1;
          bool creates_obstruction = false;
          for (const auto &obs : obstruction_hypergraph) {
            if ((test_set & obs) == obs) {
              creates_obstruction = true;
              break;
            }
          }
          if (!creates_obstruction) {
            is_maximal = false;
            break;
          }
        }
      }
      if (is_maximal) {
        maximal_transversals.push_back(current_set);
      }
    }
    return;
  }

  if (static_cast<int>(current_set.count()) + (g.nvertices - next_vertex) <
      min_size) {
    return;
  }

  subgraph test_set = current_set;
  test_set[next_vertex] = 1;
  bool creates_obstruction = false;
  for (const auto &obs : obstruction_hypergraph) {
    if ((test_set & obs) == obs) {
      creates_obstruction = true;
      break;
    }
  }
  if (!creates_obstruction) {
    search_transversals(test_set, next_vertex + 1, min_size);
  }
  search_transversals(current_set, next_vertex + 1, min_size);
}

/// Seeds minimal EPPA obstructions up to size 6 using orbit symmetry so that
/// the first CEGAR transversal pass already avoids all small obstructions.
void seed_obstructions() {
  std::cerr << "Seeding obvious obstructions up to size 6..." << std::endl;

  std::vector<subgraph> candidates;
  std::unordered_set<subgraph, SubgraphHash> found;

  const std::vector<vertex_map> &gens_ref =
      !automorphisms.empty() ? automorphisms : generators;
  for (int rep : compute_vertex_orbits(gens_ref, g.nvertices)) {
    subgraph initial;
    initial[rep] = 1;
    if (found.insert(initial).second) {
      candidates.push_back(initial);
      for (const auto &img : expand_orbit(initial)) {
        found.insert(img);
      }
    }
  }

  for (std::size_t i = 0; i < candidates.size(); i++) {
    subgraph current = candidates[i];
    if (current.count() >= 6)
      continue;

    for (int v = 0; v < g.nvertices; v++) {
      if (current[v])
        continue;
      subgraph next_sg = current;
      next_sg[v] = 1;

      if (found.find(next_sg) != found.end())
        continue;

      bool known = false;
      for (const auto &obs : obstruction_hypergraph) {
        if ((next_sg & obs) == obs) {
          known = true;
          break;
        }
      }
      if (known)
        continue;

      if (transversal_check_ext(next_sg, v, found)) {
        candidates.push_back(next_sg);
        for (const auto &img : expand_orbit(next_sg)) {
          found.insert(img);
        }
      } else {
        add_obstruction_orbit(next_sg);
      }
    }
  }
  std::cerr << "Seed phase found " << minimal_obstructions.size()
            << " minimal obstruction classes, resulting in "
            << obstruction_hypergraph.size() << " hyperedges." << std::endl;
}

void print_help(const char *progname) {
  std::printf("Usage: %s [options] <graph_file_or_g6> [<generators_file>]\n",
              progname);
  std::printf("Options:\n");
  std::printf("  --format gap|new|g6  Input format (default: gap)\n");
  std::printf("  --base <name>        Base filename for output files (default: "
              "subgraph)\n");
  std::printf("  --half               Only output subgraphs with at least n/2 "
              "vertices\n");
  std::printf("  --best <n>           Output top n variants for each subgraph "
              "based on score\n");
  std::printf("  --width <w>          Rescale coordinates so graph spans "
              "width w\n");
  std::printf("  -n, --no-blocks      Disable block-system visualization in "
              "SVG output\n");
  std::printf("  --threshold a/b      Require at least ceil(a*n/b) vertices\n");
  std::printf("  --json FILE          Write labelled maximal witness selections; no drawings by default\n");
  std::printf("  --svg                Also render legacy SVG and metadata with --json\n");
  std::printf("  --include-disconnected  Solve disconnected hosts (default in legacy mode)\n");
  std::printf("  --skip-disconnected     Skip disconnected hosts before group computation\n");
  std::printf("  --no-family-shortcuts  Use generic search instead of exact crown/C5-blowup rules\n");
  std::printf("  --help               Show this help\n");
}

} // namespace

int main(int argc, char **argv) try {
  std::string format = "gap";
  std::string base_filename = "subgraph";
  Occupancy occupancy;
  std::string json_path;
  bool draw = false, allow_disconnected = false, skip_disconnected = false;
  bool family_shortcuts = true;
  int best_n = 1;
  double target_width = 0.0;

  static struct option long_options[] = {
      {"format", required_argument, 0, 'f'},
      {"base", required_argument, 0, 'b'},
      {"half", no_argument, 0, 'H'},
      {"threshold", required_argument, 0, 'T'},
      {"json", required_argument, 0, 'J'},
      {"svg", no_argument, 0, 'S'},
      {"no-family-shortcuts", no_argument, 0, 'F'},
      {"include-disconnected", no_argument, 0, 'D'},
      {"skip-disconnected", no_argument, 0, 'd'},
      {"best", required_argument, 0, 'B'},
      {"width", required_argument, 0, 'w'},
      {"no-blocks", no_argument, 0, 'n'},
      {"help", no_argument, 0, 'h'},
      {0, 0, 0, 0}};

  int opt = 0;
  while ((opt = getopt_long(argc, argv, "f:b:HT:J:SFDdB:w:nh", long_options, nullptr)) !=
         -1) {
    switch (opt) {
    case 'f':
      format = optarg;
      break;
    case 'b':
      base_filename = optarg;
      break;
    case 'H':
      occupancy.set("1/2");
      break;
    case 'T':
      try { occupancy.set(optarg); }
      catch (const std::exception& e) {
        std::cerr << e.what() << "\n"; return 1;
      }
      break;
    case 'J': json_path = optarg; if(json_path.empty())throw std::runtime_error("empty JSON output path"); break;
    case 'S': draw = true; break;
    case 'F': family_shortcuts = false; break;
    case 'D': allow_disconnected = true; break;
    case 'd': skip_disconnected = true; break;
    case 'B':
      { size_t end=0; best_n=std::stoi(optarg,&end);
        if(end!=std::string(optarg).size()||best_n<=0)throw std::runtime_error("--best requires a positive integer"); }
      break;
    case 'w':
      { size_t end=0; target_width=std::stod(optarg,&end);
        if(end!=std::string(optarg).size()||!valid_coordinate(target_width)||target_width<=0)
          throw std::runtime_error("--width requires a positive finite coordinate range"); }
      break;
    case 'n':
      show_blocks = false;
      break;
    case 'h':
      print_help(argv[0]);
      return 0;
    default:
      print_help(argv[0]);
      return 1;
    }
  }

  if (optind >= argc) {
    print_help(argv[0]);
    return 1;
  }

  std::string graph_input = argv[optind++];
  if (format == "new")
    make_from_file_new(graph_input);
  else if (format == "g6")
    make_from_file_g6(graph_input);
  else if (format == "gap")
    make_from_file_gap(graph_input);
  else {
    std::fprintf(stderr, "Error: unknown --format '%s' (expected gap|new|g6)\n",
                 format.c_str());
    return 1;
  }

  if(argc-optind>1)throw std::runtime_error("unexpected positional arguments");
  if(skip_disconnected&&allow_disconnected)throw std::runtime_error("conflicting disconnected-host options");
  if(draw&&json_path.empty())throw std::runtime_error("--svg requires --json (legacy mode already draws)");
  validate_host();
  if(draw&&!g.has_coords)throw std::runtime_error("SVG requires vertex coordinates (use new or g6 format)");
  rescale_coords_to_width(target_width);
  validate_host();
  const bool supplied=optind<argc;
  if(supplied) read_generators(argv[optind]);

  if (g.nvertices == 0) {
    std::cerr << "Empty host is not supported\n"; return 1;
  }
  if ((skip_disconnected || (!json_path.empty() && !allow_disconnected)) &&
      !host_connected()) {
    write_witness_json(json_path, occupancy, "skipped_disconnected", "none", "none", {});
    std::cerr << "Disconnected host skipped\n";
    return 0;
  }
  if (!json_path.empty() && !draw &&
      (homogeneous_cluster(false) || homogeneous_cluster(true))) {
    write_witness_json(json_path, occupancy, "complete", "homogeneous-cluster", "none", {all_vertices()});
    return 0;
  }
  // The family formulas give all maximal orbits, not just a half witness.
  // Leave legacy figure/failure generation and explicit generator files alone.
  if (family_shortcuts && !json_path.empty() && !draw && optind == argc) {
    if (auto result = exact_family_maxima()) {
      write_witness_json(json_path, occupancy, "complete", result->method,
                         "constructive", result->maximal);
      return 0;
    }
  }
  const std::string backend = init_solver_group(supplied);

  seed_obstructions();

  const int min_subgraph_size = occupancy.minimum();
  std::vector<subgraph> true_maximal_eppa;
  std::unordered_set<subgraph, SubgraphHash> verified_set;

  while (true) {
    maximal_transversals.clear();
    std::cerr << "\n--- CEGAR Iteration ---" << std::endl;
    std::cerr << "Generating transversals over "
              << obstruction_hypergraph.size() << " obstructions..."
              << std::endl;

    subgraph empty;
    search_transversals(empty, 0, min_subgraph_size);

    std::cerr << "Generated " << maximal_transversals.size()
              << " candidate transversals." << std::endl;
    if (maximal_transversals.empty()) {
      EPPA_REQUIRE(min_subgraph_size>1);
      std::cerr << "No transversals found of required size!" << std::endl;
      break;
    }

    bool found_new_obstruction = false;
    for (const auto &candidate : maximal_transversals) {
      if (verified_set.find(candidate) != verified_set.end())
        continue;

      subgraph obs = find_minimal_obstruction_in_set(candidate);
      if (obs.count() == 0) {
        if (verified_set.insert(candidate).second) {
          true_maximal_eppa.push_back(candidate);
        }
      } else {
        found_new_obstruction = true;
        std::cerr << "Candidate transversal failed. Found new minimal "
                     "obstruction of size "
                  << obs.count() << "!" << std::endl;
        add_obstruction_orbit(obs);
        break;
      }
    }

    if (!found_new_obstruction) {
      std::cerr << "All candidate transversals successfully verified! CEGAR "
                   "loop complete."
                << std::endl;
      break;
    }
  }

  std::vector<subgraph> unique_maximal;
  for (const auto &sg : true_maximal_eppa) {
    bool is_duplicate = false;
    for (const auto &existing : unique_maximal) {
      if (in_same_orbit(existing, sg)) {
        is_duplicate = true;
        break;
      }
    }
    if (!is_duplicate) {
      unique_maximal.push_back(sg);
    }
  }
  unique_maximal = filter_maximal_up_to_automorphism(unique_maximal);

  std::cerr << "Found " << unique_maximal.size()
            << " UNIQUE isomorphism classes of maximal EPPA subgraphs!"
            << std::endl;

  write_witness_json(json_path, occupancy, "complete", "exact-transversal", backend, unique_maximal);
  if (!json_path.empty() && !draw) return 0;
  const std::vector<vertex_map> &gens_for_label =
      !automorphisms.empty() ? automorphisms : generators;
  std::string graph_label = compute_graph_label(gens_for_label, g.nvertices);
  std::vector<int> block_system =
      find_block_system(gens_for_label, g.nvertices);

  report_host_summary(graph_label);
  emit_maximal_subgraphs(unique_maximal, base_filename, graph_label,
                         block_system, false, best_n, /*emit_dot=*/false);

  return 0;
} catch(const std::exception &e) {
  std::fprintf(stderr,"EPPA error: %s\n",e.what());
  return 1;
}
