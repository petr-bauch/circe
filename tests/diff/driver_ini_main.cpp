// Whole-program differential driver for P5-close: the native INI
// binary is the end-to-end oracle (stdin in, lookup result out).
//
// Usage: `circe_ini_main_native <sec> <k1> <k2> <dflt>`, with the INI
// text on stdin. `sec`/`k1`/`k2` are single characters as argv text
// (the real `main`/`argv` surface, not the byte-number encoding the
// slice drivers use); `dflt` is a small int. The text is read fully
// from stdin and passed as a `string_view` to the real `ini_get2`
// (depth-2 DAG: entry -> wrapper -> proved core, so tampering any of
// the three C++ functions is caught). The result prints on one line;
// malformed input aborts loudly in C++ (nonzero exit, nothing to
// compare — the Lean side never sends it through the native path).
#include <cstdio>
#include <cstdlib>
#include <string>
#include <string_view>

int ini_get2(std::string_view text, std::string_view section,
             std::string_view k1, std::string_view k2, int dflt);

int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  std::string ssec(argv[1]), sk1(argv[2]), sk2(argv[3]);
  if (ssec.size() != 1 || sk1.size() != 1 || sk2.size() != 1)
    return 2;
  char *end = nullptr;
  long dflt = strtol(argv[4], &end, 10);
  if (end == argv[4] || *end != '\0')
    return 3;
  if (dflt < -1000000 || dflt > 1000000)
    return 3;
  std::string buf;
  char chunk[4096];
  size_t n = 0;
  while ((n = fread(chunk, 1, sizeof(chunk), stdin)) > 0)
    buf.append(chunk, n);
  if (ferror(stdin))
    return 3;
  std::string_view text(buf), section(ssec), k1(sk1), k2(sk2);
  printf("%d\n", (int)ini_get2(text, section, k1, k2, (int)dflt));
  return 0;
}
