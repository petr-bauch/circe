// Differential-test driver for single-source Dijkstra over a flat
// row-major adjacency matrix: args are `nm m0 ... nd d0 ... np p0 ...
// no o0 ... npa pa0 ... n src dst` (matrix/dist/prev/done/path values
// as signed 64-bit, range-checked to `int32_t`; `n`/`src`/`dst` as
// unsigned 64-bit), applies `dijkstra(m, dist, prev, done, path, n,
// src, dst)` to locally built vectors (the entry takes the matrix by
// `const&` and the buffers by mutable `&`; the caller owns
// construction — growth paths never run here) and prints the
// resulting path length on the first line and the path words on the
// second line by calling the real entry (so tampering the C++ under
// test is caught). Any `at()` miss throws `std::out_of_range`
// natively: the driver catches it and exits 4 (the Lean side expects
// loud `.error` there). The arg count is exact (`argc == 9 + nm +
// nd + np + no + npa`: `argv[0]` plus the eight header words).
// Mismatch = P0.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <vector>
#include <stdexcept>

unsigned long dijkstra(const std::vector<int> &m, std::vector<int> &dist,
                       std::vector<int> &prev, std::vector<int> &done,
                       std::vector<int> &path, unsigned long n,
                       unsigned long src, unsigned long dst);

static std::vector<int32_t> readVec(char **argv, long &at, long nw,
                                    const char *what) {
  std::vector<int32_t> v;
  for (long k = 0; k < nw; k++) {
    long long w = strtoll(argv[at++], 0, 10);
    if (w < INT32_MIN || w > INT32_MAX) {
      fprintf(stderr, "bad %s word\n", what);
      exit(3);
    }
    v.push_back((int32_t)w);
  }
  return v;
}

int main(int argc, char **argv) {
  if (argc < 9)
    return 2;
  long pos = 1;
  long nm = strtol(argv[pos++], 0, 10);
  if (nm < 0 || nm > 64)
    return 2;
  std::vector<int32_t> m = readVec(argv, pos, nm, "m");
  long nd = strtol(argv[pos++], 0, 10);
  if (nd < 0 || nd > 64)
    return 2;
  std::vector<int32_t> dist = readVec(argv, pos, nd, "dist");
  long np = strtol(argv[pos++], 0, 10);
  if (np < 0 || np > 64)
    return 2;
  std::vector<int32_t> prev = readVec(argv, pos, np, "prev");
  long no = strtol(argv[pos++], 0, 10);
  if (no < 0 || no > 64)
    return 2;
  std::vector<int32_t> done = readVec(argv, pos, no, "done");
  long npa = strtol(argv[pos++], 0, 10);
  if (npa < 0 || npa > 64)
    return 2;
  std::vector<int32_t> path = readVec(argv, pos, npa, "path");
  if (argc != pos + 3)
    return 2;
  unsigned long n = strtoul(argv[pos++], 0, 10);
  unsigned long src = strtoul(argv[pos++], 0, 10);
  unsigned long dst = strtoul(argv[pos++], 0, 10);
  unsigned long got = 0;
  try {
    got = dijkstra(m, dist, prev, done, path, n, src, dst);
  } catch (const std::out_of_range &) {
    return 4;
  }
  printf("%lu\n", got);
  for (size_t k = 0; k < path.size(); k++) {
    if (k)
      printf(" ");
    printf("%d", path[k]);
  }
  printf("\n");
  return 0;
}
