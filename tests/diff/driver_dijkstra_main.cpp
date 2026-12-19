// Native oracle driver for the split Dijkstra program
// (Steps 5.2/5.3): reads the shell stdin format
//   n
//   n rows of n weights (decimal, whitespace-separated)
//   src dst
// builds the dense matrix, calls the kernel entry from
// dijkstra_kernel.cpp, and prints dist[dst]. Malformed
// input exits nonzero printing nothing — the shell
// contract the Lean model mirrors.
#include <cstdint>
#include <cstdio>
#include <vector>

unsigned long dijkstra(const std::vector<int> &m,
                       std::vector<int> &dist,
                       std::vector<int> &prev,
                       std::vector<int> &done,
                       std::vector<int> &path, unsigned long n,
                       unsigned long src, unsigned long dst);

int main() {
  unsigned long n;
  if (scanf("%lu", &n) != 1 || n == 0 || n > 64)
    return 1;
  std::vector<int> m(n * n);
  for (unsigned long i = 0; i < n * n; i++) {
    long w;
    if (scanf("%ld", &w) != 1 || w < 0 || w > 99)
      return 1;
    m[i] = (int)w;
  }
  unsigned long src, dst;
  if (scanf("%lu %lu", &src, &dst) != 2 || src >= n || dst >= n)
    return 1;
  std::vector<int> dist(n), prev(n), done(n), path(n);
  dijkstra(m, dist, prev, done, path, n, src, dst);
  printf("%d\n", dist[dst]);
  return 0;
}
