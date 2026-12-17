// dijkstra: single-source shortest paths over a flat row-major adjacency
// matrix (R-slice corpus) plus single-destination path reconstruction.
// Discipline: `m` is `const&`, `dist`, `prev`, `done`, the caller-provided
// `path` are `&` (single-reference triples each, oracle governance vacuous,
// verdict honestly `unknown`); the seed inits `dist` to INF / `prev` to -1 /
// `done` to 0, then sets `dist[src] = 0`; the outer `while` settles at most
// `n` vertices: each round scans for the unsettled minimum (`best`, the G1
// gated idiom recast — gate one `done.at(i) == 0`, gate two
// `dist.at(i) < best`), breaks when none is reachable, marks it done, and
// relaxes its row `m.at(u*n+u)` (the G2 index computation) with the guarded
// relax (`w != 0`, target unsettled, `dist.at(u) != INF` so the signed
// `dist.at(u) + w` add, the slice's single `nsw` site, can never overflow
// under the 1..99 weight discipline). After the settle loop, an unreachable
// `dst` (`dist.at(dst) == INF`) returns 0 with no walk; otherwise the
// `prev`-chain is walked from `dst` back to `src` into `path` (the walk
// terminates because tight predecessors strictly decrease `dist`), then
// reversed in place (`2*i+1 < len` bound, wrapping `u64` subs that never
// underflow since `i` stays below the midpoint) so the buffer holds the
// forward src→dst chain. The return is the path length (`u64`), 0 exactly
// on unreachable. Reading past any vector, empty buffers, and the `n == 0`
// seed are all loud (the bound checks live in the `at()` callees; the
// cursor arithmetic is wrapping `u64`). Input discipline (roadmap R):
// `1 ≤ n ≤ 64`, every matrix entry `0` or `1..99`, `INF = 1000000000`
// sits far above every real distance (`63 * 99 = 6237`) and far below
// `i32` overflow on the guarded relax.
#include <vector>

static const int INF = 1000000000;

unsigned long dijkstra(const std::vector<int> &m, std::vector<int> &dist, std::vector<int> &prev, std::vector<int> &done, std::vector<int> &path, unsigned long n, unsigned long src, unsigned long dst) {
  for (unsigned long i = 0; i < n; i++) {
    dist.at(i) = INF;
    prev.at(i) = -1;
    done.at(i) = 0;
  }
  dist.at(src) = 0;
  prev.at(src) = -1;
  unsigned long settled = 0;
  while (settled < n) {
    unsigned long u = n;
    int best = INF;
    for (unsigned long i = 0; i < n; i++) {
      if (done.at(i) == 0 && dist.at(i) < best) {
        best = dist.at(i);
        u = i;
      }
    }
    if (u == n || best == INF) {
      break;
    }
    done.at(u) = 1;
    settled = settled + 1;
    for (unsigned long v = 0; v < n; v++) {
      int w = m.at(u * n + v);
      if (w != 0) {
        if (done.at(v) == 0) {
          if (dist.at(u) != INF) {
            int nd = dist.at(u) + w;
            if (nd < dist.at(v)) {
              dist.at(v) = nd;
              prev.at(v) = (int)u;
            }
          }
        }
      }
    }
  }
  if (dist.at(dst) == INF) {
    return 0;
  }
  unsigned long len = 0;
  unsigned long cur = dst;
  while (cur != src) {
    path.at(len) = (int)cur;
    cur = (unsigned long)prev.at(cur);
    len = len + 1;
  }
  path.at(len) = (int)src;
  len = len + 1;
  for (unsigned long i = 0; 2 * i + 1 < len; i++) {
    unsigned long j = len - 1 - i;
    int t = path.at(i);
    path.at(i) = path.at(j);
    path.at(j) = t;
  }
  return len;
}
