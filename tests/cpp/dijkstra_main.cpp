// dijkstra_main: shell translation unit of the split
// Dijkstra program (Step 5.2 exemplar). Declares the
// kernel entry (resolved against dijkstra_kernel.cpp at
// link time; CIRGen elides the unused declaration) and
// carries the shell-side helper functions in admitted
// leaf/caller shapes. The modeled `main` (stdin decode)
// is the Lean shell of Step 5.3, following the P5-close
// precedent: syscalls live only in the native driver,
// which calls the kernel entry directly.
#include <cstdint>
#include <vector>

unsigned long dijkstra(const std::vector<int> &m,
                       std::vector<int> &dist,
                       std::vector<int> &prev,
                       std::vector<int> &done,
                       std::vector<int> &path, unsigned long n,
                       unsigned long src, unsigned long dst);

int32_t shell_add2(int32_t a, int32_t b) { return a + b; }

int32_t shell_div(int32_t a, int32_t b) { return a / b; }

int32_t shell_neg(int32_t a) { return -a; }

int32_t shell_max(int32_t a, int32_t b) { return a > b ? a : b; }

int32_t shell_abs(int32_t a) { return a >= 0 ? a : -a; }
