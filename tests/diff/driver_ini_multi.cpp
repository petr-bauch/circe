// Differential-test driver for Pillar 5 slice 2 `ini_get2`:
// args are `nt t0 ... t(nt-1) sec k1 k2 dflt` (bytes as signed
// 64-bit, range-checked to `[-128, 127]`; `sec`/`k1`/`k2` single
// bytes; `dflt` a small int), prints `ini_get2` over a
// `string_view` of those bytes on one line by calling the real
// `ini_get2` (depth-2 DAG: entry -> wrapper -> proved core, so
// tampering any of the three C++ functions is caught).
// Bytes travel as numbers (argv cannot carry NUL/newline as
// text); the `std::string` is built byte-by-byte so embedded
// zeroes and newlines work. Only clean (well-formed) inputs
// reach this binary: malformed lines abort loudly in C++
// (`std::abort`), which the Lean side never sends.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <string_view>

int ini_get2(std::string_view text, std::string_view section,
             std::string_view k1, std::string_view k2, int dflt);

int main(int argc, char **argv) {
  if (argc < 6)
    return 2;
  long nt = strtol(argv[1], 0, 10);
  if (nt < 0 || nt > 400 || argc != 6 + nt)
    return 2;
  std::string buf;
  for (long i = 0; i < nt; i++) {
    long long x = strtoll(argv[2 + i], 0, 10);
    if (x < -128 || x > 127)
      return 3;
    buf.push_back((char)x);
  }
  long long sec = strtoll(argv[2 + nt], 0, 10);
  long long key1 = strtoll(argv[3 + nt], 0, 10);
  long long key2 = strtoll(argv[4 + nt], 0, 10);
  long dflt = strtol(argv[5 + nt], 0, 10);
  if (sec < -128 || sec > 127 || key1 < -128 || key1 > 127 ||
      key2 < -128 || key2 > 127)
    return 3;
  if (dflt < -1000000 || dflt > 1000000)
    return 3;
  std::string ssec(1, (char)sec), sk1(1, (char)key1), sk2(1, (char)key2);
  std::string_view text(buf), section(ssec), k1(sk1), k2(sk2);
  printf("%d\n", (int)ini_get2(text, section, k1, k2, (int)dflt));
  return 0;
}
