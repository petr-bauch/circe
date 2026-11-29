// Differential-test driver for Pillar 5 slice 1 `ini_lookup`:
// args are `nt t0 ... t(nt-1) sec key dflt` (bytes as signed
// 64-bit, range-checked to `[-128, 127]`; `sec`/`key` single
// bytes; `dflt` a small int), prints `ini_lookup` over a
// `string_view` of those bytes on one line by calling the real
// `ini_lookup` (so tampering the C++ under test is caught).
// Bytes travel as numbers (argv cannot carry NUL/newline as
// text); the `std::string` is built byte-by-byte so embedded
// zeroes and newlines work. Only clean (well-formed) inputs
// reach this binary: malformed lines abort loudly in C++
// (`std::abort`), which the Lean side never sends (it fuzzes
// clean inputs where forward, oracle, and native must agree).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <string_view>

int ini_lookup(std::string_view text, std::string_view section,
               std::string_view key, int dflt);

int main(int argc, char **argv) {
  if (argc < 5)
    return 2;
  long nt = strtol(argv[1], 0, 10);
  if (nt < 0 || nt > 400 || argc != 5 + nt)
    return 2;
  std::string buf;
  for (long i = 0; i < nt; i++) {
    long long x = strtoll(argv[2 + i], 0, 10);
    if (x < -128 || x > 127)
      return 3;
    buf.push_back((char)x);
  }
  long long sec = strtoll(argv[2 + nt], 0, 10);
  long long key = strtoll(argv[3 + nt], 0, 10);
  long dflt = strtol(argv[4 + nt], 0, 10);
  if (sec < -128 || sec > 127 || key < -128 || key > 127)
    return 3;
  if (dflt < -1000000 || dflt > 1000000)
    return 3;
  std::string ssec(1, (char)sec), skey(1, (char)key);
  std::string_view text(buf), section(ssec), k(skey);
  printf("%d\n", (int)ini_lookup(text, section, k, (int)dflt));
  return 0;
}
