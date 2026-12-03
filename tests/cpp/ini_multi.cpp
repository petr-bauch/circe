// ini_multi: Pillar 5 slice 2 corpus — multi-function composition over
// the proved `ini_lookup` core (depth-2 DAG: entry -> wrapper -> leaf).
// Discipline (inherited from slice 1): read-only `string_view` text /
// section / keys, single-char section/keys, single-digit values, loud
// `std::abort` on malformed lines, missing key returns `dflt`.
// The leaf below is the slice-1 core verbatim (same validated shape);
// `ini_lookup_or` probes with `INT_MIN` (outside the 0-9 value range,
// so probe-miss is unambiguous) and `ini_get2` maps the probe miss
// back to the user `dflt`. All three functions are `noinline` so the
// call graph survives CIRGen (checked: three `cir.func` definitions,
// `cir.call` sites only).
#include <climits>
#include <cstdlib>
#include <string_view>

__attribute__((noinline)) int ini_lookup(std::string_view text, std::string_view section,
               std::string_view key, int dflt) {
  if (section.size() != 1) {
    std::abort();
  }
  if (key.size() != 1) {
    std::abort();
  }
  int sec = section.at(0);
  int want = key.at(0);
  unsigned long n = text.size();
  unsigned long i = 0;
  int state = 0;
  int cur = 0;
  int have = 0;
  int kch = 0;
  while (i < n) {
    int ch = text.at(i);
    if (state == 0) {
      if (ch == 32) {
        i = i + 1;
      } else if (ch == 9) {
        i = i + 1;
      } else if (ch == 13) {
        i = i + 1;
      } else if (ch == 10) {
        i = i + 1;
      } else if (ch == 35) {
        state = 1;
        i = i + 1;
      } else if (ch == 59) {
        state = 1;
        i = i + 1;
      } else if (ch == 91) {
        state = 2;
        i = i + 1;
      } else {
        kch = ch;
        state = 6;
        i = i + 1;
      }
    } else if (state == 1) {
      if (ch == 10) {
        state = 0;
      }
      i = i + 1;
    } else if (state == 2) {
      if (ch == 10) {
        std::abort();
      }
      cur = ch;
      state = 3;
      i = i + 1;
    } else if (state == 3) {
      if (ch == 93) {
        have = 1;
        state = 5;
        i = i + 1;
      } else {
        std::abort();
      }
    } else if (state == 6) {
      if (ch == 32) {
        i = i + 1;
      } else if (ch == 9) {
        i = i + 1;
      } else if (ch == 13) {
        i = i + 1;
      } else if (ch == 61) {
        state = 7;
        i = i + 1;
      } else {
        std::abort();
      }
    } else if (state == 7) {
      if (ch == 32) {
        i = i + 1;
      } else if (ch == 9) {
        i = i + 1;
      } else if (ch == 13) {
        i = i + 1;
      } else if (ch == 48) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 0;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 49) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 1;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 50) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 2;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 51) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 3;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 52) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 4;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 53) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 5;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 54) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 6;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 55) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 7;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 56) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 8;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else if (ch == 57) {
        if (have == 1) {
          if (cur == sec) {
            if (kch == want) {
              return 9;
            }
          }
        }
        state = 5;
        i = i + 1;
      } else {
        std::abort();
      }
    } else if (state == 5) {
      if (ch == 10) {
        state = 0;
        i = i + 1;
      } else if (ch == 32) {
        i = i + 1;
      } else if (ch == 9) {
        i = i + 1;
      } else if (ch == 13) {
        i = i + 1;
      } else {
        std::abort();
      }
    } else {
      std::abort();
    }
  }
  // A final line without a trailing newline never sees its closing
  // character: a pending opener (`[`, section char, key, `=`) is a
  // truncated line, so it aborts exactly like its newline-terminated
  // malformed sibling. States 0 (line start), 1 (comment), and 5
  // (trailing spaces) are complete at end of text.
  if (state == 2) {
    std::abort();
  } else if (state == 3) {
    std::abort();
  } else if (state == 6) {
    std::abort();
  } else if (state == 7) {
    std::abort();
  }
  return dflt;
}

// Wrapper: first hit wins. Probes k1 with the out-of-range sentinel
// `INT_MIN` (values are single digits 0-9, so the probe never
// collides): a non-sentinel answer is k1's value, otherwise k2 is
// looked up with the user `dflt`.
__attribute__((noinline)) int ini_lookup_or(std::string_view text,
    std::string_view section, std::string_view k1,
    std::string_view k2, int dflt) {
  int probe = ini_lookup(text, section, k1, INT_MIN);
  if (probe != INT_MIN) {
    return probe;
  }
  return ini_lookup(text, section, k2, dflt);
}

// Entry: user-facing two-key lookup. Translates the wrapper's
// sentinel miss back to the user `dflt`.
__attribute__((noinline)) int ini_get2(std::string_view text,
    std::string_view section, std::string_view k1,
    std::string_view k2, int dflt) {
  int r = ini_lookup_or(text, section, k1, k2, INT_MIN);
  if (r == INT_MIN) {
    return dflt;
  }
  return r;
}
