// ini_lookup: INI-like config query over a read-only text view
// (pillar-5 slice 1: string kit + pure parse core). Discipline:
// `text`, `section`, `key` are read-only `string_view` borrows;
// every byte goes through the checked `at()` path; the `i < n`
// guard keeps all reads in bounds (the OOB leg is unreachable but
// loud, the `vec_at_sum` precedent). Single-char section names,
// single-char keys, single-digit values; `#`/`;` comments, blank
// lines, and space/tab/CR whitespace are skipped. Malformed lines
// (bad headers, multi-char names, missing `=`, empty or
// non-digit values, trailing junk) abort loudly (`std::abort`,
// the new loud-abort skeleton); a missing key returns `dflt`.
// Flat single-`while` char state machine (no nested loops):
// states are line-start (0), comment (1), section-open (2),
// section-char (3), after-key (6), after-`=` (7), to-EOL (5).
// Early return on match (the `vec_find` precedent).
#include <cstdlib>
#include <string_view>

int ini_lookup(std::string_view text, std::string_view section,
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
