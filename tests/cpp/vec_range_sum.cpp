#include <cstdint>
#include <vector>
int vec_range_sum(const std::vector<std::int32_t> &v) {
    int s = 0;
    for (auto x : v) {
        s += x;
    }
    return s;
}
