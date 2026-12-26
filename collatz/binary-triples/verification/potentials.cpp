// Reconstruct the integer potentials of Appendix A. Compile with a C++17
// compiler and redirect standard output to a temporary file for grid.py.
// The Lean verifier checks all edges independently of this iteration.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;

// Each row represents all magnitudes in [i/S,(i+1)/S). The phase is
// the residue of the signed high part before adding that magnitude.
struct Row {
    std::array<int,4> successor;
    int weight;
};

static std::vector<int> phases(int q) {
    std::vector<int> result;
    for (int b = 0; b < q; ++b) {
        if (std::gcd(b,q) != 1) continue;
        bool safe = true;
        int r = b;
        do {
            if (8*r >= 7*q) safe = false;
            r = (2*r)%q;
        } while (r != b);
        if (safe) result.push_back(b);
    }
    return result;
}

// A bin meets at most two words. Compute both overlapping counts
// independently by repeated division, including the final position.
static int forced(Integer l, Integer D) {
    Integer B = 1;
    while (2*B <= D) B *= 2;
    auto count = [](Integer x) {
        int n = 0;
        for (; x >= 7; x /= 2) n += (x%8 == 7);
        return n;
    };
    return std::min(count(l*B/D),count(((l+1)*B-1)/D));
}

static void graph(int q, bool negative) {
    const int k = q == 1 ? 18 : q == 5 ? (negative ? 17 : 15) :
                  q == 7 ? (negative ? 16 : 15) : (negative ? 15 : 17);
    const int S = 1<<k, H = S/2;
    const auto phase = phases(q);
    const int n = static_cast<int>(phase.size())*H;
    std::vector<Row> rows(n);
    for (int j = 0; j < n; ++j) {
        const int i = H+j%H, b = phase[j/H];
        const Integer l = b*S + (negative ? -i-1 : i);
        const int h = forced(l,q*S);
        rows[j].weight = (3*h-4)*(negative ? 1000 : 1) - negative;
        for (int offset = 0; offset < 4; ++offset) {
            const int a = 3*i-negative+offset;
            const int f = a < 2*S ? 2 : 4;
            int dest = 0;
            while (dest*H < n && (f*phase[dest]-3*b)%q != 0) ++dest;
            if (dest*H >= n || a/f < H || a/f >= S)
                throw std::logic_error("incomplete successor set");
            rows[j].successor[offset] = dest*H+a/f-H;
        }
    }

    // Increasing a reversed potential repairs violated inequalities.
    // The limit on rounds only detects failure and cannot prove success.
    std::vector<int> value(n,0);
    for (int round = 0; ; ++round) {
        if (round == 500) throw std::logic_error("no stable potential");
        bool changed = false;
        for (int j = n-1; j >= 0; --j) {
            for (int dest : rows[j].successor) {
                int need = value[dest]-rows[j].weight;
                if (need > value[j]) {
                    changed = true;
                    value[j] = need;
                }
            }
        }
        if (!changed) break;
    }
    std::cerr << (negative ? -q : q) << " vertices " << n << " maximum "
              << *std::max_element(value.begin(),value.end()) << '\n';
    for (int j = 0; j < n; ++j) {
        if (j%H == 0) std::cout << (negative ? -q : q) << ' ' << phase[j/H];
        std::cout << ' ' << value[j];
        if ((j+1)%H == 0) std::cout << '\n';
    }
}

int main() {
    for (int q : {1,5,7,23}) {
        graph(q,false);
        if (q != 1) graph(q,true);
    }
}
