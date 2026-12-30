#include "../src/distance.hpp"

#include <fstream>
#include <set>

namespace {
constexpr array<Mask, 4> qRows = {0, 6, 12, 10};

bool has_defect(const Mat &x) {
    int n = x.size();
    for (const Mat &a : {x, transpose(x)}) {
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < i; ++j) {
                if (dot(a[i], a[j], n) != 2 * (j < 4 && i >= 4)) return false;
            }
        }
    }
    return true;
}

Mat upper_witness(Mat x) {
    int q = (x.size() - 4) / 4;
    for (int i = 0; i < 4; ++i) x[i] = (x[i] & ~low(4)) | (qRows[i] ^ bit(0));
    for (unsigned i = 4; i < x.size(); ++i)
        x[i] = (x[i] & ~low(4)) | qRows[(i - 4) / q];
    return x;
}

// Make the diagonal of D consist of the unique negatives in its four
// diagonal field blocks at order twenty. Order twelve needs no relabeling.
Mat align_diagonal(Mat x) {
    if (x.size() == 12) return x;
    for (int i = 4; i < 20; ++i) {
        Mask m = ((x[i] >> (i - i % 4)) & low(4));
        assert(popcount(m) == 1);
        int dst = i - i % 4 + countr_zero(m);
        if (i != dst) {
            swap(x[i], x[dst]);
            --i;
        }
    }
    return x;
}

// An equivalence of positive defects can use only a common signing on
// each axis. The two signs have product +1 in this normal form. The
// corner forces the same permutation of the four fields on both axes.
bool equivalent(const Mat &x, const Mat &y) {
    int q = (x.size() - 4) / 4;
    array<int, 4> fields = {0, 1, 2, 3};
    array<int, 4> within = {0, 1, 2, 3};
    vector<array<int, 4>> permutations;
    do {
        permutations.push_back(within);
    } while (next_permutation(within.begin(), within.begin() + q));

    array<array<int, 4>, 4> rows, cols;
    auto pair_matches = [&](int a, int b) {
        for (int i = 0; i < q; ++i)
            for (int j = 0; j < q; ++j)
                if (sign(x[4 + q * a + i], 4 + q * b + j) !=
                    sign(y[4 + q * fields[a] + rows[a][i]],
                         4 + q * fields[b] + cols[b][j])) return false;
        return true;
    };
    auto search = [&](auto &&self, int a) -> bool {
        if (a == 4) return true;
        for (const auto &r : permutations) {
            rows[a] = r;
            for (const auto &c : permutations) {
                if (q == 4 && c != r) continue;
                cols[a] = c;
                bool compatible = true;
                for (int b = 0; b < a; ++b)
                    compatible &= pair_matches(a, b) && pair_matches(b, a);
                if (compatible && self(self, a + 1)) return true;
            }
        }
        return false;
    };
    do {
        if (search(search, 0)) return true;
    } while (next_permutation(fields.begin(), fields.end()));
    return false;
}

Mat order12(int pattern) {
    Mat x(12);
    for (int a = 0; a < 4; ++a) {
        x[a] = bit(a) | (Mask(3) << (4 + 2 * a));
        for (int i = 0; i < 2; ++i) x[4 + 2 * a + i] = bit(a);
        for (int b = 0; b < 4; ++b) {
            if (b == a) continue;
            int orientation = pattern & 1;
            pattern >>= 1;
            for (int i = 0; i < 2; ++i)
                x[4 + 2 * a + i] |= bit(4 + 2 * b + (i ^ orientation));
        }
    }
    return x;
}

// Undo the construction of upper_witness using any four top rows of
// a Hadamard representative. A corner column has even parity on the
// top four rows and every outside column has odd parity there.
set<Mat> inverse_order20(const Mat &h) {
    set<Mat> matrices;
    for (int a = 0; a < 17; ++a)
    for (int b = a + 1; b < 18; ++b)
    for (int c = b + 1; c < 19; ++c)
    for (int d = c + 1; d < 20; ++d) {
        array<int, 4> top = {a, b, c, d};
        array<Mask, 20> column{};
        // Run all assignments of the four selected rows to the
        // four positions in the repair corner.
        do {
            for (int i = 0; i < 20; ++i) {
                column[i] = 0;
                for (int j = 0; j < 4; ++j)
                    if (h[top[j]] & bit(i)) column[i] |= bit(j);
            }
            // Complementing every selected row sign is equivalent to
            // complementing every column sign and each lower row sign.
            for (Mask top_sign = 0; top_sign < 8; ++top_sign) {
                array<vector<int>, 4> fields;
                array<int, 4> corner{};
                corner.fill(-1);
                Mask col_sign = 0;
                bool ok = true;
                for (int j = 0; j < 20; ++j) {
                    Mask v = column[j] ^ top_sign;
                    int w = popcount(v);
                    if (w & 1) {
                        if (w == 3) v ^= low(4), col_sign |= bit(j);
                        fields[countr_zero(v)].push_back(j);
                    } else {
                        // The columns of Q with column zero negated.
                        constexpr array<Mask, 4> templates = {15, 10, 6, 12};
                        int t = 0;
                        while (t < 4 && v != templates[t] && (v ^ low(4)) != templates[t])
                            ++t;
                        if (t == 4 || corner[t] != -1) {
                            ok = false;
                            break;
                        }
                        corner[t] = j;
                        if (v != templates[t]) col_sign |= bit(j);
                    }
                }
                if (!ok || any_of(corner.begin(), corner.end(), [](int j) { return j == -1; }))
                    continue;
                if (any_of(fields.begin(), fields.end(), [](const auto &f) { return f.size() != 4; }))
                    continue;
                array<vector<Mask>, 4> rows;
                for (int i = 0; i < 20; ++i) {
                    if (find(top.begin(), top.end(), i) != top.end()) continue;
                    Mask row = h[i] ^ col_sign;
                    if (row & bit(corner[0])) row ^= low(20);
                    Mask v = 0;
                    for (int j = 1; j < 4; ++j)
                        if (row & bit(corner[j])) v |= bit(j);
                    auto it = find(qRows.begin(), qRows.end(), v);
                    if (it == qRows.end()) {
                        ok = false;
                        break;
                    }
                    Mask m = bit(int(it - qRows.begin()));
                    for (int s = 0; s < 4; ++s)
                        for (int k = 0; k < 4; ++k)
                            if (row & bit(fields[s][k])) m |= bit(4 + 4 * s + k);
                    rows[it - qRows.begin()].push_back(m);
                }
                if (!ok || any_of(rows.begin(), rows.end(), [](const auto &f) { return f.size() != 4; }))
                    continue;
                Mat x;
                for (int i = 0; i < 4; ++i) x.push_back(bit(i) | (Mask(15) << (4 + 4 * i)));
                for (const auto &field : rows) x.insert(x.end(), field.begin(), field.end());
                if (has_defect(x)) matrices.insert(align_diagonal(x));
            }
        } while (next_permutation(top.begin(), top.end()));
    }
    return matrices;
}

void check_distances(const set<Mat> &cases) {
    vector<Mat> distinct;
    vector<unsigned> counts;
    for (const auto &x : cases) {
        unsigned i = 0;
        while (i < distinct.size() && !equivalent(x, distinct[i])) ++i;
        if (i == distinct.size()) {
            distinct.push_back(x);
            counts.push_back(0);
        }
        ++counts[i];
    }
    cout << "normal_forms=" << cases.size() << " orbits=" << distinct.size() << endl;
    for (unsigned i = 0; i < distinct.size(); ++i) {
        const auto &x = distinct[i];
        Bounds bounds(x);
        Mat upper = upper_witness(x);
        assert(energy(upper) == 0 && dist(x, upper) == int(x.size()) + 2);
        bounds.offer(upper);
        bounds.initial();
        bounds.lo = max(bounds.lo, int(x.size()) - 4);
        if (bounds.lo < bounds.hi) Bounds::Solver(bounds, 20000000000LL).solve();
        assert(bounds.lo == bounds.hi);
        cout << x.size() << ' ' << counts[i] << ' ' << bounds.lo << ' ' << bounds.probes
             << ' ' << encode(x) << ' ' << encode(bounds.witness) << endl;
    }
}
}

int main(int argc, char **argv) {
    set<Mat> cases12;
    for (int k = 0; k < (1 << 12); ++k) {
        Mat x = order12(k);
        if (has_defect(x)) cases12.insert(x);
    }
    check_distances(cases12);
    if (argc != 2) return 0;
    ifstream file(argv[1]);
    assert(file);
    set<Mat> cases20;
    string line;
    unsigned representatives = 0;
    while (getline(file, line)) {
        istringstream words(line);
        Mat h;
        Mask m;
        while (words >> hex >> m) h.push_back(m);
        assert(h.size() == 20 && energy(h) == 0);
        auto cases = inverse_order20(h);
        cout << "representative=" << ++representatives << " normal_forms=" << cases.size() << endl;
        cases20.merge(cases);
    }
    assert(representatives == 3);
    check_distances(cases20);
}
