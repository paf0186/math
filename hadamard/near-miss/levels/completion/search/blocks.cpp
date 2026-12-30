// Exact mixed-equation search, with one representative per tested map.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int max_m = 16;
using Matrix = std::array<int, max_m * max_m>;

struct Transform {
    int shift;
    int direction;
};

struct Products {
    Matrix vu{}, uv{};
};

struct Signs {
    std::array<int, max_m> row{}, col{};
};

struct Trial {
    std::array<int, 4> blocks;
    std::array<Transform, 4> transforms;
    Signs signs;
};

std::vector<Transform> maps(int period, int h)
{
    std::vector<Transform> result;
    for (int shift = 0; shift < period; ++shift)
        for (int direction : {1, -1}) {
            // On three and four reduced indices these are all distinct.
            if (h < 3)
                std::abort();
            result.push_back({shift, direction});
        }
    return result;
}

Products contribution(int m, int dest, int source, int period, int defect_sign,
                      Transform map, const Matrix &v, const Matrix &u)
{
    Products result;
    int h = m / 4;
    for (int j = 0; j < h; ++j) {
        int pos = (period + map.shift + map.direction * j) % period;
        bool crossed = pos >= h;
        int k = dest * h + j;
        int p = source * h + pos % h;
        int v_sign = crossed ? defect_sign : 1;
        int u_sign = crossed ? -v_sign : 1;
        for (int r = 0; r < m; ++r)
            for (int c = 0; c < m; ++c) {
                result.vu[r * m + c] += v_sign * v[r * m + p] * u[k * m + c];
                result.uv[r * m + c] += u_sign * u[r * m + p] * v[k * m + c];
            }
    }
    return result;
}

bool factor(int m, const Products &products, Signs &signs)
{
    // Propagate over each component of the bipartite nonzero support graph.
    for (int start = 0; start < m; ++start) {
        if (signs.row[start])
            continue;
        signs.row[start] = 1;
        std::array<int, 2 * max_m> queue{};
        int end = 1;
        queue[0] = start;
        for (int head = 0; head < end; ++head) {
            int i = queue[head] % m;
            bool from_row = queue[head] < m;
            int current = from_row ? signs.row[i] : signs.col[i];
            for (int j = 0; j < m; ++j) {
                int pos = from_row ? i * m + j : j * m + i;
                if (!products.vu[pos])
                    continue;
                int ratio = products.vu[pos] == products.uv[pos] ? 1 : -1;
                auto &next = from_row ? signs.col[j] : signs.row[j];
                int expected = current * ratio;
                if (next && next != expected)
                    return false;
                if (!next) {
                    next = expected;
                    queue[end++] = from_row ? m + j : j;
                }
            }
        }
    }
    for (int j = 0; j < m; ++j)
        if (!signs.col[j])
            signs.col[j] = 1;
    return true;
}

void print_trial(char kind, int m, const Trial &trial)
{
    std::cout << kind;
    for (auto block : trial.blocks)
        std::cout << ' ' << block;
    for (auto map : trial.transforms)
        std::cout << ' ' << map.shift << ' ' << map.direction;
    if (kind == 'W') {
        for (int i = 0; i < m; ++i)
            std::cout << ' ' << trial.signs.row[i];
        for (int j = 0; j < m; ++j)
            std::cout << ' ' << trial.signs.col[j];
    }
    std::cout << '\n';
}

void search(int m, int period, int defect_sign, const Matrix &v, const Matrix &u)
{
    auto transforms = maps(period, m / 4);
    using Table = std::array<std::array<std::vector<Products>, 4>, 4>;
    Table table;
    for (int d = 0; d < 4; ++d)
        for (int s = 0; s < 4; ++s)
            for (auto t : transforms)
                table[d][s].push_back(contribution(m, d, s, period, defect_sign, t, v, u));

    std::array<int, 4> blocks = {0, 1, 2, 3};
    int tested = 0;
    int magnitude = 0;
    int solutions = 0;
    Trial first_good{}, first_bad_sign{};
    bool have_bad_sign = false;
    do {
        std::array<std::vector<Products> const *, 4> choices;
        for (int i = 0; i < 4; ++i)
            choices[i] = &table[i][blocks[i]];
        int n = static_cast<int>(transforms.size());
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                for (int k = 0; k < n; ++k)
                    for (int l = 0; l < n; ++l) {
                        ++tested;
                        auto &a = (*choices[0])[i];
                        auto &b = (*choices[1])[j];
                        auto &c = (*choices[2])[k];
                        auto &d = (*choices[3])[l];
                        Products products;
                        int p = 0;
                        for (; p < m * m; ++p) {
                            int vu = a.vu[p] + b.vu[p] + c.vu[p] + d.vu[p];
                            int uv = a.uv[p] + b.uv[p] + c.uv[p] + d.uv[p];
                            if (vu != uv && vu != -uv)
                                break;
                            products.vu[p] = vu;
                            products.uv[p] = uv;
                        }
                        if (p != m * m)
                            continue;
                        ++magnitude;
                        Trial trial{blocks, {transforms[i], transforms[j],
                                               transforms[k], transforms[l]}, {}};
                        if (factor(m, products, trial.signs)) {
                            if (solutions++ == 0)
                                first_good = trial;
                        } else if (!have_bad_sign) {
                            have_bad_sign = true;
                            first_bad_sign = trial;
                        }
                    }
    } while (std::next_permutation(blocks.begin(), blocks.end()));

    std::cout << tested << ' ' << magnitude << ' ' << solutions << '\n';
    if (solutions)
        print_trial('W', m, first_good);
    if (have_bad_sign)
        print_trial('F', m, first_bad_sign);
}

int main()
{
    int m, period, defect_sign;
    if (!(std::cin >> m >> period >> defect_sign) ||
        (m != 12 && m != 16) || (period != m / 4 && period != m / 2) ||
        (defect_sign != 1 && defect_sign != -1))
        return 1;
    Matrix v{}, u{};
    for (auto p : {&v, &u})
        for (int i = 0; i < m * m; ++i)
            if (!(std::cin >> (*p)[i]) || std::abs((*p)[i]) > 1)
                return 1;
    search(m, period, defect_sign, v, u);
}
