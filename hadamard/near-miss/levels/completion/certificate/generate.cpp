// Search the column space of U modulo seven for short odd vectors.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using Row = array<int,16>;
using Matrix = array<Row,16>;
struct Cert { int mask, support; Row w; };

constexpr int all = 65535;
constexpr int order = 5764801;  // 7^8
Matrix V, U;
int cols[8];
bool covered[65536];

void basis() {
    Matrix a = U;
    int r = 0;
    for (int j = 0; j < 16; ++j) {
        int l = r;
        while (l < 16 && !a[l][j]) ++l;
        if (l == 16) continue;
        assert(r < 8);
        swap(a[l], a[r]);
        cols[r] = j;
        int f = 1;
        while ((a[r][j]*f + 70)%7 != 1) ++f;
        for (int &x : a[r]) x = (f*x + 70)%7;
        for (int i = 0; i < 16; ++i) if (i != r) {
            int z = a[i][j];
            for (int k = 0; k < 16; ++k) a[i][k] = (a[i][k] - z*a[r][k] + 70)%7;
        }
        ++r;
    }
    assert(r == 8);
}

bool representative(int v) {
    while (!(v%7)) v /= 7;
    return v%7 == 1;
}

Row word(int v) {
    Row a = {};
    for (int j = 0; j < 8; ++j, v /= 7)
        for (int i = 0; i < 16; ++i) a[i] += U[i][cols[j]]*(v%7);
    for (int &x : a) x = (x+70)%7;
    return a;
}

bool lift(const Row &a, int mask, Row &w) {
    constexpr int odd[] = {7,1,-5,3,-3,5,-1};
    Row b = {};
    for (int i = 0; i < 16; ++i) if (a[i]) {
        int z = (mask>>i)&1 ? -a[i] : a[i];
        for (int k = 0; k < 16; ++k) b[k] += z*V[i][k];
    }
    for (int f = 1; f <= 3; ++f) {
        int norm = 0;
        for (int j = 0; j < 16 && norm <= 56; ++j) {
            w[j] = odd[(f*b[j]+700)%7];
            norm += w[j]*w[j];
        }
        if (norm == 56) return true;
    }
    return false;
}

void print(const Cert &c) {
    cout << c.support << " " << c.mask;
    for (int k : c.w) cout << " " << k;
    cout << "\n";
}

int gain(const Cert &c, bool mark) {
    int free = all ^ c.support;
    int count = 0;
    for (int s = free;; s = (s-1)&free) {
        int m = c.mask | s;
        if (!covered[m]) count += 2;
        if (mark) covered[m] = covered[all^m] = true;
        if (!s) break;
    }
    return count;
}

int main() {
    int q, id, junk;
    cin >> q >> id;
    assert(q == 8 && id == 15);
    for (int i = 0; i < 4; ++i) cin >> junk;
    for (Matrix *p : {&V,&U}) for (auto &row : *p) for (int &x : row) cin >> x;
    assert(cin.good());
    basis();
    vector<Cert> pool;
    for (int v = 1; v < order; ++v) if (representative(v)) {
        Row a = word(v), w;
        int t = 0, supp = 0, indices[16];
        for (int i = 0; i < 16; ++i) if (a[i]) {
            indices[t++] = i;
            supp |= 1<<i;
        }
        if (t > 11) continue;
        for (int s = 0; s < (1<<(t-1)); ++s) {
            int mask = 0;
            for (int j = 0; j < t; ++j) mask |= ((s>>j)&1)<<indices[j];
            if (lift(a,mask,w)) pool.push_back({mask,supp,w});
        }
    }
    auto weight = [](const Cert &c) { return popcount(unsigned(c.support)); };
    sort(pool.begin(), pool.end(), [&](const Cert &a, const Cert &b) {
        return weight(a) < weight(b);
    });
    for (int t = 1; t <= 11; ++t) while (true) {
        int best = 0, which = -1;
        for (int i = 0; i < int(pool.size()); ++i) {
            if (weight(pool[i]) > t) break;
            int n = gain(pool[i],false);
            if (n > best) best = n, which = i;
        }
        if (!best) break;
        gain(pool[which],true);
        print(pool[which]);
    }
    // For residual masks try every image line without the weight restriction.
    for (int m = 0; m < 32768; ++m) if (!covered[m]) {
        for (int v = 1; v < order; ++v) if (representative(v)) {
            Row a = word(v), w;
            if (!lift(a,m,w)) continue;
            int supp = 0;
            for (int i = 0; i < 16; ++i) if (a[i]) supp |= 1<<i;
            print({m&supp,supp,w});
            covered[m] = true;
            break;
        }
        assert(covered[m]);
    }
}
