// Exhaustion for n = r = 3 in the skew signed row-pair fill.
// Compile with c++ -O3 -std=c++17 check36.cpp -o check36
// Run ./check36 with no arguments.  Only the C++ standard library is needed.
// All filtering is by necessary conditions on the symmetric matrices 3 D_i.
// A nonzero "remaining" count would require additional work, not imply existence.
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

#include <numeric>
using namespace std;
struct M {
  int a[6][6] = {};
  int *operator[](int i) { return a[i]; }
  const int *operator[](int i) const { return a[i]; }
  M trans() const {
    M z;
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++)
        z[i][j] = a[j][i];
    return z;
  }
  M operator*(const M &y) const {
    M z;
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++)
        for (int k = 0; k < 6; k++)
          z[i][j] += a[i][k] * y[k][j];
    return z;
  }
};
M K[6][6];
constexpr int p = 7;
int mod(int x) {
  return (x % p + p) % p;
}
int idx[6][6];
void setidx() {
  int h = 0;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      idx[i][j] = idx[j][i] = h++;
  assert(h == 15);
}
// Homogeneous equations over F_7 for the 15 independent entries
// of a symmetric 6 by 6 matrix A with zero diagonal.  Each even
// closed word L based at this label gives A L - L A = 0.
struct Elim {
  int rank = 0;
  int mat[15][16] = {};
  void add(int *eq) {
    for (int i = 0; i < 15; i++) {
      int c = mod(eq[i]);
      if (!c)
        continue;
      if (mat[i][i]) {
        for (int j = i + 1; j < 15; j++)
          eq[j] -= c * mat[i][j];
      } else {
        int d = 1;
        while (d * c % p != 1)
          d++;
        for (int j = i; j < 15; j++)
          mat[i][j] = mod(d * eq[j]);
        rank++;
        break;
      }
    }
  }
  void commute(const M &B, bool sym) {
    for (int i = 0; i < 6; i++)
      for (int j = (sym ? i + 1 : 0); j < 6; j++) {
        int v[16] = {};
        for (int k = 0; k < 6; k++) {
          if (k != i)
            v[idx[i][k]] += B[k][j];
          if (k != j)
            v[idx[j][k]] -= B[i][k];
        }
        add(v);
        if (rank == 15)
          return;
      }
  }
};
// If rows have equal sign product their half-dot-product is odd.
// Otherwise it is even.  The whole row of 3 D has squared norm 9.
bool valid(const M &A) {
  int c[6] = {};
  for (int j = 1; j < 6; j++)
    c[j] = 1 - (abs(A[0][j]) % 2);
  for (int i = 0; i < 6; i++) {
    int wt = 0;
    if (A[i][i])
      return false;
    for (int j = 0; j < 6; j++)
      if (i != j) {
        int v = abs(A[i][j]);
        if (v > 3 || v % 2 != (c[i] == c[j]) || A[i][j] != A[j][i])
          return false;
        wt += v * v;
      }
    if (wt > 9)
      return false;
  }
  return true;
}
int center(int x) {
  return mod(x + 3) - 3;
}
// Once reduced modulo 7, each possible entry has a unique lift
// to [-3,3].  The zero solution fails the two-color test.
vector<M> candidates(const Elim &E) {
  int free = 15 - E.rank;
  vector<M> ret;
  assert(free <= 6);
  int cnt = 1;
  for (int i = 0; i < free; i++)
    cnt *= 7;
  for (int w = 1; w < cnt; w++) {
    int x[16] = {}, u = w;
    for (int j = 14; j >= 0; j--) {
      if (E.mat[j][j]) {
        int z = 0;
        for (int k = j + 1; k < 15; k++)
          z -= E.mat[j][k] * x[k];
        x[j] = center(z);
      } else {
        x[j] = center(u % 7);
        u /= 7;
      }
    }
    M A;
    for (int i = 0; i < 6; i++)
      for (int j = i + 1; j < 6; j++)
        A[i][j] = A[j][i] = x[idx[i][j]];
    if (valid(A))
      ret.push_back(A);
  }
  return ret;
}

M Iden() {
  M a;
  for (int i = 0; i < 6; i++)
    a[i][i] = 1;
  return a;
}
bool eq(const M &a, const M &b) {
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      if (a[i][j] != b[i][j])
        return false;
  return true;
}
// In the triple-edge graph, every off-diagonal K block used in the
// transport step has an integer inverse.  Recover it modulo 7, then
// certify the inverse over the integers before using it.
M invm(const M &a) {
  int x[6][12] = {};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++) {
      x[i][j] = mod(a[i][j]);
      x[i][j + 6] = (i == j);
    }
  for (int i = 0; i < 6; i++) {
    int r = i;
    while (r < 6 && x[r][i] == 0)
      r++;
    assert(r < 6);
    swap(x[r], x[i]);
    int f = 1;
    while (f * x[i][i] % 7 != 1)
      f++;
    for (int j = 0; j < 12; j++)
      x[i][j] = mod(x[i][j] * f);
    for (int t = 0; t < 6; t++)
      if (t != i) {
        int y = x[t][i];
        for (int j = 0; j < 12; j++)
          x[t][j] = mod(x[t][j] - y * x[i][j]);
      }
  }
  M b;
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      b[i][j] = center(x[i][j + 6]);
  assert(eq(a * b, Iden()));
  return b;
}
M neg(M x) {
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      x[i][j] = -x[i][j];
  return x;
}
M A[6], C[6], B[6];
M I[6][6];
void prepInv() {
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      if (i != j)
        I[i][j] = invm(K[i][j]);
}
// With 3 D_i = [ A_i, B_i ; B_i^t, C_i ], solve
// A_i K_ij = -K_ij C_j from A_0, then check every ordered pair.
bool prop(M a) {
  A[0] = a;
  for (int j = 1; j < 6; j++) {
    C[j] = neg(I[0][j] * a * K[0][j]);
    if (!valid(C[j]))
      return false;
  }
  for (int i = 1; i < 6; i++) {
    int j = (i == 1 ? 2 : 1);
    A[i] = neg(K[i][j] * C[j] * I[i][j]);
    if (!valid(A[i]))
      return false;
  }
  C[0] = neg(I[1][0] * A[1] * K[1][0]);
  if (!valid(C[0]))
    return false;
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      if (i != j) {
        if (!eq(A[i] * K[i][j], neg(K[i][j] * C[j])))
          return false;
      }
  return true;
}

// The B block at label zero satisfies B L = L B for an even loop L,
// B L = L B^t for an odd loop.  Pivot from the right so an equation
// can be tested as soon as its last variable is assigned.
struct Filter {
  int rank = 0;
  int mat[36][36] = {};
  void add(int *eq) {
    for (int i = 35; i >= 0; i--) {
      int c = mod(eq[i]);
      if (!c)
        continue;
      if (mat[i][i]) {
        for (int j = i - 1; j >= 0; j--)
          eq[j] -= c * mat[i][j];
      } else {
        int d = 1;
        while (d * c % p != 1)
          d++;
        for (int j = 0; j <= i; j++)
          mat[i][j] = mod(d * eq[j]);
        rank++;
        break;
      }
    }
  }
  void addloop(const M &Y, bool odd) {
    for (int i = 0; i < 6; i++)
      for (int j = 0; j < 6; j++) {
        int eq[36] = {};
        for (int k = 0; k < 6; k++) {
          eq[6 * i + k] += Y[k][j];
          eq[odd ? 6 * j + k : 6 * k + j] -= Y[i][k];
        }
        add(eq);
      }
  }
  bool validstep(const M &b, int row) const {
    for (int i = 6 * row; i < 6 * row + 6; i++)
      if (mat[i][i]) {
        int d = 0;
        for (int j = 0; j <= i; j++)
          d += mat[i][j] * b[j / 6][j % 6];
        if (mod(d) != 0)
          return false;
      }
    return true;
  }
};
Filter F;
void prepLoop() {
  F = Filter();
  for (int i = 1; i < 6; i++) {
    F.addloop(K[0][i] * K[i][0], false);
    for (int j = 1; j < 6; j++)
      if (i != j)
        F.addloop(K[0][i] * K[i][j] * K[j][0], true);
  }
}

// Enumerate B_0 row by row.  Try both ways to align parity classes.
// In each class the size h obeys h-1 = 9 mod 4 by summing squares.
// Check [A B ; B^t C]^2 = 9 I and the short loops at zero.
vector<M> getrows(const M &a, const M &c) {
  vector<M> out;
  for (int color = 0; color < 2; color++) {
    int pa[6] = {}, pc[6] = {};
    for (int i = 0; i < 6; i++) {
      pa[i] = (i > 0 ? 1 - abs(a[0][i]) % 2 : 0);
      pc[i] = (i > 0 ? 1 - abs(c[0][i]) % 2 : 0) ^ color;
    }
    int sz = accumulate(pa, pa + 6, 0) + accumulate(pc, pc + 6, 0);
    if (sz % 4 != 2)
      continue;
    auto aa = a * a, cc = c * c;
    vector<array<int, 6>> rows[6];
    for (int i = 0; i < 6; i++) {
      array<int, 6> u = {};
      auto chooserow = [&](auto &self, int j, int wt) -> void {
        if (wt > 9)
          return;
        if (j == 6) {
          if (wt == 9)
            rows[i].push_back(u);
          return;
        }
        int l = (pa[i] == pc[j] ? 1 : 0);
        for (int v = -2 - l; v <= 2 + l; v += 2) {
          if (v * v + cc[j][j] > 9)
            continue;
          u[j] = v;
          self(self, j + 1, wt + v * v);
        }
      };
      chooserow(chooserow, 0, aa[i][i]);
      if (rows[i].empty())
        break;
    }
    M b;
    auto combine = [&](auto &self, int i) -> void {
      if (i == 6) {
        if (!eq(a * b, neg(b * c)))
          return;
        auto bb = b.trans() * b;
        for (int j = 0; j < 6; j++)
          for (int k = 0; k < 6; k++)
            if (bb[j][k] + cc[j][k] != 9 * (j == k))
              return;
        out.push_back(b);
        return;
      }
      for (auto &u : rows[i]) {
        bool ok = true;
        for (int j = 0; j < i && ok; j++)
          if (inner_product(u.begin(), u.end(), b[j], aa[i][j]) != 0)
            ok = false;
        if (!ok)
          continue;
        for (int j = 0; j < 6; j++)
          b[i][j] = u[j];
        if (F.validstep(b, i))
          self(self, i + 1);
      }
    };
    if (!rows[5].empty())
      combine(combine, 0);
  }
  return out;
}
// B_i K_ij = K_ij B_j^t.  This test alone rejects the remaining
// lifts.  We do not need to impose the existence of a sign basis.
bool propB(const M &b) {
  B[0] = b;
  for (int j = 1; j < 6; j++) {
    B[j] = (I[0][j] * b * K[0][j]).trans();
  }
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      if (i != j)
        if (!eq(B[i] * K[i][j], K[i][j] * B[j].trans()))
          return false;
  return true;
}

// Each of nine copies of the order-four conference matrix is
// specified by the pair of labels MISSING from its four columns.
// The rows are grouped by their three-label supports, encoded as bit sets.
using Matching = array<int, 36>;
vector<Matching> perms, out;
vector<int> patterns[64];
int lab[36], posl[36];
int V4[4][4] = {{0, 1, 1, 1}, {-1, 0, 1, -1}, {-1, -1, 0, 1}, {-1, 1, -1, 0}};
// Choose a bijection between each pair of complementary patterns,
// retaining only the least matching under equal-block permutations.
void comb(Matching &ma, int x) {
  if (x >= 32) {
    for (const auto &pm : perms) {
      Matching other;
      for (int i = 0; i < 36; i++)
        other[pm[i]] = pm[ma[i]];
      if (other < ma)
        return;
    }
    out.push_back(ma);
    return;
  }
  if (patterns[x].empty()) {
    comb(ma, x + 1);
    return;
  }
  auto p = patterns[63 - x];
  assert(p.size() == patterns[x].size());
  do {
    for (int i = 0; i < (int)p.size(); i++) {
      int y = patterns[x][i], z = p[i];
      ma[y] = z;
      ma[z] = y;
    }
    comb(ma, x + 1);
  } while (next_permutation(p.begin(), p.end()));
}
void getunsigned(int seq[]) {
  for (auto &v : patterns)
    v.clear();
  perms.clear();
  out.clear();
  int count[6] = {};
  for (int i = 0; i < 9; i++) {
    int t = 0;
    for (int k = 0; k < 6; k++)
      if (seq[2 * i] != k && seq[2 * i + 1] != k) {
        lab[4 * i + t] = k;
        posl[4 * i + t] = count[k]++;
        patterns[63 - (1 << seq[2 * i]) - (1 << seq[2 * i + 1]) - (1 << k)].push_back(4 * i +
                                                                                      t);
        t++;
      }
  }
  // All repeated blocks have consecutive indices.
  array<int, 9> perm;
  iota(perm.begin(), perm.end(), 0);
  do {
    bool ok = true;
    for (int i = 0; i < 9; i++)
      if (seq[2 * perm[i]] != seq[2 * i] || seq[2 * perm[i] + 1] != seq[2 * i + 1]) {
        ok = false;
        break;
      }
    if (ok) {
      Matching p;
      for (int i = 0; i < 36; i++)
        p[i] = 4 * perm[i / 4] + i % 4;
      perms.push_back(p);
    }
  } while (next_permutation(perm.begin(), perm.end()));
  Matching ma;
  comb(ma, 0);
}
// Orient each edge from its smaller row index to its larger one.
// Multiplying all rows and columns in a conference block by -1
// preserves W, so we can fix signs on a spanning forest.
int gauges(Matching ma, Matching &bit) {
  int i0[9];
  iota(i0, i0 + 9, 0);
  int cnt = 0;
  for (int i = 0; i < 36; i++)
    if (i < ma[i]) {
      int j = ma[i], s = i0[i / 4], t = i0[j / 4];
      if (s == t) {
        bit[i] = 1 << cnt;
        cnt++;
      } else {
        bit[i] = 0;
        for (int &v : i0)
          if (v == s)
            v = t;
      }
    }
  return cnt;
}
// Directly accumulate the six-by-six blocks of W^t T W.
void makegen(Matching ma, Matching bit, int signs) {
  for (auto &row : K)
    for (auto &x : row)
      x = M();
  for (int i = 0; i < 36; i++)
    if (i < ma[i]) {
      int j = ma[i], sg = (signs & bit[i] ? -1 : 1);
      for (int h = i - i % 4; h < i - i % 4 + 4; h++)
        if (h != i)
          for (int k = j - j % 4; k < j - j % 4 + 4; k++)
            if (k != j) {
              int u = lab[h], v = lab[k], a = posl[h], b = posl[k],
                  val = sg * V4[i % 4][h % 4] * V4[j % 4][k % 4];
              assert(u != v);
              K[u][v][a][b] += val;
              K[v][u][b][a] -= val;
            }
    }
}
// Even loops of lengths two and four are enough.  We can omit
// the reverse orientation, which gives the transposed equation.
Elim eval(int r) {
  Elim E;
  for (int i = 0; i < 6; i++)
    if (i != r) {
      E.commute(K[r][i] * K[i][r], true);
      if (E.rank == 15)
        return E;
    }
  for (int i = 0; i < 6; i++)
    if (i != r)
      for (int j = 0; j < 6; j++)
        if (i != j && j != r)
          for (int k = 0; k <= i; k++)
            if (k != j && k != r) {
              E.commute((K[r][i] * K[i][j]) * (K[j][k] * K[k][r]), i == k);
              if (E.rank == 15)
                return E;
            }
  return E;
}

struct Stats {
  long long tested = 0, nullspace = 0, shape = 0, lifts = 0;
};
void testcase(int id, Stats &st) {
  st.tested++;
  if (id == 0) {
    Elim e = eval(0);
    if (e.rank == 15)
      return;
    st.nullspace++;
    assert(e.rank >= 9);
    auto options = candidates(e);
    if (options.empty())
      return;
    st.shape++;
    prepInv();
    prepLoop();
    for (const auto &a : options)
      if (prop(a)) {
        for (const auto &b : getrows(A[0], C[0]))
          if (propB(b))
            st.lifts++;
      }
  } else {
    // For every other graph it suffices to examine the diagonal blocks.
    for (int i = 0; i < 6; i++) {
      auto e = eval(i);
      if (e.rank == 15)
        return;
      if (e.rank >= 11 && candidates(e).empty())
        return;
    }
    st.lifts++;
  }
}
using Graph = array<int, 18>;

// Generate all cubic loopless multigraphs on six vertices by their
// nondecreasing list of nine edges. Reduce by all 6! vertex permutations.
set<Graph> labelled;
void build(int start, int depth, Graph &g, array<int, 6> &deg) {
  if (depth == 9) {
    labelled.insert(g);
    return;
  }
  for (int i = 0; i < 6; i++) {
    if (deg[i] == 3)
      continue;
    for (int j = i + 1; j < 6; j++) {
      if (6 * i + j < start || deg[j] == 3)
        continue;
      g[2 * depth] = i;
      g[2 * depth + 1] = j;
      ++deg[i];
      ++deg[j];
      build(6 * i + j, depth + 1, g, deg);
      --deg[i];
      --deg[j];
    }
    // The least vertex whose degree is still below three must come next.
    break;
  }
}
vector<Graph> graphreps() {
  Graph g{};
  array<int, 6> degree{};
  build(0, 0, g, degree);
  assert(labelled.size() == 760);
  vector<Graph> reps;
  while (!labelled.empty()) {
    g = *labelled.begin();
    reps.push_back(g);
    array<int, 6> perm{0, 1, 2, 3, 4, 5};
    do {
      array<pair<int, int>, 9> edges;
      for (int j = 0; j < 9; j++)
        edges[j] = minmax(perm[g[2 * j]], perm[g[2 * j + 1]]);
      sort(edges.begin(), edges.end());
      Graph y;
      for (int j = 0; j < 9; j++) {
        y[2 * j] = edges[j].first;
        y[2 * j + 1] = edges[j].second;
      }
      labelled.erase(y);
    } while (next_permutation(perm.begin(), perm.end()));
  }
  assert(reps.size() == 9);
  auto triple = [](const Graph &x) {
    for (int i = 0; i < 18; i++)
      if (x[i] != x[6 * (i / 6) + i % 2])
        return false;
    return true;
  };
  assert(count_if(reps.begin(), reps.end(), triple) == 1);
  iter_swap(reps.begin(), find_if(reps.begin(), reps.end(), triple));
  return reps;
}
int main() {
  setidx();
  long long total = 0, passed = 0;
  auto graphs = graphreps();
  cout << "id   omitted pairs                     unsigned   signed     remaining" << endl;
  for (int id = 0; id < 9; id++) {
    getunsigned(graphs[id].data());
    Stats st;
    for (const auto &ma : out) {
      Matching bit = {};
      int b = gauges(ma, bit);
      for (int i = 0; i < (1 << b); i++) {
        makegen(ma, bit, i);
        testcase(id, st);
      }
    }
    total += st.tested;
    passed += st.lifts;
    cout << id << "    ";
    for (int j = 0; j < 9; j++)
      cout << graphs[id][2 * j] << graphs[id][2 * j + 1] << " ";
    cout << "      " << out.size() << "        " << st.tested << "        " << st.lifts
         << endl;
    if (id == 0)
      cout << "     after loop equations " << st.nullspace << ", after parity and norm "
           << st.shape << endl;
  }
  cout << "Signed cases tested " << total << ", remaining " << passed << endl;
  assert(total == 2870272);
  return int(passed != 0);
}
