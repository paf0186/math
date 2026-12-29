// Necessary local conditions from 2612.10590 Sections 4 and 5.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint64_t;
constexpr int N = 14;
constexpr int P = 17;
struct Mat {
    int v[N][N] = {};
    int *operator[](int i) {return v[i];}
    const int *operator[](int i) const {return v[i];}
};
int d, n, r;
int mod(int a) {return (a%P+P)%P;}
int inv(int a) {
    for (int b=1;b<P;b++) if (mod(a*b)==1) return b;
    abort();
}
struct System {
    int size, rank = 0;
    int mat[N*N][N*N];
    bool used[N*N] = {};
    System(int k):size(k) {}
    void add(int *a) {
        for (int i=0;i<size;i++) {
            int z=mod(a[i]);
            if (!z) continue;
            if (used[i]) {
                for (int j=i+1;j<size;j++) a[j]-=z*mat[i][j];
            } else {
                int b=inv(z);
                for (int j=i+1;j<size;j++) mat[i][j]=mod(mod(a[j])*b);
                used[i]=true;
                rank++;
                return;
            }
        }
    }
    void solve(int code,int *v) const {
        for (int i=size-1;i>=0;i--) {
            if (used[i]) {
                int z=0;
                for (int j=i+1;j<size;j++) z-=mat[i][j]*v[j];
                v[i]=mod(z);
            } else {v[i]=code%P;code/=P;}
            if (v[i]>P/2) v[i]-=P;
        }
    }
};
int idx[N][N];
void commute(System &sys,const Mat &L,bool sym) {
    for (int i=0;i<d;i++) for (int j=sym?i+1:0;j<d;j++) {
        int eq[N*N]={};
        for (int k=0;k<d;k++) {
            if (!sym || i!=k) eq[sym?idx[i][k]:i*d+k]+=L[k][j];
            if (!sym || j!=k) eq[sym?idx[k][j]:k*d+j]-=L[i][k];
        }
        sys.add(eq);
        if (sys.rank==sys.size) return;
    }
}
bool possible(const Mat &A) {
    int color[N]={};
    for (int i=1;i<d;i++) color[i]=1-abs(A[0][i])%2;
    for (int i=0;i<d;i++) {
        int norm=0;
        for (int j=0;j<d;j++) {
            if (i!=j && abs(A[i][j])%2!=(color[i]==color[j])) return false;
            norm+=A[i][j]*A[i][j];
        }
        if (norm>r*r) return false;
    }
    return true;
}
bool orth(const Mat &A,const Mat &B) {
    for (int i=0;i<d;i++) for (int j=i;j<d;j++) {
        int sum=0;
        for (int k=0;k<d;k++) sum+=A[i][k]*A[j][k]+B[i][k]*B[j][k];
        if (sum!=r*r*(i==j)) return false;
    }
    return true;
}
struct Edge {int x,y,bit,sign;};
vector<vector<Edge>> graphs;

int test(Word signs, int depth) {
    System S(d*(d-1)/2);
    vector<Mat> loops;
    for (int j=0;j<depth;j++) {
        const auto &edges=graphs[j];
        Mat K,L;
        for (auto e:edges) K[e.x][e.y]+=((signs>>e.bit)&1)?-e.sign:e.sign;
        for (int i=0;i<d;i++) for (int j=0;j<d;j++)
            for (int k=0;k<d;k++) L[i][j]+=K[i][k]*K[j][k];
        commute(S,L,true);
        if (S.rank==S.size) return 0;
        loops.push_back(L);
    }
    if (S.size-S.rank>3) return 3;
    int v[N*N], total=1;
    for (int i=S.rank;i<S.size;i++) total*=P;
    vector<Mat> As;
    for (int a=1;a<total;a++) {
        Mat A;
        S.solve(a,v);
        for (int i=0;i<d;i++) for (int j=i+1;j<d;j++) A[i][j]=A[j][i]=v[idx[i][j]];
        if (possible(A)) As.push_back(A);
    }
    if (As.empty()) return 1;
    System F(d*d);
    for (auto &L:loops) commute(F,L,false);
    if (F.size-F.rank>4) return 3;
    total=1;
    for (int i=F.rank;i<F.size;i++) total*=P;
    for (int a=0;a<total;a++) {
        F.solve(a,v);
        Mat B;
        for (int i=0;i<d*d;i++) B[i/d][i%d]=v[i];
        for (auto &A:As) if (orth(A,B)) return 4;
    }
    return 2;
}

// Each matching sign is one binary variable. Remove vertex signs
// on a spanning forest of the selected bipartite K blocks.
vector<Word> switches(int vars) {
    vector<vector<pair<int,int>>> adj((graphs.size()+1)*d);
    for (int j=0;j<(int)graphs.size();j++) for (auto e:graphs[j]) {
        int y=(j+1)*d+e.y;
        adj[e.x].emplace_back(y,e.bit);
        adj[y].emplace_back(e.x,e.bit);
    }
    vector<Word> val(adj.size()), piv(vars);
    vector<bool> seen(adj.size());
    for (int x=0;x<(int)adj.size();x++) if (!seen[x]) {
        vector<int> todo{x};
        seen[x]=true;
        while (!todo.empty()) {
            int z=todo.back();todo.pop_back();
            for (auto [y,bit]:adj[z]) {
                Word t=val[z]^(Word(1)<<bit);
                if (!seen[y]) {
                    val[y]=t;seen[y]=true;todo.push_back(y);
                } else {
                    t^=val[y];
                    while (t) {
                        int b=__builtin_ctzll(t);
                        if (piv[b]) t^=piv[b];
                        else {piv[b]=t;break;}
                    }
                }
            }
        }
    }
    return piv;
}

// Add free bits for the larger graph. Cancel their effects on the
// old cycle signs by solving the old triangular system backwards.
vector<Word> extend(const vector<Word> &prev, const vector<Word> &piv) {
    vector<Word> delta;
    for (int b=0;b<(int)piv.size();b++) {
        assert(!prev[b] || piv[b]);
        if (!piv[b] || prev[b]) continue;
        Word v=Word(1)<<b;
        for (int i=(int)piv.size()-1;i>=0;i--)
            if (__builtin_parityll(v & prev[i])) v|=Word(1)<<i;
        delta.push_back(v);
    }
    return delta;
}
int main(int argc,char **argv) {
    assert(argc>=3);
    cin>>n>>r;
    d=2*r;
    assert(cin && d<=N && d*n<64 && d<P);
    vector<vector<int>> W(2*d*n,vector<int>(2*d*n));
    for (auto &row:W) for (int &a:row) cin>>a;
    vector<pair<int,int>> match(d*n);
    for (auto &[x,y]:match) cin>>x>>y;
    assert(cin);
    int c=0;
    for (int i=0;i<d;i++) for (int j=i+1;j<d;j++) idx[i][j]=idx[j][i]=c++;
    int i=stoi(argv[1]);
    vector<Word> prev(d*n), cases{0};
    int dim=0;
    for (int arg=2;arg<argc;arg++) {
        int j=stoi(argv[arg]);
        assert(i>=0 && i<2*n && j>=0 && j<2*n && i!=j);
        vector<Edge> E;
        for (int bit=0;bit<d*n;bit++) {
            auto [x,y]=match[bit];
            for (int sign:{1,-1}) {
                for (int s=0;s<d;s++) for (int t=0;t<d;t++) {
                    int a=sign*W[x][d*i+s]*W[y][d*j+t];
                    if (a) E.push_back({s,t,bit,a});
                }
                swap(x,y);
            }
        }
        graphs.push_back(E);
        if (arg==2 && argc>3) continue;
        auto piv=switches(d*n);
        auto delta=extend(prev,piv);
        dim+=delta.size();
        assert(delta.size()<25);
        vector<Word> next;
        long long count[5]={};
        for (Word signs:cases) {
            for (Word t=0;t<(Word(1)<<delta.size());t++) {
                Word s=signs;
                for (int j=0;j<(int)delta.size();j++) if ((t>>j)&1) s^=delta[j];
                int result=test(s,graphs.size());
                count[result]++;
                if (result>=3) next.push_back(s);
            }
        }
        cout<<n<<" "<<r<<" "<<i<<" "<<j<<" "<<dim;
        for (auto num:count) cout<<" "<<num;
        cout<<endl;
        prev=piv;
        cases.swap(next);
        if (cases.empty()) return 0;
    }
    return 1;
}
