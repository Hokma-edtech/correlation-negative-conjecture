// C++17. Exact expansion in the 26 background weights on eight labelled vertices.
// Compile with -O3 and run with a filename argument to export the remainder.
// Use -DINCIDENT for marks 01,02. The default marks are 01,23.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint64_t;
using Coeff = int64_t;
#ifdef INCIDENT
constexpr bool adjacent = true;
#else
constexpr bool adjacent = false;
#endif
constexpr int N=8, M=26, G=adjacent ? 120 : 96;
constexpr int f0=adjacent ? 0 : 2, f1=adjacent ? 2 : 3;
constexpr int freeStart=adjacent ? 3 : 4;
int U[M],V[M],idx[N][N];
Word one(int i){return Word(1)<<(2*i);}
int degree(Word x,int i){return int(x>>(2*i))&3;}
struct Perm {
    Word edge[M], lo[1<<16],hi[1<<16];
    Word act(Word x)const{
        Word a=0;
        while(x){int i=__builtin_ctzll(x)/2; a+=degree(x,i)*edge[i]; x&=~(3*one(i));}
        return a;
    }
    Word fast(Word x)const{return lo[x&65535]|hi[(x>>16)&65535];}
};
Perm P[G];
struct Orbit {
    Word label=0;
    vector<int> send;
    int size=0;
};
Orbit classes[1<<20];
void setup(){
    int m=0;
    auto edge=[&](int i,int j){idx[i][j]=idx[j][i]=m; U[m]=i; V[m++]=j;};
    // Both ranges of edge indices, [0,16) and [16,26), are invariant.
    for(int i=0;i<freeStart;i++)for(int j=freeStart;j<8;j++)edge(i,j);
    if(adjacent)edge(1,2);
    assert(m==16);
    for(int i=freeStart;i<8;i++)for(int j=i+1;j<8;j++)edge(i,j);
    if(!adjacent)for(int i=0;i<2;i++)for(int j=2;j<4;j++)edge(i,j);
    assert(m==M);
    int k=0;
    array<int,8> a={0,1,2,3,4,5,6,7};
    do {
        for(int l=0;l<(adjacent ? 1 : 4);l++){
            if(!adjacent){a[0]=l&1; a[1]=1-a[0]; a[2]=2+(l>>1); a[3]=5-a[2];}
            Perm &g=P[k++];
            for(int e=0;e<m;e++)g.edge[e]=one(idx[a[U[e]]][a[V[e]]]);
            for(Word x=0;x<65536;x++){
                g.lo[x]=g.act(x);g.hi[x]=g.act(x<<16);
            }
        }
    }while(next_permutation(a.begin()+freeStart,a.end()));
    assert(k==G);
    for(int t=0;t<1<<20;t++){
        bool ok=true;
        for(int i=0;i<10;i++)if(degree(t,i)==3)ok=false;
        if(!ok)continue;
        auto &o=classes[t];
        o.label=~Word(0);
        for(int i=0;i<G;i++){
            Word h=P[i].act(Word(t)<<32);
            if(h<o.label){o.label=h;o.send.clear();}
            if(h==o.label)o.send.push_back(i);
        }
    }
}
Word canonical(Word x){
    const auto &o=classes[x>>32];
    Word y=~Word(0);
    for(int k:o.send)y=min(y,P[k].fast(x));
    return o.label|y;
}
struct State {
    int col[N]={0,1,2,3,4,5,6,7};
    bool join(int u,int v){
        int a=col[u],b=col[v];
        if(a==b)return false;
        for(int &h:col)if(h==b)h=a;
        return true;
    }
};
using Signed = pair<Word,int>;
vector<Signed> Z,A,B,D;
map<Word,vector<Signed>> squares;
int path[N+1], plen;
bool treepath(Word x,int u,int prev){
    if(u==0)return true;
    for(int v=0;v<N;v++)if(v!=u&&v!=prev){
        bool marked=min(u,v)==f0&&max(u,v)==f1;
        if(!marked&&(!(x&one(idx[u][v]))||(min(u,v)==0&&max(u,v)==1)))continue;
        path[plen++]=v;
        if(treepath(x,v,u))return true;
        plen--;
    }
    return false;
}
void cycle(Word x){
    // x is a forest such that each marked edge alone is accepted but both together are not.
    plen=2;path[0]=0;path[1]=1;
    if(!treepath(x,1,-1))throw 1;
    int l=plen-1;
    int ids[8],ori[8];
    Word h=0;
    for(int i=0;i<l;i++){
        int a=path[i],b=path[i+1];ori[i]=a<b?1:-1;
        if(i==0)ids[i]=-2;
        else if(min(a,b)==f0&&max(a,b)==f1)ids[i]=-1;
        else {ids[i]=idx[a][b];h|=one(ids[i]);}
    }
    for(Word s=h;;s=(s-1)&h){
        int sign=1,nb=0;
        if(s!=h){
            auto active=[&](int j){return ids[j]<0||(s&one(ids[j]));};
            int gap=l-1;
            while(active(gap))gap--;
            int reps[8]={},start=-1;
            for(int j=0;j<l;j++){
                int p=(j+gap+1)%l;
                if(!active(p)){start=-1;continue;}
                if(start<0){start=nb++;reps[start]=p;}
                else if(ids[p]<ids[reps[start]])reps[start]=p;
            }
            assert(nb>=1&&nb<=(adjacent ? 3 : 4));
            if(nb<4){
                int j=0; while(ids[reps[j]]!=-2)j++;
                rotate(reps,reps+j,reps+nb);
                for(int r=0;r<nb;r++){
                    sign*=ori[reps[r]];
                    for(int t=0;t<r;t++)if(ids[reps[r]]<ids[reps[t]])sign*=-1;
                }
            }
        }
        if(nb<4)squares[s].emplace_back(x-s,sign);
        if(!s)break;
    }
}
void forests(int first,Word x,State st){
    State a=st,b=st;
    bool i=a.join(0,1),j=b.join(f0,f1);
    Z.emplace_back(x,1);
    if(i)A.emplace_back(x,1);
    if(j)B.emplace_back(x,1);
    if(i&&j){
        if(a.join(f0,f1))D.emplace_back(x,1);
        else cycle(x);
    }
    for(int k=first;k<M;k++){
        State r=st;
        if(r.join(U[k],V[k]))forests(k+1,x|one(k),r);
    }
}
// For each first factor (s,x), keep one representative, pairing it with every
// second factor at s. Both the product of signs and the canonical key are
// constant when the same relabelling acts on (s,x,y).
unordered_map<Word,Coeff> total;
uint64_t countTerms=0;
void add(Word s,const vector<Signed>&left,const vector<Signed>&right,int sign){
    vector<int> keep;
    for(int i=0;i<G;i++){
        Word a=P[i].act(s);
        if(a<s)return;
        if(a==s)keep.push_back(i);
    }
    for(auto [x,c]:left){
        int stabilizer=0;bool skip=false;
        for(int i:keep){
            Word a=P[i].act(x);
            if(a<x){skip=true;break;}
            if(a==x)stabilizer++;
        }
        if(skip)continue;
        assert(stabilizer>0&&G%stabilizer==0);
        int w=c*sign*(G/stabilizer);
        countTerms+=uint64_t(G/stabilizer)*right.size();
        for(auto [y,b]:right) total[canonical(s+x+y)]+=w*b;
    }
}
int main(int argc,char**argv){
    setup();forests(0,0,State{});
    cout<<"Forests, accepting e, accepting f, accepting both: "<<Z.size()<<" "<<A.size()<<" "<<B.size()<<" "<<D.size()<<endl;
    cout<<"Squares: "<<squares.size()<<endl;
    total.reserve(7500000);
    add(0,A,B,1);
    add(0,Z,D,-1);
    for(auto& [s,list]:squares)add(s,list,list,-1);
    map<Word,Coeff> terms;
    for(auto [x,v]:total)if(v){
        set<Word> keys;
        for(auto& g:P)keys.insert(g.act(x));
        Coeff n=keys.size();
        if(v%n)throw 2;
        for(auto y:keys){
            if(canonical(y)!=x||terms.count(y))throw 3;
            terms[y]=v/n;
        }
    }
    cout<<"Products counted: "<<countTerms<<endl;
    cout<<"Monomial orbits: "<<total.size()<<endl;
    cout<<"Nonzero terms of the remainder: "<<terms.size()<<endl;
    if(terms.size()!=(adjacent ? 0 : 3696)) return 1;
    if(argc==2){
        ofstream f(argv[1]);if(!f)return 1;
        for(auto [x,v]:terms){
            f<<v;
            for(int k=0;k<M;k++)for(int j=0;j<degree(x,k);j++)f<<" "<<U[k]<<" "<<V[k];
            f<<"\n";
        }
        if(!f)return 1;
    }
}
