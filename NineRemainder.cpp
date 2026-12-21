// The two degree tests on nine vertices. The marked pairs are 01 and 23.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <map>
#include <fstream>
#include <vector>
using namespace std;
using Graph = array<int,13>;
using Vector = array<int,9>;
constexpr int cap=1<<13;
int low[13],high[13],nslots,degree;
int bit(int i){ return 1<<i; }
struct Forest {
    Vector col={0,1,2,3,4,5,6,7,8};
    bool join(int u,int v){
        int a=col[u],b=col[v];
        if(a==b)return false;
        for(int &t:col)if(t==b)t=a;
        return true;
    }
};
struct Cell {
    bool acceptE=false,acceptF=false,both=false,forest=false;
    int mask=0,len=0,edge[9]={},direction[9]={};
    bool path(int vertex,int prev,int available){
        if(!vertex)return true;
        int original=available; while(available){
            int k=__builtin_ctz(available);
            available^=bit(k);
            int u=(k==13?2:low[k]),v=(k==13?3:high[k]);
            if(vertex!=u&&vertex!=v)continue;
            int next=u+v-vertex;
            if(next==prev)continue;
            edge[len]=(k==13?-1:k);direction[len++]=(vertex==u?1:-1);
            if(path(next,vertex,original))return true;
            len--;
        }
        return false;
    }
    void fill(int selected){
        *this=Cell{};
        Forest f;
        for(int rem=selected;rem;rem&=rem-1){
            int k=__builtin_ctz(rem);
            if(!f.join(low[k],high[k]))return;
        }
        forest=true;
        acceptE=f.col[0]!=f.col[1];
        acceptF=f.col[2]!=f.col[3];
        if(!acceptE||!acceptF)return;
        f.join(0,1);both=f.join(2,3);
        if(both)return;
        len=1;edge[0]=-2;direction[0]=1;
        if(!path(1,-1,selected|bit(13)))throw 1;
        for(int i=1;i<len;i++)if(edge[i]>=0)mask|=bit(edge[i]);
    }
    int sign(int s)const{
        if(s==mask)return 1;
        int gap=0;
        auto active=[&](int j){return edge[j]<0||(s&bit(edge[j]));};
        while(active(gap))gap++;
        int rep[9]={},q=0;
        bool start=true;
        for(int j=1;j<=len;j++){
            int i=(j+gap)%len;
            if(!active(i)){start=true;continue;}
            if(start){rep[q++]=i;start=false;}
            else if(edge[rep[q-1]]>edge[i])rep[q-1]=i;
        }
        if(q>3)return 0;
        int i=0;while(edge[rep[i]]!=-2)i++;
        rotate(rep,rep+i,rep+q);
        int v=1;
        for(int r=0;r<q;r++){
            v*=direction[rep[r]];
            for(int k=0;k<r;k++)if(edge[rep[r]]<edge[rep[k]])v=-v;
        }
        return v;
    }
};
Cell cells[cap];
// The target has singly occurring letters first and duplicated letters last.
// Every duplicated letter belongs to both forests and cannot belong to S.
int excess(int single){
    const int full=bit(single)-1, common=bit(nslots)-bit(single);
    for(int a=0;a<=full;a++)cells[a].fill(a|common);
    int r=0;
    for(int a=0;a<=full;a++){
        const Cell &x=cells[a],&y=cells[full-a];
        r+=(x.acceptE&&y.acceptF)-(x.forest&&y.both);
        if(!x.len)continue;
        for(int s=x.mask&a;;s=(s-1)&x.mask&a){
            const Cell &z=cells[(full-a)|s];
            if(z.len&&!(s&~z.mask))r-=x.sign(s)*z.sign(s);
            if(!s)break;
        }
    }
    return r;
}
map<Graph,int> expected;
vector<array<int,90>> maps;
int countAll,countNonzero;
void solve(Graph &q){
    for(const auto &map:maps){
        Graph p={};
        for(int j=0;j<degree;j++)p[j]=map[q[j]];
        if(degree==13)sort(p.begin(),p.end());
        else sort(p.begin(),p.begin()+12);
        if(p<q)return;
    }
    countAll++;
    int m=0;
    for(int repeat:{1,2}){
        for(int i=0;i<degree;){
            int k=i+1;
            while(k<degree&&q[k]==q[i])k++;
            if(k-i==repeat){
                low[m]=q[i]/10;high[m]=q[i]%10;
                m++;
            }
            i=k;
        }
    }
    nslots=m;
    int r=excess(2*m-degree);
    if(r)countNonzero++;
    int wanted=degree==12?expected[q]:0;
    if(r!=wanted){
        for(int i=0;i<degree;i++)cerr<<q[i]<<" ";
        cerr<<" H="<<r<<" expected="<<wanted<<endl;
        throw 3;
    }
}
void generate(Graph &q,Vector &deg,int cur,int i,int j){
    while(i<9&&!deg[i]){i++;j=i+1;}
    if(i==9){solve(q);return;}
    for(int k=j;k<9;k++)if(deg[k]&&!(i==0&&k==1)&&!(i==2&&k==3)){
        int h=i*10+k;if(cur>=2&&q[cur-2]==h)continue;
        q[cur]=h;deg[i]--;deg[k]--;generate(q,deg,cur+1,i,k);deg[i]++;deg[k]++;
    }
}
// Degree sequences have one or three excess units. Keep one sequence per
// orbit, then restrict the remaining permutations to its stabilizer.
int main(int argc,char**argv){
    if(argc!=2)return 1;
    ifstream file(argv[1]);if(!file)return 1;
    int coeff;
    while(file>>coeff){
        Graph q={};
        for(int i=0;i<12;i++)if(!(file>>q[i]))throw 6;
        expected[q]=coeff;
    }
    if(expected.size()!=923880)throw 7;
    cout<<expected.size()<<" candidate coefficients read."<<endl;
    for(degree=12;degree<=13;degree++){
        set<Vector> found;
        countAll=countNonzero=0;
        for(int i=0;i<9;i++)for(int j=0;j<=(degree==12?0:i);j++)for(int k=0;k<=j;k++){
            Vector deg={2,2,2,2,3,3,3,3,3};deg[i]++;
            if(degree==13){deg[j]++;deg[k]++;}
            Vector g={0,1,2,3,4,5,6,7,8};
            maps.clear();bool hit=false;
            do {
                do {
                    if(g[0]/2!=g[1]/2)continue;
                    Vector d;for(int i=0;i<9;i++)d[i]=deg[g[i]];
                    if(found.count(d))hit=true;
                    if(d!=deg)continue;
                    array<int,90>p{};
                    for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)
                        p[10*i+j]=10*min(g[i],g[j])+max(g[i],g[j]);
                    maps.push_back(p);
                }while(next_permutation(g.begin(),g.begin()+4));
            }while(next_permutation(g.begin()+4,g.end()));
            if(hit)continue;
            found.insert(deg);
            Graph q={};
            generate(q,deg,0,0,1);
        }
        if(degree==12&&(countAll!=4627||countNonzero!=1105))throw 8;
        if(degree==13&&(countAll!=137255||countNonzero!=0))throw 9;
        cout<<"Degree "<<degree<<": "<<countAll<<" orbits, "<<countNonzero<<" nonzero, all exact."<<endl;
    }
}
