// Determinant interpolation modulo PRIME. Run via NinePositiveCheck.py.
#include <ctime>
#include <cstdio>
#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
using namespace std;
constexpr int N=14,M=PRIME;
struct Mod {
 int x=0;
 Mod()=default;
 Mod(int64_t t):x((t%M+M)%M){}
 Mod operator+(Mod b)const{Mod r;r.x=x+b.x;if(r.x>=M)r.x-=M;return r;}
 Mod operator-(Mod b)const{Mod r;r.x=x-b.x;if(r.x<0)r.x+=M;return r;}
 Mod operator*(Mod b)const{Mod r;r.x=int64_t(x)*b.x%M;return r;}
 Mod pow(int t)const{Mod y=1,z=*this;while(t){if(t&1)y=y*z;t>>=1;z=z*z;}return y;}
 Mod inv()const{return pow(M-2);}
};
struct Vec{
 Mod v[N];
 Vec()=default;
 Vec(int i){v[i]=1;}
 Vec operator+(const Vec& b)const{Vec r;for(int i=0;i<N;i++)r.v[i]=v[i]+b.v[i];return r;}
 Vec operator-(const Vec& b)const{Vec r;for(int i=0;i<N;i++)r.v[i]=v[i]-b.v[i];return r;}
 friend Vec operator*(Mod t,const Vec& b){Vec r;for(int i=0;i<N;i++)r.v[i]=t*b.v[i];return r;}
};
struct Mat{
 Mod a[N][N];
 void prod(Mod t,const Vec& X,const Vec& Y){
  for(int i=0;i<N;i++)if(X.v[i].x){Mod p=t*X.v[i];for(int j=0;j<N;j++)if(Y.v[j].x)a[i][j]=a[i][j]+p*Y.v[j];}
 }
 void sq(Mod t,const Vec& X){prod(t,X,X);}
 void ab(Mod t,const Vec& X,const Vec& Y){prod(t,X,Y);prod(t,Y,X);}
 void psi(Mod t,const Vec& F,const Vec& X,const Vec& Y,const Vec& U,const Vec& V){
  sq(t,U);ab(t*2,F,V);ab(Mod(-2)*t,X,Y);
 }
 void construct(Mod* m,Mod* w){
  Vec F=0,X[3]={1,2,3},U[3]={4,5,6},V[3]={7,8,9},W[3]={10,11,12},R=13;
  Mod d[3],D[3],p[3];
  for(int k=0;k<3;k++){
    d[k]=m[k]+1+w[(k+1)%3]+w[(k+2)%3];
    p[k]=m[k].inv();
  }
  Mod Dt=d[0]*d[1]*d[2]-w[0]*w[1]*w[2]*2;
  for(int k=0;k<3;k++){
   int i=(k+1)%3,j=(k+2)%3;
   D[k]=d[i]*d[j]-w[k]*(w[k]+1);
   Dt=Dt-w[k]*(w[k]+1)*d[k];
  }
  Vec H=Dt*F+R;
  for(int k=0;k<3;k++){
   int i=(k+1)%3,j=(k+2)%3;
   H=H+D[k]*X[k]+(w[k]*d[k]+w[i]*w[j])*U[k]+d[k]*V[k]+w[k]*W[k];
  }
  sq(2,H);
  for(int k=0;k<3;k++){
   int i=(k+1)%3,j=(k+2)%3;
   Vec f=d[k]*F+X[k], x=d[k]*X[i]+V[j]+w[j]*U[j], y=d[k]*X[j]+V[i]+w[i]*U[i];
   Vec u=d[k]*U[k]+W[k]+w[j]*U[i]+w[i]*U[j], v=d[k]*V[k]+R+w[j]*W[j]+w[i]*W[i];
   psi(w[k],f,x,y,u,v);
   ab(w[k]*2,X[k],w[i]*w[j]*U[k]-w[i]*w[i]*X[i]-w[j]*w[j]*X[j]);
   ab(w[k]*2,F,w[j]*w[j]*V[i]+w[i]*w[i]*V[j]-w[i]*w[j]*W[k]);
   psi(w[i]*w[j],F,X[i],X[j],U[k],V[k]);
   Vec ef=2*X[k],ex=2*V[j]+w[j]*U[j],ey=2*V[i]+w[i]*U[i];
   Vec eu=2*W[k]+w[j]*U[i]+w[i]*U[j],ev=2*R+w[j]*W[j]+w[i]*W[i];
   psi(w[k]*p[k]*Mod(2).inv(),ef,ex,ey,eu,ev);
   sq(p[k],D[k]*ef+d[j]*ex+d[i]*ey+w[k]*eu+ev);
   sq(p[i]*p[j]*Mod(2).inv(),4*(d[k]*V[k]+R)+2*(w[i]*W[i]+w[j]*W[j])+w[i]*w[j]*U[k]+w[k]*(d[k]*U[k]+W[k]));
   for(int l:{i,j}){
     int h=i+j-l;
     sq(w[k]*p[l]*Mod(2).inv(),d[k]*U[k]+W[k]+w[l]*U[h]);
     sq(w[k]*p[l]*p[k]*Mod(2).inv(),2*W[k]+w[l]*U[h]);
     sq(w[i]*w[j]*p[l]*Mod(2).inv(),U[k]);
   }
  }
  sq(p[0]*p[1]*p[2],8*R+2*(w[0]*W[0]+w[1]*W[1]+w[2]*W[2]));
 }
 Mod det(){
  Mod z=1;
  for(int k=0;k<N;k++){
   if(!a[k][k].x){
    int l=k+1;while(l<N&&!a[l][k].x)l++;if(l==N)return 0;
    for(int j=k;j<N;j++)swap(a[l][j],a[k][j]);z=Mod(0)-z;
   }
   Mod t=a[k][k];z=z*t;t=t.inv();
   for(int i=k+1;i<N;i++){
    Mod g=a[i][k]*t;
    for(int j=k+1;j<N;j++)a[i][j]=a[i][j]-g*a[k][j];
   }
  }
  return z;
 }
};
constexpr int J=15,K=21,C=J*K,W=C*C*C;
int index(int i,int j,int k){return (i*C+j)*C+k;}
void interp(vector<Mod>& V,int n,int step){
 Mod H[21][21]={};
 for(int i=0;i<n;i++){
  Mod b[21]={1},p=1;
  for(int j=0;j<n;j++)if(j!=i){
   for(int k=n-1;k>=0;k--)b[k]=(k?b[k-1]:Mod(0))-b[k]*(j+1);
   p=p*(i-j);
  }
  for(int k=0;k<n;k++)H[k][i]=b[k]*p.inv();
 }
 for(int t=0;t<W;t+=n*step)for(int j=t;j<t+step;j++){
  Mod d[21];for(int k=0;k<n;k++)d[k]=V[j+k*step];
  for(int k=0;k<n;k++){
   Mod y=0;
   for(int i=0;i<n;i++)y=y+d[i]*H[k][i];
   V[j+k*step]=y;
  }
 }
}
int main(){
 vector<Mod> Z(W);const Mod factor=Mod(6).pow(14);
 for(int i=0;i<C;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
  Mod m[]={i/K+1,j/K+1,k/K+1},w[]={i%K+1,j%K+1,k%K+1};
  Mat A;A.construct(m,w);
  Mod t=A.det()*factor*(m[0]*m[1]*m[2]).pow(9);
  Z[index(i,j,k)]=Z[index(i,k,j)]=Z[index(j,i,k)]=Z[index(j,k,i)]=Z[index(k,i,j)]=Z[index(k,j,i)]=t;
 }
 cerr<<"evaluated "<<M<<" at "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 for(int h=1;h<=C*C;h*=C){
  interp(Z,K,h);interp(Z,J,h*K);
 }
 Mod sum=0;
 FILE* f=fopen(("det"+to_string(M)+".dat").c_str(),"wb");
 int n=0;for(int i=0;i<C;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
  auto t=Z[index(i,j,k)];sum=sum+t*(i==k?1:(i==j||k==j)?3:6);
  fwrite(&t,4,1,f);n+=t.x!=0;
 }
 fclose(f);assert(sum.x>=0);
 Mod p[3]={1,1,1};Mat A;A.construct(p,p);
 assert(sum.x==(A.det()*factor).x);
 cerr<<"done "<<M<<" n="<<n<<" time "<<(double)clock()/CLOCKS_PER_SEC<<endl;
}
