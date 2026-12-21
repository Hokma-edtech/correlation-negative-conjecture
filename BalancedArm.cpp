// Exact coefficient checks for the balanced terminal direction.
// Build with a C++17 compiler. Run without arguments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace arm {
using Int = std::int64_t;
using Key = std::int64_t;
using Poly = std::unordered_map<Key, Int>;
using Row = std::array<Poly, 3>;
using State = std::array<Poly, 5>;

void check(bool ok) {
    if (!ok) throw std::logic_error("coefficient check failed");
}

// Variables X1,X2,X3,Y1,Y2,Y3,s,t,q in base 32. Products are checked
// before multiplication. An L1 bound controls even intermediate sums.
constexpr Key power(unsigned i) { return Key(1) << (5*i); }
Poly var(unsigned i) { return {{power(i),1}}; }
const Poly one{{0,1}};
Int norm(const Poly& p) {
    Int v = 0;
    for (auto [k,c] : p) {
        check(c != std::numeric_limits<Int>::min());
        check(std::abs(c) <= std::numeric_limits<Int>::max()-v);
        v += std::abs(c);
    }
    return v;
}
Key max_exponent(const Poly& p) {
    Key m = 0;
    for (auto [k,c] : p) {
        check(k >= 0 && k < power(9));
        for (unsigned i=0;i<9;++i)
            m = std::max(m,(k/power(i))%32);
    }
    return m;
}
void check_product(const Poly& p, const Poly& q) {
    check(max_exponent(p)+max_exponent(q) < 32);
    const Int n = norm(p);
    if (n) check(norm(q) <= std::numeric_limits<Int>::max()/n);
}
void clean(Poly& p) {
    for (auto it=p.begin(); it!=p.end();) {
        if (it->second==0) it=p.erase(it);
        else ++it;
    }
}
Poly operator+(Poly p, const Poly& q) {
    check(norm(q) <= std::numeric_limits<Int>::max()-norm(p));
    for (auto [k,c] : q) p[k] += c;
    clean(p);
    return p;
}
Poly operator-(Poly p, const Poly& q) {
    check(norm(q) <= std::numeric_limits<Int>::max()-norm(p));
    for (auto [k,c] : q) p[k] -= c;
    clean(p);
    return p;
}
Poly operator*(const Poly& p, const Poly& q) {
    check_product(p,q);
    Poly out;
    for (auto [i,c] : p)
        for (auto [j,d] : q) out[i+j] += c*d;
    clean(out);
    return out;
}
Poly negative(const Poly& p) {
    Poly u;
    for (auto [i,c] : p) if (c<0) u[i]=-c;
    return u;
}
template<std::size_t n>
std::array<Poly,n> operator+(std::array<Poly,n> x, const std::array<Poly,n>& y) {
    for (unsigned i=0;i<n;++i) x[i]=x[i]+y[i];
    return x;
}
template<std::size_t n>
std::array<Poly,n> operator*(const Poly& v, std::array<Poly,n> x) {
    for (auto& p : x) p=v*p;
    return x;
}
Poly total(const Row& p) { return p[0]+p[1]+p[2]; }

// Empty, one of the three pairs, or one connected triple. The old
// pair can merge with a different new pair but not with itself.
State stars(std::initializer_list<Row> rows) {
    State r{one};
    for (const auto& u : rows) {
        const Poly d=one+total(u);
        State v=d*r;
        v[4]=v[4]+u[0]*u[1]*u[2]*r[0];
        std::array<Poly,3> pairs{u[0]*u[1],u[0]*u[2],u[1]*u[2]};
        for (int i=0;i<3;++i) {
            v[i+1]=v[i+1]+pairs[i]*r[0];
            for (int j=0;j<3;++j) if (j!=i)
                v[4]=v[4]+pairs[i]*r[j+1];
        }
        r=std::move(v);
    }
    return r;
}
struct Half {
    Poly n,x,y,z,r,a,b,c,d,e,f,g,h,i,j;
    Half() {
        Row X{var(0),var(1),var(2)}, Y{var(3),var(4),var(5)};
        const Poly s=var(6),t=var(7),q=var(8);
        const Row Z=(s+t)*X+s*Y;
        const Poly p=(s+one)*q+s*total(Y);
        const State merged=stars({X+Y+Z});
        const State U=t*(stars({X,Z,Y})+q*stars({X,Z+Y}))
            +p*(stars({X+Y,Z})+q*merged);
        const State V=t*stars({X+Z,Y})+(p+t*q)*merged;
        auto w=[&](int u,int v) { return U[u]*V[v]-U[v]*V[u]; };
        n=U[0];x=U[1];y=U[2];z=U[3];r=U[4];
        a=w(0,1);b=w(0,2);c=w(0,3);d=w(0,4);
        e=w(1,2);f=w(1,3);g=w(1,4);h=w(2,3);i=w(2,4);j=w(3,4);
    }
};


void run() {
    const Half w;
    check((w.a+w.b).size()==2536 && negative(w.a+w.b).empty());
    const Poly L=w.x*(w.b+w.c)+w.y*w.c;
    const Poly J=w.n*w.d-(w.y+w.z)*w.a-(w.x+w.z)*w.b-(w.x+w.y)*w.c+L;
    const Poly H0=J+L;
    const Poly H=H0+w.n*w.c;
    const Key k=2*power(0)+power(2)+power(4)+power(5)+2*power(6)+3*power(7);
    check(L.size()==99064 && negative(L)==Poly{{k,1}});
    check(L.at(k-power(6))==2 && L.at(k+power(6))==21);
    check(J.size()==101070 && negative(J).empty());
    check(H0.size()==101261 && negative(H0).empty());
    check(H.size()==113092 && negative(H).empty());
    std::cout<<"L: "<<L.size()<<" nonzero, one negative, neighbours "
             <<L.at(k-power(6))<<" "<<L.at(k+power(6))<<"\n"
             <<"J, H0, H: "<<J.size()<<" "<<H0.size()<<" "<<H.size()<<" positive\n";
    const Poly W=w.n*w.i+(w.y+w.z)*w.e;
    check(W.size()==118792 && negative(W).size()==276);
    const Poly certificate=w.y*H+(w.x+w.y)*W;
    check(certificate.size()==2167256 && negative(certificate).empty());
    std::cout<<"W: "<<W.size()<<" nonzero, "<<negative(W).size()<<" negative\n"
             <<"certificate: "<<certificate.size()<<" positive\n";
}
} // namespace arm
#ifndef ARM_NO_MAIN
int main() { arm::run(); }
#endif
