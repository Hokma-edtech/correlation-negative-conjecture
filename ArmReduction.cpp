// Exact inequality for replacing a marked harmonic triple by one star.
// Compile as C++17, in the same directory as BalancedArm.cpp.
#define ARM_NO_MAIN
#include "BalancedArm.cpp"

namespace arm {
// It suffices to convolve at the exponents of the subtrahend.
// As all coefficients on the left are nonnegative, stop at the
// requested lower bound. At a deficit the entire sum is evaluated.
Poly shortfall(const Poly& A, const Poly& B, const Poly& target) {
    check_product(A,B);
    const Int bound = norm(A)*norm(B);
    check(bound <= std::numeric_limits<Int>::max()-norm(target));
    check(negative(A).empty() && negative(B).empty() && negative(target).empty());
    check(max_exponent(B) < 16);
    Key mask=0;
    for (unsigned j=0;j<9;++j) mask |= 16*power(j);
    std::vector<std::pair<Key,Int>> terms(A.begin(), A.end());
    std::sort(terms.begin(),terms.end());
    Poly deficit;
    for (auto [k,need] : target) {
        for (auto [i,a] : terms) {
            if (i>k) break;
            if ((k-i)&mask) continue;
            auto it=B.find(k-i);
            if (it!=B.end()) need-=a*it->second;
            if (need<=0) break;
        }
        if (need>0) deficit[k]=need;
    }
    return deficit;
}
void reduce_check() {
    const Half w;
    const Poly M=negative(w.c);
    Poly lower=w.x*(w.b+w.c)+w.y*w.c;
    const Key j=2*power(0)+power(2)+power(4)+power(5)+2*power(6)+3*power(7);
    const Key s=power(6);
    check(negative(lower)==Poly{{j,1}} && lower.at(j-s)==2 && lower.at(j+s)==21);
    // Drop s^(r-1)(1-s+s^2) with the other variables fixed.
    lower.erase(j);
    lower.at(j-s)--;
    lower.at(j+s)--;
    const Poly left=w.z*(w.b+w.c)+(w.y+w.z)*M;
    const Poly right=w.n*w.y*M*M;
    check(M.size()==51 && right.size()==578744);
    const Poly debt=shortfall(left,lower,right);
    check(debt.size()==23);
    Poly neighbours;
    for (auto [k,c] : debt) {
        check((k/s)%32>0 && (k/s)%32<31);
        check(!debt.count(k-s) && !debt.count(k+s));
        neighbours[k-s]+=c;
        neighbours[k+s]+=c;
    }
    Poly demand=neighbours;
    for (auto& [k,c] : demand) {
        if (right.count(k)) c+=right.at(k);
    }
    check(shortfall(left,lower,demand).empty());
    std::cout<<"Negative part of c: "<<M.size()<<" terms\n"
             <<"Positive factors: "<<left.size()<<" and "<<lower.size()<<" terms\n"
             <<"Target: "<<right.size()<<" terms\n"
             <<"Deficits: "<<debt.size()<<", total "<<norm(debt)<<"\n"
             <<"All "<<demand.size()<<" neighbouring coefficients cover the assigned amounts.\n";
}
}
int main() {arm::reduce_check();}
