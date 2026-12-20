"""Exact verification of the 81/80 forest correlation bound.

Python 3.10+ and SymPy. Run with python3 ForestCertificate.py.
All symbolic calculations start from the 15 incidence determinants.
No floating-point optimization or external data is used by this verifier.
"""
import itertools as it
from math import comb, lcm
import sympy as S

Q = S.Rational
u, delta, c, t, g = S.symbols('u delta c t g')
a, b, A, B, n, j = S.symbols('a b A B n j')
p, rho, m, q, tau, ell = S.symbols('p rho m q tau ell')
X, Y = (1,p,rho,m), (1,q,tau,ell)
target = Q(1,80)
cuts = (0,22,36,44,50,55,58,61,63,65,67,69,71,74,77,81,86,91,100)
lam, beta = S.symbols('lam beta')
# Each row specifies the exact parameters lam, beta, t, g.
tests = [
    ('-18', '-18', '111/2500', '1'),
    ('1/10', '28/25', '-100/39', '1'),
    ('11', '11', '-1091/10000', '1'),
    ('6', '6', '-4167/10000', '9/5'),
    ('9', '9', '-1667/10000', '1'),
    ('8', '8', '-3/20', '6/5'),
    ('11/2', '11/2', '-2727/10000', '6/5'),
    ('1/5', '28/25', '-100/17', '1'),
    ('-9', '-9', '139/2500', '1'),
    ('17/4', '17/4', '-1647/5000', '6/5'),
    ('-8', '-8', '7/80', '1'),
    ('2/5', '28/25', '-20', '6/5'),
    ('1/10', '1', '-100/39', '1'),
    ('-16', '-16', '219/5000', '2'),
    ('1/10', '28/25', '-100/27', '4/5'),
    ('15/4', '15/4', '-2/5', '6/5'),
    ('7/4', '7/4', '-22857/5000', '8/5'),
    ('30', '30', '-367/10000', '7/5'),
    ('2/5', '28/25', '-100/13', '6/5'),
    ('15/4', '15/4', '-12/25', '6/5'),
    ('-9/4', '-9/4', '289/2500', '6/5'),
    ('-11/4', '-11/4', '727/10000', '1'),
    ('1/10', '24/25', '-100/39', '1'),
    ('1/5', '24/25', '-100/17', '1'),
    ('13/4', '13/4', '-2769/5000', '6/5'),
    ('3/10', '24/25', '-100/7', '6/5'),
    ('1/10', '26/25', '-100/37', '1'),
    ('4', '4', '-3/8', '6/5'),
    ('1979/10000', '5291/5000', '-16467/10000', '33/25'),
]

def check(ok, message):
    if not ok:
        raise ArithmeticError(message)

def extra_shift():
    """Check the formula outside the three-parameter family, term by term."""
    z,w=S.symbols('z w')
    h=S.Matrix([1,-1,0,0])
    f=S.Matrix([0,0,1,-1])
    M=-S.ones(4,4)+(z*h*h.T+w*f*f.T)/2
    for r in it.product(range(4),repeat=4):
        if any(r[x]>1+max(r[:x],default=-1) for x in range(4)):
            continue
        L=S.Matrix(1+max(r),4,lambda x,y: int(r[y]==x))
        pm=S.expand((S.eye(L.rows)+L*M*L.T).det(method='berkowitz'))
        I=''.join(map(str,r))
        A0,B0=int(r[0]!=r[1]),int(r[2]!=r[3])
        a0,b0=int(I=='0012'),int(I=='0122')
        y0,l0=int(I in ('0101','0110')),int(I=='0011')
        U0=A0*B0-y0
        D0=int(I=='0123')
        bse=-15+6*(A0+B0)+4*(a0+b0)+8*l0-4*y0-2*(U0-D0)
        X0=-7*A0+2*b0+Q(5*U0+3*D0,2)
        Y0=-7*B0+2*a0+Q(5*U0+3*D0,2)
        J0=Q(D0-13*U0,4)
        check(S.expand(pm-bse-X0*z-Y0*w-J0*z*w)==0, ('extra shift',I))
    print('Additional shift minus the all-ones matrix verified on all 15 states.')

def obstruction(P,i,k,z,w):
    """Test all i,k,t, not just the shifts used by the finite certificate."""
    T = {'0123':1,'0012':Q(25,48),'0122':Q(25,48),'0011':Q(625,2304),
         '0101':Q(1,64),'0110':Q(1,64),'0000':Q(20671,73728)}
    T.update({r:Q(1,8) for r in ('0102','0112','0120','0121')})
    T.update({r:Q(7,48) for r in ('0001','0010','0100','0111')})
    check(set(T)==set(P) and sum(T.values())==Q(30375,8192),'obstruction weights')
    s = S.Symbol('s',real=True)
    # All choices i,k are attained by this parametrization.
    R = S.expand(sum(P[r]*v for r,v in T.items()).subs({i:-5*c/4+s,k:-5*c/4-s}))
    D,U,V,J = R.subs({z:0,w:0}),R.coeff(z).subs(w,0),R.coeff(w).subs(z,0),R.coeff(z*w)
    W=S.expand(U*V-J*D)
    check(S.Poly(W,s).degree()==2 and W.coeff(s)==0,'even offset')
    for part in (W.coeff(s,0),W.coeff(s,2)):
        q0=S.Poly(part,t)
        check(q0.degree()==2,'test degree')
        for pol in [q0.nth(2),-q0.discriminant()]:
            v=S.Poly(pol,c,domain=S.QQ)
            check(v.eval(0)>0 and v.count_roots(-S.oo,S.oo)==0,'Sturm sign')
    # Evaluate both the ratio and the all-ones shift directly on this table.
    n0=sum(T.values())
    A0=sum(wt for r,wt in T.items() if r[0]!=r[1])
    B0=sum(wt for r,wt in T.items() if r[2]!=r[3])
    u0=sum(wt for r,wt in T.items() if r[0]!=r[1] and r[2]!=r[3] and r not in ('0101','0110'))
    check(n0*u0/(A0*B0)==Q(81,80),'obstruction ratio')
    d0=-15*n0+6*(A0+B0)+4*(T['0012']+T['0122'])+8*T['0011']-4*(T['0101']+T['0110'])-2*(u0-1)
    r0=-7*A0+2*T['0122']+(5*u0+3)/2
    r1=-7*B0+2*T['0012']+(5*u0+3)/2
    check(r0*r1-d0*(1-13*u0)/4==-Q(440629,589824),'all-ones obstruction')
    print('Abstract partition law with ratio 81/80 passes the restricted shift family.')

def full_family_obstruction():
    """All real parameters for the symmetric table in Section 8."""
    wt={'0123':128,'0012':128,'0122':128,'0011':128,
        '0101':2,'0110':2,'0000':93}
    wt.update({r:16 for r in ('0102','0112','0120','0121')})
    wt.update({r:34 for r in ('0001','0010','0100','0111')})
    n0=sum(wt.values())
    A0=sum(y for r,y in wt.items() if r[0]!=r[1])
    B0=sum(y for r,y in wt.items() if r[2]!=r[3])
    u0=sum(y for r,y in wt.items() if r[0]!=r[1] and r[2]!=r[3] and r not in ('0101','0110'))
    check((n0,A0,B0,u0)==(809,392,392,192) and Q(n0*u0,A0*B0)==Q(2427,2401),'second table')
    s,c,d,z,w=S.symbols('s c d z w')
    L=S.Matrix([1,1,0,0])
    R=S.Matrix([0,0,1,1])
    h=S.Matrix([1,-1,0,0])
    k=S.Matrix([0,0,1,-1])
    M=t*L*L.T+s*R*R.T+c*(L*R.T+R*L.T)+(z*h*h.T+w*k*k.T)/2
    P=0
    for r,y in wt.items():
        C=S.Matrix(1+max(map(int,r)),4,lambda i,j: int(int(r[j])==i))
        P+=y*(S.eye(C.rows)+C*M*C.T).det(method='berkowitz')
    v=S.Matrix([1,t,s,c,d])
    F=S.Matrix([[809,2452,2452,1432,5344],[392,784,1008,416,1664],
                [392,1008,784,416,1664],[176,320,320,128,512]])
    D0,U,W,J=F*v
    check(S.expand(P-(D0+z*U+w*W+z*w*J).subs(d,t*s-c*c))==0,'expanded second table')
    G=S.Matrix([[705,376,376,-920,32],[376,352,320,-832,512],[376,320,352,-832,512],
                [-920,-832,-832,2560,-1024],[32,512,512,-1024,2048]])
    check(S.expand((U*W-D0*J-16*(v.T*G*v)[0]).subs(d,t*s-c*c))==0,'quadratic form')
    minors=[G[:i,:i].det() for i in range(1,6)]
    check(minors==[705,106784,6112256,3052339200,298634444800],'positive definiteness')
    # If all triple excesses vanish, a realization would reduce to K4.
    lap=S.Matrix([[10,-8,-1],[-8,10,-1],[-1,-1,10]])/8
    check(lap.det()==Q(81,128) and wt['0000']>81,'K4 mismatch')
    print('Abstract ratio 2427/2401 passes every test in the full four-parameter family.')


def rayleigh():
    i,k,z,w = S.symbols('i k z w')
    v = S.Matrix([i,k,1,1])
    h = S.Matrix([1,-1,0,0])
    f = S.Matrix([0,0,1,-1])
    M = S.diag(i,k,0,0) + (t*v*v.T + z*h*h.T + w*f*f.T)/2
    # Restricted growth strings encode partitions in the order 0,1,2,3.
    P = {}
    for r in it.product(range(4),repeat=4):
        if any(r[i0]>1+max(r[:i0],default=-1) for i0 in range(4)):
            continue
        L = S.Matrix(1+max(r),4,lambda x,y: int(r[y]==x))
        P[''.join(map(str,r))] = S.expand((S.eye(L.rows)+L*M*L.T).det(method='berkowitz'))
    check(len(P)==15,'partition count')
    obstruction(P,i,k,z,w)
    i0=lam+(lam+1)*g*j
    k0=lam-(lam+1)*g*j
    v=S.Matrix([beta+(beta+1)*g*j,beta-(beta+1)*g*j,1,1])
    M=S.diag(i0,k0,0,0)+(t*v*v.T+z*h*h.T+w*f*f.T)/2
    for r in P:
        L=S.Matrix(1+max(map(int,r)),4,lambda x,y: int(int(r[y])==x))
        P[r]=S.expand((S.eye(L.rows)+L*M*L.T).det(method='berkowitz'))
    for i0,k0 in [('0102','0120'),('0112','0121'),('0001','0010'),
                  ('0100','0111'),('0101','0110')]:
        check(P[i0]==P[k0], (i0,k0))
    coeff=t*(lam-beta)
    check(S.expand(P['0011']-P['0000']-4*coeff)==0,'first pair correction')
    check(S.expand(P['0101']+P['0000']-P['0100']-P['0001']+2*coeff)==0,'second pair correction')
    T,W = A-b-u, B-a-u
    R = (P['0123']+((u-1)/2+j)*P['0102']+((u-1)/2-j)*P['0112']
         +a*P['0012']+b*P['0122']+T*P['0100']+W*P['0001']
         +(n-u-a-b-T-W)*P['0000']+4*coeff*a*b)
    R = S.expand(R)
    # Check the reconstruction with independent masses, the discrete mass fixed at 1.
    # T and W both include the two crossed double pairs.
    wt = {r:S.Symbol('wt'+r) for r in P}
    wt['0123']=S.Integer(1)
    r0=wt['0102']+wt['0120']
    r1=wt['0112']+wt['0121']
    subs={n:sum(wt.values()), A:sum(x for r,x in wt.items() if r[0]!=r[1]),
          B:sum(x for r,x in wt.items() if r[2]!=r[3]),u:1+r0+r1,
          a:wt['0012'],b:wt['0122']}
    err=coeff*(4*(a*b-wt['0011'])+2*(wt['0101']+wt['0110']))
    # In this identity j inside M is independent of the imbalance in the weights.
    lifted=(P['0123']+r0*P['0102']+r1*P['0112']+a*P['0012']+b*P['0122']
         +T*P['0100']+W*P['0001']+(n-u-a-b-T-W)*P['0000']+4*coeff*a*b)
    check(S.expand((lifted-err).xreplace(subs)-sum(P[r]*wt[r] for r in P))==0,'reconstruction')
    check(S.expand(lifted.xreplace({wt['0102']:(u-1)/2+j,wt['0120']:0,
                  wt['0112']:(u-1)/2-j,wt['0121']:0})-R)==0,'row masses')
    check(S.Poly(R,j).degree()==2 and R.coeff(j)==0,'imbalance parity')
    D,U,V,J = R.subs({z:0,w:0}),R.coeff(z).subs(w,0),R.coeff(w).subs(z,0),R.coeff(z*w)
    check(S.expand(R-D-z*U-w*V-z*w*J)==0,'affine expansion')
    check(S.expand(4*J-(3*u+1+2*(u+1)*lam+2*t*(2*lam+u*(beta+1)**2+(beta-1)**2)))==0,'mixed coefficient')
    parts=[]
    for Z,H in zip((D,U,V,J),(A*B,A,B,1)):
        P0 = Z.subs({n:A*B*(1+delta)/u,a:B*tau,b:A*rho,j**2:B*ell})
        parts.append(S.expand((P0/H).subs({A:1/p,B:1/q})))
    d0,d1,d2,d3=parts
    R=S.expand(d1*d2-d0*d3)
    check(R.free_symbols <= {p,rho,m,q,tau,ell,u,lam,beta,t,g,delta},'parameters')
    check(all(S.Poly(R,*v).total_degree()<=1 for v in [X[1:],Y[1:],(delta,)]),'affineness')
    check(S.diff(R,delta).free_symbols <= {u,lam,beta,t,g},'slope')
    # Independent verification of the preliminary inequality.
    K = (u-1)-(2*u+1)*(2*u**2+u+1)*delta
    check(S.cancel(4*u*R.subs({lam:-u-1,beta:-u-1,t:0,g:2/u})-K
                   +4*u*(u+1)*(1-u*tau-(u+1)**2*q/4+ell))==0, 'initial bound')
    K=K.subs(delta,target)
    left,right=Q(6,5),Q(311,100)
    check(K.subs(u,left)<0 and K.subs(u,right)<0 and K.diff(u).subs(u,left)>0
          and K.diff(u).subs(u,right)<0 and all(x<0 for x in S.Poly(K.diff(u,2),u).all_coeffs()), 'range')
    print('15 partitions, all cancellations, separate affinity and range verified.')
    return J*coeff,S.expand(R+R.xreplace(dict(zip(X[1:]+Y[1:],Y[1:]+X[1:]))))

def polynomials(inp):
    sign,R=inp
    # Embed the four vertices O, E, P, I with positive multiplier 4u(u+1)^2.
    h=(u+1)**2
    W=4*u*h
    C=S.Matrix([[W,0,4*h,0],[W,0,0,0],[W,16*u,0,0],[W,4*h,0,h*(u-1)**2]])
    # R is affine in each triple. M is its matrix in homogeneous coordinates.
    mat=S.Poly(S.expand(u*R),*(X[1:]+Y[1:]))
    M=S.Matrix(4,4,lambda i,k:mat.coeff_monomial(X[i]*Y[k]))
    check(S.expand((S.Matrix([X])*M*S.Matrix(Y))[0]-u*R)==0,'matrix expansion')
    for li,bi,ti,gi in tests:
        pars={lam:Q(li),beta:Q(bi),t:Q(ti),g:Q(gi)}
        # A nonpositive product makes the substituted Rayleigh difference an upper bound.
        extra=S.Poly(-sign.subs(pars),u,domain=S.QQ)
        N=M.subs(pars)
        check(not N.atoms(S.Float), "exact arithmetic")
        deriv=N.diff(delta)
        check(all(deriv[i,k]==0 for i,k in it.product(range(4),repeat=2) if i+k),
              'constant slope across vertices')
        slope=S.Poly(-deriv[0,0],u,domain=S.QQ)
        poly=[S.Poly(e,u,domain=S.QQ) for e in -C*N.subs(delta,target)*C.T]
        scale=lcm(*(int(d0.q) for P in poly+[slope,extra] for d0 in P.all_coeffs()))
        deg=max(P.degree() for P in poly+[slope,extra])
        def coeffs(P):
            return [int(P.nth(i)*scale) for i in range(deg+1)]
        yield [coeffs(P) for P in poly+[slope,extra]]

def transform(L,R,N):
    # Columns are (L+R z)^i (100+100 z)^(N-i), for the interval [L/100,R/100].
    return [[100**(N-i)*sum(comb(i,j)*L**(i-j)*R**j*comb(N-i,k-j)
            for j in range(max(0,k-N+i),min(i,k)+1)) for i in range(N+1)] for k in range(N+1)]

def vectors(rows,coeff):
    return [sum(x*y for x,y in zip(row,coeff)) for row in rows]

def verify():
    extra_shift()
    full_family_obstruction()
    P=list(polynomials(rayleigh()))
    # Index 0 is E, index 1 is I, all others lie along the edge OP.
    vs=[(0,100,0,0),(0,0,0,100)]+[(100-x,0,x,0) for x in cuts]
    cells=[(0,1,i+2,i+3) for i in range(len(cuts)-1)]
    pairs=list(it.combinations_with_replacement(range(len(vs)),2))
    tests_by_cell=[{tuple(sorted(k)) for k in it.product(a,b)}
                   for a,b in it.combinations_with_replacement(cells,2)]
    hit=[0]*len(P)
    total=0
    for L in range(120,311):
        missing=list(range(len(tests_by_cell)))
        for index,ps in enumerate(P):
            tr=transform(L,L+1,len(ps[0])-1)
            if min(vectors(tr,ps[-2]))<=0 or min(vectors(tr,ps[-1]))<0:
                continue
            zz=[vectors(tr,P0) for P0 in ps[:-2]]
            ok=set()
            for i,k in pairs:
                terms=[(a*4+b,vs[i][a]*vs[k][b]) for a in range(4) if vs[i][a]
                       for b in range(4) if vs[k][b]]
                co=[sum(zz[j0][z]*h for j0,h in terms) for z in range(len(tr))]
                if min(co)>0:
                    ok.add((i,k))
            left=[a for a in missing if not tests_by_cell[a].issubset(ok)]
            hit[index]+=len(missing)-len(left)
            missing=left
            if not missing:
                break
        check(not missing, ('uncovered',L,missing))
        total+=len(tests_by_cell)
    print('Covered',total,'closed interval and unordered tetrahedron-pair cases.')
    print('Uses of the 29 tests in the listed order:',hit)
    print('All signs certified by integers. The bound is 81/80.')
if __name__=='__main__':
    verify()
