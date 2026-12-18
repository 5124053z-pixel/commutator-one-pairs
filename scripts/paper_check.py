# Checks the formulas of paper.tex literally, for small d.
import sys, random
from sympy import symbols, Poly, Rational, prod, linsolve, binomial, floor
x=symbols('x')
def run(d):
    N=2*d+2; n=2*d-1
    sig=lambda j:(d+1)*(2*d-1)-j*(2*d+1)
    beta=lambda e: prod([(e+k) for k in range(d)])
    lam=lambda e: beta(e+d+1)*beta(e)
    r=lambda e: Rational(1,2)-e
    Kset=[k for k in range(2*d+1) if k!=d]
    assert Poly(lam(x)-prod([x+k for k in Kset]),x).is_zero
    T=lambda s,f: Poly(lam(x+s)*f.as_expr()-f.as_expr().subs(x,x+N)*lam(x),x)
    U=lambda s,f: Poly(r(x+s)*f.as_expr()-f.as_expr().subs(x,x+1)*r(x),x)
    pis=[Poly(prod([beta(x+k*(d+1)) for k in range(n)]),x)]
    assert T(sig(0),pis[0]).is_zero
    A=Rational(1)
    for j in range(1,d+1):
        b=(d-j)*(2*d-1); rho=-U(sig(j-1),pis[-1])
        cs=symbols('c0:%d'%(b+1))
        f=Poly(sum(c*x**i for i,c in enumerate(cs)),x)
        eq=Poly((T(sig(j),f)-rho).as_expr(),x).all_coeffs()
        sol=list(linsolve(eq,cs)); assert len(sol)==1 and not sol[0].free_symbols, (d,j)
        pj=Poly(sum(c*x**i for i,c in enumerate(sol[0])),x); pis.append(pj)
        A=-Rational(n-2*j+2,2*j)*A
        assert pj.degree()==b and pj.LC()==A
        c=2-sig(j); assert Poly(pj.as_expr().subs(x,c-x)-(-1)**(d+j)*pj.as_expr(),x).is_zero
        # chains
        s=sig(j); assert s==N*(d-1-j)+d+1+j
        chains=[(k1,k2,(k1-k2+s)//N) for k1 in Kset for k2 in Kset if (k1-k2+s)%N==0 and (k1-k2+s)>=0]
        for (k1,k2,m) in chains:
            assert (k1==k2+d+1-j and m==d-j) or (k2==k1+d+1+j and m==d-1-j)
        S1=[(k2+d+1-j,k2,d-j) for k2 in range((d-1+j)//2+1) if k2!=j-1]
        S2=[(k1,k1+d+1+j,d-1-j) for k1 in range((d-1-j)//2+1)] if j<=d-1 else []
        S=S1+S2; eps=(d+j+1)%2
        assert all(c in chains for c in S), (d,j,S,chains)
        assert len(S)==d-eps
        a=2-s-N
        pts=lambda ch:[-ch[0]-s+i*N for i in range(ch[2]+1)]
        for i1,c1 in enumerate(S):
            for i2,c2 in enumerate(S):
                if i1!=i2:
                    assert not set(pts(c1))&set(pts(c2)); assert not set(a-p for p in pts(c1))&set(pts(c2))
            if c1[0]+c1[1]==2*d: assert eps==0
        # every chain is in S or the mirror of one in S
        for (k1,k2,m) in chains: assert (k1,k2,m) in S or (2*d-k2,2*d-k1,m) in S
        # chain functionals, trace identity
        for (k1,k2,m) in chains:
            t=-k1-s
            w=[prod([lam(t+l*N) for l in range(i)])*prod([lam(t+s+l*N) for l in range(i+1,m+1)]) for i in range(m+1)]
            assert w[0]!=0
            if k1+k2==2*d: assert w[m]==w[0]
            ell=lambda g: sum(w[i]*g.eval(t+i*N) for i in range(m+1))
            assert ell(rho)==0
            Emax=3
            X=lambda k,K: t+k*N-(K-1)*(N-1)
            Y=lambda i,J: t+s+(m+1-i)*N+(J-1)*(N-1)
            a_={}; b_={}
            for k in range(m+2):
                a_[k,0]=0; a_[k,1]=prod([lam(t+l*N) for l in range(k)])
                b_[k,0]=0; b_[k,1]=prod([lam(t+s+(m-l)*N) for l in range(k)])
            assert a_[m+1,1]==0 and b_[m+1,1]==0
            for K in range(1,Emax+3):
                a_[m+1,K+1]=0; b_[m+1,K+1]=0
                for k in range(m,-1,-1):
                    a_[k,K+1]=(a_[k+1,K+1]-r(X(k,K))*a_[k,K])/lam(X(k,K+1))
                    b_[k,K+1]=(b_[k+1,K+1]-r(Y(k+1,K+1))*b_[k,K])/lam(Y(k+1,K+1))
            tau=lambda E,g: sum(a_[k,K]*b_[m-k,E-K]*g.eval(X(k,K)) for k in range(m+1) for K in range(E+1))
            for _ in range(2):
                g=Poly([random.randint(-5,5) for _ in range(7)],x)
                assert tau(1,g)==0 and tau(2,g)==ell(g)
                assert ell(T(s,g))==0
                for E in range(Emax+1):
                    ss=s+E*(N-1)
                    assert tau(E+2,T(ss,g))+tau(E+1,U(ss,g))==0,(d,j,E)
    kap=(-1)**d*binomial(2*d,d)/Rational(4)**d
    assert pis[d].as_expr()==kap==A
    print('d =',d,'ok, kappa =',kap)
for d in map(int,sys.argv[1:]): run(d)
