"""Exact spectral arithmetic and local IUM decision for independent gaps.

This implementation is a reproducible companion to the Lean theorem,
not itself a Lean-certified program. SymPy 1.14 exact algebraic fields
represent all coefficients; no tolerance is used for equality/rank.
For dependent gaps this returns 'outside-independent-sector' and emits
the general Laurent input, never an incorrect negative IUM decision.
"""
from dataclasses import dataclass
from itertools import permutations
from functools import reduce
from math import lcm
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

def exact_expr(x):
    x=sp.sympify(x)
    if x.has(sp.Float):
        raise ValueError("inexact floating point input; supply exact algebraic expressions")
    return x

def field_of(values):
    vals=list(dict.fromkeys(exact_expr(v) for v in values))
    return sp.QQ.algebraic_field(*(vals or [sp.Integer(0)]))

def coords(K,v):
    a=list(map(K.dom.to_sympy,v.to_list()))
    return sp.Matrix([sp.S.Zero]*(K.ext.minpoly.degree()-len(a))+a)

def norm_sq(K,z):
    return z*K.from_sympy(sp.conjugate(K.to_sympy(z)))

def sign_real(K,z):
    """Exact zero/rational handling; real root identification by the
    minimal polynomial's separation bound and isolating roots.
    Raises on unsupported expressions instead of guessing a sign.
    Do not use AlgebraicField.is_positive, which tests leading terms.
    """
    if not z: return 0
    v=K.to_sympy(z)
    if v.is_Rational: return 1 if v>0 else -1
    if v.is_positive is True: return 1
    if v.is_negative is True: return -1
    p=sp.Poly(sp.minimal_polynomial(v))
    if p.degree()==1:
        root=-p.nth(0)/p.nth(1)
        return 1 if root>0 else -1
    roots=p.real_roots(radicals=False)
    matches=[r for r in roots if p.same_root(r,v)]
    if len(matches)!=1: raise ValueError("unable to certify a unique real algebraic root")
    r=matches[0]
    if r.is_positive is True: return 1
    if r.is_negative is True: return -1
    raise ValueError("could not certify sign of isolated root")

@dataclass
class Arithmetic:
    K: object
    frequency_rank: int
    scaled_basis: list
    W: object
    coordinate_matrix: object
    integer_kernel: object

def spectral_arithmetic(K,energy):
    """Relative to mode 0. W is integral, basis rationally independent.
    Smith right columns in the zero diagonal block give a SATURATED
    integer kernel, unlike individually clearing rational null vectors.
    """
    gaps=[z-energy[0] for z in energy[1:]]
    B=sp.Matrix.hstack(*[coords(K,g) for g in gaps]) if gaps else sp.zeros(K.ext.minpoly.degree(),0)
    rank=len(B.rref()[1])
    pivots=list(B.rref()[1])
    if rank:
        base=B[:,pivots]
        C=base.gauss_jordan_solve(B)[0]
        scale=lcm(*[int(q.q) for q in C])
        W=(scale*C).T
        basis=[K.to_sympy(gaps[j])/scale for j in pivots]
        assert base*C==B
        assert all(x.is_Integer for x in W)
    else:
        W=sp.zeros(len(gaps),0);basis=[]
    if gaps:
        den=lcm(*[int(q.q) for q in B])
        Z=(den*B).applyfunc(int)
        D,S,T=smith_normal_decomp(DomainMatrix.from_Matrix(Z).convert_to(sp.ZZ))
        D,S,T=map(lambda x:x.to_Matrix(),(D,S,T))
        assert S*Z*T==D
        assert abs(S.det())==abs(T.det())==1
        assert sum(D[i,i]!=0 for i in range(min(D.shape)))==rank
        kernel=T[:,rank:]
        assert Z*kernel==sp.zeros(Z.rows,kernel.cols)
    else: kernel=sp.zeros(0,0)
    return Arithmetic(K,rank,basis,sp.zeros(1,rank).col_join(W),B,kernel)

def laurent_targets(arith,rows):
    """Exact finite Laurent coefficients keyed by integer exponent tuple.
    They are the input to the general polynomial/sign algorithm; does
    not itself run that algorithm or a real QE engine.
    """
    K=arith.K
    m=len(rows);N=len(rows[0]);W=arith.W
    out=[]
    for j in range(N):
        p={}
        for u in range(m):
            for v in range(m):
                key=tuple(int(x) for x in W.row(u)-W.row(v))
                p[key]=p.get(key,K.zero)+rows[u][j]*K.from_sympy(sp.conjugate(K.to_sympy(rows[v][j])))
        zero=(0,)*arith.frequency_rank
        p[zero]=p.get(zero,K.zero)-K.from_sympy(sp.Rational(1,N))
        out.append({k:tuple(coords(K,c)) for k,c in p.items() if c})
    return out

def decide_spectral(energies,projector_rows,start=0,export=False):
    """Inputs are distinct exact real eigenvalues and the matching
    spectral projector starting rows, satisfying physical spectral
    decomposition. We validate normalization, orthogonality, and
    return weights. The theorem assumes these are actual projectors.
    """
    energy0=list(map(exact_expr,energies))
    if any(v.is_real is not True for v in energy0): raise ValueError("certifiably real eigenvalues required")
    raw=[list(map(exact_expr,row)) for row in projector_rows]
    if not raw or len(raw)!=len(energy0): raise ValueError("missing spectral data")
    N=len(raw[0])
    if N<2 or not 0<=start<N or any(len(v)!=N for v in raw): raise ValueError("bad dimension/start")
    values=energy0+[v for row in raw for v in row]
    K=field_of(values+[sp.conjugate(v) for row in raw for v in row]+[sp.sqrt(sp.Rational(1,N))])
    energy=[K.from_sympy(v) for v in energy0]
    if len(set(energy))!=len(energy): raise ValueError("distinct eigenvalues required")
    rows=[[K.from_sympy(v) for v in row] for row in raw]
    if any(sum((row[j] for row in rows),K.zero)!=(K.one if j==start else K.zero) for j in range(N)):
        raise ValueError("projector rows must sum to initial coordinate vector")
    for k,row in enumerate(rows):
        if sum((norm_sq(K,v) for v in row),K.zero)!=row[start]: raise ValueError("projector row norm mismatch")
        for z in rows[:k]:
            if sum((v*K.from_sympy(sp.conjugate(K.to_sympy(w))) for v,w in zip(row,z)),K.zero):
                raise ValueError("projector rows not orthogonal")
    indices=[k for k,row in enumerate(rows) if row[start]]
    for k,row in enumerate(rows):
        if k not in indices and any(row): raise ValueError("zero return coefficient but nonzero projector row")
    energy=[energy[k] for k in indices];rows=[rows[k] for k in indices]
    m=len(rows)
    ar=spectral_arithmetic(K,energy)
    info={'m':m,'rank':ar.frequency_rank,'integer_relations':ar.integer_kernel.tolist(),
          'basis':list(map(str,ar.scaled_basis)),'W':ar.W.tolist(),
          'field_generator':str(K.ext.as_expr()),'field_minpoly':str(K.ext.minpoly.as_expr()),
          'coefficient_coordinate_order':'descending powers, padded to field degree'}
    if export: info['laurent_targets']=laurent_targets(ar,rows)
    if ar.frequency_rank!=m-1:
        return dict(info,status='outside-independent-sector')
    if m==1 or m>=4: return dict(info,status='no')
    q=K.from_sympy(sp.Rational(1,N));r=K.from_sympy(sp.sqrt(sp.Rational(1,N)))
    if m==2:
        j=next(j for j in range(N) if j!=start)
        a=rows[1][start];w=norm_sq(K,rows[1][j])
        ok=(sign_real(K,4*w-q)>=0 and (K.one-q)*w==q*a*(K.one-a) and
            all(norm_sq(K,rows[1][v])==w for v in range(N) if v!=start))
        return dict(info,status='yes' if ok else 'no',
                    witness_time=str(sp.acos(1-K.to_sympy(q/w)/2)/sp.Abs(K.to_sympy(energy[1]-energy[0]))) if ok else None)
    for k,u,v in permutations(range(3)):
        if rows[k][start]!=r or rows[u][start]!=rows[v][start]:continue
        if all((rows[k][j]==K.zero and norm_sq(K,rows[u][j]-rows[v][j])==q) or
               (rows[u][j]==rows[v][j] and norm_sq(K,rows[k][j])==q) for j in range(N)):
            return dict(info,status='yes',ordering=[indices[a] for a in (k,u,v)],
                        witness_time=str(sp.pi/sp.Abs(K.to_sympy(energy[u]-energy[v]))))
    return dict(info,status='no')

def rational_symmetric_input(A,start=0,export=False,fast_primes=()):
    """Rational symmetric matrix entry point. Optional modular
    irreducibility and (1,N-1) factorization certificates avoid building
    the splitting field. For other small inputs construct it exactly.
    """
    A=sp.Matrix(A)
    N=A.rows
    if A.cols!=N or N<2 or not 0<=start<N or A!=A.T or not all(v.is_Rational for v in A):
        raise ValueError("expected exact rational symmetric matrix")
    x=sp.Symbol('x')
    poly=sp.Poly(A.charpoly(x).as_expr(),x)
    if fast_primes and N>=4:
        f=poly.clear_denoms()[1]
        p=q=None
        for prime in fast_primes:
            if not sp.isprime(prime) or int(f.LC())%prime==0: continue
            mod=sp.Poly(f.as_expr(),x,modulus=prime)
            if mod.is_irreducible:p=prime
            if sorted((z.degree(),e) for z,e in mod.factor_list()[1])==[(1,1),(N-1,1)]:q=prime
            if p is not None and q is not None:break
        if p and q:
            v=sp.eye(N)[:,start];cols=[]
            for _ in range(N):cols.append(v);v=A*v
            if sp.Matrix.hstack(*cols).det()!=0:
                return {'status':'no','m':N,'rank':N-1,'certificate':{'irreducible_mod':p,'cycle_1_and_nminus1_mod':q,'krylov_nonsingular':True}}
    roots=list(dict.fromkeys(poly.all_roots(radicals=False)))
    K=field_of(roots)
    E=[K.from_sympy(r) for r in roots]
    M=DomainMatrix.from_Matrix(A).convert_to(K).to_dense()
    I=DomainMatrix.eye(N,K).to_dense()
    P=[]
    for i,a in enumerate(E):
        row=DomainMatrix.from_Matrix(sp.eye(N)[start,:]).convert_to(K).to_dense()
        for j,b in enumerate(E):
            if i!=j:row=row.matmul((M-I.scalarmul(b)).scalarmul(K.one/(a-b)))
        P.append([K.to_sympy(z) for z in row.to_list()[0]])
    return decide_spectral(roots,P,start,export)
