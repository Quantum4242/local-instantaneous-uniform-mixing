"""Independent exact checks: construct projectors, verify witness phases,
and check nontrivial Smith kernel against a known primitive relation."""
import sympy as s
from independent_mixing_exact import decide_spectral, rational_symmetric_input, spectral_arithmetic, field_of

# Three-mode witnesses with unrelated initial coordinate and complex signing.
for N, start in [(4,2),(9,5),(16,10),(25,17)]:
    k=s.integer_nthroot(N,2)[0]
    e=s.eye(N)[:,start]
    S={start,*[j for j in range(N) if j!=start][:k-1]}
    p=s.Matrix([s.Rational(1,k) if j in S else 0 for j in range(N)])
    q=s.Matrix([0 if j in S else s.I**(j%4)/k for j in range(N)])
    u=(e-p+q)/2; v=(e-p-q)/2
    projs=[]
    for w in [p,u,v]:
        E=w*w.conjugate().T/(w.conjugate().T*w)[0]
        assert E*E==E and E*e==w
        projs.append(E)
    for i in range(3):
        for j in range(i):
            assert projs[i]*projs[j]==s.zeros(N)
    R=s.eye(N)-sum(projs,s.zeros(N))
    assert R*e==s.zeros(N,1)
    got=decide_spectral([0,s.sqrt(2),s.sqrt(3),s.Integer(7)],
        [list(p),list(u),list(v),[0]*N],start=start)
    assert got['status']=='yes' and got['m']==3
    for z in [s.S.One,s.I,s.Rational(3,5)+s.I*s.Rational(4,5)]:
        prob=[s.simplify(a*s.conjugate(a)) for a in p+z*(u-v)]
        assert prob==[s.Rational(1,N)]*N
    print("constructed projector columns, partial support, direct witness",N,start)

# Two-mode threshold from the actual spectral projectors of K_n.
for N in [2,3,4,5]:
    E=s.ones(N)/N
    F=s.eye(N)-E
    got=rational_symmetric_input(s.ones(N)-s.eye(N))
    assert (got['status']=='yes')==(N<=4)
    if N<=4:
        z=1-s.Rational(N,2)+s.I*s.sqrt(1-(1-s.Rational(N,2))**2)
        col=(z*E+F)[:,0]
        assert [s.simplify(a*s.conjugate(a)) for a in col]==[s.Rational(1,N)]*N
    print("direct complete graph threshold",N)

# Smith nullspace must contain a primitive relation, not just a rational span.
energies=[s.S.Zero,2*s.sqrt(2),3*s.sqrt(3),s.sqrt(2)+s.sqrt(3)]
K=field_of(energies)
a=spectral_arithmetic(K,[K.from_sympy(t) for t in energies])
assert a.frequency_rank==2
k=a.integer_kernel
assert k==s.Matrix([-3,-2,6]) or k==s.Matrix([3,2,-6])
assert a.W.T*s.Matrix([0,-3,-2,6])==s.zeros(2,1)
print("saturated integer kernel",k.T)
# Non-primitive scaled basis reconstruction using exact expressions.
for i,t in enumerate(energies):
    assert s.simplify(sum(a.W[i,j]*a.scaled_basis[j] for j in range(2))-t)==0
print("INDEPENDENT AUDIT PASSED")
