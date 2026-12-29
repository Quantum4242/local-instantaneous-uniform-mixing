"""Reproducible regression suite for exact predicate/clock and relation compiler."""
import sympy as s
from independent_mixing_exact import decide_spectral,rational_symmetric_input,spectral_arithmetic,field_of,coords

def check(name, got, status, rank=None):
    assert got['status']==status,(name,got)
    if rank is not None:assert got['rank']==rank,(name,got)
    print(name,got['status'],'rank',got['rank'],'time',got.get('witness_time'),flush=True)

for n in [2,3,4,5]:
    check('K'+str(n),rational_symmetric_input(s.ones(n)-s.eye(n)), 'yes' if n<=4 else 'no',1)
check('single supported',rational_symmetric_input(s.diag(0,1,2)), 'no',0)
for k in [2,3,4,5,6,8]:
    N=k*k;e=s.eye(N)[:,0]
    p=s.Matrix([s.Rational(1,k) if j<k else 0 for j in range(N)])
    q=s.Matrix([0 if j<k else s.Rational(1,k) for j in range(N)])
    u=(e-p+q)/2;v=(e-p-q)/2
    got=decide_spectral([0,s.sqrt(2),s.sqrt(3)],[list(p),list(u),list(v)])
    check('square '+str(N),got,'yes',2)
# Same three-mode support with equal return weights broken; exact no.
# Take two-mode of a 2x2 real symmetric input with uneven weights.
check('asymmetric two-mode',rational_symmetric_input(s.Matrix([[0,1],[1,4]])), 'no',1)
# 4-mode rational orthogonal eigenbasis, independent algebraic gaps.
W=s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
rows=[list(W[:,j]*W[0,j]) for j in range(4)]
check('four independent',decide_spectral([0,s.sqrt(2),s.sqrt(3),s.sqrt(5)],rows),'no',3)
g=decide_spectral([0,s.sqrt(2),s.sqrt(3),s.sqrt(2)+s.sqrt(3)],rows,export=True)
check('four dependent',g,'outside-independent-sector',2)
assert g['integer_relations']==[[-1],[-1],[1]] or g['integer_relations']==[[1],[1],[-1]]
assert g['laurent_targets']
print("dependent Laurent target count",len(g['laurent_targets']),"integer kernel",g['integer_relations'],flush=True)
C4=s.Matrix([[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]])
check('C4',rational_symmetric_input(C4,export=True),'outside-independent-sector',1)
# Reuse the archived six-vertex graph certificate (no new enumeration).
edges=[(0,1),(0,2),(0,3),(0,5),(1,2),(1,4),(2,3)]
A=s.zeros(6)
for i,j in edges:A[i,j]=A[j,i]=1
for i in range(6):
    check('six-vertex modular start '+str(i),rational_symmetric_input(A,i,fast_primes=[5,17]),'no',5)
# Complex row signing retains the actual local probabilities, algebraicity.
p=s.Matrix([s.Rational(1,2),s.I/2,0,0])
q=s.Matrix([0,0,s.Rational(1,2),s.I/2])
e=s.eye(4)[:,0]
u=(e-p+q)/2;v=(e-p-q)/2
check('chiral/signing square 4',decide_spectral([0,s.sqrt(2),s.sqrt(3)],[list(p),list(u),list(v)]),'yes',2)
print('ALL CHECKS PASSED',flush=True)
