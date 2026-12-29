"""Mechanical header conversion for Lean 4.36 modules. Input is frozen legacy source."""
from pathlib import Path
import sys,hashlib
src,dst=map(Path,sys.argv[1:3]);dst.mkdir(parents=True,exist_ok=True)
for p in sorted(src.glob('CyclePilot*.lean')):
    lines=p.read_text().splitlines(keepends=True)
    k=0
    for i,line in enumerate(lines):
        if line.startswith('import '): k=i+1
    lines[:k]=[l.replace('import ','public import ',1) if l.startswith('import ') else l for l in lines[:k]]
    s='module\n'+''.join(lines[:k])+'\n@[expose] public section\n'+''.join(lines[k:])
    for old,new in [('private theorem ','theorem '),('private def ','def '),('private lemma ','lemma '),('private noncomputable def ','noncomputable def ')]:
        s=s.replace(old,new)
    if p.stem=='CyclePilotOrbitClosure':
        old='    have hi : Complex.normSq (osc (a i) t-(z i:ℂ)) ≤ phaseError a z t :=\n      single_le_sum (fun j _=>Complex.normSq_nonneg _) (mem_univ i)'
        new='    have hi : Complex.normSq (osc (a i) t-(z i:ℂ)) ≤ phaseError a z t := by\n      unfold phaseError\n      exact single_le_sum (f := fun j => Complex.normSq (osc (a j) t-(z j:ℂ)))\n        (fun j _=>Complex.normSq_nonneg _) (mem_univ i)'
        assert old in s
        s=s.replace(old,new)
    (dst/p.name).write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),p.name)
