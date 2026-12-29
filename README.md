# Local Instantaneous Uniform Mixing with Rationally Independent Spectral Gaps

**有理线性独立谱间隙下的局部瞬时均匀混合**

Preprint · 29 December 2026 · Lean 4.36.0

This paper classifies **local** instantaneous uniform mixing from an initial coordinate state of a finite algebraic Hermitian Hamiltonian, assuming that the relative gaps of its supported eigenvalues are rationally independent.

| Supported modes | Classification |
| --- | --- |
| 1 | Impossible for dimension > 1 |
| 2 | Exact projector-modulus criterion |
| 3 | Equal-weight antipodal pair plus a complementary projector, with disjoint support; perfect-square dimension |
| ≥4 | Impossible |

For any nonempty set of starting sites with independently supported relative gaps, individual local mixing implies a common mixing time. This synchronization corollary is also Lean-verified for both row and physical column conventions.

The theorem is a special-sector contribution towards [Coutinho–Guo Open Problem 3.3](https://doi.org/10.1515/spma-2024-0025), not a claim to solve the entire global problem. Random-time uniform average mixing, approximate mixing, and exact instantaneous mixing are different notions.

The later [QWM-06 general spectral decidability paper](https://github.com/Quantum4242/quantum-uniform-mixing-decidability) removes the independent-gap restriction for **global exact** instantaneous mixing and gives a random-time existence decision. The present paper retains a more explicit **local** classification by supported mode count, projector conditions, and the multi-start synchronization theorem; the general global existence criterion does not replace these structural results.

## Read

- [English paper (PDF)](papers/independent-mixing-en.pdf) · [LaTeX](papers/independent-mixing-en.tex)
- [中文论文 (PDF)](papers/independent-mixing-zh.pdf) · [LaTeX](papers/independent-mixing-zh.tex)
- [Technical and literature audit](REVIEW.md)
- [Formal verification, pins and reproducibility](VERIFICATION.md)
- [Rights and attribution](RIGHTS.md)

## Reproduce

Run the exact algebraic program using Python 3 and SymPy 1.14:

```sh
python -m pip install -r tests/requirements.txt
cd tests
python test_independent_mixing_exact.py
python test_independent_audit.py
```

On Linux, run `bash scripts/verify.sh` to rebuild and replay the legacy quantum-walk modules, build the pinned external Schanuel dependency, convert the quantum-walk imports to the Lean module system, and compile and replay the linked declarations. This is a large build; the external closure alone contains 1,710 modules. `bash scripts/verify.sh legacy` and `bash scripts/verify.sh linked` split the two verification paths. This release does not include the later general decision development; that is available separately in QWM-06.

本文的主分类及多起点同步推论已形式化；两个无限构造及精确程序属于解析/计算成果，并未单独形式化。论文未经过外部同行评审。参考来源、复现范围和外部定理归属均单独列明。

## AI-use declaration

This research was completed collaboratively by a human researcher and AI systems. The human researcher contributed question selection, research direction and progress evaluation; AI systems contributed mathematical exploration, proof development, formalization, computation and manuscript drafting. External mathematics and software are credited to their respective sources. No personal author name is assigned.
