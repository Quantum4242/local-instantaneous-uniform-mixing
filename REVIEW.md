# Manuscript review, 29 December 2026

Internal mathematical and literature review, not independent peer review.

## Mathematical checks

- Hypotheses are dimension > 1, finite algebraic Hermitian matrix, actual exponential evolution, fixed coordinate initial state, positive finite time, independent **relative supported** gaps. Repeated eigenvalues are consolidated in the algebraic projectors. The row and physical column conventions now have separate Lean statements; the latter uses transpose and the same interpolating projectors.
- Two supported modes: direct exact scalar elimination, including the endpoint magnitudes; K2–K5 threshold verified directly. The norm identity makes one equality redundant but it matches the verified predicate.
- Four or more modes: use a maximal independent subset of the relative exponentials, prove the return quadratic irreducible by its two coprime separable discriminant factors, compare endpoint and return coefficients and derive negative three-pair coherence. A zero leading endpoint coefficient would force the entire endpoint polynomial to vanish, contradicted by evaluation at all phases 1.
- Three modes: checked the possible discriminant degeneracies, coefficient common roots, cross multiplication, equal-weight rebasing, and Möbius branch at +1 and -1. The Möbius branch forces equal nonzero endpoint coefficient moduli and an incompatible strict ratio. Antipodal branch gives mutually exclusive supports; projector norm implies square dimension. Explicit positive clocks match the criteria.
- Galois criterion includes the necessary compatibility and full-support conditions. The modular example uses irreducibility, squarefree factorization type (1,5), and nonsingular actual Krylov matrices at every start; not graph enumeration.
- Square realizations and the weighted complete Walsh family are analytic constructions, not separately certified Lean constructions. Exact tests independently verify projector identities, partial support, complex coefficients and concrete phase witnesses. A nontrivial Smith kernel is checked against its primitive integer generator.
- Finite random-time distribution in the Walsh example is obtained by convolving binary laws to annihilate each nonzero spectral gap. The independent torus orbit gives approximation; the local obstruction forbids exact instantaneous mixing.
- The executable only decides independent-gap cases and outputs a separate outside-sector status for dependent gaps. The Smith-coordinate compiler is not a full general real-algebraic decision engine.

## Literature and priority

Sources rechecked on 29 December 2026. No identical classification was located in these works; this is not an exhaustive priority guarantee.

* [Coutinho and Guo, Selected open problems in continuous-time quantum walks (2024)](https://doi.org/10.1515/spma-2024-0025), Open Problem 3.3: time-free global uniform mixing from an input spectral decomposition. This manuscript solves a local independent-gap sector, not the original entire unrestricted global problem.
* [Godsil, Sedentary quantum walks (2021)](https://doi.org/10.1016/j.laa.2020.08.027) treats cones and complete graphs, including local mixing at the cone apex. The two-mode calculation is elementary and contains established special cases; no claim of priority for these.
* [Monterde, arXiv:2603.20977v1](https://arxiv.org/html/2603.20977v1): approximate local mixing and spectral obstructions; Corollary 14 imposes algebraic target-state entries for the integer-matrix periodicity implication. Our criterion imposes no algebraicity assumption on the evolved flat vector.
* [Levine et al., arXiv:2605.04414v3](https://arxiv.org/abs/2605.04414v3): oriented/signature Hamiltonians, complete graph examples, and measurement-guided mixing; not a supported independent-gap classification.
* [Godsil–Mullin–Roy (2017)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i3p22) and [Kang, arXiv:2610.10017](https://arxiv.org/abs/2610.10017): association schemes, strongly regular graphs, and random-time mixing. The latter corrects parts of the former instantaneous classification. No independent priority claim over SRG results.
* [Ye, OQP A36](https://openquantumproblems.com/p/A36) and [Balani, arXiv:2612.33602v2](https://arxiv.org/html/2612.33602v2): earlier Schanuel/common-factor reduction for cycles, with distinct arguments to exclude a common factor. We credit this method and do not claim the cycle conjecture. The current different proof uses the return-probability quadratic and endpoint coefficient independence; the main claim is the independent-gap structural classification.
* Dixon (1997), Acta Arith. 82, 293–302, Theorem 1': double transitivity excludes nontrivial rational zero-sum root relations. The orbit Gram argument is an alternative classical arithmetic derivation, not the novel quantum-walk content.
* [OpenAI, Schanuel's conjecture](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026) and [A. Sutherland's verification report](https://math.mit.edu/~drew/schanuel/): external mathematical result, with machine checks on the original version. Our linked result uses the actual theorem, not a locally assumed axiom. Our port and replay bounds are in VERIFICATION.md.

The meaningful novelty candidate is the structural rigidity for three supported modes, the four-or-more independent-mode impossibility, and their unified projector-level criterion for arbitrary algebraic Hermitian input. The elementary two-mode formula, Schanuel theorem, common-factor principle, Galois root relation, trace form and Smith normal form are credited background.
