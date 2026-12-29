# Verification and reproducibility

## Exact statements

- `IntegratedIndependentGapClassification.classify`: row-convention local instantaneous mixing iff the time-free two- or three-supported-mode criterion.
- `IntegratedColumnClassification.classify`: column convention via matrix transpose, matching the physical column in the paper.
- `IntegratedGaloisMixing.nonsquare_obstruction` and `IntegratedGaloisMixing.galois_no_uniform`: arithmetic consequences, with the explicit compatible doubly transitive action certificate as appropriate.
- `IntegratedSynchronization.synchronized_rows` and `IntegratedSynchronization.synchronized_columns`: local-to-simultaneous mixing for any nonempty set of independently supported starts.
- `LocalSchanuel.rank`: external published theorem linked to the project's rank statement.
- `LocalSchanuelInterface.rank_of_published`: exact interface, without adding an axiom.

95 legacy custom source modules, six additional interface/linking files (101 total). The initial 93 legacy modules contain 9,104 lines; two synchronization modules extend them without changing existing proof files. MODULES.txt lists the dependency closure. Legacy sources have been compiled and stock LeanChecker replayed as part of the original research. The port script converts their module headers and public declaration visibility, with one tactic transparency rewrite; it does not replace mathematical statements. Exact generated hashes are in proof/ported-module-sha256.txt. The linked interface and other linking modules compiled and passed module-aware declaration replay; their individual logs and standard axiom reports are in proof/. No sorry/admit/native_decide or newly introduced axioms. The 98-module base was freshly built locally; the three synchronization modules were compiled against that frozen base and passed module-aware kernel replay. Two new legacy modules passed official stock LeanChecker replay, and all 11 new explicit axiom reports contain only standard axioms. The combined 101-module reproduction is scripted below.

## Pinned external dependency

- Lean 4.36.0: commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib v4.36.0: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Complex Schanuel original theorem: OpenAI, openai/math commit `0a7d702ba75d`, OAI.NumberTheory.Transcendence.schanuel.
- Lean 4.36 port: [Carlo Perassi's port](https://github.com/carlok/openai-math-v436-four-exp/tree/68ad32753b8f72b8a2127f1d81a84c538bbe8738), pinned exactly.
- [Oscar Bartra's smaller build patch](https://gist.github.com/f336f76c945e8437eb6fda6e58293f97/e9d5b0379a6598120f5a8fca4c95b3845ac8ebc6) was applied unchanged with `git apply -p2` against the pinned port. Recreated OAI directory byte-compared against the actually built tree. SHA-256 manifest restricts to the 1,710 modules in the actual closure.

A prior local build compiled all 1,710 external source modules to completion; the dependency list and source hashes are supplied. This is not a new independent kernel replay of the full upstream proof. The upstream original development underwent independent machine checking documented by [Andrew Sutherland](https://math.mit.edu/~drew/schanuel/), with its one supplementary whole-build Lean kernel replay exhausting memory but a lean4lean replay passing. This package uses a **module-aware local replay** (adapted from the official checker) for the interfaces and linked conclusion modules; it imports the compiled dependency environment. It checks only those newly introduced declarations, not the entire imported closure again.

## Operational boundary

The portable reproduction script starts from fresh custom and external outputs with cached pinned Mathlib allowed. It is configured for GitHub Actions with separate legacy and linked jobs. The actual result of a run, rather than workflow existence, is the evidence of GitHub verification. See the repository Actions page for current status.

The two infinite example constructions, numerical/arithmetical regressions and executable prototype are not separate Lean theorems. The proof is not independent journal peer review. No empirical finite checks are substituted for the general theorem.
