import CyclePilotHamiltonianGaps
import Mathlib.Analysis.Matrix.Spectrum

/-! The preceding real spectral witness is automatically supplied by
Mathlib's Hermitian spectral theorem over ℝ. -/
noncomputable section
namespace CyclePilotSymmetricHamiltonian
open CyclePilotRealHamiltonian CyclePilotHamiltonianGaps

variable {n : Type} [Fintype n] [DecidableEq n]

def hermitianBasis (H : Matrix n n ℝ) (h : H.IsHermitian) : (Matrix n n ℝ)ˣ :=
  Unitary.toUnits h.eigenvectorUnitary

theorem hermitian_diagonalization (H : Matrix n n ℝ) (h : H.IsHermitian) :
    H = (hermitianBasis H h : Matrix n n ℝ) * Matrix.diagonal h.eigenvalues *
      (↑(hermitianBasis H h)⁻¹ : Matrix n n ℝ) := by
  simpa only [Unitary.conjStarAlgAut_apply, hermitianBasis, RCLike.ofReal_real_eq_id,
    Function.id_comp, ← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv,
    Unitary.coe_star] using h.spectral_theorem

theorem symmetric_cosine (H : Matrix n n ℝ) (h : H.IsSymm) :
    ∃ U : (Matrix n n ℝ)ˣ, ∃ lam : n→ℝ,
      (H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ)) ∧
      ∀ ij t, mixing H ij t = CyclePilotCosineAlgebra.eval (mixingTerms U lam ij) t := by
  let hH : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h
  exact ⟨hermitianBasis H hH, hH.eigenvalues, hermitian_diagonalization H hH,
    physical_cosine H _ _ (hermitian_diagonalization H hH)⟩

def symmetricBasis (H : Matrix n n ℝ) (h : H.IsSymm) : (Matrix n n ℝ)ˣ :=
  hermitianBasis H (Matrix.isHermitian_iff_isSymm.mpr h)

def symmetricEigenvalues (H : Matrix n n ℝ) (h : H.IsSymm) : n → ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr h).eigenvalues

theorem symmetric_diagonalization (H : Matrix n n ℝ) (h : H.IsSymm) :
    H = (symmetricBasis H h : Matrix n n ℝ) * Matrix.diagonal (symmetricEigenvalues H h) *
      (↑(symmetricBasis H h)⁻¹ : Matrix n n ℝ) :=
  hermitian_diagonalization H (Matrix.isHermitian_iff_isSymm.mpr h)

open Finset CyclePilotCharacterWindow CyclePilotPhaseSynthesis CyclePilotGeneralReadout
variable {G J : Type*} [AddCommGroup G] [Fintype J]

/-- The physical finite phase certificate applies to ANY real symmetric
Hamiltonian. No diagonalization, cosine expansion, or gap representatives
are input assumptions; they are provided by the verified spectral chain. -/
theorem symmetric_phase_law (H : Matrix n n ℝ) (h : H.IsSymm)
    (g : n → G) (hs : sound (symmetricEigenvalues H h) g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqm : ∑ j, q j = 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (desired : n × n → ℝ)
    (htarget : ∀ ij,
      ((mixingTerms (symmetricBasis H h) (symmetricEigenvalues H h) ij).map
        (fun p => p.1 * (if p.2 = 0 then 1 else
          target g χ q ε (gapWord (symmetricEigenvalues H h)) |p.2|))).sum = desired ij) :
    SamplingLaw (mixing H) desired :=
  finite_spectral_phase_law H (symmetricBasis H h) (symmetricEigenvalues H h)
    (symmetric_diagonalization H h) g hs χ q hq hqm ε hε hε1 desired htarget

#print axioms hermitian_diagonalization
#print axioms symmetric_cosine
#print axioms symmetric_phase_law
end CyclePilotSymmetricHamiltonian
