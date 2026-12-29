import CyclePilotSpectralInput
import CyclePilotSymmetricHamiltonian

/-! Every algebraic Hermitian matrix supplies an algebraic spectral resolution.
Projectors are interpolating polynomials of the matrix, not individual
eigenvectors. This remains valid for repeated eigenvalues. -/
noncomputable section
namespace CyclePilotAlgebraicProjectors
open Finset Complex Polynomial CyclePilotSpectralInput
variable {n : Type} [Fintype n] [DecidableEq n]

def complexMatrix (A : Matrix n n CA) : Matrix n n ℂ :=
  A.map (algebraMap CA ℂ)

theorem eigenvalue_algebraic (A : Matrix n n CA)
    (h : (complexMatrix A).IsHermitian) (j : n) :
    h.eigenvalues j ∈ RA := by
  have hroot : (A.charpoly.map (algebraMap CA ℂ)).eval (h.eigenvalues j : ℂ) = 0 := by
    rw [← Matrix.charpoly_map, ← complexMatrix, h.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (mem_univ j)
    simp
  have hz : IsAlgebraic CA (h.eigenvalues j : ℂ) :=
    ⟨A.charpoly, A.charpoly_monic.ne_zero, by rwa [← Polynomial.eval_map_algebraMap]⟩
  apply (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp
  exact mem_algebraicClosure_iff.mpr (hz.restrictScalars ℚ)

def eigenvalue (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (j : n) : RA :=
  ⟨h.eigenvalues j, eigenvalue_algebraic A h j⟩

def modes (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) : Finset RA :=
  univ.image (eigenvalue A h)

def mode (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (j : n) : modes A h :=
  ⟨eigenvalue A h j, mem_image.mpr ⟨j,mem_univ j,rfl⟩⟩

def projectorPoly (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) : Polynomial CA :=
  ∏ l ∈ univ.erase k, C ((realCA k.val - realCA l.val)⁻¹) * (X - C (realCA l.val))

theorem realCA_injective : Function.Injective realCA := by
  intro a b h
  apply Subtype.ext
  apply Complex.ofReal_injective
  exact congrArg Subtype.val h

theorem projectorPoly_eval (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k l : modes A h) :
    (projectorPoly A h k).eval (realCA l.val) = if l = k then 1 else 0 := by
  classical
  by_cases he : l = k
  · subst l
    rw [ite_eq_left rfl,projectorPoly,eval_prod]
    apply prod_eq_one
    intro j hj
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    apply inv_mul_cancel₀
    exact sub_ne_zero.mpr (realCA_injective.ne (fun h => (mem_erase.mp hj).1 (Subtype.ext h.symm)))
  · rw [ite_eq_right he,projectorPoly,eval_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨he,mem_univ _⟩)
    simp

def projector (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) : Matrix n n CA := aeval A (projectorPoly A h k)

theorem projector_diagonal (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) :
    complexMatrix (projector A h k) =
      (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary)
        (Matrix.diagonal (fun j => if mode A h j = k then (1 : ℂ) else 0)) := by
  -- Use the canonical CA-algebra embedding, rather than an arbitrary coefficient map.
  let f' := (Algebra.ofId CA ℂ).mapMatrix (m := n)
  have hm : complexMatrix (projector A h k) =
      aeval (complexMatrix A) (projectorPoly A h k) := by
    exact (Polynomial.aeval_algHom_apply f' A _).symm
  rw [hm]
  let g := (AlgEquiv.restrictScalars CA
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary).toAlgEquiv).toAlgHom
  let v : n → ℂ := fun j => (h.eigenvalues j : ℂ)
  have hg : complexMatrix A = g (Matrix.diagonal v) := h.spectral_theorem
  change aeval (complexMatrix A) (projectorPoly A h k) = g _
  rw [congrArg (fun x : Matrix n n ℂ => aeval x (projectorPoly A h k)) hg,
    Polynomial.aeval_algHom_apply g]
  apply congrArg g
  change aeval ((Matrix.diagonalAlgHom CA) v) _ = _
  rw [Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom CA)]
  apply congrArg Matrix.diagonal
  funext j
  change (Pi.evalAlgHom CA (fun _ : n => ℂ) j) (aeval v (projectorPoly A h k)) = _
  refine (Polynomial.aeval_algHom_apply (Pi.evalAlgHom CA (fun _ : n => ℂ) j) v (projectorPoly A h k)).symm.trans ?_
  change aeval (v j) (projectorPoly A h k) = _
  have hv : v j = algebraMap CA ℂ (realCA (mode A h j).val) := rfl
  rw [hv]
  refine (Polynomial.aeval_algHom_apply (Algebra.ofId CA ℂ) (realCA (mode A h j).val) (projectorPoly A h k)).trans ?_
  change algebraMap CA ℂ ((projectorPoly A h k).eval (realCA (mode A h j).val)) = _
  rw [projectorPoly_eval]
  split <;> simp


set_option maxHeartbeats 600000 in
/-- Algebraic interpolation projectors provide the exact physical spectral
expansion, including repeated eigenvalues, by the existing matrix readout. -/
theorem spectral_resolution (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (t : ℝ) (ij : n × n) :
    CyclePilotMatrix.evolution (complexMatrix A) t ij.1 ij.2 =
      ∑ k : modes A h, (projector A h k ij.1 ij.2 : ℂ) *
        Complex.exp (((k.val : ℝ) * t : ℝ) * Complex.I) := by
  classical
  let U := Unitary.toUnits h.eigenvectorUnitary
  let g := (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary).toAlgEquiv
  let v : n → ℂ := fun j => Complex.exp (Complex.I * (t : ℂ) * (h.eigenvalues j : ℂ))
  let e : modes A h → ℂ := fun k => Complex.exp (((k.val : ℝ) * t : ℝ) * Complex.I)
  let Q : modes A h → Matrix n n ℂ := fun k =>
    Matrix.diagonal (fun j => if mode A h j = k then 1 else 0)
  have hA : complexMatrix A = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun j => (h.eigenvalues j : ℂ)) * (↑U⁻¹ : Matrix n n ℂ) := by
    have hs := h.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def] at hs
    convert hs using 1; rfl
  have hread := CyclePilotMatrix.evolution_diagonalized (complexMatrix A) U _ hA t
  have hD : Matrix.diagonal v = ∑ k, e k • Q k := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Q, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
      change Complex.exp (Complex.I * (t : ℂ) * (h.eigenvalues i : ℂ)) =
        Complex.exp (((h.eigenvalues i * t : ℝ) : ℂ) * Complex.I)
      rw [Complex.ofReal_mul]
      congr 1
      ring
    · simp only [Matrix.diagonal_apply, ite_eq_right hij, Matrix.sum_apply, Matrix.smul_apply, Q, smul_zero, sum_const_zero]
  have hconj : CyclePilotMatrix.evolution (complexMatrix A) t = g (Matrix.diagonal v) := by
    rw [hread]
    change _ = (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary) (Matrix.diagonal v)
    simp only [Unitary.conjStarAlgAut_apply, U, Unitary.val_toUnits_apply, ← map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    rfl
  rw [hconj, hD, map_sum, Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [map_smul, Matrix.smul_apply]
  have hp : g (Q k) = complexMatrix (projector A h k) :=
    (projector_diagonal A h k).symm
  rw [hp]
  change e k * (projector A h k ij.1 ij.2 : ℂ) = _
  exact mul_comm _ _

/-- End-to-end spectral criterion for every finite algebraic Hermitian
Hamiltonian. All coordinates and projectors are constructed, and the only
arithmetic input is the standard Schanuel proposition. -/
theorem hermitian_instant_sign (hSC : CyclePilotSchanuelAdapter.StandardSchanuel)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → RA, ∃ w : modes A h → Fin d → ℤ,
      LinearIndependent ℚ (fun i => (b i : ℝ)) ∧
      (∀ k, (k.val : ℝ) = CyclePilotCharacterWindow.freq (fun i => (b i : ℝ)) (w k)) ∧
      ((∃ t : ℝ, 0 < t ∧ ∀ i j, ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖ ^ 2 =
        1 / (Fintype.card n : ℝ)) ↔
        (∀ ij : n × n, CyclePilotInstantSpectral.probabilityTarget conjCA
          (fun k => projector A h k ij.1 ij.2) w (1 / (Fintype.card n : CA)) = 0) ∨
        CyclePilotExactSign.SignCertificate (fun ij : n × n =>
          CyclePilotInstantSpectral.probabilityTarget conjCA
            (fun k => projector A h k ij.1 ij.2) w (1 / (Fintype.card n : CA)))) :=
  spectral_resolution_sign hSC (complexMatrix A) Subtype.val
    (fun ij k => projector A h k ij.1 ij.2) (spectral_resolution A h)

#print axioms spectral_resolution
#print axioms hermitian_instant_sign
#print axioms eigenvalue_algebraic
#print axioms projectorPoly_eval
#print axioms projector_diagonal
end CyclePilotAlgebraicProjectors
