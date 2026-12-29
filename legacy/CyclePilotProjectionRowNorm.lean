import CyclePilotIndependentGapClassification

/-! Row norm identity for every orthogonal algebraic spectral
projector, reusable in arithmetic obstructions. -/
noncomputable section
namespace CyclePilotProjectionRowNorm
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction

variable {n : Type} [Fintype n] [DecidableEq n]

theorem row_norm (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i : n) :
    ∑ j,‖(projector A h k i j:ℂ)‖^2 = (projector A h k i i:ℂ).re := by
  let P := complexMatrix (projector A h k)
  obtain ⟨hP,hP2⟩ := projector_orthogonal A h k
  have he : ∑ v,P i v*star (P i v)=P i i := by
    have hh := congrArg (fun M : Matrix n n ℂ=>M i i) hP2
    change (P*P) i i=P i i at hh
    rw [Matrix.mul_apply] at hh
    calc
      _ = ∑ v,P i v*P v i := by
        apply sum_congr rfl
        intro v _
        rw [hP.apply v i]
      _ = _ := hh
  change (∑ v,P i v*(starRingEnd ℂ) (P i v))=P i i at he
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  rw [← Complex.ofReal_sum] at he
  exact congrArg Complex.re he

#print axioms row_norm
end CyclePilotProjectionRowNorm
