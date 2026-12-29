module
public import IntegratedIndependentGapClassification
public section
noncomputable section
namespace IntegratedColumnClassification
open CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotIndependentGapClassification
open scoped Matrix
theorem transpose_hermitian {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) :
    (complexMatrix Aᵀ).IsHermitian := h.transpose

theorem evolution_transpose {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (t : ℝ) :
    CyclePilotMatrix.evolution (complexMatrix Aᵀ) t =
      (CyclePilotMatrix.evolution (complexMatrix A) t)ᵀ := by
  unfold CyclePilotMatrix.evolution
  exact Matrix.exp_transpose _

/-- Column convention: evaluate the row criterion on the transpose.
The transpose has the same spectrum and transposed spectral projectors. -/
theorem classify {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes Aᵀ (transpose_hermitian A h) i)
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes Aᵀ (transpose_hermitian A h) i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t v i‖^2=
      1/(Fintype.card n:ℝ)) ↔
    twoCriterion Aᵀ (transpose_hermitian A h) i j ∨ threeCriterion Aᵀ (transpose_hermitian A h) i := by
  rw [← IntegratedIndependentGapClassification.classify Aᵀ (transpose_hermitian A h) i j hij k₀ hβ]
  simp only [evolution_transpose, Matrix.transpose_apply]
#print axioms classify
end IntegratedColumnClassification
