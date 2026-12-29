import CyclePilotTwoModePhysical

/-! Eliminate even the single auxiliary scalar from the two-mode
criterion. All conditions are algebraic equalities and one inequality
on the spectral projector entries. -/
noncomputable section
namespace CyclePilotTwoModeExplicit
open Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotSupportedReadout CyclePilotTwoModePhysical

variable {n : Type} [Fintype n] [DecidableEq n]

theorem two_mode_explicit_iff (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i j : n) (hij : i≠j) (e : Option PUnit ≃ supportedModes A h i) :
    let q := 1/(Fintype.card n:ℝ)
    let w := ‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2
    let a := returnWeight A h i e
    (∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=q) ↔
    q≤4*w ∧ (1-q)*w=q*a*(1-a) ∧
      ∀ v : n, i≠v → ‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=w := by
  dsimp only
  let q := 1/(Fintype.card n:ℝ)
  let w := ‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2
  let a := returnWeight A h i e
  have : Nonempty n := ⟨i⟩
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  have hq : 0<q := one_div_pos.mpr hn
  rw [two_mode_iff A h i j hij e]
  change (∃ D : ℝ, 0<D ∧ D≤4 ∧ D*a*(1-a)=1-q ∧
    ∀ v : n,i≠v→D*‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=q) ↔
    q≤4*w ∧ (1-q)*w=q*a*(1-a) ∧
      ∀ v : n,i≠v→‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=w
  constructor
  · rintro ⟨D,hD,hD4,ha,hv⟩
    have hj : D*w=q := hv j hij
    have hw : 0≤w := sq_nonneg _
    refine ⟨by rw [← hj]; exact mul_le_mul_of_nonneg_right hD4 hw,?_,?_⟩
    · linear_combination -w*ha+a*(1-a)*hj
    · intro v hvi
      exact mul_left_cancel₀ hD.ne' ((hv v hvi).trans hj.symm)
  · rintro ⟨hw4,ha,hv⟩
    have hw : 0<w := by linarith
    let D := q/w
    refine ⟨D,div_pos hq hw,(div_le_iff₀ hw).mpr hw4,?_,?_⟩
    · dsimp [D]
      field_simp [hw.ne']
      linear_combination -ha
    · intro v hvi
      rw [hv v hvi]
      dsimp [D]
      field_simp

#print axioms two_mode_explicit_iff
end CyclePilotTwoModeExplicit
