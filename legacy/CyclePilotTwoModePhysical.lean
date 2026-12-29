import CyclePilotTwoModeScalar

/-! Complete two-supported-mode local instantaneous mixing criterion.
All times are eliminated in favor of one scalar linear feasibility
problem, with an explicit positive observation time in the converse. -/
noncomputable section
namespace CyclePilotTwoModePhysical
open Finset Complex CyclePilotPhaseCriterion CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction CyclePilotSupportedReadout CyclePilotReturnContradiction
  CyclePilotAffineProducts CyclePilotTwoModeScalar

variable {n : Type} [Fintype n] [DecidableEq n]

def refGap (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option PUnit ≃ supportedModes A h i) : RA :=
  (e (some PUnit.unit)).val.val-(e none).val.val

theorem refGap_ne_zero (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option PUnit ≃ supportedModes A h i) :
    (refGap A h i e:ℝ)≠0 := by
  intro hz
  change ((e (some PUnit.unit)).val.val:ℝ)-((e none).val.val:ℝ)=0 at hz
  have he : e (some PUnit.unit)=e none :=
    Subtype.ext (Subtype.ext (Subtype.ext (sub_eq_zero.mp hz)))
  have hs := e.injective he
  cases hs

def returnWeight (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option PUnit ≃ supportedModes A h i) : ℝ :=
  (coeff A h i e i (some PUnit.unit):ℂ).re

theorem return_formula (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option PUnit ≃ supportedModes A h i) (t : ℝ) :
    ‖CyclePilotMatrix.evolution (complexMatrix A) t i i‖^2 =
      1-returnWeight A h i e*(1-returnWeight A h i e)*distance ((refGap A h i e:ℝ)*t) := by
  let β : PUnit→RA := fun _=>refGap A h i e
  have hgap (r : PUnit) : ((e (some r)).val.val:ℝ)=((e none).val.val:ℝ)+(β r:ℝ) := by
    cases r
    change _ = _ + (((e (some PUnit.unit)).val.val:ℝ)-((e none).val.val:ℝ))
    ring
  rw [relative_norm A h i i e β hgap t]
  obtain ⟨a,ha,hap⟩ := coeff_return_real A h i e
  have hs := coeff_sum A h i i e
  rw [Fintype.sum_option,Fintype.sum_unique,if_pos rfl] at hs
  have hsC : (coeff A h i e i none:ℂ)+(coeff A h i e i (some PUnit.unit):ℂ)=1 :=
    congrArg Subtype.val hs
  have hreal : (coeff A h i e i (some PUnit.unit):ℂ) =
      (returnWeight A h i e:ℂ) := by
    unfold returnWeight
    rw [← hap (some PUnit.unit)]
    rfl
  have hnone : (coeff A h i e i none:ℂ)=((1-returnWeight A h i e:ℝ):ℂ) := by
    rw [hreal] at hsC
    push_cast
    linear_combination hsC
  unfold forward
  rw [Fintype.sum_option,Fintype.sum_unique]
  simp only [modePhase,Option.elim,Circle.coe_one,mul_one,timePhase]
  rw [hnone,hreal]
  exact return_norm _ _

theorem endpoint_formula (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (hij : i≠j) (e : Option PUnit ≃ supportedModes A h i) (t : ℝ) :
    ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2 =
      distance ((refGap A h i e:ℝ)*t)*‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2 := by
  let β : PUnit→RA := fun _=>refGap A h i e
  have hgap (r : PUnit) : ((e (some r)).val.val:ℝ)=((e none).val.val:ℝ)+(β r:ℝ) := by
    cases r
    change _ = _ + (((e (some PUnit.unit)).val.val:ℝ)-((e none).val.val:ℝ))
    ring
  rw [relative_norm A h i j e β hgap t]
  have hs := coeff_sum A h i j e
  rw [Fintype.sum_option,Fintype.sum_unique,if_neg hij] at hs
  have hsC : (coeff A h i e j none:ℂ)+(coeff A h i e j (some PUnit.unit):ℂ)=0 :=
    congrArg Subtype.val hs
  have hnone : (coeff A h i e j none:ℂ)=-(coeff A h i e j (some PUnit.unit):ℂ) := by
    linear_combination hsC
  unfold forward
  rw [Fintype.sum_option,Fintype.sum_unique]
  simp only [modePhase,Option.elim,Circle.coe_one,mul_one,timePhase]
  rw [hnone]
  exact endpoint_norm _ _

theorem two_mode_iff (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (hij : i≠j) (e : Option PUnit ≃ supportedModes A h i) :
    (∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2 =
      1/(Fintype.card n:ℝ)) ↔
    ∃ D : ℝ, 0<D ∧ D≤4 ∧
      D*returnWeight A h i e*(1-returnWeight A h i e)=1-1/(Fintype.card n:ℝ) ∧
      ∀ v : n, i≠v → D*‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=1/(Fintype.card n:ℝ) := by
  have : Nonempty n := ⟨i⟩
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  have hp : 0 < 1/(Fintype.card n:ℝ) := one_div_pos.mpr hn
  constructor
  · rintro ⟨t,ht,ha⟩
    let D := distance ((refGap A h i e:ℝ)*t)
    have hD := distance_bounds ((refGap A h i e:ℝ)*t)
    have hj := ha j
    rw [endpoint_formula A h i j hij e t] at hj
    have hDpos : 0<D := by
      by_contra hnot
      have hz : D=0 := le_antisymm (le_of_not_gt hnot) hD.1
      change D*‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2=_ at hj
      rw [hz,zero_mul] at hj
      exact hp.ne' hj.symm
    refine ⟨D,hDpos,hD.2,?_,?_⟩
    · have hi := ha i
      rw [return_formula A h i e t] at hi
      change 1-returnWeight A h i e*(1-returnWeight A h i e)*D=_ at hi
      linear_combination -hi
    · intro v hv
      have hv' := ha v
      rwa [endpoint_formula A h i v hv e t] at hv'
  · rintro ⟨D,hD,hD4,ha,hv⟩
    obtain ⟨t,ht,htD⟩ := distance_realize (refGap A h i e:ℝ) D (refGap_ne_zero A h i e) hD hD4
    refine ⟨t,ht,?_⟩
    intro v
    by_cases hvi : i=v
    · subst v
      rw [return_formula A h i e t,htD]
      linear_combination -ha
    · rw [endpoint_formula A h i v hvi e t,htD]
      exact hv v hvi

#print axioms refGap_ne_zero
#print axioms return_formula
#print axioms endpoint_formula
#print axioms two_mode_iff
end CyclePilotTwoModePhysical
