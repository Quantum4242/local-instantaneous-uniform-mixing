import CyclePilotThreeModeRebase

/-! An antipodal pair has a positive clock time, and is invariant under
re-expressing the three phases with a different reference mode. -/
noncomputable section
namespace CyclePilotThreeModeClock
open Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotThreeModeReadout CyclePilotThreeModeRebase CyclePilotPhaseCriterion
variable {n : Type} [Fintype n] [DecidableEq n]

theorem exp_antipodal (u v : ℝ) (h : u≠v) :
    ∃ t : ℝ,0<t ∧ (Circle.exp (u*t):ℂ)+(Circle.exp (v*t):ℂ)=0 := by
  let δ := u-v
  have hδ : δ≠0 := sub_ne_zero.mpr h
  let t := Real.pi/|δ|
  have ht : 0<t := div_pos Real.pi_pos (abs_pos.mpr hδ)
  have harg : δ*t=Real.pi ∨ δ*t= -Real.pi := by
    by_cases hh : 0≤δ
    · left
      dsimp only [t]
      rw [abs_of_nonneg hh]
      field_simp
    · right
      dsimp only [t]
      rw [abs_of_neg (lt_of_not_ge hh)]
      field_simp
  have hexp : Complex.exp ((δ*t:ℝ)*Complex.I)=-1 := by
    rcases harg with he|he
    · rw [he,Complex.exp_pi_mul_I]
    · rw [he,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
      simp
  refine ⟨t,ht,?_⟩
  rw [Circle.coe_exp,Circle.coe_exp,
    show ((u*t:ℝ):ℂ)*Complex.I=((δ*t:ℝ):ℂ)*Complex.I+((v*t:ℝ):ℂ)*Complex.I by
      dsimp [δ]; push_cast; ring,Complex.exp_add,hexp]
  ring

theorem phase_rebase (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k l : Fin 2) (t : ℝ) :
    (timePhase (fun v=>(gaps A h i (rebase A h i e k) v:ℝ)) t l:ℂ) =
      (if l=k then (1:ℂ) else (timePhase (fun v=>(gaps A h i e v:ℝ)) t l:ℂ))/
        (timePhase (fun v=>(gaps A h i e v:ℝ)) t k:ℂ) := by
  by_cases he : l=k
  · subst l
    rw [if_pos rfl]
    have hg : (gaps A h i (rebase A h i e k) k:ℝ)= -(gaps A h i e k:ℝ) := by
      change (((rebase A h i e k (some k)).val.val:ℝ)-((rebase A h i e k none).val.val:ℝ)) =
        -(((e (some k)).val.val:ℝ)-((e none).val.val:ℝ))
      rw [rebase_selected,rebase_none]
      ring
    simp only [timePhase,hg,neg_mul,Circle.exp_neg,Circle.coe_inv,one_div]
  · rw [if_neg he]
    have hg : (gaps A h i (rebase A h i e k) l:ℝ)=(gaps A h i e l:ℝ)-(gaps A h i e k:ℝ) := by
      change (((rebase A h i e k (some l)).val.val:ℝ)-((rebase A h i e k none).val.val:ℝ)) =
        (((e (some l)).val.val:ℝ)-((e none).val.val:ℝ))-(((e (some k)).val.val:ℝ)-((e none).val.val:ℝ))
      rw [rebase_other A h i e k l he,rebase_none]
      ring
    simp only [timePhase,hg]
    rw [sub_mul,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,Circle.coe_mul,Circle.coe_inv,div_eq_mul_inv]

#print axioms exp_antipodal
#print axioms phase_rebase
end CyclePilotThreeModeClock
