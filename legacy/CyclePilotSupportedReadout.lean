import CyclePilotSupportReduction

/-! Reusable local supported spectral readout in relative-phase coordinates. -/
noncomputable section
namespace CyclePilotSupportedReadout
open Finset Complex CyclePilotPhaseCriterion CyclePilotSpectralInput
  CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotReturnContradiction CyclePilotAffineProducts

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

def coeff (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option I ≃ supportedModes A h i) (j : n) (r : Option I) : CA :=
  projector A h (e r).val i j

theorem coeff_sum (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (e : Option I ≃ supportedModes A h i) :
    ∑ r,coeff A h i e j r=(if i=j then 1 else 0 : CA) := by
  classical
  apply Subtype.ext
  change (algebraMap CA ℂ) (∑ r,coeff A h i e j r)=_
  rw [map_sum]
  have he := spectral_resolution_supported A h i j 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at he
  rw [show CyclePilotMatrix.evolution (complexMatrix A) 0 = 1 by simp [CyclePilotMatrix.evolution],
    Matrix.one_apply] at he
  change (∑ r : Option I,(projector A h (e r).val i j:ℂ)) = _
  rw [e.sum_comp (fun k=>(projector A h k.val i j:ℂ))]
  by_cases h : i=j <;> simp [h] at he ⊢ <;> exact he.symm

theorem coeff_return_real (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option I ≃ supportedModes A h i) :
    ∃ a : Option I→RA, (∀ r, a r≠0) ∧ (∀ r,realCA (a r)=coeff A h i e i r) := by
  classical
  choose a ha using fun r : Option I => CyclePilotPhysicalUniformGap.projector_return_real A h (e r).val i
  refine ⟨a,?_,ha⟩
  intro r hz
  have he := (mem_supportedModes A h i (e r).val).mp (e r).property
  apply he
  rw [← ha r,hz]
  rfl

set_option maxHeartbeats 800000 in
theorem relative_readout (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (e : Option I ≃ supportedModes A h i) (β : I→RA)
    (hgap : ∀ r : I, ((e (some r)).val.val:ℝ)=((e none).val.val:ℝ)+(β r:ℝ)) (t : ℝ) :
    CyclePilotMatrix.evolution (complexMatrix A) t i j =
      (Circle.exp (((e none).val.val:ℝ)*t):ℂ)*
        forward (timePhase (fun r=>(β r:ℝ)) t) (coeff A h i e j) := by
  classical
  rw [spectral_resolution_supported A h i j t,
    ← e.sum_comp (fun k=>(projector A h k.val i j:ℂ) *
        Complex.exp (((k.val.val : ℝ) * t : ℝ) * Complex.I))]
  unfold forward
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  cases r with
  | none =>
    simp only [coeff,modePhase,Option.elim,Circle.coe_one,mul_one,Circle.coe_exp]
    exact mul_comm _ _
  | some r =>
    simp only [coeff,modePhase,Option.elim,timePhase,Circle.coe_exp]
    rw [hgap,add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring

theorem relative_norm (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (e : Option I ≃ supportedModes A h i) (β : I→RA)
    (hgap : ∀ r : I, ((e (some r)).val.val:ℝ)=((e none).val.val:ℝ)+(β r:ℝ)) (t : ℝ) :
    ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2 =
        ‖forward (timePhase (fun r=>(β r:ℝ)) t) (coeff A h i e j)‖^2 := by
  rw [relative_readout A h i j e β hgap t,norm_mul]
  have hn : ‖(Circle.exp (((e none).val.val:ℝ)*t):ℂ)‖=1 := Circle.norm_coe _
  rw [hn,one_mul]

theorem uniform_radius (i : n) : ∃ b : RA,b≠0 ∧ (b:ℝ)^2=1/(Fintype.card n:ℝ) := by
  let b₀ : RA := 1/(Fintype.card n:RA)
  have : Nonempty n := ⟨i⟩
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  have hp : 0 < 1/(Fintype.card n:ℝ) := one_div_pos.mpr hn
  have hc : (b₀:ℝ)=1/(Fintype.card n:ℝ) := by simp [b₀]
  let s := Real.sqrt (1/(Fintype.card n:ℝ))
  have hs : s^2 = 1/(Fintype.card n:ℝ) := Real.sq_sqrt hp.le
  have hsa : s ∈ RA := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hs,← hc]
    exact mem_algebraicClosure_iff.mp b₀.property
  refine ⟨⟨s,hsa⟩,?_,hs⟩
  intro he
  have hzero : s=0 := congrArg Subtype.val he
  rw [hzero,zero_pow two_ne_zero] at hs
  exact hp.ne' hs.symm

#print axioms coeff_sum
#print axioms coeff_return_real
#print axioms relative_readout
#print axioms relative_norm
#print axioms uniform_radius
end CyclePilotSupportedReadout
