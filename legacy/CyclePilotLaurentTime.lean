import CyclePilotLaurentDegree
import CyclePilotCoordinateRelations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Laurent evaluation in an arbitrary coefficient field embedded in ℂ,
with actual continuous-time derivative. The coefficient field is kept
separate from ℂ: the principal-kernel premise is over this smaller field. -/
noncomputable section
namespace CyclePilotLaurentTime
open Finset AddMonoidAlgebra Complex CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
  CyclePilotCharacterWindow CyclePilotFiniteRelations CyclePilotLaurentDegree
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

abbrev Laurent (K : Type) (I : Type) [Semiring K] := AddMonoidAlgebra K (I → ℤ)

def phaseMonoidHom (z : Phase (n := I)) : Multiplicative (I → ℤ) →* ℂ where
  toFun w := wordPhase z w.toAdd
  map_one' := by change (wordPhase z 0 : ℂ)=1; simp [wordPhase]
  map_mul' u v := by
    change (wordPhase z (u.toAdd+v.toAdd) : ℂ)=(wordPhase z u.toAdd : ℂ)*(wordPhase z v.toAdd : ℂ)
    rw [wordPhase_add,Circle.coe_mul]

def eval (z : Phase (n := I)) : Laurent K I →ₐ[K] ℂ :=
  AddMonoidAlgebra.lift K ℂ (I → ℤ) (phaseMonoidHom z)

theorem eval_sum (z : Phase (n := I)) (p : Laurent K I) :
    eval z p = ∑ w ∈ p.coeff.support,algebraMap K ℂ (p.coeff w)*(wordPhase z w : ℂ) := by
  rfl

theorem eval_single (z : Phase (n := I)) (w : I → ℤ) (c : K) :
    eval z (single w c : Laurent K I) = algebraMap K ℂ c*(wordPhase z w : ℂ) := by
  rw [eval,AddMonoidAlgebra.lift_single,Algebra.smul_def]
  rfl

theorem eval_weighted_sum (z : Phase (n := I)) (p : Laurent K I) (μ : (I → ℤ) → K) :
    eval z (weighted μ p) =
      ∑ w ∈ p.coeff.support,algebraMap K ℂ (μ w*p.coeff w)*(wordPhase z w : ℂ) := by
  rw [eval_sum]
  calc
    _ = ∑ w ∈ p.coeff.support,algebraMap K ℂ ((weighted μ p).coeff w)*(wordPhase z w : ℂ) := by
      apply Finset.sum_subset (weighted_support_subset μ p)
      intro w _ hw
      rw [Finsupp.notMem_support_iff.mp hw,map_zero,zero_mul]
    _ = _ := by simp

private theorem circle_exp_sum (S : Finset I) (f : I → ℝ) :
    Circle.exp (∑ i∈S,f i)=∏ i∈S,Circle.exp (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,Circle.exp_add,ih]

theorem wordPhase_time (β : I → ℝ) (w : I → ℤ) (t : ℝ) :
    wordPhase (timePhase β t) w = Circle.exp (freq β w*t) := by
  unfold wordPhase timePhase freq
  simp_rw [← Circle.exp_intCast_mul,← circle_exp_sum,show ∀ i,(w i:ℝ)*(β i*t)=((w i:ℝ)*β i)*t by intro; ring,← sum_mul]

theorem freq_injective (β : I → ℝ) (hβ : LinearIndependent ℚ β) :
    Function.Injective (freq β) := by
  intro u v h
  have he : freq β (u-v)=0 := by rw [freq_sub,h,sub_self]
  have hsum : ∑ i,(u-v) i • β i=0 := by simpa [freq,zsmul_eq_mul] using he
  have hz : LinearIndependent ℤ β := hβ.restrict_scalars' ℤ
  have hzero := Fintype.linearIndependent_iff.mp hz _ hsum
  exact sub_eq_zero.mp (funext hzero)

theorem multiplier_injective (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ)) :
    Function.Injective μ := by
  intro u v h
  apply freq_injective β hβ
  apply Complex.ofReal_injective
  rw [← hμ u,← hμ v,h]

theorem hasDerivAt_eval_time (β : I → ℝ)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ))
    (p : Laurent K I) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>eval (timePhase β s) p)
      (Complex.I*eval (timePhase β t) (weighted μ p)) t := by
  have hterm (w : I → ℤ) : HasDerivAt
      (fun s : ℝ=>algebraMap K ℂ (p.coeff w)*(wordPhase (timePhase β s) w : ℂ))
      (algebraMap K ℂ (p.coeff w)*(wordPhase (timePhase β t) w : ℂ)*
        ((freq β w : ℂ)*Complex.I)) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (freq β w : ℂ)
    have hc := (h.mul_const Complex.I).cexp.const_mul (algebraMap K ℂ (p.coeff w))
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] at hc
    simp_rw [wordPhase_time,Circle.coe_exp,Complex.ofReal_mul]
    convert hc using 1 <;> ring
  have hsum := HasDerivAt.fun_sum (u:=p.coeff.support) (fun w _ => hterm w)
  simp_rw [eval_sum _ p]
  convert hsum using 1
  rw [eval_weighted_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [map_mul,hμ]
  ring

/-- Conditional arithmetic input: every Laurent polynomial (over K)
vanishing at a point is divisible by the selected non-monomial h.
This is the exact principal-kernel premise needed from Schanuel. -/
def KernelDivides (z : Phase (n := I)) (p : Laurent K I) : Prop :=
  ∀ q : Laurent K I,eval z q=0 → p ∣ q

theorem weighted_eval_ne_zero (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ))
    (z : Phase (n := I)) (p : Laurent K I)
    (hp : ∃ a ∈ p.coeff.support, ∃ b ∈ p.coeff.support,a≠b) (hker : KernelDivides z p) :
    eval z (weighted μ p) ≠ 0 := by
  intro hz
  have hnd := not_dvd_weighted (frequencyLinear β).toAddMonoidHom
    (freq_injective β hβ) μ (multiplier_injective β hβ μ hμ) p hp
  exact hnd (hker _ hz)

theorem actual_derivative_ne_zero_of_kernel (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ))
    (p : Laurent K I) (hp : ∃ a ∈ p.coeff.support, ∃ b ∈ p.coeff.support,a≠b)
    (t : ℝ) (hker : KernelDivides (timePhase β t) p) :
    ∃ d : ℂ,d≠0 ∧ HasDerivAt (fun s : ℝ=>eval (timePhase β s) p) d t :=
  ⟨_,mul_ne_zero Complex.I_ne_zero (weighted_eval_ne_zero β hβ μ hμ _ p hp hker),
    hasDerivAt_eval_time β μ hμ p t⟩

#print axioms freq_injective
#print axioms hasDerivAt_eval_time
#print axioms weighted_eval_ne_zero
#print axioms actual_derivative_ne_zero_of_kernel
end CyclePilotLaurentTime
