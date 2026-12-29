import CyclePilotLaurentTime
import CyclePilotHalfAngle
import CyclePilotDerivativeHit

/-! Composing the algebraic conditional principal-kernel theorem, half-angle
realification, and transverse real-root closure. The arithmetic assumptions
are exposed as the finite factor-cover premises. -/
noncomputable section
namespace CyclePilotLaurentHit
open Complex Set CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra CyclePilotCharacterWindow
  CyclePilotLaurentTime CyclePilotHalfAngle CyclePilotDerivativeHit CyclePilotTransverseHit
open scoped ComplexConjugate
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

theorem eval_continuous (p : Laurent K I) :
    Continuous (fun z : Phase (n := I) => eval z p) := by
  simp_rw [eval_sum]
  apply continuous_finsetSum
  intro w _
  apply continuous_const.mul
  have hw : Continuous (fun z : Phase (n := I) => wordPhase z w) := by
    unfold wordPhase
    exact continuous_finsetProd _ (fun i _=> (continuous_apply i).zpow _)
  exact continuous_subtype_val.comp hw

theorem hasDerivAt_wordPhase_time (β : I → ℝ) (w : I → ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>(wordPhase (timePhase β s) w : ℂ))
      ((wordPhase (timePhase β t) w : ℂ)*((freq β w : ℂ)*Complex.I)) t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (freq β w : ℂ)
  have hc := (h.mul_const Complex.I).cexp
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] at hc
  simp_rw [wordPhase_time,Circle.coe_exp,Complex.ofReal_mul]
  exact hc

/-- At an original complex simple zero, the star-realified half-angle
factor has a nonzero genuine real derivative. -/
theorem realified_actual_derivative (h : Phase (n := I) → ℂ)
    (k : I → ℤ) (a c : Circle) (hc : c ^ 2 = a)
    (hstar : ∀ z,conj (h z)=(a : ℂ)*(wordPhase z k : ℂ)*h z)
    (β : I → ℝ) (t : ℝ) (hz : h (timePhase β t)=0)
    (d : ℂ) (hd : d≠0) (hD : HasDerivAt (fun s : ℝ=>h (timePhase β s)) d t) :
    ∃ r : ℝ,r≠0 ∧ HasDerivAt
      (fun s : ℝ=>(realified h k c (timePhase (fun i=>β i/2) s)).re) r t := by
  let b := fun i=>β i/2
  let G := fun s : ℝ=>realified h k c (timePhase b s)
  let D := (c : ℂ)*(wordPhase (timePhase b t) k : ℂ)*d
  have hfac := (hasDerivAt_wordPhase_time b k t).const_mul (c : ℂ)
  have hprod := hfac.mul hD
  have hG : HasDerivAt G D t := by
    convert hprod using 1
    · funext s
      simp only [G,realified,b,square_time,Pi.mul_apply]
    · simp [D,hz]
  have hD0 : D≠0 := mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero c) (Circle.coe_ne_zero _)) hd
  have him (s : ℝ) : (G s).im=0 := by
    have he := congrArg Complex.im (realified_self_conj h k a c hc hstar (timePhase b s))
    rw [Complex.conj_im] at he
    change -(G s).im=(G s).im at he
    linarith
  have hIm : HasDerivAt (fun s : ℝ=>(G s).im) D.im t := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hG
  rw [show (fun s : ℝ=>(G s).im) = fun _=>0 by funext s; exact him s] at hIm
  have hDi : D.im=0 := hIm.unique (hasDerivAt_const t (0:ℝ))
  have hDr : D.re≠0 := by
    intro hr
    apply hD0
    apply Complex.ext <;> simp [hr,hDi]
  refine ⟨D.re,hDr,?_⟩
  simpa [G,b,Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG

/-- Directional derivative at a true time is the derivative of the local
phase flow at offset zero. -/
theorem flow_derivative (β : I → ℝ) (f : Phase (n := I) → ℝ) (t d : ℝ)
    (h : HasDerivAt (fun s : ℝ=>f (timePhase β s)) d t) :
    HasDerivAt (fun s : ℝ=>f (flow β (timePhase β t) s)) d 0 := by
  have ht : HasDerivAt (fun s : ℝ=>t+s) 1 0 := (hasDerivAt_id 0).const_add t
  have h' : HasDerivAt (fun s : ℝ=>f (timePhase β s)) d (t+0) := by simpa using h
  have hs := h'.comp (0:ℝ) ht
  simpa [Function.comp_def,flow_time] using hs

/-- Conditional exact hit closure, now with the actual derivative premise
deduced from Laurent nondivisibility and the principal-kernel cover.

The hcover and hstar hypotheses are the algebraic input to be derived
from Schanuel/height-one factorization. They are not Lean axioms. -/
theorem exact_laurent_hit_closure {J : Type}
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ))
    (p : J → Laurent K I) (k : J → I → ℤ) (a : J → Circle)
    (hp : ∀ j,∃ u ∈ (p j).coeff.support,∃ v ∈ (p j).coeff.support,u≠v)
    (hstar : ∀ j z,conj (eval z (p j)) = (a j : ℂ)*(wordPhase z (k j) : ℂ)*eval z (p j))
    (P : Phase (n := I) → Prop) (B : ℝ) (hB : 0≤B)
    (hfactor : ∀ j z,eval z (p j)=0 → P z)
    (hcover : ∀ t>B,P (timePhase β t) →
      ∃ j,eval (timePhase β t) (p j)=0 ∧ KernelDivides (timePhase β t) (p j)) :
    ∃ c : J → Circle,(∀ j,c j ^ 2=a j) ∧
      closure (actualHits (fun i=>β i/2) (fun y=>P (squarePhase y)) B) =
      closure (transverseRoots (fun i=>β i/2)
        (fun j y=>(realified (fun z=>eval z (p j)) (k j) (c j) y).re)) := by
  classical
  choose c hc using fun j=>exists_square_root (a j)
  let b := fun i=>β i/2
  let f := fun j y=>(realified (fun z=>eval z (p j)) (k j) (c j) y).re
  refine ⟨c,hc,?_⟩
  change closure (actualHits b (fun y=>P (squarePhase y)) B) = closure (transverseRoots b f)
  apply derivative_hit_closure b f _ B hB
  · intro j
    exact realified_continuous _ (eval_continuous (p j)) _ _
  · intro j y hy
    exact hfactor j _ ((realified_zero_iff _ _ _ _ (hc j) (hstar j) y).mp hy)
  · rintro _ ⟨t,⟨ht,htP⟩,rfl⟩
    have htP' : P (timePhase β t) := by simpa [b,square_time] using htP
    obtain ⟨j,hz,hker⟩ := hcover t ht htP'
    have hfzero : f j (timePhase b t)=0 :=
      (actual_realified_zero_iff _ _ _ _ (hc j) (hstar j) β t).mpr hz
    obtain ⟨d,hd,hD⟩ := actual_derivative_ne_zero_of_kernel β hβ μ hμ (p j) (hp j) t hker
    obtain ⟨r,hr,hreal⟩ := realified_actual_derivative _ _ _ _ (hc j) (hstar j) β t hz d hd hD
    exact ⟨timePhase_legal b t,j,r,hfzero,hr,flow_derivative b (f j) t r hreal⟩

#print axioms realified_actual_derivative
#print axioms flow_derivative
#print axioms exact_laurent_hit_closure
end CyclePilotLaurentHit
