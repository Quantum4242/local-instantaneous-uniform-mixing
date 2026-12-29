import CyclePilotCoherenceRatio
import CyclePilotPhaseProduct

/-! Final algebraic coefficient contradiction for two simultaneous
quadratic probability targets. The proportionality factor may initially
lie in an arbitrary extension; the independent-phase argument forces it
to be algebraic and then zero, a contradiction. -/
noncomputable section
namespace CyclePilotReturnContradiction
open Finset Complex AddMonoidAlgebra CyclePilotAffineProducts CyclePilotCoherenceRatio
  CyclePilotPhaseProduct CyclePilotSpectralInput CyclePilotLaurentTime
  CyclePilotIndependentLaurent CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
open scoped ComplexConjugate
variable {J : Type} [Fintype J]

def forward (z : Phase (n:=J)) (a : Option J → CA) : ℂ :=
  ∑ r, (a r : ℂ)*(modePhase z r : ℂ)

def backward (z : Phase (n:=J)) (a : Option J → CA) : ℂ :=
  ∑ r, (a r : ℂ)/(modePhase z r : ℂ)

theorem eval_pair_forms (z : Phase (n:=J)) (a b : Option J → CA) :
    eval z (pairPoly a b) = forward z a * backward z b := eval_pair z a b

theorem forward_scale (z : Phase (n:=J)) (k : CA) (a : Option J → CA) :
    forward z (fun r=>k*a r)=(k:ℂ)*forward z a := by
  simp only [forward,mul_sum]
  apply sum_congr rfl
  intro r _
  change (k:ℂ)*(a r:ℂ)*(modePhase z r:ℂ) = _
  ring

theorem backward_scale (z : Phase (n:=J)) (k : CA) (a : Option J → CA) :
    backward z (fun r=>k*a r)=(k:ℂ)*backward z a := by
  simp only [backward,mul_sum]
  apply sum_congr rfl
  intro r _
  change ((k:ℂ)*(a r:ℂ))/(modePhase z r:ℂ) = _
  ring

theorem realCA_conj (a : RA) : conjCA (realCA a)=realCA a :=
  Subtype.ext (Complex.conj_ofReal (a:ℝ))

theorem forward_real_nonzero (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j=>(z j:ℂ))) (a : Option J→RA)
    (h₀ : a none ≠ 0) :
    forward z (fun r=>realCA (a r)) ≠ 0 := by
  have hnr : realCA (a none) ≠ 0 :=
    fun h=>h₀ (CyclePilotAlgebraicProjectors.realCA_injective
      (h.trans (show (0:CA)=realCA 0 from rfl)))
  have h := affine_eval_nonzero (fun j=>(z j:ℂ)) hz (realCA (a none)) hnr
    (fun j=>realCA (a (some j)))
  unfold forward
  rw [Fintype.sum_option]
  simpa [modePhase] using h

theorem independent_forward_backward (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j=>(z j:ℂ))) [Nonempty J]
    (a : Option J→RA) (ha : ∀ r,a r≠0) :
    Transcendental CA (forward z (fun r=>realCA (a r))*
      backward z (fun r=>realCA (a r))) := by
  have h := independent_product_transcendental z hz (a none) (ha none)
    (fun j=>a (some j)) (fun j=>ha (some j))
  unfold forward backward
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [modePhase,Option.elim,Circle.coe_one,mul_one,div_one]
  exact h

/-- In the independently varying other modes, no shared scalar can
relate the three coefficients of the return and endpoint quadratics. -/
theorem no_proportionality (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j=>(z j:ℂ))) [Nonempty J]
    (hm : 2 ≤ Fintype.card J)
    (a₁ c : RA) (ha₁ : a₁≠0) (hc : c≠0)
    (a : Option J→RA) (ha : ∀ r,a r≠0)
    (d₁ : CA) (d : Option J→CA)
    (hsuma : realCA a₁+∑ r,realCA (a r)=1)
    (hsumd : d₁+∑ r,d r=0)
    (k : ℂ)
    (hlead : (d₁:ℂ)*backward z (fun r=>conjCA (d r)) =
      ((a₁:ℝ):ℂ)*backward z (fun r=>realCA (a r))*k)
    (hconst : (conjCA d₁:ℂ)*forward z d =
      ((a₁:ℝ):ℂ)*forward z (fun r=>realCA (a r))*k)
    (hmid : (d₁:ℂ)*(conjCA d₁:ℂ)+forward z d*backward z (fun r=>conjCA (d r))-((c:ℝ):ℂ)=
      (((a₁:ℝ):ℂ)^2+forward z (fun r=>realCA (a r))*backward z (fun r=>realCA (a r))-((c:ℝ):ℂ))*k) :
    False := by
  let ar : Option J→CA := fun r=>realCA (a r)
  let A := forward z ar
  let B := backward z ar
  let C := forward z d
  let D := backward z (fun r=>conjCA (d r))
  let aa := realCA a₁
  let cc := realCA c
  have hA : A≠0 := forward_real_nonzero z hz a (ha none)
  have nr (r : RA) (hr : r≠0) : realCA r ≠ 0 :=
    fun e=>hr (CyclePilotAlgebraicProjectors.realCA_injective (e.trans (show (0:CA)=realCA 0 from rfl)))
  have haC : (aa:ℂ)≠0 := by exact_mod_cast nr a₁ ha₁
  have hcC : (cc:ℂ)≠0 := by exact_mod_cast nr c hc
  change (d₁:ℂ)*D=(aa:ℂ)*B*k at hlead
  change (conjCA d₁:ℂ)*C=(aa:ℂ)*A*k at hconst
  change (d₁:ℂ)*(conjCA d₁:ℂ)+C*D-(cc:ℂ)=
    ((aa:ℂ)^2+A*B-(cc:ℂ))*k at hmid
  by_cases hd : d₁=0
  · have hk : k=0 := by
      have hzero : (aa:ℂ)*A*k=0 := by rw [← hconst,hd]; simp
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero haC hA)
    have hCD : C*D=(cc:ℂ) := by
      rw [hd,hk] at hmid
      simpa [sub_eq_zero] using hmid
    have he : eval z (pairPoly d (fun r=>conjCA (d r))) =
        eval z (single (0 : J→ℤ) cc) := by
      rw [eval_pair_forms,eval_single]
      simpa [C,D,wordPhase] using hCD
    have hp := eval_injective_of_independent z hz he
    let z₀ : Phase (n:=J) := fun _=>1
    have hh := congrArg (eval z₀) hp
    have hsum : ∑ r,d r=0 := by simpa [hd] using hsumd
    have hF : forward z₀ d=0 := by
      simp only [forward,modePhase,z₀]
      have h₁ (r : Option J) : Option.elim r (1:Circle) (fun _ : J=>1)=1 := by cases r <;> rfl
      simp only [h₁,Circle.coe_one,mul_one]
      exact (map_sum (algebraMap CA ℂ) d univ).symm.trans (by rw [hsum,map_zero])
    rw [eval_pair_forms,hF,zero_mul,eval_single] at hh
    exact hcC (by simpa [wordPhase] using hh.symm)
  · have hcross : A*((d₁:ℂ)*D) = ((conjCA d₁:ℂ)*C)*B := by
      rw [hlead,hconst]
      ring
    have hcross' : eval z (pairPoly ar (fun s=>d₁*conjCA (d s))) =
        eval z (pairPoly (fun r=>conjCA d₁*d r) ar) := by
      rw [eval_pair_forms,eval_pair_forms,backward_scale,forward_scale]
      exact hcross
    obtain ⟨T,hT⟩ := constant_ratio_from_cross z hz ar d d₁ hm
      (fun r=>nr _ (ha r)) hd hcross'
    have hC : C=(T:ℂ)*A := by
      change forward z d=(T:ℂ)*forward z ar
      rw [show d=(fun r=>T*ar r) by funext r; exact hT r]
      exact forward_scale z T ar
    have hD : D=(conjCA T:ℂ)*B := by
      have he : (fun r=>conjCA (d r))=(fun r=>conjCA T*ar r) := by
        funext r
        rw [hT,map_mul]
        change conjCA T*conjCA (realCA (a r))=_
        rw [realCA_conj]
      rw [show D=backward z (fun r=>conjCA (d r)) from rfl,he]
      exact backward_scale z (conjCA T) ar
    let kk : CA := conjCA d₁*T/aa
    have hk : (kk:ℂ)=k := by
      apply (mul_left_cancel₀ (mul_ne_zero haC hA))
      rw [← hconst,hC]
      change (aa:ℂ)*A*((conjCA d₁:ℂ)*(T:ℂ)/(aa:ℂ))=_
      field_simp [haC]
      <;> ring
    let v : CA := T*conjCA T-kk
    let u : CA := (aa^2-cc)*kk-d₁*conjCA d₁+cc
    have hvu : (v:ℂ)*(A*B)=(u:ℂ) := by
      rw [hC,hD,← hk] at hmid
      change ((T:ℂ)*(conjCA T:ℂ)-(kk:ℂ))*(A*B)=
        (((aa:ℂ)^2-(cc:ℂ))*(kk:ℂ)-(d₁:ℂ)*(conjCA d₁:ℂ)+(cc:ℂ))
      linear_combination hmid
    have ht := independent_forward_backward z hz a ha
    have hv : v=0 := by
      by_contra hv
      have hvC : (v:ℂ)≠0 := by exact_mod_cast hv
      have he : A*B=((u/v:CA):ℂ) := by
        change A*B=(u:ℂ)/(v:ℂ)
        apply (eq_div_iff hvC).2
        rw [mul_comm]
        exact hvu
      apply ht
      rw [show forward z (fun r=>realCA (a r))*backward z (fun r=>realCA (a r))=A*B from rfl,he]
      exact isAlgebraic_algebraMap (u/v)
    have hkk : T*conjCA T=kk := sub_eq_zero.mp hv
    have hsum : d₁+T*(1-aa)=0 := by
      have he : ∑ r,d r=T*∑ r,ar r := by simp_rw [hT,mul_sum]
      rw [he,show ∑ r,ar r=1-aa by linear_combination hsuma] at hsumd
      exact hsumd
    have hd₁ : d₁= -T*(1-aa) := by linear_combination hsum
    have hT0 : T≠0 := by intro h; apply hd; rw [hd₁,h,neg_zero,zero_mul]
    have hka : aa*kk=conjCA d₁*T := by
      dsimp [kk]
      have haa : aa≠0 := nr a₁ ha₁
      field_simp [haa]
      <;> ring
    rw [hd₁,map_mul,map_neg,map_sub,map_one,realCA_conj] at hka
    have hfinal : kk=0 := by
      rw [← hkk] at hka ⊢
      change aa*(T*conjCA T)= -conjCA T*(1-aa)*T at hka
      linear_combination hka
    exact mul_ne_zero hT0 (by simpa using conjCA.injective.ne hT0) (hkk.trans hfinal)

#print axioms no_proportionality
end CyclePilotReturnContradiction
