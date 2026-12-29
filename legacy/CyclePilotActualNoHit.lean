import CyclePilotActualCommonRoot

/-! The two probability equations cannot hold simultaneously for a
full-support return with three or more independent relative coordinates
after the fixed mode is removed and one phase is excepted. -/
noncomputable section
namespace CyclePilotActualNoHit
open Finset Complex IntermediateField Polynomial CyclePilotPhaseCriterion
  CyclePilotSpectralInput CyclePilotActualReturnQuad CyclePilotReturnContradiction
  CyclePilotIndependentLaurent CyclePilotQuadraticRank CyclePilotActualCommonRoot

theorem quadratic_of_product (x u v A B c : ℂ) (hx : x≠0)
    (h : (u*x+A)*(v/x+B)=c) :
    (u*B)*x^2+(u*v+A*B-c)*x+v*A=0 := by
  calc
    _ = x*((u*x+A)*(v/x+B)-c) := by field_simp [hx]; ring
    _ = 0 := by rw [h,sub_self,mul_zero]

variable {J : Type} [Fintype J] [Nonempty J]

theorem no_hit (x y : Circle) (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j : Option J => (extendedPhase y z j : ℂ)))
    (a₁ b : RA) (ha₁ : a₁≠0) (hb : b≠0)
    (a : Option (Option J) → RA) (ha : ∀ r,a r≠0)
    (d₁ : CA) (d : Option (Option J) → CA)
    (hsuma : realCA a₁+∑ r,realCA (a r)=1)
    (hsumd : d₁+∑ r,d r=0)
    (hret : (((a₁:ℝ):ℂ)*(x:ℂ)+forward (extendedPhase y z) (fun r=>realCA (a r))) *
      (((a₁:ℝ):ℂ)/(x:ℂ)+backward (extendedPhase y z) (fun r=>realCA (a r))) =
      ((b:ℝ):ℂ)^2)
    (hend : ((d₁:ℂ)*(x:ℂ)+forward (extendedPhase y z) d) *
      ((conjCA d₁:ℂ)/(x:ℂ)+backward (extendedPhase y z) (fun r=>conjCA (d r))) =
      ((b:ℝ):ℂ)^2) : False := by
  let E := (restField z)⟮(y:ℂ)⟯
  let v := extendedPhase y z
  let A := liftedForward y z (fun r=>realCA (a r))
  let B := liftedBackward y z (fun r=>realCA (a r))
  let C := liftedForward y z d
  let D := liftedBackward y z (fun r=>conjCA (d r))
  let u := algebraMap CA E (realCA a₁)
  let w := algebraMap CA E (realCA b)
  let p := algebraMap CA E d₁
  let q := algebraMap CA E (conjCA d₁)
  have hx : (x:ℂ)≠0 := Circle.coe_ne_zero x
  have hA : (A:ℂ)=forward v (fun r=>realCA (a r)) := coe_liftedForward _ _ _
  have hB : (B:ℂ)=backward v (fun r=>realCA (a r)) := coe_liftedBackward _ _ _
  have hC : (C:ℂ)=forward v d := coe_liftedForward _ _ _
  have hD : (D:ℂ)=backward v (fun r=>conjCA (d r)) := coe_liftedBackward _ _ _
  have hu : (u:ℂ)=((a₁:ℝ):ℂ) := rfl
  have hw : (w:ℂ)=((b:ℝ):ℂ) := rfl
  have hp : (p:ℂ)=(d₁:ℂ) := rfl
  have hq : (q:ℂ)=(conjCA d₁:ℂ) := rfl
  have hirr : Irreducible (quad (u*B) (u^2+A*B-w^2) (u*A)) :=
    return_quad_lifted y z hz a₁ b ha₁ hb a ha
  have hB0 : B≠0 := by
    intro he
    have ht := independent_forward_backward v hz a ha
    apply ht
    rw [← hA,← hB,he]
    simp only [ZeroMemClass.coe_zero,mul_zero]
    exact isAlgebraic_zero
  have hu0 : u≠0 := by
    intro h
    have he : ((a₁:ℝ):ℂ)=0 := by rw [← hu,h]; rfl
    exact ha₁ (Subtype.ext (Complex.ofReal_injective he))
  have hretQ : aeval (x:ℂ) (quad (u*B) (u^2+A*B-w^2) (u*A))=0 := by
    simp only [quad,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X]
    change ((u:ℂ)*(B:ℂ))*(x:ℂ)^2 + (((u:ℂ)^2+(A:ℂ)*(B:ℂ)-(w:ℂ)^2)*(x:ℂ)+(u:ℂ)*(A:ℂ))=0
    rw [hu,hA,hB,hw]
    have h := quadratic_of_product (x:ℂ) ((a₁:ℝ):ℂ) ((a₁:ℝ):ℂ)
      (forward v (fun r=>realCA (a r))) (backward v (fun r=>realCA (a r))) (((b:ℝ):ℂ)^2) hx hret
    linear_combination h
  have hendQ : aeval (x:ℂ) (quad (p*D) (p*q+C*D-w^2) (q*C))=0 := by
    simp only [quad,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X]
    change ((p:ℂ)*(D:ℂ))*(x:ℂ)^2 + (((p:ℂ)*(q:ℂ)+(C:ℂ)*(D:ℂ)-(w:ℂ)^2)*(x:ℂ)+(q:ℂ)*(C:ℂ))=0
    rw [hp,hq,hC,hD,hw]
    have h := quadratic_of_product (x:ℂ) (d₁:ℂ) (conjCA d₁:ℂ)
      (forward v d) (backward v (fun r=>conjCA (d r))) (((b:ℝ):ℂ)^2) hx hend
    linear_combination h
  obtain ⟨k,hk1,hk2,hk3⟩ := common_quadratic_root (u*B) (u^2+A*B-w^2) (u*A)
    (p*D) (p*q+C*D-w^2) (q*C) (mul_ne_zero hu0 hB0) hirr (x:ℂ) hretQ hendQ
  have hm : 2 ≤ Fintype.card (Option J) := by
    rw [Fintype.card_option]
    have := Fintype.card_pos (α:=J)
    omega
  apply no_proportionality v hz hm a₁ (b^2) ha₁ (pow_ne_zero _ hb) a ha d₁ d hsuma hsumd (k:ℂ)
  · have h := congrArg (algebraMap E ℂ) hk1
    simp only [map_mul] at h
    change (p:ℂ)*(D:ℂ)=(u:ℂ)*(B:ℂ)*(k:ℂ) at h
    rwa [hp,hD,hu,hB] at h
  · have h := congrArg (algebraMap E ℂ) hk3
    simp only [map_mul] at h
    change (q:ℂ)*(C:ℂ)=(u:ℂ)*(A:ℂ)*(k:ℂ) at h
    rwa [hq,hC,hu,hA] at h
  · have h := congrArg (algebraMap E ℂ) hk2
    simp only [map_mul,map_add,map_sub,map_pow] at h
    change (p:ℂ)*(q:ℂ)+(C:ℂ)*(D:ℂ)-(w:ℂ)^2 =
      ((u:ℂ)^2+(A:ℂ)*(B:ℂ)-(w:ℂ)^2)*(k:ℂ) at h
    rw [hp,hq,hC,hD,hw,hu,hA,hB] at h
    have he : (((b^2:RA):ℝ):ℂ) = ((b:ℝ):ℂ)^2 := by
      change (((b:ℝ)^2:ℝ):ℂ) = _
      exact Complex.ofReal_pow _ _
    rw [he]
    exact h

#print axioms no_hit
end CyclePilotActualNoHit
