import CyclePilotActualNoHit
import CyclePilotSchanuelRank

/-! Norm-square readout of the algebraic two-target obstruction. -/
noncomputable section
namespace CyclePilotActualNormNoHit
open Finset Complex CyclePilotPhaseCriterion CyclePilotSpectralInput
  CyclePilotReturnContradiction CyclePilotActualCommonRoot CyclePilotActualNoHit
  CyclePilotAffineProducts
open scoped ComplexConjugate

variable {J : Type} [Fintype J]

theorem backward_conj (z : Phase (n:=J)) (a : Option J→CA) :
    backward z (fun r=>conjCA (a r)) = conj (forward z a) := by
  unfold backward forward
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_mul,← Circle.coe_inv_eq_conj,Circle.coe_inv,div_eq_mul_inv]
  rfl

theorem no_hit_norm [Nonempty J] (x y : Circle) (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j : Option J => (extendedPhase y z j : ℂ)))
    (a₁ b : RA) (ha₁ : a₁≠0) (hb : b≠0)
    (a : Option (Option J) → RA) (ha : ∀ r,a r≠0)
    (d₁ : CA) (d : Option (Option J) → CA)
    (hsuma : realCA a₁+∑ r,realCA (a r)=1)
    (hsumd : d₁+∑ r,d r=0)
    (hret : ‖((a₁:ℝ):ℂ)*(x:ℂ)+forward (extendedPhase y z) (fun r=>realCA (a r))‖^2=(b:ℝ)^2)
    (hend : ‖(d₁:ℂ)*(x:ℂ)+forward (extendedPhase y z) d‖^2=(b:ℝ)^2) : False := by
  apply no_hit x y z hz a₁ b ha₁ hb a ha d₁ d hsuma hsumd
  · have h := backward_conj (extendedPhase y z) (fun r=>realCA (a r))
    simp_rw [realCA_conj] at h
    rw [h,div_eq_mul_inv,← Circle.coe_inv, Circle.coe_inv_eq_conj,← Complex.conj_ofReal (a₁:ℝ),← map_mul,← map_add,Complex.conj_ofReal,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,hret]
    exact Complex.ofReal_pow _ _
  · rw [backward_conj,div_eq_mul_inv,← Circle.coe_inv,Circle.coe_inv_eq_conj]
    change ((d₁:ℂ)*(x:ℂ)+forward (extendedPhase y z) d) *
      (conj (d₁:ℂ)*conj (x:ℂ)+conj (forward (extendedPhase y z) d))=_
    rw [← map_mul,← map_add,Complex.mul_conj,Complex.normSq_eq_norm_sq,hend]
    exact Complex.ofReal_pow _ _

#print axioms no_hit_norm
end CyclePilotActualNormNoHit
