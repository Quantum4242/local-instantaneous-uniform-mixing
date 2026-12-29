import CyclePilotThreeModeNonboundary

/-! Exact factor split for the exceptional weights and the antipodal
branch's endpoint criterion. No numerical time search is involved. -/
noncomputable section
namespace CyclePilotThreeModeBoundary
open Polynomial Complex CyclePilotSpectralInput CyclePilotQuadraticRank
open scoped ComplexConjugate

theorem return_split (a r x y : ℂ) (ha : a≠0) (hx : x≠0) (hy : y≠0)
    (h : (r+a*x+a*y)*(r+a/x+a/y)=r^2) :
    x+y=0 ∨ a*(x+y)+r*(1+x*y)=0 := by
  have he : a*(x+y)*(a*(x+y)+r*(1+x*y))=0 := by
    field_simp [hx,hy] at h
    linear_combination h
  by_cases hxy : x+y=0
  · exact Or.inl hxy
  · exact Or.inr ((mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hxy))

theorem antipodal_endpoint (x : Circle) (hx : Transcendental CA (x:ℂ))
    (u v : CA) (r : RA) :
    ‖(u:ℂ)+(v:ℂ)*(x:ℂ)‖^2=(r:ℝ)^2 ↔
      (u=0 ∧ ‖(v:ℂ)‖^2=(r:ℝ)^2) ∨
      (v=0 ∧ ‖(u:ℂ)‖^2=(r:ℝ)^2) := by
  constructor
  · intro h
    have hprod : ((u:ℂ)+(v:ℂ)*(x:ℂ))*((conjCA u:ℂ)+(conjCA v:ℂ)/(x:ℂ)) = ((r:ℝ):ℂ)^2 := by
      have hc : ((conjCA u:ℂ)+(conjCA v:ℂ)/(x:ℂ))=conj ((u:ℂ)+(v:ℂ)*(x:ℂ)) := by
        rw [map_add,map_mul,← Circle.coe_inv_eq_conj,Circle.coe_inv,div_eq_mul_inv]
        rfl
      rw [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h,Complex.ofReal_pow]
    have hpoly : aeval (x:ℂ) (quad (v*conjCA u) (u*conjCA u+v*conjCA v-(realCA r)^2) (u*conjCA v))=0 := by
      simp only [quad,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C]
      change (v:ℂ)*(conjCA u:ℂ)*(x:ℂ)^2+
        (((u:ℂ)*(conjCA u:ℂ)+(v:ℂ)*(conjCA v:ℂ)-((r:ℝ):ℂ)^2)*(x:ℂ)+(u:ℂ)*(conjCA v:ℂ))=0
      have h' := CyclePilotActualNoHit.quadratic_of_product (x:ℂ) (v:ℂ) (conjCA v:ℂ)
        (u:ℂ) (conjCA u:ℂ) (((r:ℝ):ℂ)^2) (Circle.coe_ne_zero x) (by convert hprod using 1 <;> ring)
      -- The helper's middle and constant coefficients use the same terms in a different order.
      linear_combination h'
    have hp := (transcendental_iff.mp hx) _ hpoly
    have hh := congrArg (fun p : CA[X]=>p.coeff 2) hp
    have hz : v=0 ∨ u=0 := by
      simp only [quad,coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_C_mul_X_pow] at hh
      norm_num at hh
      exact hh
    rcases hz with hv|hu
    · right
      exact ⟨hv,by simpa [hv] using h⟩
    · have hu' : u=0 := hu
      left
      refine ⟨hu',?_⟩
      simpa [hu',norm_mul,Circle.norm_coe] using h
  · rintro (⟨hu,hv⟩|⟨hv,hu⟩)
    · simpa [hu,norm_mul,Circle.norm_coe] using hv
    · simpa [hv] using hu

#print axioms return_split
#print axioms antipodal_endpoint
end CyclePilotThreeModeBoundary
