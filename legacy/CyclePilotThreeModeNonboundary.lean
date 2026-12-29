import CyclePilotThreeModeNoScalar
import CyclePilotActualNoHit

/-! Exclude all nonexceptional three-mode return weights, by a common
irreducible quadratic root followed by the constant multiplier test. -/
noncomputable section
namespace CyclePilotThreeModeNonboundary
open Polynomial Complex IntermediateField CyclePilotSpectralInput CyclePilotThreeModeCoefficients
  CyclePilotQuadraticRank CyclePilotThreeModeIrreducible CyclePilotLinearMultiplier
  CyclePilotThreeModeNoScalar CyclePilotActualNoHit CyclePilotIndependentLaurent
open scoped ComplexConjugate

theorem no_hit (x y : Circle) (hy : Transcendental CA (y:ℂ))
    (a b c r : RA) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) (hc : 0<(c:ℝ))
    (hr : 0<(r:ℝ)) (hr1 : (r:ℝ)<1)
    (hsum : realCA a+realCA b+realCA c=1)
    (hboundary : ¬ ((b=a ∧ r=c) ∨ (b=c ∧ r=a) ∨ (a=c ∧ b=r)))
    (d₀ d₁ d₂ : CA) (hsumd : d₀+d₁+d₂=0)
    (hret : (((a:ℝ):ℂ)+((b:ℝ):ℂ)*(x:ℂ)+((c:ℝ):ℂ)*(y:ℂ))*
      (((a:ℝ):ℂ)+((b:ℝ):ℂ)/(x:ℂ)+((c:ℝ):ℂ)/(y:ℂ))= ((r:ℝ):ℂ)^2)
    (hend : ((d₀:ℂ)+(d₁:ℂ)*(x:ℂ)+(d₂:ℂ)*(y:ℂ))*
      ((conjCA d₀:ℂ)+(conjCA d₁:ℂ)/(x:ℂ)+(conjCA d₂:ℂ)/(y:ℂ))= ((r:ℝ):ℂ)^2) :
    False := by
  let A := realCA a
  let B := realCA b
  let C₀ := realCA c
  let R := realCA r
  have ha0 : A≠0 := by intro h; have hh : ((a:ℝ):ℂ)=0 := congrArg Subtype.val h; exact ha.ne' (Complex.ofReal_injective hh)
  have hb0 : B≠0 := by intro h; have hh : ((b:ℝ):ℂ)=0 := congrArg Subtype.val h; exact hb.ne' (Complex.ofReal_injective hh)
  have hc0 : C₀≠0 := by intro h; have hh : ((c:ℝ):ℂ)=0 := congrArg Subtype.val h; exact hc.ne' (Complex.ofReal_injective hh)
  have hr0 : R≠0 := by intro h; have hh : ((r:ℝ):ℂ)=0 := congrArg Subtype.val h; exact hr.ne' (Complex.ofReal_injective hh)
  have hd : 4*(C₀*A)*(C₀*A)-(A*A+C₀^2-(B+R)^2)^2≠0 ∨
      4*(C₀*A)*(C₀*A)-(A*A+C₀^2-(B-R)^2)^2≠0 := by
    by_contra h
    push_neg at h
    have h₁ := congrArg Subtype.val h.1
    have h₂ := congrArg Subtype.val h.2
    change (4:ℂ)*(((c:ℝ):ℂ)*((a:ℝ):ℂ))*(((c:ℝ):ℂ)*((a:ℝ):ℂ))-
      (((a:ℝ):ℂ)*((a:ℝ):ℂ)+((c:ℝ):ℂ)^2-(((b:ℝ):ℂ)+((r:ℝ):ℂ))^2)^2=0 at h₁
    change (4:ℂ)*(((c:ℝ):ℂ)*((a:ℝ):ℂ))*(((c:ℝ):ℂ)*((a:ℝ):ℂ))-
      (((a:ℝ):ℂ)*((a:ℝ):ℂ)+((c:ℝ):ℂ)^2-(((b:ℝ):ℂ)-((r:ℝ):ℂ))^2)^2=0 at h₂
    have h₁' : 4*((c:ℝ)*(a:ℝ))*((c:ℝ)*(a:ℝ))-((a:ℝ)*(a:ℝ)+(c:ℝ)^2-((b:ℝ)+(r:ℝ))^2)^2=0 := by exact_mod_cast h₁
    have h₂' : 4*((c:ℝ)*(a:ℝ))*((c:ℝ)*(a:ℝ))-((a:ℝ)*(a:ℝ)+(c:ℝ)^2-((b:ℝ)-(r:ℝ))^2)^2=0 := by exact_mod_cast h₂
    have h₁'' : 4*((a:ℝ)*(c:ℝ))^2-((a:ℝ)^2+(c:ℝ)^2-((b:ℝ)+(r:ℝ))^2)^2=0 := by linear_combination h₁'
    have h₂'' : 4*((a:ℝ)*(c:ℝ))^2-((a:ℝ)^2+(c:ℝ)^2-((b:ℝ)-(r:ℝ))^2)^2=0 := by linear_combination h₂'
    rcases CyclePilotThreeModeDegeneracy.both_degenerate _ _ _ _ ha hb hc hr h₁'' h₂'' with h|h
    · exact hboundary (Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    · exact hboundary (Or.inr (Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩))
  let E := CA⟮(y:ℂ)⟯
  let Y := AdjoinSimple.gen CA (y:ℂ)
  let m := algebraMap CA E
  let U := m A+m C₀*Y
  let V := m A+m C₀/Y
  let S := m d₀+m d₂*Y
  let T := m (conjCA d₀)+m (conjCA d₂)/Y
  have hI : Irreducible (quad (m B*V) ((m B)^2+U*V-(m R)^2) (m B*U)) :=
    transported_return_one B C₀ A A R hb0 hc0 ha0 ha0 hr0 hd (y:ℂ) hy
  have hym : (y:ℂ)≠0 := Circle.coe_ne_zero y
  have hx : (x:ℂ)≠0 := Circle.coe_ne_zero x
  have hV : V≠0 := by
    intro h
    have hv : ((a:ℝ):ℂ)+((c:ℝ):ℂ)/(y:ℂ)=0 := congrArg Subtype.val h
    have hv' : ((a:ℝ):ℂ)*(y:ℂ)+((c:ℝ):ℂ)=0 := by
      field_simp [hym] at hv
      linear_combination hv
    have hp : aeval (y:ℂ) (Polynomial.C A*X+Polynomial.C C₀)=0 := by
      simp only [map_add,map_mul,aeval_X,aeval_C]
      exact hv'
    have he := (transcendental_iff.mp hy) _ hp
    have hh := congrArg (fun p : CA[X]=>p.coeff 1) he
    simpa [ha0] using hh
  have hmB : m B≠0 := m.injective.ne hb0
  have hpx : aeval (x:ℂ) (quad (m B*V) ((m B)^2+U*V-(m R)^2) (m B*U))=0 := by
    simp only [quad,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X]
    change (((b:ℝ):ℂ)*(((a:ℝ):ℂ)+((c:ℝ):ℂ)/(y:ℂ)))*(x:ℂ)^2+
      ((((b:ℝ):ℂ)^2+(((a:ℝ):ℂ)+((c:ℝ):ℂ)*(y:ℂ))*(((a:ℝ):ℂ)+((c:ℝ):ℂ)/(y:ℂ))-((r:ℝ):ℂ)^2)*(x:ℂ)+
      ((b:ℝ):ℂ)*(((a:ℝ):ℂ)+((c:ℝ):ℂ)*(y:ℂ)))=0
    have h := quadratic_of_product (x:ℂ) ((b:ℝ):ℂ) ((b:ℝ):ℂ)
      (((a:ℝ):ℂ)+((c:ℝ):ℂ)*(y:ℂ)) (((a:ℝ):ℂ)+((c:ℝ):ℂ)/(y:ℂ)) (((r:ℝ):ℂ)^2) hx (by convert hret using 1 <;> ring)
    linear_combination h
  have hqx : aeval (x:ℂ) (quad (m d₁*T) (m d₁*m (conjCA d₁)+S*T-(m R)^2) (m (conjCA d₁)*S))=0 := by
    simp only [quad,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X]
    change ((d₁:ℂ)*((conjCA d₀:ℂ)+(conjCA d₂:ℂ)/(y:ℂ)))*(x:ℂ)^2+
       (((d₁:ℂ)*(conjCA d₁:ℂ)+((d₀:ℂ)+(d₂:ℂ)*(y:ℂ))*((conjCA d₀:ℂ)+(conjCA d₂:ℂ)/(y:ℂ))-((r:ℝ):ℂ)^2)*(x:ℂ)+
       (conjCA d₁:ℂ)*((d₀:ℂ)+(d₂:ℂ)*(y:ℂ)))=0
    have h := quadratic_of_product (x:ℂ) (d₁:ℂ) (conjCA d₁:ℂ)
      ((d₀:ℂ)+(d₂:ℂ)*(y:ℂ)) ((conjCA d₀:ℂ)+(conjCA d₂:ℂ)/(y:ℂ)) (((r:ℝ):ℂ)^2) hx (by convert hend using 1 <;> ring)
    linear_combination h
  obtain ⟨k,hL,hM,hC⟩ := common_quadratic_root (m B*V) ((m B)^2+U*V-(m R)^2) (m B*U)
    (m d₁*T) (m d₁*m (conjCA d₁)+S*T-(m R)^2) (m (conjCA d₁)*S)
    (mul_ne_zero hmB hV) hI (x:ℂ) hpx hqx
  have hac : A+C₀≠0 := by
    intro h
    have h' : ((a:ℝ):ℂ)+((c:ℝ):ℂ)=0 := congrArg Subtype.val h
    have hh : (a:ℝ)+(c:ℝ)=0 := by exact_mod_cast h'
    linarith
  have hbr : B+R≠0 := by
    intro h
    have h' : ((b:ℝ):ℂ)+((r:ℝ):ℂ)=0 := congrArg Subtype.val h
    have hh : (b:ℝ)+(r:ℝ)=0 := by exact_mod_cast h'
    linarith
  have hneq : A≠C₀ ∨ B≠R := by
    by_contra h
    push_neg at h
    apply hboundary
    exact Or.inr (Or.inr ⟨CyclePilotAlgebraicProjectors.realCA_injective h.1,CyclePilotAlgebraicProjectors.realCA_injective h.2⟩)
  have hsep := root_separated A B C₀ R ha0 hb0 hc0 hac hbr hneq
  have hL' : aeval (y:ℂ) (leading d₀ d₁ d₂ (conjCA d₀) (conjCA d₂)) =
      aeval (y:ℂ) (leading A B C₀ A C₀)*(k:ℂ) := by
    have h := congrArg Subtype.val hL
    change (d₁:ℂ)*((conjCA d₀:ℂ)+(conjCA d₂:ℂ)/(y:ℂ)) =
      (B:ℂ)*((A:ℂ)+(C₀:ℂ)/(y:ℂ))*(k:ℂ) at h
    simp only [leading,map_add,map_mul,aeval_X,aeval_C]
    change ((d₁:ℂ)*(conjCA d₀:ℂ))*(y:ℂ)+(d₁:ℂ)*(conjCA d₂:ℂ)=
      ((B:ℂ)*(A:ℂ)*(y:ℂ)+(B:ℂ)*(C₀:ℂ))*(k:ℂ)
    field_simp [hym] at h
    linear_combination h
  have hM' : aeval (y:ℂ) (middle d₀ d₁ d₂ (conjCA d₀) (conjCA d₁) (conjCA d₂) (R^2)) =
      aeval (y:ℂ) (middle A B C₀ A B C₀ (R^2))*(k:ℂ) := by
    have h := congrArg Subtype.val hM
    change (d₁:ℂ)*(conjCA d₁:ℂ)+((d₀:ℂ)+(d₂:ℂ)*(y:ℂ))*((conjCA d₀:ℂ)+(conjCA d₂:ℂ)/(y:ℂ))-(R:ℂ)^2 =
      ((B:ℂ)^2+((A:ℂ)+(C₀:ℂ)*(y:ℂ))*((A:ℂ)+(C₀:ℂ)/(y:ℂ))-(R:ℂ)^2)*(k:ℂ) at h
    simp only [middle,quad,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C]
    field_simp [hym] at h
    -- Reduce all coefficient embeddings to the same notation.
    change (d₂:ℂ)*(conjCA d₀:ℂ)*(y:ℂ)^2+
      (((d₀:ℂ)*(conjCA d₀:ℂ)+(d₁:ℂ)*(conjCA d₁:ℂ)+(d₂:ℂ)*(conjCA d₂:ℂ)-(R:ℂ)^2)*(y:ℂ)+(d₀:ℂ)*(conjCA d₂:ℂ)) =
      ((C₀:ℂ)*(A:ℂ)*(y:ℂ)^2+(((A:ℂ)*(A:ℂ)+(B:ℂ)*(B:ℂ)+(C₀:ℂ)*(C₀:ℂ)-(R:ℂ)^2)*(y:ℂ)+(A:ℂ)*(C₀:ℂ)))*(k:ℂ)
    linear_combination h
  have hC' : aeval (y:ℂ) (constant d₀ d₂ (conjCA d₁)) =
      aeval (y:ℂ) (constant A C₀ B)*(k:ℂ) := by
    have h := congrArg Subtype.val hC
    change (conjCA d₁:ℂ)*((d₀:ℂ)+(d₂:ℂ)*(y:ℂ))=
      (B:ℂ)*((A:ℂ)+(C₀:ℂ)*(y:ℂ))*(k:ℂ) at h
    simp only [constant,map_add,map_mul,map_pow,aeval_X,aeval_C]
    change (conjCA d₁:ℂ)*(d₂:ℂ)*(y:ℂ)^2+(conjCA d₁:ℂ)*(d₀:ℂ)*(y:ℂ)=
      ((B:ℂ)*(C₀:ℂ)*(y:ℂ)^2+(B:ℂ)*(A:ℂ)*(y:ℂ))*(k:ℂ)
    linear_combination (y:ℂ)*h
  obtain ⟨s,hsL,hsM,hsC⟩ := constant_multiplier (y:ℂ) hy (B*A) (B*C₀)
    (d₁*conjCA d₀) (d₁*conjCA d₂) (mul_ne_zero hb0 ha0)
    (middle A B C₀ A B C₀ (R^2)) (constant A C₀ B)
    (middle d₀ d₁ d₂ (conjCA d₀) (conjCA d₁) (conjCA d₂) (R^2))
    (constant d₀ d₂ (conjCA d₁)) hsep (k:ℂ) hL' hM' hC'
  exact no_scalar a b c r ha hb hc hr hr1 hsum d₀ d₁ d₂ s hsumd hsL hsM hsC

#print axioms no_hit
end CyclePilotThreeModeNonboundary
