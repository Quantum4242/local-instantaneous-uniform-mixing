import CyclePilotPhaseField
import CyclePilotThreeModeDegeneracy

/-! One nondegenerate discriminant factor already suffices for
irreducibility. This expands the previous two-factor squarefree test
to the full complementary region of the three-mode boundary. -/
noncomputable section
namespace CyclePilotThreeModeIrreducible
open Polynomial IntermediateField CyclePilotQuadraticRank CyclePilotReturnDiscriminant
variable {F : Type} [Field F] [CharZero F]

theorem product_nonsquare_of_one (f g : F[X]) (hs : Squarefree f)
    (hu : ¬ IsUnit f) (hc : IsRelPrime f g) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) (f*g)) := by
  rintro ⟨x,hx⟩
  have hd : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
    by simpa using (RatFunc.algebraMap_injective F).ne x.denom_ne_zero
  have he : (f*g)*x.denom^2=x.num^2 := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul,map_pow,map_pow]
    rw [← RatFunc.num_div_denom x] at hx
    field_simp [hd] at hx
    simpa [pow_two,mul_assoc] using hx
  have hnum : f ∣ x.num := (hs.dvd_pow_iff_dvd two_ne_zero).mp ⟨g*x.denom^2,by rw [← he]; ring⟩
  have hfd : f ∣ g*x.denom^2 :=
    hs.dvd_of_isSquare_mul ⟨x.num,by simpa [pow_two,mul_assoc] using he⟩
  have hden : f ∣ x.denom := (hs.dvd_pow_iff_dvd two_ne_zero).mp (hc.dvd_of_dvd_mul_left hfd)
  exact hu (x.isCoprime_num_denom.isRelPrime hnum hden)

theorem quad_product_nonsquare_one {a b₁ b₂ c : F}
    (ha : a≠0) (hc : c≠0) (hb : b₁≠b₂)
    (hd : 4*a*c-b₁^2≠0 ∨ 4*a*c-b₂^2≠0) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) (quad a b₁ c*quad a b₂ c)) := by
  have hu (b : F) : ¬ IsUnit (quad a b c) := by
    intro h
    have hdeg := natDegree_eq_zero_of_isUnit h
    rw [natDegree_quad ha] at hdeg
    omega
  rcases hd with h|h
  · exact product_nonsquare_of_one _ _ (quad_separable h).squarefree (hu _) (quad_relPrime hb hc)
  · rw [mul_comm]
    exact product_nonsquare_of_one _ _ (quad_separable h).squarefree (hu _) (quad_relPrime hb.symm hc)

theorem phase_discriminant_nonsquare_one (a A B r₁ r₂ : F)
    (ha : a≠0) (hA : A≠0) (hB : B≠0) (hr : r₁≠r₂)
    (hd : 4*(a*B)*(a*A)-(A*B+a^2-r₁)^2≠0 ∨
      4*(a*B)*(a*A)-(A*B+a^2-r₂)^2≠0) :
    ¬ IsSquare ((phaseProduct a A B-RatFunc.C r₁)*(phaseProduct a A B-RatFunc.C r₂)) := by
  intro hs
  have hn := quad_product_nonsquare_one (mul_ne_zero ha hB) (mul_ne_zero ha hA)
    (show A*B+a^2-r₁≠A*B+a^2-r₂ by intro he; apply hr; linear_combination -he) hd
  apply hn
  rw [map_mul,mapped_phase_quad,mapped_phase_quad]
  obtain ⟨s,hs⟩ := hs
  refine ⟨RatFunc.X*s,?_⟩
  calc
    _ = RatFunc.X*RatFunc.X*((phaseProduct a A B-RatFunc.C r₁)*
      (phaseProduct a A B-RatFunc.C r₂)) := by ring
    _ = _ := by rw [hs]; ring

theorem return_quadratic_one (a₁ a₂ A B b : F)
    (ha₁ : a₁≠0) (ha₂ : a₂≠0) (hA : A≠0) (hB : B≠0) (hb : b≠0)
    (hBy : RatFunc.C B+RatFunc.C a₂/RatFunc.X≠0)
    (hd : 4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁+b)^2)^2≠0 ∨
      4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁-b)^2)^2≠0) :
    Irreducible (quad
      (RatFunc.C a₁*(RatFunc.C B+RatFunc.C a₂/RatFunc.X))
      ((RatFunc.C a₁)^2+phaseProduct a₂ A B-(RatFunc.C b)^2)
      (RatFunc.C a₁*(RatFunc.C A+RatFunc.C a₂*RatFunc.X))) := by
  apply quad_irreducible_of_nonsquare
    (mul_ne_zero (by simpa using RatFunc.C_injective.ne ha₁) hBy)
  have hr : (a₁+b)^2≠(a₁-b)^2 := by
    intro he
    have h : 4*a₁*b=0 := by linear_combination he
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha₁) hb h
  have hn := phase_discriminant_nonsquare_one a₂ A B _ _ ha₂ hA hB hr hd
  convert hn using 1
  simp only [phaseProduct,map_pow,map_add,map_sub]
  ring

variable {L : Type} [Field L] [CharZero L] [Algebra F L]

theorem transported_return_one (a₁ a₂ A B b : F)
    (ha₁ : a₁≠0) (ha₂ : a₂≠0) (hA : A≠0) (hB : B≠0) (hb : b≠0)
    (hd : 4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁+b)^2)^2≠0 ∨
      4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁-b)^2)^2≠0)
    (y : L) (hy : Transcendental F y) :
    let E := F⟮y⟯
    let Y := AdjoinSimple.gen F y
    let A' := algebraMap F E A+algebraMap F E a₂*Y
    let B' := algebraMap F E B+algebraMap F E a₂/Y
    Irreducible (quad (algebraMap F E a₁*B')
      ((algebraMap F E a₁)^2+A'*B'-(algebraMap F E b)^2)
      (algebraMap F E a₁*A')) := by
  let e := RatFunc.algEquivOfTranscendental y hy
  have hBy : RatFunc.C B+RatFunc.C a₂/RatFunc.X≠0 := by
    intro he
    have hh : -RatFunc.C B=RatFunc.C a₂/RatFunc.X := by linear_combination -he
    have h' := (eq_div_iff RatFunc.X_ne_zero).mp hh
    have hpoly : algebraMap F[X] (RatFunc F) (C (-B)*X-C a₂) = algebraMap F[X] (RatFunc F) 0 := by
      rw [map_sub,map_mul,map_zero,RatFunc.algebraMap_C,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_neg,h',sub_self]
    have hp := (RatFunc.algebraMap_injective F) hpoly
    have hc := congrArg (fun p : F[X]=>p.coeff 1) hp
    simpa [hB] using hc
  have hQ := return_quadratic_one a₁ a₂ A B b ha₁ ha₂ hA hB hb hBy hd
  have hm := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mpr hQ
  have hC (u : F) : e (RatFunc.C u)=algebraMap F F⟮y⟯ u := by
    rw [← RatFunc.algebraMap_C,RatFunc.algEquivOfTranscendental_algebraMap]
    simp
  have hX : e RatFunc.X=AdjoinSimple.gen F y :=
    Subtype.ext (RatFunc.algEquivOfTranscendental_X y hy)
  change Irreducible ((Polynomial.mapEquiv e.toRingEquiv) _) at hm
  simpa [Polynomial.mapEquiv,quad,phaseProduct,hC,hX,map_add,map_sub,map_mul,map_div₀,map_pow] using hm

#print axioms product_nonsquare_of_one
#print axioms quad_product_nonsquare_one
#print axioms phase_discriminant_nonsquare_one
#print axioms return_quadratic_one
#print axioms transported_return_one
end CyclePilotThreeModeIrreducible
