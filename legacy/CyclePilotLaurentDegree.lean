import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Analysis.RCLike.Basic

/-! Directional Laurent coefficient multipliers. The two extreme degrees
for an injective real weight control the support of any quotient.
This is an elementary group-algebra version of the Newton-polytope argument,
using exact finite convolution and extremal support terms. -/
noncomputable section
namespace CyclePilotLaurentDegree
open Finset AddMonoidAlgebra
variable {A K : Type*} [AddCommGroup A] [Field K]

def weighted (μ : A → K) (p : AddMonoidAlgebra K A) : AddMonoidAlgebra K A :=
  ofCoeff (Finsupp.onFinset p.coeff.support (fun a => μ a * p.coeff a) (by
     intro a ha
     apply Finsupp.mem_support_iff.mpr
     exact fun hz => ha (by rw [hz,mul_zero])))

@[simp] theorem coeff_weighted (μ : A → K) (p : AddMonoidAlgebra K A) (a : A) :
    (weighted μ p).coeff a = μ a*p.coeff a := rfl

theorem weighted_support_subset (μ : A → K) (p : AddMonoidAlgebra K A) :
    (weighted μ p).coeff.support ⊆ p.coeff.support := by
  intro a ha
  rw [Finsupp.mem_support_iff,coeff_weighted] at ha
  exact Finsupp.mem_support_iff.mpr (fun hz=>ha (by rw [hz,mul_zero]))

/-- If the product's support stays in that of its first factor, the
second factor has no strictly positive degree in the given weight. -/
theorem support_weight_nonpos (ω : A →+ ℝ) (hω : Function.Injective ω)
    (p q : AddMonoidAlgebra K A) (hp : p ≠ 0) (hq : q ≠ 0)
    (hsub : (p*q).coeff.support ⊆ p.coeff.support) :
    ∀ a ∈ q.coeff.support, ω a ≤ 0 := by
  classical
  have hp' : p.coeff.support.Nonempty := by simpa using hp
  have hq' : q.coeff.support.Nonempty := by simpa using hq
  obtain ⟨u,hu,humax⟩ := Finset.exists_max_image p.coeff.support ω hp'
  obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image q.coeff.support ω hq'
  have hc : (p*q).coeff (u+v)=p.coeff u*q.coeff v := by
    simp_rw [coeff_mul,Finsupp.sum]
    rw [Finset.sum_eq_single_of_mem u hu]
    · rw [Finset.sum_eq_single_of_mem v hv]
      · simp
      · intro b hb hne
        apply ite_eq_right
        intro he
        have hh := congrArg ω he
        simp only [map_add] at hh
        have hlt : ω b < ω v := lt_of_le_of_ne (hvmax b hb) (hω.ne hne)
        linarith
    · intro a ha hne
      apply Finset.sum_eq_zero
      intro b hb
      apply ite_eq_right
      intro he
      have hh := congrArg ω he
      simp only [map_add] at hh
      have hlt : ω a < ω u := lt_of_le_of_ne (humax a ha) (hω.ne hne)
      linarith [hvmax b hb]
  have huv : u+v ∈ (p*q).coeff.support :=
    Finsupp.mem_support_iff.mpr (by rw [hc]; exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hv))
  have hv0 : ω v ≤ 0 := by
    have h := humax (u+v) (hsub huv)
    rw [map_add] at h
    linarith
  intro a ha
  exact (hvmax a ha).trans hv0

/-- Using both degree directions proves the quotient has support at 0. -/
theorem quotient_support_zero (ω : A →+ ℝ) (hω : Function.Injective ω)
    (p q : AddMonoidAlgebra K A) (hp : p ≠ 0) (hq : q ≠ 0)
    (hsub : (p*q).coeff.support ⊆ p.coeff.support) :
    q = single 0 (q.coeff 0) := by
  classical
  have hneg : Function.Injective (-ω) := by
    intro a b h
    apply hω
    exact neg_injective h
  have hpos := support_weight_nonpos ω hω p q hp hq hsub
  have hlow := support_weight_nonpos (-ω) hneg p q hp hq hsub
  have hz (a : A) (ha : a∈q.coeff.support) : a = 0 := by
    apply hω
    rw [map_zero]
    have hh := hlow a ha
    change -(ω a) ≤ 0 at hh
    linarith [hpos a ha]
  ext a
  by_cases h : a=0
  · subst a
    simp
  · rw [coeff_single,Finsupp.single_apply]
    simp [Ne.symm h,Finsupp.notMem_support_iff.mp (fun ha=>h (hz a ha))]
    
/-- Multiplying each monomial by an injective scalar label cannot produce
a multiple of a Laurent polynomial with two different nonzero terms.
The underlying ring may have any field coefficients. -/
theorem not_dvd_weighted (ω : A →+ ℝ) (hω : Function.Injective ω)
    (μ : A → K) (hμ : Function.Injective μ) (p : AddMonoidAlgebra K A)
    (hp : ∃ a ∈ p.coeff.support, ∃ b ∈ p.coeff.support,a≠b) :
    ¬p ∣ weighted μ p := by
  obtain ⟨a,ha,b,hb,hab⟩ := hp
  have hpa := Finsupp.mem_support_iff.mp ha
  have hpb := Finsupp.mem_support_iff.mp hb
  have hp0 : p≠0 := by intro he; simp [he] at hpa
  have hd0 : weighted μ p≠0 := by
    intro he
    have hwa : μ a*p.coeff a=0 := by simpa only [← coeff_weighted,he,coeff_zero,Finsupp.zero_apply]
    have hwb : μ b*p.coeff b=0 := by simpa only [← coeff_weighted,he,coeff_zero,Finsupp.zero_apply]
    exact hab (hμ ((mul_eq_zero.mp hwa).resolve_right hpa |>.trans ((mul_eq_zero.mp hwb).resolve_right hpb).symm))
  rintro ⟨q,he⟩
  have hq : q≠0 := by intro h; exact hd0 (by rw [he,h,mul_zero])
  have hsub : (p*q).coeff.support ⊆ p.coeff.support := he ▸ weighted_support_subset μ p
  have hsingle := quotient_support_zero ω hω p q hp0 hq hsub
  have hcoeff (x : A) (hx : p.coeff x≠0) : μ x=q.coeff 0 := by
    have hc := congrArg (fun r : AddMonoidAlgebra K A=>r.coeff x) he
    rw [coeff_weighted,hsingle,coeff_mul_single_zero] at hc
    exact mul_right_cancel₀ hx (by simpa [mul_comm] using hc)
  exact hab (hμ ((hcoeff a hpa).trans (hcoeff b hpb).symm))

#print axioms support_weight_nonpos
#print axioms quotient_support_zero
#print axioms not_dvd_weighted
end CyclePilotLaurentDegree
