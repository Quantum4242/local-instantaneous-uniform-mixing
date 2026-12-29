import CyclePilotLaurentTime
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! The conjugate-reversed Laurent polynomial has reflected support.
A principal evaluation kernel forces self-reciprocity up to a unit
monomial, and the unit coefficient has complex modulus one. -/
noncomputable section
namespace CyclePilotLaurentStar
open Finset AddMonoidAlgebra Complex CyclePilotLaurentTime CyclePilotPhaseCriterion
  CyclePilotWordPhaseAlgebra
open scoped ComplexConjugate
variable {A K : Type*} [AddCommGroup A] [Field K]

private theorem extreme_product (ω : A →+ ℝ) (hω : Function.Injective ω)
    (p q : AddMonoidAlgebra K A) {u v : A}
    (hu : u∈p.coeff.support) (hv : v∈q.coeff.support)
    (humax : ∀ a∈p.coeff.support,ω a≤ω u) (hvmax : ∀ b∈q.coeff.support,ω b≤ω v) :
    u+v∈(p*q).coeff.support := by
  classical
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
  exact Finsupp.mem_support_iff.mpr (by rw [hc]; exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hv))

theorem quotient_monomial_of_reflection (ω : A →+ ℝ) (hω : Function.Injective ω)
    (p q : AddMonoidAlgebra K A) (hp : p≠0) (hq : q≠0)
    (href : ∀ x∈(p*q).coeff.support,-x∈p.coeff.support) :
    ∃ v : A,∃ c : K,c≠0 ∧ q=single v c := by
  classical
  have hp' : p.coeff.support.Nonempty := by simpa using hp
  have hq' : q.coeff.support.Nonempty := by simpa using hq
  obtain ⟨u,hu,humax⟩ := Finset.exists_max_image p.coeff.support ω hp'
  obtain ⟨u',hu',humin⟩ := Finset.exists_min_image p.coeff.support ω hp'
  obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image q.coeff.support ω hq'
  obtain ⟨v',hv',hvmin⟩ := Finset.exists_min_image q.coeff.support ω hq'
  have hneg : Function.Injective (-ω) := fun a b h=>hω (neg_injective h)
  have hmx := href _ (extreme_product ω hω p q hu hv humax hvmax)
  have hmi := href _ (extreme_product (-ω) hneg p q hu' hv'
    (fun a ha=>neg_le_neg (humin a ha)) (fun a ha=>neg_le_neg (hvmin a ha)))
  have hm1 := humin _ hmx
  have hm2 := humax _ hmi
  have hweight : ω v ≤ ω v' := by
    simp only [map_neg,map_add] at hm1 hm2
    linarith
  have hall (a : A) (ha : a∈q.coeff.support) : a=v := by
    apply hω
    linarith [hvmin a ha,hvmax a ha]
  refine ⟨v,q.coeff v,Finsupp.mem_support_iff.mp hv,?_⟩
  ext a
  by_cases he : a=v
  · subst a
    simp
  · rw [coeff_single,Finsupp.single_apply]
    simp [Ne.symm he,Finsupp.notMem_support_iff.mp (fun ha=>he (hall a ha))]

def reverse (σ : K ≃+* K) : AddMonoidAlgebra K A ≃+* AddMonoidAlgebra K A :=
  (AddMonoidAlgebra.mapDomainRingEquiv K (AddEquiv.neg A)).trans (AddMonoidAlgebra.mapRingEquiv A σ)

@[simp] theorem reverse_coeff (σ : K ≃+* K) (p : AddMonoidAlgebra K A) (w : A) :
    (reverse σ p).coeff w = σ (p.coeff (-w)) := by
  simp [reverse,AddMonoidAlgebra.coeff_mapDomainRingEquiv]

@[simp] theorem reverse_single (σ : K ≃+* K) (w : A) (c : K) :
    reverse σ (single w c) = single (-w) (σ c) := by simp [reverse]

section Phase
variable {I F : Type} [Fintype I] [Field F] [Algebra F ℂ]

private theorem wordPhase_neg (z : Phase (n := I)) (w : I → ℤ) :
    wordPhase z (-w)=(wordPhase z w)⁻¹ := by
  rw [← zero_sub,wordPhase_sub]
  simp [wordPhase]

theorem eval_reverse (σ : F ≃+* F) (hσ : ∀ c,algebraMap F ℂ (σ c)=conj (algebraMap F ℂ c))
    (z : Phase (n := I)) (p : Laurent F I) :
    eval z (reverse σ p) = conj (eval z p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add,hp,hq]
  | single w c => rw [reverse_single,eval_single,eval_single,hσ,wordPhase_neg,Circle.coe_inv_eq_conj,map_mul]

theorem reverse_involutive (σ : F ≃+* F) (hσ : ∀ c,algebraMap F ℂ (σ c)=conj (algebraMap F ℂ c))
    (p : Laurent F I) :
    reverse σ (reverse σ p)=p := by
  ext w
  rw [reverse_coeff,reverse_coeff,neg_neg]
  apply (algebraMap F ℂ).injective
  rw [hσ,hσ,starRingEnd_self_apply]

/-- The star-reciprocal factor identity is forced by principal-kernel
divisibility at a genuine unit phase zero. Conjugation compatibility
of the coefficient field is the only extra field premise. -/
theorem star_reciprocal_of_kernel (σ : F ≃+* F)
    (hσ : ∀ c,algebraMap F ℂ (σ c)=conj (algebraMap F ℂ c))
    (ω : (I → ℤ) →+ ℝ) (hω : Function.Injective ω)
    (z : Phase (n := I)) (p : Laurent F I) (hp : p≠0)
    (hz : eval z p=0) (hker : KernelDivides z p) :
    ∃ k : I → ℤ,∃ a : Circle,∀ y,
      conj (eval y p) = (a : ℂ)*(wordPhase y k : ℂ)*eval y p := by
  have hzero : eval z (reverse σ p)=0 := by rw [eval_reverse σ hσ,hz,map_zero]
  obtain ⟨q,hq⟩ := hker _ hzero
  have hq0 : q≠0 := by
    intro he
    apply hp
    apply (reverse σ).injective
    rw [hq,he,mul_zero,map_zero]
  have href : ∀ w∈(p*q).coeff.support,-w∈p.coeff.support := by
    intro w hw
    rw [← hq,Finsupp.mem_support_iff,reverse_coeff] at hw
    exact Finsupp.mem_support_iff.mpr (fun he=>hw (by rw [he,map_zero]))
  obtain ⟨k,c,hc,hmon⟩ := quotient_monomial_of_reflection ω hω p q hp hq0 href
  rw [hmon] at hq
  have hrec : p=p*single 0 (c*σ c) := by
    calc
      p = reverse σ (reverse σ p) := (reverse_involutive σ hσ p).symm
      _ = p*single 0 (c*σ c) := by
        conv => lhs; rw [hq,map_mul,reverse_single,hq,mul_assoc,single_mul_single,add_neg_cancel]
  obtain ⟨w,hw⟩ : p.coeff.support.Nonempty := by simpa using hp
  have hw0 := Finsupp.mem_support_iff.mp hw
  have hcc := congrArg (fun x : Laurent F I=>x.coeff w) hrec
  rw [coeff_mul_single_zero] at hcc
  have hc1 : c*σ c = 1 := mul_left_cancel₀ hw0 (by simpa using hcc.symm)
  have hccC := congrArg (algebraMap F ℂ) hc1
  rw [map_mul,hσ,map_one] at hccC
  have hnorm : ‖(algebraMap F ℂ c)‖=1 := by
    rw [Complex.mul_conj] at hccC
    have hsq : Complex.normSq (algebraMap F ℂ c)=1 := by
      simpa using congrArg Complex.re hccC
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (algebraMap F ℂ c)]
  let a : Circle := ⟨algebraMap F ℂ c,mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine ⟨k,a,?_⟩
  intro y
  rw [← eval_reverse σ hσ,hq,map_mul,eval_single]
  change _ = (algebraMap F ℂ c)*(wordPhase y k : ℂ)*eval y p
  ring
end Phase

#print axioms quotient_monomial_of_reflection
#print axioms eval_reverse
#print axioms star_reciprocal_of_kernel
end CyclePilotLaurentStar
