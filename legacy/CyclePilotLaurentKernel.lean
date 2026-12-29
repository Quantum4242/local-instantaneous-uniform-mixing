import CyclePilotMvKernel
import CyclePilotLaurentShift
import CyclePilotLaurentCommonFactors

/-! Principal irreducible Laurent evaluation kernel follows from algebraic
independence of all but one ordinary coordinate. The proof clears only a
unit monomial, applies the ordinary polynomial Gauss theorem, and uses the
already checked extremal-support fact to cancel nonzero Laurent factors. -/
noncomputable section
namespace CyclePilotLaurentKernel
open Finset AddMonoidAlgebra CyclePilotLaurentTime CyclePilotPhaseCriterion
  CyclePilotLaurentShift CyclePilotLaurentDegree CyclePilotMvKernel
  CyclePilotCharacterWindow CyclePilotFiniteRelations
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

theorem mul_ne_zero_of_weight (ω : (I → ℤ) →+ ℝ) (hω : Function.Injective ω)
    {p q : Laurent K I} (hp : p≠0) (hq : q≠0) : p*q≠0 := by
  intro hz
  have hsub : (p*q).coeff.support ⊆ p.coeff.support := by rw [hz]; simp
  have hqsingle := quotient_support_zero ω hω p q hp hq hsub
  have hc0 : q.coeff 0≠0 := by
    intro hc
    apply hq
    conv => lhs; rw [hqsingle,hc,single_zero]
  obtain ⟨w,hw⟩ : p.coeff.support.Nonempty := by simpa using hp
  have hw0 := Finsupp.mem_support_iff.mp hw
  have h := congrArg (fun x : Laurent K I=>x.coeff w) hz
  rw [hqsingle,coeff_mul_single_zero,coeff_zero,Finsupp.zero_apply] at h
  exact mul_ne_zero hw0 hc0 h

/-- A nonzero generator of the evaluation kernel is irreducible. The
proof only requires a faithful additive real weight to cancel products. -/
theorem kernel_generator_irreducible (ω : (I → ℤ) →+ ℝ) (hω : Function.Injective ω)
    (z : Phase (n := I)) (p : Laurent K I) (hp : p≠0)
    (hz : eval z p=0) (hker : KernelDivides z p) : Irreducible p := by
  constructor
  · intro h
    have hu : IsUnit (eval z p) := h.map (eval z).toMonoidHom
    exact hu.ne_zero hz
  · intro a b hab
    have hzero : eval z a*eval z b=0 := by rw [← map_mul,← hab,hz]
    rcases mul_eq_zero.mp hzero with ha | hb
    · obtain ⟨r,hr⟩ := hker a ha
      have hcancel : p*(r*b-1)=0 := by rw [mul_sub,mul_one,← mul_assoc,← hr,← hab,sub_self]
      have hunit : r*b=1 := sub_eq_zero.mp (by
        by_contra hn
        exact mul_ne_zero_of_weight ω hω hp hn hcancel)
      exact Or.inr (IsUnit.of_mul_eq_one_right r hunit)
    · obtain ⟨r,hr⟩ := hker b hb
      have hcancel : p*(r*a-1)=0 := by rw [mul_sub,mul_one,← mul_assoc,← hr,mul_comm b a,← hab,sub_self]
      have hunit : r*a=1 := sub_eq_zero.mp (by
        by_contra hn
        exact mul_ne_zero_of_weight ω hω hp hn hcancel)
      exact Or.inl (IsUnit.of_mul_eq_one_right r hunit)

/-- The ordinary-vs-Laurent bridge is unconditional: given algebraic
independence after omitting any one coordinate and a nonzero relation,
the complex phase evaluation kernel has an irreducible generator. -/
theorem principal_kernel_except (ω : (I → ℤ) →+ ℝ) (hω : Function.Injective ω)
    (z : Phase (n := I)) (i₀ : I)
    (hAI : AlgebraicIndependent K (fun i : {i:I // i≠i₀}=>(z i.val : ℂ)))
    (hex : ∃ q : Laurent K I,q≠0 ∧ eval z q=0) :
    ∃ p : Laurent K I,Irreducible p ∧ eval z p=0 ∧ KernelDivides z p := by
  classical
  obtain ⟨q,hq,hz⟩ := hex
  obtain ⟨m,r,he⟩ := shift_to_ordinary q
  have hr : r≠0 := by
    intro hr0
    have h := congrArg (fun x : Laurent K I=>x*single (-m) 1) he
    rw [monomial_shift_cancel,hr0,map_zero,zero_mul] at h
    exact hq h
  have hrzero : MvPolynomial.aeval (fun i=>(z i:ℂ)) r=0 := by
    rw [← eval_toLaurent,← he,map_mul,hz,zero_mul]
  obtain ⟨p,hp,hpzero,hdiv⟩ := CyclePilotMvKernel.principal_kernel_except
    (fun i=>(z i:ℂ)) i₀ hAI ⟨r,hr,hrzero⟩
  let pL : Laurent K I := toLaurent p
  have hpL : pL≠0 := by simpa [pL] using toLaurent_injective.ne hp.ne_zero
  have hpLzero : eval z pL=0 := by simpa [pL,eval_toLaurent] using hpzero
  have hk : KernelDivides z pL := by
    intro s hs
    obtain ⟨w,r',he'⟩ := shift_to_ordinary s
    have hr'zero : MvPolynomial.aeval (fun i=>(z i:ℂ)) r'=0 := by
      rw [← eval_toLaurent,← he',map_mul,hs,zero_mul]
    obtain ⟨v,hv⟩ := (hdiv r').mp hr'zero
    refine ⟨toLaurent v*single (-w) 1,?_⟩
    calc
      s = (s*single w 1)*single (-w) 1 := (monomial_shift_cancel s w).symm
      _ = pL*(toLaurent v*single (-w) 1) := by rw [he',hv,map_mul,mul_assoc]
  exact ⟨pL,kernel_generator_irreducible ω hω z pL hpL hpLzero hk,hpLzero,hk⟩

/-- Spectral version. No theorem about the source of the algebraic
independence premise (e.g. Schanuel) is assumed by the proof. -/
theorem spectral_principal_kernel_except (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (z : Phase (n := I)) (i₀ : I)
    (hAI : AlgebraicIndependent K (fun i : {i:I // i≠i₀}=>(z i.val : ℂ)))
    (hex : ∃ q : Laurent K I,q≠0 ∧ eval z q=0) :
    ∃ p : Laurent K I,Irreducible p ∧ eval z p=0 ∧ KernelDivides z p :=
  principal_kernel_except (frequencyLinear β).toAddMonoidHom (freq_injective β hβ) z i₀ hAI hex

#print axioms mul_ne_zero_of_weight
#print axioms kernel_generator_irreducible
#print axioms principal_kernel_except
#print axioms spectral_principal_kernel_except
end CyclePilotLaurentKernel
