import CyclePilotLaurentCommonFactors
import CyclePilotSchanuelRank

/-! A time-free sign criterion for exact instantaneous hitting. The
statement retains the Schanuel rank hypothesis explicitly. It uses an
irreducible common factor and two phase assignments, not a time parameter
or directional derivative. The earlier derivative machinery is reused only
in the proof of necessity. -/
noncomputable section
namespace CyclePilotExactSign
open Set Finset Complex CyclePilotPhaseCriterion CyclePilotApproxCriterion
  CyclePilotWordPhaseAlgebra CyclePilotCharacterWindow CyclePilotLaurentTime
  CyclePilotLaurentHit CyclePilotLaurentStar CyclePilotLaurentCommonFactors
  CyclePilotHalfAngle CyclePilotOrbitClosure CyclePilotDerivativeHit
  CyclePilotTransverseHit CyclePilotSchanuelRank
open scoped ComplexConjugate
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

/-- A rationally independent frequency basis imposes no integer phase relations. -/
theorem legal_of_independent (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (z : Phase (n := I)) : legal β z := by
  intro w hw
  have h : freq β w = freq β 0 := by simpa [freq] using hw
  have hw0 := freq_injective β hβ h
  simp [hw0]

/-- Data in the polynomial system alone: no actual frequency or time occurs
in this certificate. Star reciprocity is an equality on the phase torus. -/
def SignCertificate {S : Type} (target : S → Laurent K I) : Prop :=
  ∃ p : Laurent K I, Irreducible p ∧ (∀ s, p ∣ target s) ∧
    ∃ k : I → ℤ, ∃ a c : Circle, c ^ 2 = a ∧
      (∀ z : Phase (n := I), conj (eval z p) =
        (a : ℂ)*(wordPhase z k : ℂ)*eval z p) ∧
      ∃ y₁ y₂ : Phase (n := I),
        (realified (fun z=>eval z p) k c y₁).re < 0 ∧
        0 < (realified (fun z=>eval z p) k c y₂).re

/-- A strict sign on a legal phase is attained by some actual late time. -/
theorem late_sign (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (f : Phase (n := I) → ℝ) (hf : Continuous f)
    (y : Phase (n := I)) (hy : f y < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ t : ℝ, B < t ∧ f (timePhase β t) < 0 := by
  have hc : y ∈ closure ((timePhase β) '' Ioi B) := by
    rw [legal_phase_closure β B hB]
    exact legal_of_independent β hβ y
  have hO : IsOpen {z : Phase (n := I) | f z < 0} :=
    isOpen_lt hf continuous_const
  have hne := (mem_closure_iff.mp hc) _ hO hy
  obtain ⟨_, hs, ⟨t, ht, rfl⟩⟩ := hne
  exact ⟨t, ht, hs⟩

theorem sign_sufficient {S : Type} (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (target : S → Laurent K I) (hs : SignCertificate target) (B : ℝ) (hB : 0 ≤ B) :
    ∃ t : ℝ, B < t ∧ targetZero target (timePhase β t) := by
  obtain ⟨p, _, hdvd, k, a, c, hc, hstar, y₁, y₂, hy₁, hy₂⟩ := hs
  let b := fun i => β i / 2
  have hb : LinearIndependent ℚ b := by
    have h := hβ.map' (LinearMap.mulRight ℚ (1/2 : ℝ))
      (LinearMap.ker_eq_bot_of_injective (mul_left_injective₀ (by norm_num : (1/2 : ℝ) ≠ 0)))
    convert h using 1
    funext i
    change β i / 2 = β i * (1/2)
    ring
  let f := fun y => (realified (fun z => eval z p) k c y).re
  have hf : Continuous f := realified_continuous _ (eval_continuous p) _ _
  obtain ⟨t₁, ht₁, hn⟩ := late_sign b hb f hf y₁ hy₁ B hB
  obtain ⟨t₂, ht₂, hp⟩ := late_sign b hb (fun y=> - f y) hf.neg y₂ (by linarith) t₁ (by linarith)
  have hcont : Continuous (fun t => f (timePhase b t)) := hf.comp (timePhase_continuous b)
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc ht₂.le hcont.continuousOn
    (show (0:ℝ) ∈ Icc (f (timePhase b t₁)) (f (timePhase b t₂)) from ⟨hn.le, by linarith⟩)
  have he : eval (timePhase β t) p = 0 :=
    (actual_realified_zero_iff _ _ _ _ hc hstar β t).mp hz
  refine ⟨t, lt_of_lt_of_le ht₁ ht.1, ?_⟩
  intro s
  obtain ⟨q,hq⟩ := hdvd s
  rw [hq,map_mul,he,zero_mul]

variable [Algebra ℚ K] [IsScalarTower ℚ K ℂ] [Algebra.IsAlgebraic ℚ K]

/-- An actual nontrivial simultaneous Laurent equality hit forces one
irreducible common factor of the phase expressions to change sign. -/
theorem sign_necessary [Nonempty I] {S : Type} (hSC : SchanuelRank)
    (σ : K ≃+* K) (hσ : ∀ c, algebraMap K ℂ (σ c) = conj (algebraMap K ℂ c))
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (ν : I → K) (hν : ∀ i, algebraMap K ℂ (ν i) = (β i : ℂ)*Complex.I)
    (μ : (I → ℤ) → K) (hμ : ∀ w, algebraMap K ℂ (μ w) = (freq β w : ℂ))
    (target : S → Laurent K I) (s₀ : S) (hs₀ : target s₀ ≠ 0)
    (t : ℝ) (ht : 0 < t) (hh : targetZero target (timePhase β t)) :
    SignCertificate target := by
  obtain ⟨p, hp, hz, hker⟩ := principal_kernel_of_schanuel hSC β hβ t ht.ne' ν hν
    ⟨target s₀, hs₀, hh s₀⟩
  have hdiv : ∀ s, p ∣ target s := fun s => hker _ (hh s)
  have hp2 := two_terms_of_vanishing _ p hp.ne_zero hz
  obtain ⟨k,a,hstar⟩ := star_reciprocal_of_kernel σ hσ (CyclePilotFiniteRelations.frequencyLinear β).toAddMonoidHom
    (freq_injective β hβ) (timePhase β t) p hp.ne_zero hz hker
  obtain ⟨c,hc⟩ := exists_square_root a
  let b := fun i => β i / 2
  let f := fun y => (realified (fun z=>eval z p) k c y).re
  have hfzero : f (timePhase b t) = 0 :=
    (actual_realified_zero_iff _ _ _ _ hc hstar β t).mpr hz
  obtain ⟨d,hd,hD⟩ := actual_derivative_ne_zero_of_kernel β hβ μ hμ p hp2 t hker
  obtain ⟨r,hr,hreal⟩ := realified_actual_derivative _ k a c hc hstar β t hz d hd hD
  have hloc := flow_derivative b f t r hreal
  refine ⟨p,hp,hdiv,k,a,c,hc,hstar,?_⟩
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hcross := crossing_of_pos_derivative b (fun x => - f x) (timePhase b t)
      (by simp [hfzero]) (-r) (by linarith) hloc.neg
    obtain ⟨u,v,_,hn,hp,_⟩ := hcross 1 (by norm_num)
    exact ⟨flow b (timePhase b t) v, flow b (timePhase b t) u, by linarith, by linarith⟩
  · have hcross := crossing_of_pos_derivative b f (timePhase b t) hfzero r hpos hloc
    obtain ⟨u,v,_,hn,hp,_⟩ := hcross 1 (by norm_num)
    exact ⟨flow b (timePhase b t) u, flow b (timePhase b t) v,hn,hp⟩

/-- The general conditional exact phase criterion, including identically
zero targets. All terms of the right side are purely spectral polynomial
data, so it does not refer to even one candidate observation time. -/
theorem exact_sign_iff [Nonempty I] {S : Type} (hSC : SchanuelRank)
    (σ : K ≃+* K) (hσ : ∀ c, algebraMap K ℂ (σ c) = conj (algebraMap K ℂ c))
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (ν : I → K) (hν : ∀ i, algebraMap K ℂ (ν i) = (β i : ℂ)*Complex.I)
    (μ : (I → ℤ) → K) (hμ : ∀ w, algebraMap K ℂ (μ w) = (freq β w : ℂ))
    (target : S → Laurent K I) :
    (∃ t : ℝ, 0 < t ∧ targetZero target (timePhase β t)) ↔
      (∀ s, target s = 0) ∨ SignCertificate target := by
  classical
  constructor
  · rintro ⟨t,ht,h⟩
    by_cases hall : ∀ s, target s = 0
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨s₀,hs₀⟩ := hall
      exact Or.inr (sign_necessary hSC σ hσ β hβ ν hν μ hμ target s₀ hs₀ t ht h)
  · rintro (h | h)
    · exact ⟨1, by norm_num, fun s => by rw [h s,map_zero]⟩
    · exact sign_sufficient β hβ target h 0 le_rfl

#print axioms legal_of_independent
#print axioms late_sign
#print axioms sign_sufficient
#print axioms sign_necessary
#print axioms exact_sign_iff
end CyclePilotExactSign
