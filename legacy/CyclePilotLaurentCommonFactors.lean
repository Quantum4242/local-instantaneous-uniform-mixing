import CyclePilotLaurentHit
import CyclePilotLaurentStar
import Mathlib.Algebra.GroupWithZero.Associated

/-! The finite common-factor reduction from one factored nonzero target
polynomial and the conditional irreducible principal-kernel assertion.
Star reciprocity and the non-monomial condition are derived, not assumed
independently for the factors which actually generate a kernel. -/
noncomputable section
namespace CyclePilotLaurentCommonFactors
open Finset Set Complex AddMonoidAlgebra CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
  CyclePilotCharacterWindow CyclePilotFiniteRelations CyclePilotLaurentTime CyclePilotLaurentHit
  CyclePilotLaurentStar CyclePilotDerivativeHit CyclePilotTransverseHit CyclePilotHalfAngle
open scoped ComplexConjugate
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

theorem two_terms_of_vanishing (z : Phase (n := I)) (p : Laurent K I)
    (hp : p≠0) (hz : eval z p=0) :
    ∃ a∈p.coeff.support,∃ b∈p.coeff.support,a≠b := by
  classical
  obtain ⟨a,ha⟩ : p.coeff.support.Nonempty := by simpa using hp
  by_contra! h
  have he : p=single a (p.coeff a) := by
    ext b
    by_cases hab : b=a
    · subst b; simp
    · rw [coeff_single,Finsupp.single_apply]
      simp [Ne.symm hab,Finsupp.notMem_support_iff.mp (fun hb=>hab (h a ha b hb).symm)]
  have hn : p.coeff a≠0 := Finsupp.mem_support_iff.mp ha
  have hnC : algebraMap K ℂ (p.coeff a)≠0 := by simpa using (algebraMap K ℂ).injective.ne hn
  have hh : eval z p = algebraMap K ℂ (p.coeff a)*(wordPhase z a : ℂ) := by
    conv => lhs; rw [he,eval_single]
  exact mul_ne_zero hnC (Circle.coe_ne_zero _) (hh.symm.trans hz)

def CommonStarFactors {S J : Type} (target : S → Laurent K I) (p : J → Laurent K I) :=
  {j : J // (∀ s,p j ∣ target s) ∧
    (∃ u∈(p j).coeff.support,∃ v∈(p j).coeff.support,u≠v) ∧
    ∃ k : I → ℤ,∃ a : Circle,∀ z : Phase (n := I),
      conj (eval z (p j))=(a : ℂ)*(wordPhase z k : ℂ)*eval z (p j)}

def targetZero {S : Type} (target : S → Laurent K I) (z : Phase (n := I)) : Prop :=
  ∀ s,eval z (target s)=0

/-- If some nonzero target polynomial was factored, then any genuine
target hit with an irreducible principal kernel generator selects one
of those finitely many irreducible factors, which must divide every
target polynomial and is automatically star-reciprocal. -/
theorem common_factor_cover {S J : Type} [Fintype J]
    (σ : K ≃+* K) (hσ : ∀ c,algebraMap K ℂ (σ c)=conj (algebraMap K ℂ c))
    (ω : (I → ℤ) →+ ℝ) (hω : Function.Injective ω)
    (target : S → Laurent K I) (p : J → Laurent K I)
    (hirr : ∀ j,Irreducible (p j)) (s₀ : S) (u : Units (Laurent K I))
    (hfac : target s₀=(u : Laurent K I)*∏ j,p j)
    (z : Phase (n := I)) (hz : targetZero target z)
    (hprincipal : ∃ h : Laurent K I,Irreducible h ∧ KernelDivides z h) :
    ∃ j : CommonStarFactors target p,eval z (p j.val)=0 ∧ KernelDivides z (p j.val) := by
  have hprod := hz s₀
  rw [hfac,map_mul,map_prod] at hprod
  have hu : IsUnit (eval z (u : Laurent K I)) := u.isUnit.map (eval z).toMonoidHom
  have hzprod := (mul_eq_zero.mp hprod).resolve_left hu.ne_zero
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hzprod
  obtain ⟨h,hi,hker⟩ := hprincipal
  have hassoc := hi.associated_of_dvd (hirr j) (hker _ hj)
  have hker' : KernelDivides z (p j) := fun q hq=>hassoc.dvd'.trans (hker q hq)
  have hcommon : ∀ s,p j ∣ target s := fun s=>hker' _ (hz s)
  have htwo := two_terms_of_vanishing z (p j) (hirr j).ne_zero hj
  have hstar := star_reciprocal_of_kernel σ hσ ω hω z (p j) (hirr j).ne_zero hj hker'
  exact ⟨⟨j,hcommon,htwo,hstar⟩,hj,hker'⟩

/-- One conditional finite-factor theorem for exact temporal hits of
arbitrary finite systems of Laurent polynomial equations. The remaining
arithmetic premise is the irreducible principal kernel at actual hits;
a factored nonzero target polynomial and algebraic coefficient conjugation
data are supplied explicitly. -/
theorem exact_common_factor_hit_closure {S J : Type} [Fintype J]
    (σ : K ≃+* K) (hσ : ∀ c,algebraMap K ℂ (σ c)=conj (algebraMap K ℂ c))
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (μ : (I → ℤ) → K) (hμ : ∀ w,algebraMap K ℂ (μ w)=(freq β w : ℂ))
    (target : S → Laurent K I) (p : J → Laurent K I)
    (hirr : ∀ j,Irreducible (p j)) (s₀ : S) (u : Units (Laurent K I))
    (hfac : target s₀=(u : Laurent K I)*∏ j,p j)
    (B : ℝ) (hB : 0≤B)
    (hprincipal : ∀ t>B,targetZero target (timePhase β t) →
      ∃ h : Laurent K I,Irreducible h ∧ KernelDivides (timePhase β t) h) :
    ∃ k : CommonStarFactors target p → I → ℤ,∃ c : CommonStarFactors target p → Circle,
      closure (actualHits (fun i=>β i/2) (fun y=>targetZero target (squarePhase y)) B) =
      closure (transverseRoots (fun i=>β i/2)
        (fun j y=>(realified (fun z=>eval z (p j.val)) (k j) (c j) y).re)) := by
  classical
  let Z := CommonStarFactors target p
  have hstar (j : Z) : ∃ k : I → ℤ,∃ a : Circle,∀ z : Phase (n := I),
      conj (eval z (p j.val))=(a : ℂ)*(wordPhase z k : ℂ)*eval z (p j.val) := j.prop.2.2
  choose k a ha using hstar
  have hf (j : Z) (z : Phase (n := I)) (hz : eval z (p j.val)=0) : targetZero target z := by
    intro s
    obtain ⟨q,hq⟩ := j.prop.1 s
    rw [hq,map_mul,hz,zero_mul]
  have hcov (t : ℝ) (ht : B<t) (hz : targetZero target (timePhase β t)) :
      ∃ j : Z,eval (timePhase β t) (p j.val)=0 ∧ KernelDivides (timePhase β t) (p j.val) :=
    common_factor_cover σ hσ (frequencyLinear β).toAddMonoidHom (freq_injective β hβ)
      target p hirr s₀ u hfac _ hz (hprincipal t ht hz)
  obtain ⟨c,_,he⟩ := exact_laurent_hit_closure β hβ μ hμ
    (fun j : Z=>p j.val) k a (fun j=>j.prop.2.1) ha (targetZero target) B hB hf hcov
  exact ⟨k,c,he⟩

#print axioms two_terms_of_vanishing
#print axioms common_factor_cover
#print axioms exact_common_factor_hit_closure
end CyclePilotLaurentCommonFactors
