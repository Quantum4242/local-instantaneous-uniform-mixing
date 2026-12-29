import CyclePilotLaurentKernel
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! Finite transcendence-rank formulation of Schanuel. The rank of a
finite set in the algebraic independence matroid is its transcendence
rank. All arguments below are conditional on an explicit lower-rank
bound; no transcendence conjecture is introduced as a Lean axiom. -/
noncomputable section
namespace CyclePilotSchanuelRank
open Set AlgebraicIndependent
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

/-- A finite phase family whose algebraic rank is at least n−1 has a
coordinate whose omission leaves an algebraically independent family.
Using the pullback matroid handles repeated phase values correctly. -/
theorem exists_omit_of_rank [Nonempty I] (v : I → ℂ)
    (hr : (Fintype.card I : ℕ∞) ≤ (matroid K ℂ).eRk (Set.range v)+1) :
    ∃ i₀ : I,AlgebraicIndependent K (fun i : {i:I // i≠i₀}=>v i.val) := by
  classical
  let M := (matroid K ℂ).comap v
  obtain ⟨B,hB⟩ := M.exists_isBasis' (Set.univ : Set I)
  have hBcard : B.encard=(matroid K ℂ).eRk (Set.range v) := by
    rw [hB.encard_eq_eRk]
    change ((matroid K ℂ).comap v).eRk Set.univ = _
    rw [Matroid.eRk_comap,Set.image_univ]
  have hBfin : B.Finite := Set.toFinite _
  have hcfin : (Bᶜ).Finite := Set.toFinite _
  have hsum : B.encard+(Bᶜ).encard=(Fintype.card I : ℕ∞) := by
    rw [← Set.encard_union_eq disjoint_compl_right,Set.union_compl_self,Set.encard_univ,ENat.card_eq_coe_fintype_card]
  have hcard : (Fintype.card I : ℕ∞) ≤ B.encard+1 := by rwa [hBcard]
  rw [hBfin.encard_eq_coe,hcfin.encard_eq_coe] at hsum
  rw [hBfin.encard_eq_coe] at hcard
  norm_cast at hsum hcard
  have hc : (Bᶜ).encard ≤ 1 := by
    rw [hcfin.encard_eq_coe]
    exact_mod_cast (show (Bᶜ).encard.toNat≤1 by omega)
  have hsubset : ∃ i₀ : I, {i : I | i≠i₀} ⊆ B := by
    rcases Set.encard_le_one_iff_eq.mp hc with h | ⟨i,h⟩
    · obtain ⟨i⟩ := ‹Nonempty I›
      refine ⟨i,?_⟩
      intro j _
      by_contra hj
      have hmem : j∈Bᶜ := hj
      rw [h] at hmem
      exact hmem
    · refine ⟨i,?_⟩
      intro j hj
      by_contra hjB
      have hmem : j∈Bᶜ := hjB
      rw [h,Set.mem_singleton_iff] at hmem
      exact hj hmem
  obtain ⟨i₀,hi⟩ := hsubset
  obtain ⟨hI,hinj⟩ := Matroid.comap_indep_iff.mp hB.indep
  have hAI : AlgebraicIndepOn K v B :=
    (algebraicIndependent_image hinj).mpr (matroid_indep_iff.mp hI)
  exact ⟨i₀,hAI.mono hi⟩

section AlgebraicBase
variable [Algebra ℚ K] [IsScalarTower ℚ K ℂ] [Algebra.IsAlgebraic ℚ K]

/-- Algebraic scalar extension cannot lower the finite transcendence
rank, because algebraically independent families remain independent. -/
theorem rank_le_of_algebraic_base (S : Set ℂ) :
    (matroid ℚ ℂ).eRk S ≤ (matroid K ℂ).eRk S := by
  obtain ⟨B,hB⟩ := (matroid ℚ ℂ).exists_isBasis' S
  have hQ : AlgebraicIndependent ℚ ((↑) : B → ℂ) := matroid_indep_iff.mp hB.indep
  have hK : AlgebraicIndependent K ((↑) : B → ℂ) := hQ.extendScalars K
  have hI : (matroid K ℂ).Indep B := matroid_indep_iff.mpr hK
  rw [← hB.encard_eq_eRk]
  exact hI.encard_le_eRk_of_subset hB.subset

/-- Schanuel's lower bound in finite-set transcendence-rank form. -/
def SchanuelRank : Prop :=
  ∀ (J : Type) [Fintype J] (u : J → ℂ), LinearIndependent ℚ u →
    (Fintype.card J : ℕ∞) ≤
      (matroid ℚ ℂ).eRk (Set.range u ∪ Set.range (fun i=>Complex.exp (u i)))

def schanuelVector (β : I → ℝ) (t : ℝ) (i : I) : ℂ :=
  ((β i*t : ℝ) : ℂ)*Complex.I

theorem schanuelVector_independent (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (t : ℝ) (ht : t≠0) : LinearIndependent ℚ (schanuelVector β t) := by
  let f : ℝ →ₗ[ℚ] ℂ := (LinearMap.mulRight ℚ ((t:ℂ)*Complex.I)).comp
    (Complex.ofRealCLM.toLinearMap.restrictScalars ℚ)
  have htC : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hf : Function.Injective f := by
    intro a b h
    apply Complex.ofReal_injective
    exact mul_right_cancel₀ (mul_ne_zero htC Complex.I_ne_zero) h
  have h := hβ.map' f (LinearMap.ker_eq_bot_of_injective hf)
  convert h using 1
  funext i
  simp [schanuelVector,f,Complex.ofReal_mul,mul_assoc]

/-- Each Schanuel input i*β_j*t belongs to the algebraic-matroid closure
of the single t when i*β_j is in the coefficient field. Hence adding
all inputs to all exponentials can increase rank by at most one. -/
theorem phase_rank_from_schanuel [Nonempty I] (hSC : SchanuelRank)
    (β : I → ℝ) (hβ : LinearIndependent ℚ β) (t : ℝ) (ht : t≠0)
    (ν : I → K) (hν : ∀ i,algebraMap K ℂ (ν i)=(β i:ℂ)*Complex.I) :
    ∃ i₀ : I,AlgebraicIndependent K
      (fun i : {i:I // i≠i₀}=>(CyclePilotPhaseCriterion.timePhase β t i.val : ℂ)) := by
  classical
  let u := schanuelVector β t
  let v := fun i=>(CyclePilotPhaseCriterion.timePhase β t i : ℂ)
  have hv : v=(fun i=>Complex.exp (u i)) := by
    funext i
    simp [v,u,schanuelVector,CyclePilotPhaseCriterion.timePhase,Circle.coe_exp]
  have hQ := hSC I u (schanuelVector_independent β hβ t ht)
  rw [← hv] at hQ
  have hK := hQ.trans (rank_le_of_algebraic_base (K:=K) (Set.range u ∪ Set.range v))
  let M := matroid K ℂ
  have hcl : Set.range u ⊆ M.closure ({(t:ℂ)} : Set ℂ) := by
    rintro _ ⟨i,rfl⟩
    rw [show M = matroid K ℂ from rfl,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    have hm : u i∈Algebra.adjoin K ({(t:ℂ)} : Set ℂ) := by
      have he : u i=algebraMap K ℂ (ν i)*(t:ℂ) := by
        rw [hν]
        simp [u,schanuelVector,Complex.ofReal_mul]
        ring
      rw [he]
      exact mul_mem ((Algebra.adjoin K ({(t:ℂ)} : Set ℂ)).algebraMap_mem _)
        (Algebra.subset_adjoin (Set.mem_singleton _))
    exact isAlgebraic_algebraMap (⟨u i,hm⟩ : Algebra.adjoin K ({(t:ℂ)} : Set ℂ))
  have hmono := M.eRk_mono (union_subset_union hcl (Subset.rfl : Set.range v⊆Set.range v))
  rw [M.eRk_union_closure_left_eq] at hmono
  have hle : (Fintype.card I : ℕ∞) ≤ M.eRk (Set.range v)+1 := calc
    _ ≤ M.eRk (Set.range u∪Set.range v) := hK
    _ ≤ M.eRk ({(t:ℂ)}∪Set.range v) := hmono
    _ ≤ M.eRk ({(t:ℂ)} : Set ℂ)+M.eRk (Set.range v) := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add_right (M.eRk_singleton_le _) _
  exact exists_omit_of_rank v hle

/-- The formal Schanuel-to-principal-kernel implication. This is the
algebraic conditional step that was previously explicitly missing. -/
theorem principal_kernel_of_schanuel [Nonempty I] (hSC : SchanuelRank)
    (β : I → ℝ) (hβ : LinearIndependent ℚ β) (t : ℝ) (ht : t≠0)
    (ν : I → K) (hν : ∀ i,algebraMap K ℂ (ν i)=(β i:ℂ)*Complex.I)
    (hex : ∃ q : CyclePilotLaurentTime.Laurent K I,q≠0 ∧
      CyclePilotLaurentTime.eval (CyclePilotPhaseCriterion.timePhase β t) q=0) :
    ∃ p : CyclePilotLaurentTime.Laurent K I,Irreducible p ∧
      CyclePilotLaurentTime.eval (CyclePilotPhaseCriterion.timePhase β t) p=0 ∧
      CyclePilotLaurentTime.KernelDivides (CyclePilotPhaseCriterion.timePhase β t) p := by
  obtain ⟨i₀,hi⟩ := phase_rank_from_schanuel hSC β hβ t ht ν hν
  exact CyclePilotLaurentKernel.spectral_principal_kernel_except β hβ _ i₀ hi hex

end AlgebraicBase

#print axioms exists_omit_of_rank
#print axioms rank_le_of_algebraic_base
#print axioms phase_rank_from_schanuel
#print axioms principal_kernel_of_schanuel
end CyclePilotSchanuelRank
