import CyclePilotSupportedReadout

/-! The independent-gap obstruction on the actual spectral support,
not on all eigenvalues of the Hamiltonian. -/
noncomputable section
namespace CyclePilotSupportedGapNoHit
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSchanuelRank CyclePilotSupportReduction CyclePilotSupportedReadout
  CyclePilotReturnContradiction CyclePilotIndependentGapNoHit

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

theorem no_uniform_supported (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (e : Option I ≃ supportedModes A h i) (β : I→RA)
    (hβ : LinearIndependent ℚ (fun r=>(β r:ℝ))) (hm : 3 ≤ Fintype.card I)
    (hgap : ∀ r : I, ((e (some r)).val.val:ℝ)=((e none).val.val:ℝ)+(β r:ℝ)) :
    ¬ ∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2 =
      1/(Fintype.card n:ℝ) := by
  classical
  rintro ⟨t,ht,hall⟩
  obtain ⟨a,ha,hap⟩ := coeff_return_real A h i e
  obtain ⟨b,hb,hs⟩ := uniform_radius i
  have hret := hall i
  have hend := hall j
  rw [relative_norm A h i i e β hgap t,
    show coeff A h i e i = (fun r=>realCA (a r)) by funext r; exact (hap r).symm,← hs] at hret
  rw [relative_norm A h i j e β hgap t,← hs] at hend
  apply no_local_hit hSC β hβ hm a ha (coeff A h i e j) _ _ b hb t ht.ne' hret hend
  · simp_rw [hap]
    simpa using coeff_sum A h i i e
  · simpa [hij] using coeff_sum A h i j e

/-- Intrinsic statement indexed by the supported modes themselves;
the choice of reference eigenvalue only removes the global phase. -/
theorem no_uniform_supported_reference (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (hcard : 4 ≤ Fintype.card (supportedModes A h i))
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes A h i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    ¬ ∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2 =
      1/(Fintype.card n:ℝ) := by
  classical
  let e := Equiv.optionSubtypeNe k₀
  let β : {k : supportedModes A h i // k≠k₀}→RA :=
    fun k=>k.val.val.val-k₀.val.val
  have hm : 3 ≤ Fintype.card {k : supportedModes A h i // k≠k₀} := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_option] at hc
    omega
  have hβ' : LinearIndependent ℚ (fun r=>(β r:ℝ)) := hβ
  refine no_uniform_supported hSC A h i j hij e β hβ' hm ?_
  intro r
  change (r.val.val.val:ℝ)=(k₀.val.val:ℝ)+((r.val.val.val:ℝ)-(k₀.val.val:ℝ))
  ring

#print axioms no_uniform_supported
#print axioms no_uniform_supported_reference
end CyclePilotSupportedGapNoHit
