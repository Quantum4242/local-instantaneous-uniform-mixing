import CyclePilotThreeModeClassification
import CyclePilotTwoModeExplicit
import CyclePilotOneModePhysical
import CyclePilotSupportedGapNoHit

/-! Complete local instantaneous uniform mixing classification on
rationally independent relative spectral support. Time-free two- and
three-mode predicates, with all other support sizes excluded for
a nontrivial Hilbert space. -/
noncomputable section
namespace CyclePilotIndependentGapClassification
open Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotSupportedReadout CyclePilotTwoModePhysical CyclePilotTwoModeExplicit
  CyclePilotThreeModeReadout CyclePilotThreeModeClassification CyclePilotOneModePhysical
  CyclePilotSupportedGapNoHit CyclePilotSchanuelRank

variable {n : Type} [Fintype n] [DecidableEq n]

def twoCriterion (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) : Prop :=
  ∃ e : Option PUnit ≃ supportedModes A h i,
    let q := 1/(Fintype.card n:ℝ)
    let w := ‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2
    let a := returnWeight A h i e
    q≤4*w ∧ (1-q)*w=q*a*(1-a) ∧
      ∀ v : n,i≠v→‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=w

def threeCriterion (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n) : Prop :=
  ∃ r : RA, 0<(r:ℝ) ∧ (r:ℝ)<1 ∧ (r:ℝ)^2=1/(Fintype.card n:ℝ) ∧
    CyclePilotThreeModeClassification.criterion A h i r

theorem classify (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes A h i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ)) ↔ twoCriterion A h i j ∨ threeCriterion A h i := by
  classical
  constructor
  · intro hh
    let m := Fintype.card (supportedModes A h i)
    have hm : 0<m := support_nonempty A h i
    by_cases hm1 : m=1
    · exact (one_mode_no_uniform A h i j hij hm1 hh).elim
    by_cases hm2 : m=2
    · left
      let e : Option PUnit ≃ supportedModes A h i :=
        Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_punit]; exact hm2.symm)
      exact ⟨e,(two_mode_explicit_iff A h i j hij e).mp hh⟩
    by_cases hm3 : m=3
    · right
      let E := {k : supportedModes A h i // k≠k₀}
      have hc : Fintype.card E=2 := by
        have hcard := Fintype.card_congr (Equiv.optionSubtypeNe k₀)
        rw [Fintype.card_option] at hcard
        change Fintype.card E+1=m at hcard
        omega
      let f : Fin 2 ≃ E := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
      let e : Option (Fin 2) ≃ supportedModes A h i :=
        (Equiv.optionCongr f).trans (Equiv.optionSubtypeNe k₀)
      have he : LinearIndependent ℚ (fun l=>(gaps A h i e l:ℝ)) := by
        have hβ' := hβ.comp f f.injective
        convert hβ' using 1
        funext l
        rfl
      obtain ⟨r,hr,hr1,hr2⟩ := uniform_positive_radius i j hij
      have ht : ∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=(r:ℝ)^2 := by
        rw [hr2]
        exact hh
      exact ⟨r,hr,hr1,hr2,(three_mode_iff hSC A h i j hij e he r hr hr1).mp ht⟩
    have hm4 : 4≤m := by omega
    exact (no_uniform_supported_reference hSC A h i j hij k₀ hm4 hβ hh).elim
  · rintro (⟨e,he⟩|⟨r,hr,hr1,hr2,he⟩)
    · exact (two_mode_explicit_iff A h i j hij e).mpr he
    · have hh := sufficiency A h i r he
      rwa [hr2] at hh

#print axioms classify
end CyclePilotIndependentGapClassification
