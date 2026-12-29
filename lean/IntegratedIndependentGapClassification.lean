module
public import LocalSchanuel
public import CyclePilotIndependentGapClassification

/-! The complete local independent-supported-gap classification,
with the published and compiled Schanuel theorem linked. -/
public section
noncomputable section
namespace IntegratedIndependentGapClassification
open CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotIndependentGapClassification

theorem classify {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes A h i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ)) ↔ twoCriterion A h i j ∨ threeCriterion A h i :=
  CyclePilotIndependentGapClassification.classify LocalSchanuel.rank A h i j hij k₀ hβ

#print axioms classify
end IntegratedIndependentGapClassification
