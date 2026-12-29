import CyclePilotWordPhaseAlgebra
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite generation of the full lattice of exact spectral integer relations.
This gives a finite generating set, not an effective algorithm for extracting it
from arbitrary real inputs. -/
noncomputable section
namespace CyclePilotFiniteRelations
open Finset CyclePilotPhaseCriterion CyclePilotCharacterWindow CyclePilotWordPhaseAlgebra
variable {I : Type} [Fintype I]

def frequencyLinear (a : I → ℝ) : (I → ℤ) →ₗ[ℤ] ℝ :=
  ( { toFun := freq a
      map_zero' := by simp [freq]
      map_add' := freq_add a } : (I → ℤ) →+ ℝ).toIntLinearMap

def phaseLinear (z : Phase (n := I)) : (I → ℤ) →ₗ[ℤ] Additive Circle :=
  ({ toFun := fun w => Additive.ofMul (wordPhase z w)
     map_zero' := by change wordPhase z 0 = 1; simp [wordPhase]
     map_add' := by intro u v; change wordPhase z (u+v) = wordPhase z u * wordPhase z v
                    exact wordPhase_add z u v } : (I → ℤ) →+ Additive Circle).toIntLinearMap

def relationLattice (a : I → ℝ) : Submodule ℤ (I → ℤ) :=
  LinearMap.ker (frequencyLinear a)

theorem mem_relationLattice (a : I → ℝ) (w : I → ℤ) :
    w ∈ relationLattice a ↔ freq a w = 0 := Iff.rfl

theorem legal_iff_lattice (a : I → ℝ) (z : Phase (n := I)) :
    legal a z ↔ relationLattice a ≤ LinearMap.ker (phaseLinear z) := by
  rfl

theorem exists_relation_generators (a : I → ℝ) :
    ∃ S : Finset (I → ℤ), Submodule.span ℤ (↑S : Set (I → ℤ)) = relationLattice a := by
  classical
  exact IsNoetherian.noetherian (relationLattice a)

theorem legal_iff_generators (a : I → ℝ) (z : Phase (n := I))
    (S : Finset (I → ℤ)) (hS : Submodule.span ℤ (↑S : Set (I → ℤ)) = relationLattice a) :
    legal a z ↔ ∀ w ∈ S, wordPhase z w = 1 := by
  rw [legal_iff_lattice, ← hS, Submodule.span_le]
  rfl

/-- A single finite set works uniformly for all phase vectors. -/
theorem exists_finite_legal_test (a : I → ℝ) :
    ∃ S : Finset (I → ℤ), (∀ w ∈ S, freq a w = 0) ∧
      ∀ z : Phase (n := I), legal a z ↔ ∀ w ∈ S, wordPhase z w = 1 := by
  obtain ⟨S,hS⟩ := exists_relation_generators a
  refine ⟨S, ?_,fun z => legal_iff_generators a z S hS⟩
  intro w hw
  apply (mem_relationLattice a w).mp
  rw [← hS]
  exact Submodule.subset_span hw

#print axioms exists_relation_generators
#print axioms legal_iff_generators
#print axioms exists_finite_legal_test
end CyclePilotFiniteRelations
