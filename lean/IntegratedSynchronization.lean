module
public import LocalSchanuel
public import CyclePilotSyncPhysical
public import IntegratedColumnClassification
public section
noncomputable section
namespace IntegratedSynchronization
open CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
open scoped Matrix

theorem synchronized_rows {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n CA)
    (h : (complexMatrix A).IsHermitian) (S : Set n) (i : n) (hi : i∈S)
    (hn : 1<Fintype.card n)
    (hind : ∀ j∈S, ∃ k₀ : supportedModes A h j,
      LinearIndependent ℚ (fun k : {k : supportedModes A h j // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∀ j∈S, ∃ t : ℝ, 0<t ∧ SyncPhysical.Flat A t j) ↔
      ∃ t : ℝ, 0<t ∧ ∀ j∈S, SyncPhysical.Flat A t j :=
  SyncPhysical.synchronized LocalSchanuel.rank A h S i hi hn hind

theorem synchronized_columns {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (S : Set n) (i : n) (hi : i∈S) (hn : 1<Fintype.card n)
    (hind : ∀ j∈S, ∃ k₀ : supportedModes Aᵀ
      (IntegratedColumnClassification.transpose_hermitian A h) j,
      LinearIndependent ℚ (fun k : {k : supportedModes Aᵀ
      (IntegratedColumnClassification.transpose_hermitian A h) j // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∀ j∈S, ∃ t : ℝ,0<t ∧ ∀ v,
      ‖CyclePilotMatrix.evolution (complexMatrix A) t v j‖^2=1/(Fintype.card n:ℝ)) ↔
      ∃ t : ℝ,0<t ∧ ∀ j∈S,∀ v,
      ‖CyclePilotMatrix.evolution (complexMatrix A) t v j‖^2=1/(Fintype.card n:ℝ) := by
  have hh := synchronized_rows Aᵀ
    (IntegratedColumnClassification.transpose_hermitian A h) S i hi hn hind
  simpa only [SyncPhysical.Flat, IntegratedColumnClassification.evolution_transpose,
    Matrix.transpose_apply] using hh

#print axioms synchronized_rows
#print axioms synchronized_columns
end IntegratedSynchronization
