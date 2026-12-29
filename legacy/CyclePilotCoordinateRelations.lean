import CyclePilotFiniteRelations
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Integer kernel certificate bridge from rationally independent
spectral coordinates supplied with a common nonzero denominator.
This verifies the reduction to integer linear algebra, but is not an
implementation of number-field coordinate extraction or Smith reduction. -/
noncomputable section
namespace CyclePilotCoordinateRelations
open Finset CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotFiniteRelations
  CyclePilotWordPhaseAlgebra
variable {I J : Type} [Fintype I] [Fintype J]

def integerRows (A : I → J → ℤ) (w : I → ℤ) : J → ℤ :=
  fun j => ∑ i,w i*A i j

def integerLinear (A : I → J → ℤ) : (I → ℤ) →ₗ[ℤ] (J → ℤ) :=
  ({ toFun := integerRows A
     map_zero' := by funext j; simp [integerRows]
     map_add' := by intro u v; funext j; simp [integerRows,add_mul,sum_add_distrib] } :
    (I → ℤ) →+ (J → ℤ)).toIntLinearMap

theorem denominator_freq (a : I → ℝ) (b : J → ℝ) (A : I → J → ℤ) (d : ℤ)
    (hA : ∀ i,(d : ℝ)*a i=∑ j,(A i j : ℝ)*b j) (w : I → ℤ) :
    (d : ℝ)*freq a w = ∑ j,(integerRows A w j : ℝ)*b j := by
  classical
  unfold freq integerRows
  simp_rw [mul_sum,show ∀ i,(d:ℝ)*((w i:ℝ)*a i)=(w i:ℝ)*((d:ℝ)*a i) by intro; ring,
    hA,mul_sum,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

/-- Clearing one denominator and expanding in a genuine rational
independent family computes the full integral relation lattice,
not merely a finite-index sublattice. -/
theorem relation_iff_integer_rows (a : I → ℝ) (b : J → ℝ) (A : I → J → ℤ)
    (d : ℤ) (hd : d ≠ 0) (hB : LinearIndependent ℚ b)
    (hA : ∀ i,(d : ℝ)*a i=∑ j,(A i j : ℝ)*b j) (w : I → ℤ) :
    freq a w=0 ↔ ∀ j,integerRows A w j=0 := by
  have h := denominator_freq a b A d hA w
  constructor
  · intro hf
    have hz : ∑ j,integerRows A w j • b j = 0 := by
      rw [hf,mul_zero] at h
      simpa [zsmul_eq_mul] using h.symm
    have hZ : LinearIndependent ℤ b := hB.restrict_scalars' ℤ
    exact Fintype.linearIndependent_iff.mp hZ _ hz
  · intro hzero
    have hz : (d : ℝ)*freq a w=0 := by simpa [hzero] using h
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    exact (mul_eq_zero.mp hz).resolve_left hdR

theorem relationLattice_eq_integerKer (a : I → ℝ) (b : J → ℝ) (A : I → J → ℤ)
    (d : ℤ) (hd : d ≠ 0) (hB : LinearIndependent ℚ b)
    (hA : ∀ i,(d : ℝ)*a i=∑ j,(A i j : ℝ)*b j) :
    relationLattice a = LinearMap.ker (integerLinear A) := by
  ext w
  rw [mem_relationLattice,relation_iff_integer_rows a b A d hd hB hA]
  change (∀ j,integerRows A w j=0) ↔ integerRows A w=0
  exact ⟨fun h=>funext h,fun h j=>congrFun h j⟩

/-- A generating-set certificate for the ordinary integer kernel
suffices for the exact legal-phase test. Saturation cannot be skipped. -/
theorem legal_of_integer_kernel_certificate (a : I → ℝ) (b : J → ℝ) (A : I → J → ℤ)
    (d : ℤ) (hd : d ≠ 0) (hB : LinearIndependent ℚ b)
    (hA : ∀ i,(d : ℝ)*a i=∑ j,(A i j : ℝ)*b j)
    (S : Finset (I → ℤ))
    (hS : Submodule.span ℤ (↑S : Set (I → ℤ)) = LinearMap.ker (integerLinear A))
    (z : Phase (n := I)) :
    legal a z ↔ ∀ w ∈ S,wordPhase z w=1 := by
  apply legal_iff_generators a z S
  rw [hS,relationLattice_eq_integerKer a b A d hd hB hA]

#print axioms denominator_freq
#print axioms relation_iff_integer_rows
#print axioms relationLattice_eq_integerKer
#print axioms legal_of_integer_kernel_certificate
end CyclePilotCoordinateRelations
