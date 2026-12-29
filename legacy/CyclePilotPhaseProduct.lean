import CyclePilotIndependentLaurent
import CyclePilotAlgebraicProjectors

/-! Independent unit phases make the product of reciprocal affine sums
transcendental over the original algebraic coefficient field. One free
coordinate suffices, and the rest are placed in an intermediate field. -/
noncomputable section
namespace CyclePilotPhaseProduct
open Finset Complex IntermediateField CyclePilotPhaseCriterion
  CyclePilotSpectralInput CyclePilotPhaseField CyclePilotIndependentLaurent
open scoped ComplexConjugate

variable {J : Type} [Fintype J] [Nonempty J]

theorem independent_product_transcendental
    (z : Phase (n := J)) (hz : AlgebraicIndependent CA (fun j => (z j : ℂ)))
    (a₀ : RA) (h₀ : a₀ ≠ 0) (a : J → RA) (ha : ∀ j, a j ≠ 0) :
    Transcendental CA
      ((((a₀ : ℝ) : ℂ) + ∑ j, ((a j : ℝ) : ℂ)*(z j : ℂ)) *
       (((a₀ : ℝ) : ℂ) + ∑ j, ((a j : ℝ) : ℂ)/(z j : ℂ))) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty J›
  let S : Set J := {i}ᶜ
  let F := IntermediateField.adjoin CA ((fun j => (z j : ℂ)) '' S)
  let Z : {j : J // j ≠ i} → F := fun j =>
    ⟨z j.val,IntermediateField.subset_adjoin _ _ ⟨j.val,j.property,rfl⟩⟩
  let aF : J → F := fun j => algebraMap CA F (realCA (a j))
  let cF : F := algebraMap CA F (realCA a₀)
  let A : F := cF + ∑ j : {j : J // j ≠ i}, aF j.val * Z j
  let B : F := cF + ∑ j : {j : J // j ≠ i}, aF j.val / Z j
  have hu : AlgebraicIndependent CA (fun j : {j : J // j ≠ i} => (z j.val : ℂ)) :=
    hz.comp Subtype.val Subtype.val_injective
  have hAcoe : (A : ℂ) = ((a₀ : ℝ) : ℂ) +
      ∑ j : {j : J // j ≠ i}, ((a j.val : ℝ) : ℂ)*(z j.val : ℂ) := by
    change (algebraMap F ℂ) A = _
    rw [show A = cF + ∑ j : {j : J // j ≠ i}, aF j.val * Z j from rfl,map_add,map_sum]
    rfl
  have hBcoe : (B : ℂ) = ((a₀ : ℝ) : ℂ) +
      ∑ j : {j : J // j ≠ i}, ((a j.val : ℝ) : ℂ)/(z j.val : ℂ) := by
    change (algebraMap F ℂ) B = _
    rw [show B = cF + ∑ j : {j : J // j ≠ i}, aF j.val / Z j from rfl,map_add,map_sum]
    rfl
  have hA : A ≠ 0 := by
    intro he
    have hh := affine_eval_nonzero (fun j : {j : J // j ≠ i} => (z j.val : ℂ)) hu
      (realCA a₀) (CyclePilotAlgebraicProjectors.realCA_injective.ne h₀)
      (fun j => realCA (a j.val))
    apply hh
    change ((a₀ : ℝ) : ℂ) + ∑ j : {j : J // j ≠ i}, ((a j.val : ℝ) : ℂ)*(z j.val : ℂ) = 0
    rw [← hAcoe,he]
    rfl
  have hB : B ≠ 0 := by
    have he : (B : ℂ) = conj (A : ℂ) := by
      rw [hAcoe,hBcoe,map_add,map_sum,Complex.conj_ofReal]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [map_mul,Complex.conj_ofReal,← Circle.coe_inv_eq_conj, Circle.coe_inv,div_eq_mul_inv]
    intro hB0
    apply hA
    apply Subtype.ext
    apply (starRingEnd ℂ).injective
    rw [← he,hB0]
    change (0 : ℂ) = conj 0
    simp
  have haF : aF i ≠ 0 := by
    intro h
    have he := (algebraMap CA F).injective (by simpa [aF] using h)
    exact ha i (CyclePilotAlgebraicProjectors.realCA_injective (he.trans (show (0 : CA) = realCA 0 from rfl)))
  have hy : Transcendental F (z i : ℂ) :=
    transcendental_intermediate (fun j => (z j : ℂ)) hz S i (by simp [S])
  have ht := phase_product_transcendental (K:=F) (aF i) A B haF hA hB (z i : ℂ) hy (Circle.coe_ne_zero _)
  have ht' := ht.restrictScalars (algebraMap CA F).injective
  change Transcendental CA (((A:ℂ) + ((a i:ℝ):ℂ)*(z i:ℂ))*
    ((B:ℂ) + ((a i:ℝ):ℂ)/(z i:ℂ))) at ht'
  have hsum1 : (∑ j ∈ univ.erase i, ((a j : ℝ) : ℂ)*(z j : ℂ)) =
      ∑ j : {j : J // j ≠ i}, ((a j.val : ℝ) : ℂ)*(z j.val : ℂ) := by
    exact sum_subtype _ (by simp) _
  have hsum2 : (∑ j ∈ univ.erase i, ((a j : ℝ) : ℂ)/(z j : ℂ)) =
      ∑ j : {j : J // j ≠ i}, ((a j.val : ℝ) : ℂ)/(z j.val : ℂ) := by
    exact sum_subtype _ (by simp) _
  rw [hAcoe,hBcoe,add_assoc,add_assoc,← hsum1,← hsum2,
    sum_erase_add _ _ (mem_univ i),sum_erase_add _ _ (mem_univ i)] at ht'
  exact ht'

#print axioms independent_product_transcendental
end CyclePilotPhaseProduct
