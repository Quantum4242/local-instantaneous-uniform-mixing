import CyclePilotSchanuelRank
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Connect the conventional transcendence-degree form of Schanuel to the
finite matroid-rank hypothesis. No extra transcendence assumption. -/
noncomputable section
namespace CyclePilotSchanuelAdapter
open Set AlgebraicIndependent
open scoped IntermediateField.algebraAdjoinAdjoin

theorem trdeg_adjoin_le_rank (S : Set ℂ) :
    (Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)).toENat ≤
      (matroid ℚ ℂ).eRk S := by
  let E := IntermediateField.adjoin ℚ S
  obtain ⟨B,hB⟩ := (matroid ℚ E).exists_isBase
  have hAI : AlgebraicIndependent ℚ ((↑) : B → E) :=
    matroid_indep_iff.mp hB.indep
  have hinj : Function.Injective (E.val : E → ℂ) := Subtype.val_injective
  have hAI' := hAI.map' (f := E.val) hinj
  have hI : (matroid ℚ ℂ).Indep (E.val '' B) :=
    matroid_indep_iff.mpr ((algebraicIndependent_image hinj.injOn).mp hAI')
  have hsub : E.val '' B ⊆ (matroid ℚ ℂ).closure S := by
    rintro _ ⟨x,_,rfl⟩
    rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ℚ S) x).algebraMap
  have hle := hI.encard_le_eRk_of_subset hsub
  rw [(matroid ℚ ℂ).eRk_closure_eq, hinj.injOn.encard_image, hB.encard_eq_eRank,
    ← (matroid ℚ E).toENat_cRank_eq, matroid_cRank_eq] at hle
  exact hle

def StandardSchanuel : Prop :=
  ∀ (J : Type) [Fintype J] (u : J → ℂ), LinearIndependent ℚ u →
    (Fintype.card J : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range u ∪ Set.range (fun i => Complex.exp (u i))))

theorem schanuelRank_of_standard (h : StandardSchanuel) :
    CyclePilotSchanuelRank.SchanuelRank := by
  intro J _ u hu
  have hle := Cardinal.enat_gc.monotone_u (h J u hu)
  simpa using hle.trans (trdeg_adjoin_le_rank _)

#print axioms trdeg_adjoin_le_rank
#print axioms schanuelRank_of_standard
end CyclePilotSchanuelAdapter
