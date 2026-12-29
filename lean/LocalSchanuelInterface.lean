module
public import CyclePilotSchanuelAdapter

@[expose] public section

/-! Exact interface to OpenAI's checked theorem at openai/math commit
0a7d702ba75d, OAI.NumberTheory.Transcendence.schanuel.
The theorem parameter below has that exact type; it is not an axiom.
A separately built dependency can discharge this parameter by direct
application, after the Lean/Mathlib versions are aligned. -/
noncomputable section
namespace LocalSchanuelInterface

def PublishedSchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem standard_of_published (h : PublishedSchanuel) :
    CyclePilotSchanuelAdapter.StandardSchanuel := by
  intro J _ u hu
  let e := Fintype.equivFin J
  let z := u ∘ e.symm
  have hz : LinearIndependent ℚ z := hu.comp _ e.symm.injective
  have hr : Set.range z = Set.range u := by
    simp [z, Set.range_comp, e.symm.surjective.range_eq]
  have hexp : Set.range (Complex.exp ∘ z) = Set.range (fun i => Complex.exp (u i)) := by
    rw [Set.range_comp, hr, ← Set.range_comp]
    rfl
  have hh := h (Fintype.card J) z hz
  have heq : Set.range z ∪ Set.range (Complex.exp ∘ z) =
      Set.range u ∪ Set.range (fun i => Complex.exp (u i)) := congrArg₂ (· ∪ ·) hr hexp
  have htr := congrArg (fun S : Set ℂ => Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) heq
  exact hh.trans_eq htr

theorem rank_of_published (h : PublishedSchanuel) : CyclePilotSchanuelRank.SchanuelRank :=
  CyclePilotSchanuelAdapter.schanuelRank_of_standard (standard_of_published h)

#print axioms standard_of_published
#print axioms rank_of_published
end LocalSchanuelInterface
