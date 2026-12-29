import CyclePilotTwoModeScalar

/-! Three-mode discriminant boundary. The only way that both of the
coprime discriminant factors can lose squarefreeness is that two of
the positive return weights coincide and the third is the target
amplitude. This is the algebraic boundary, not yet the full hit test. -/
noncomputable section
namespace CyclePilotThreeModeDegeneracy

theorem both_degenerate (a b c r : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hr : 0<r)
    (hp : 4*(a*c)^2-(a^2+c^2-(b+r)^2)^2=0)
    (hm : 4*(a*c)^2-(a^2+c^2-(b-r)^2)^2=0) :
    (b=a ∧ r=c) ∨ (b=c ∧ r=a) := by
  have hfactor (x : ℝ) (hx : 4*(a*c)^2-(a^2+c^2-x)^2=0) :
      x=(a+c)^2 ∨ x=(a-c)^2 := by
    have h : (x-(a+c)^2)*(x-(a-c)^2)=0 := by
      linear_combination -hx
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hbig : (b-r)^2 < (b+r)^2 := by nlinarith [mul_pos hb hr]
  have hsmall : (a-c)^2 < (a+c)^2 := by nlinarith [mul_pos ha hc]
  have hp' := hfactor ((b+r)^2) hp
  have hm' := hfactor ((b-r)^2) hm
  have hsum2 : (b+r)^2=(a+c)^2 := by
    rcases hp' with h|h
    · exact h
    · rcases hm' with g|g <;> linarith
  have hdiff2 : (b-r)^2=(a-c)^2 := by
    rcases hm' with h|h
    · linarith
    · exact h
  have hsum : b+r=a+c := by
    have hz : (b+r-(a+c))*(b+r+(a+c))=0 := by linear_combination hsum2
    rcases mul_eq_zero.mp hz with h|h
    · linarith
    · linarith
  have hprod : b*r=a*c := by nlinarith [hsum2,hdiff2]
  have hz : (b-a)*(b-c)=0 := by
    calc
      _ = b*(b+r-a-c)-(b*r-a*c) := by ring
      _ = 0 := by rw [hprod,show b+r-a-c=0 by linarith]; ring
  rcases mul_eq_zero.mp hz with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem both_degenerate_iff (a b c r : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hr : 0<r) :
    (4*(a*c)^2-(a^2+c^2-(b+r)^2)^2=0 ∧
      4*(a*c)^2-(a^2+c^2-(b-r)^2)^2=0) ↔
    (b=a ∧ r=c) ∨ (b=c ∧ r=a) := by
  constructor
  · rintro ⟨hp,hm⟩
    exact both_degenerate a b c r ha hb hc hr hp hm
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

#print axioms both_degenerate
#print axioms both_degenerate_iff
end CyclePilotThreeModeDegeneracy
