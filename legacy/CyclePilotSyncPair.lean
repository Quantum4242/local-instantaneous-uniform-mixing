import CyclePilotTwoModeScalar

/-! A common clock follows from a symmetric off-diagonal spectral
signature. The pair is read from any edge joining two successful starts. -/
noncomputable section
namespace SyncPair
open CyclePilotTwoModeScalar

structure Clock {V M : Type} (W : M → V → V → ℝ)
    (energy : M → ℝ) (q : ℝ) (flat : ℝ → V → Prop) (i : V) where
  p : M
  r : M
  distinct : p ≠ r
  weight : ℝ
  weight_pos : 0 < weight
  weight_lt : weight < q
  feasible : q ≤ 4 * weight
  pair_values : ∀ j, i ≠ j → W p i j = weight ∧ W r i j = weight
  other_values : ∀ k j, i ≠ j → k ≠ p → k ≠ r → W k i j = 0 ∨ W k i j = q
  clock : ∀ t, distance ((energy p-energy r)*t) = q/weight → flat t i

variable {V M : Type} {W : M → V → V → ℝ} {ev : M → ℝ}
  {q : ℝ} {flat : ℝ → V → Prop}

theorem mid_iff {i : V} (C : Clock W ev q flat i) {j : V} (hij : i ≠ j) (k : M) :
    (0 < W k i j ∧ W k i j < q) ↔ k = C.p ∨ k = C.r := by
  constructor
  · intro hk
    by_cases hp : k = C.p
    · exact Or.inl hp
    by_cases hr : k = C.r
    · exact Or.inr hr
    rcases C.other_values k j hij hp hr with h | h
    · rw [h] at hk; linarith [hk.1]
    · rw [h] at hk; linarith [hk.2]
  · rintro (rfl | rfl)
    · rw [(C.pair_values j hij).1]
      exact ⟨C.weight_pos,C.weight_lt⟩
    · rw [(C.pair_values j hij).2]
      exact ⟨C.weight_pos,C.weight_lt⟩

theorem match_clocks {i j : V} (hij : i ≠ j)
    (C : Clock W ev q flat i) (D : Clock W ev q flat j)
    (symm : ∀ k u v, W k u v = W k v u) :
    (C.p = D.p ∧ C.r = D.r ∨ C.p = D.r ∧ C.r = D.p) ∧ C.weight = D.weight := by
  have hp := (mid_iff D hij.symm C.p).mp (by
    rw [← symm C.p i j]
    exact (mid_iff C hij C.p).mpr (Or.inl rfl))
  have hr := (mid_iff D hij.symm C.r).mp (by
    rw [← symm C.r i j]
    exact (mid_iff C hij C.r).mpr (Or.inr rfl))
  rcases hp with hp | hp <;> rcases hr with hr | hr
  · exact (C.distinct (hp.trans hr.symm)).elim
  · refine ⟨Or.inl ⟨hp,hr⟩,?_⟩
    calc
      C.weight = W C.p i j := (C.pair_values j hij).1.symm
      _ = W D.p j i := by rw [symm,hp]
      _ = D.weight := (D.pair_values i hij.symm).1
  · refine ⟨Or.inr ⟨hp,hr⟩,?_⟩
    calc
      C.weight = W C.p i j := (C.pair_values j hij).1.symm
      _ = W D.r j i := by rw [symm,hp]
      _ = D.weight := (D.pair_values i hij.symm).2
  · exact (C.distinct (hp.trans hr.symm)).elim

theorem common_time (S : Set V) (i : V) (hi : i ∈ S)
    (clocks : ∀ j ∈ S, Nonempty (Clock W ev q flat j))
    (symm : ∀ k u v, W k u v = W k v u)
    (inj : Function.Injective ev) (hq : 0 < q) :
    ∃ t : ℝ, 0 < t ∧ ∀ j ∈ S, flat t j := by
  classical
  let C := Classical.choice (clocks i hi)
  have hδ : ev C.p-ev C.r ≠ 0 := sub_ne_zero.mpr (inj.ne C.distinct)
  obtain ⟨t,ht,htD⟩ := distance_realize _ (q/C.weight) hδ
    (div_pos hq C.weight_pos) ((div_le_iff₀ C.weight_pos).mpr C.feasible)
  refine ⟨t,ht,?_⟩
  intro j hj
  by_cases h : i=j
  · subst j; exact C.clock t htD
  let D := Classical.choice (clocks j hj)
  have hm := match_clocks h C D symm
  apply D.clock
  rw [← hm.2]
  rcases hm.1 with ⟨hp,hr⟩ | ⟨hp,hr⟩
  · simpa [← hp,← hr] using htD
  · rw [← hr,← hp,show (ev C.r - ev C.p)*t = -((ev C.p - ev C.r)*t) by ring]
    simpa [distance,Real.cos_neg] using htD

#print axioms mid_iff
#print axioms match_clocks
#print axioms common_time
end SyncPair
