import CyclePilotRealHamiltonian

/-! Actual absolute-gap representatives for real-diagonalized matrices.
This removes hand-supplied coverage and word-frequency conditions. -/
noncomputable section
namespace CyclePilotHamiltonianGaps
open Finset CyclePilotCosineAlgebra CyclePilotCharacterWindow CyclePilotWindowConnect
  CyclePilotRealHamiltonian CyclePilotPhaseSynthesis CyclePilotGeneralReadout

variable {n : Type} [Fintype n] [DecidableEq n]

def gapFrequencies (lam : n → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (n × n)).image (fun rs => |lam rs.1 - lam rs.2|)).filter (fun v => 0 < v)

omit [DecidableEq n] in
theorem gap_mem (lam : n → ℝ) (r s : n) (h : lam r-lam s ≠ 0) :
    |lam r-lam s| ∈ gapFrequencies lam := by
  apply mem_filter.mpr
  exact ⟨mem_image.mpr ⟨(r,s),mem_univ _,rfl⟩, abs_pos.mpr h⟩

theorem mixing_coverage (U : (Matrix n n ℝ)ˣ) (lam : n → ℝ) (ij : n × n)
    (p : Raw) (hp : p ∈ mixingTerms U lam ij) (hn : p.2 ≠ 0) :
    |p.2| ∈ gapFrequencies lam := by
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,he⟩ := List.mem_map.mp hq
  rw [← he] at hn ⊢
  exact gap_mem lam r s hn

omit [DecidableEq n] in
/-- Each required finite positive gap is represented by an integer word
in the actual real eigenvalue list. -/
theorem gap_word (lam : n → ℝ) (v : ℝ) (hv : v ∈ gapFrequencies lam) :
    ∃ w : n → ℤ, freq lam w = v := by
  obtain ⟨hm,hpos⟩ := mem_filter.mp hv
  obtain ⟨⟨r,s⟩,hrs,he⟩ := mem_image.mp hm
  by_cases h : 0 ≤ lam r-lam s
  · refine ⟨singleWord r 1-singleWord s 1, ?_⟩
    rw [abs_of_nonneg h] at he
    rw [freq_sub, freq_single, freq_single]
    push_cast
    linarith
  · refine ⟨singleWord s 1-singleWord r 1, ?_⟩
    rw [freq_sub, freq_single, freq_single]
    rw [abs_of_neg (lt_of_not_ge h)] at he
    push_cast
    linarith

def gapWord (lam : n → ℝ) (v : ℝ) : n → ℤ :=
  if h : v ∈ gapFrequencies lam then Classical.choose (gap_word lam v h) else 0

omit [DecidableEq n] in
theorem gapWord_frequency (lam : n → ℝ) (v : ℝ) (hv : v ∈ gapFrequencies lam) :
    freq lam (gapWord lam v) = v := by
  simp only [gapWord, dite_eq_left hv]
  exact Classical.choose_spec (gap_word lam v hv)

variable {G J : Type*} [AddCommGroup G] [Fintype J]

/-- The actual spectral pair terms and required frequency set are built
automatically from the witness. Only label soundness, strict slack,
and linear target equations remain. -/
theorem finite_spectral_phase_law (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ)
    (lam : n → ℝ)
    (hH : H = (U : Matrix n n ℝ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℝ))
    (g : n → G) (hs : sound lam g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqm : ∑ j, q j = 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (desired : n × n → ℝ)
    (htarget : ∀ ij, ((mixingTerms U lam ij).map (fun p => p.1 *
      (if p.2 = 0 then 1 else target g χ q ε (gapWord lam) |p.2|))).sum = desired ij) :
    SamplingLaw (mixing H) desired :=
  physical_phase_law H U lam hH lam g hs χ q hq hqm ε hε hε1
    (gapFrequencies lam) (gapWord lam) (fun _ hv => (mem_filter.mp hv).2)
    (gapWord_frequency lam) desired (mixing_coverage U lam) htarget

#print axioms gap_word
#print axioms gapWord_frequency
#print axioms finite_spectral_phase_law
end CyclePilotHamiltonianGaps
