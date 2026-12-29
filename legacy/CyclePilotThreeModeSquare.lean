import CyclePilotProjectionRowNorm

/-! The exceptional three-mode condition quantizes dimension: the
reference spectral projector has exactly sqrt(N) nonzero entries
in the starting row, each of magnitude 1/sqrt(N). -/
noncomputable section
namespace CyclePilotThreeModeSquare
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction CyclePilotSupportedReadout CyclePilotThreeModeClassification
  CyclePilotIndependentGapClassification CyclePilotSchanuelRank CyclePilotProjectionRowNorm
variable {n : Type} [Fintype n] [DecidableEq n]

theorem row_count (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (r : RA) (hr : 0<(r:ℝ))
    (hw : specialWeights A h i e r) (he : ∀ j,endpointCondition A h i e r j) :
    let s := univ.filter fun j=>coeff A h i e j none≠0
    (s.card:ℝ)*(r:ℝ)=1 ∧ ∀ j ∈ s,‖(coeff A h i e j none:ℂ)‖^2=(r:ℝ)^2 := by
  classical
  let d := fun j=>coeff A h i e j none
  let s := univ.filter fun j=>d j≠0
  have hs (j : n) (hj : j∈s) : ‖(d j:ℂ)‖^2=(r:ℝ)^2 := by
    have hne : d j≠0 := (Finset.mem_filter.mp hj).2
    rcases he j with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact (hne h0).elim
    · exact h1
  have hsum : ∑ j,‖(d j:ℂ)‖^2=(s.card:ℝ)*(r:ℝ)^2 := by
    calc
      _ = ∑ j ∈ s,‖(d j:ℂ)‖^2 := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro j _ hj
        have hz : d j=0 := by simpa [s] using hj
        simp [hz]
      _ = ∑ j ∈ s,(r:ℝ)^2 := sum_congr rfl hs
      _ = _ := by simp
  have hrow : ∑ j,‖(d j:ℂ)‖^2=(r:ℝ) := by
    have hh := row_norm A h (e none).val i
    change ∑ j,‖(d j:ℂ)‖^2=(d i:ℂ).re at hh
    rw [show d i=realCA r from hw.1] at hh
    exact hh
  have hcnt : (s.card:ℝ)*(r:ℝ)=1 := by
    apply mul_right_cancel₀ hr.ne'
    have heq := hsum.symm.trans hrow
    linear_combination heq
  exact ⟨hcnt,hs⟩

theorem three_criterion_square (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (hc : threeCriterion A h i) :
    ∃ m : ℕ,m^2=Fintype.card n := by
  classical
  obtain ⟨r,hr,hr1,hr2,e,hw,he⟩ := hc
  obtain ⟨hcnt,_⟩ := row_count A h i e r hr hw he
  let s := univ.filter fun j=>coeff A h i e j none≠0
  change (s.card:ℝ)*(r:ℝ)=1 at hcnt
  have : Nonempty n := ⟨i⟩
  have hn : 0<(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  refine ⟨s.card,?_⟩
  have hh : (s.card:ℝ)^2*(r:ℝ)^2=1 := by
    rw [← mul_pow,hcnt,one_pow]
  rw [hr2] at hh
  field_simp [hn.ne'] at hh
  exact_mod_cast hh

theorem nonsquare_obstruction (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes A h i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ)))
    (hcard : 3≤Fintype.card (supportedModes A h i))
    (hn : ¬ ∃ m : ℕ,m^2=Fintype.card n) :
    ¬ ∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ) := by
  intro hh
  rcases (classify hSC A h i j hij k₀ hβ).mp hh with ⟨e,he⟩|he
  · have hc := Fintype.card_congr e
    rw [Fintype.card_option,Fintype.card_punit] at hc
    omega
  · exact hn (three_criterion_square A h i he)

#print axioms row_count
#print axioms three_criterion_square
#print axioms nonsquare_obstruction
end CyclePilotThreeModeSquare
