import CyclePilotSupportedReadout

/-! Zero supported modes are impossible. With one supported mode,
the physical starting row changes only by a global phase. -/
noncomputable section
namespace CyclePilotOneModePhysical
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction

variable {n : Type} [Fintype n] [DecidableEq n]

theorem support_nonempty (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n) :
    0 < Fintype.card (supportedModes A h i) := by
  by_contra hn
  have hzero : Fintype.card (supportedModes A h i)=0 := Nat.eq_zero_of_not_pos hn
  haveI : IsEmpty (supportedModes A h i) := Fintype.card_eq_zero_iff.mp hzero
  have he := spectral_resolution_supported A h i i 0
  rw [show CyclePilotMatrix.evolution (complexMatrix A) 0=1 by simp [CyclePilotMatrix.evolution],
      Matrix.one_apply] at he
  simp at he

theorem one_mode_stays (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (hij : i≠j) (hc : Fintype.card (supportedModes A h i)=1) (t : ℝ) :
    CyclePilotMatrix.evolution (complexMatrix A) t i j=0 := by
  classical
  obtain ⟨k,hk⟩ := Fintype.card_eq_one_iff.mp hc
  have hs (f : supportedModes A h i→ℂ) : ∑ r,f r=f k := by
    apply Fintype.sum_eq_single k
    intro r hr
    exact (hr (hk r)).elim
  have h0 := spectral_resolution_supported A h i j 0
  rw [show CyclePilotMatrix.evolution (complexMatrix A) 0=1 by simp [CyclePilotMatrix.evolution],
    Matrix.one_apply,if_neg hij,hs] at h0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h0
  rw [spectral_resolution_supported A h i j t,hs,← h0,zero_mul]

theorem one_mode_no_uniform (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (hij : i≠j) (hc : Fintype.card (supportedModes A h i)=1) :
    ¬ ∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2 =
      1/(Fintype.card n:ℝ) := by
  rintro ⟨t,ht,ha⟩
  have hj := ha j
  rw [one_mode_stays A h i j hij hc t,norm_zero,zero_pow two_ne_zero] at hj
  have : Nonempty n := ⟨i⟩
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  exact (one_div_pos.mpr hn).ne' hj.symm

#print axioms support_nonempty
#print axioms one_mode_stays
#print axioms one_mode_no_uniform
end CyclePilotOneModePhysical
