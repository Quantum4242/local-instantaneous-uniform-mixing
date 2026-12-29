import CyclePilotThreeModePhase
import CyclePilotSupportedReadout

/-! Reusable three-mode physical coefficient readout and positivity. -/
noncomputable section
namespace CyclePilotThreeModeReadout
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction CyclePilotSupportedReadout CyclePilotPhaseCriterion
  CyclePilotReturnContradiction CyclePilotAffineProducts

variable {n : Type} [Fintype n] [DecidableEq n]

def gaps (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) : Fin 2→RA :=
  fun k=>(e (some k)).val.val-(e none).val.val

theorem gap_eq (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k : Fin 2) :
    ((e (some k)).val.val:ℝ)=((e none).val.val:ℝ)+(gaps A h i e k:ℝ) := by
  change _ = _ + (((e (some k)).val.val:ℝ)-((e none).val.val:ℝ))
  ring

theorem row_three (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (t : ℝ) :
    ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2 =
      ‖(coeff A h i e j none:ℂ)+(coeff A h i e j (some 0):ℂ)*
        (timePhase (fun k=>(gaps A h i e k:ℝ)) t 0:ℂ)+
        (coeff A h i e j (some 1):ℂ)*(timePhase (fun k=>(gaps A h i e k:ℝ)) t 1:ℂ)‖^2 := by
  rw [relative_norm A h i j e (gaps A h i e) (gap_eq A h i e) t]
  unfold forward
  rw [Fintype.sum_option,Fin.sum_univ_two]
  simp only [modePhase,Option.elim,Circle.coe_one,mul_one]
  congr 2
  ring

theorem coeff_three_sum (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) :
    coeff A h i e j none + coeff A h i e j (some 0)+coeff A h i e j (some 1)=
      (if i=j then 1 else 0 : CA) := by
  have hs := coeff_sum A h i j e
  rw [Fintype.sum_option,Fin.sum_univ_two] at hs
  linear_combination hs

theorem return_positive (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i : n) (k : supportedModes A h i) :
    ∃ a : RA, 0<(a:ℝ) ∧ realCA a=projector A h k.val i i := by
  obtain ⟨a,ha⟩ := CyclePilotPhysicalUniformGap.projector_return_real A h k.val i
  refine ⟨a,?_,ha⟩
  let P := complexMatrix (projector A h k.val)
  obtain ⟨hP,hP2⟩ := projector_orthogonal A h k.val
  have he : ∑ v,P i v*star (P i v)=P i i := by
    have hh := congrArg (fun M : Matrix n n ℂ=>M i i) hP2
    change (P*P) i i=P i i at hh
    rw [Matrix.mul_apply] at hh
    calc
      _ = ∑ v,P i v*P v i := by
        apply sum_congr rfl
        intro v _
        rw [hP.apply v i]
      _ = _ := hh
  have hre : P i i=((a:ℝ):ℂ) := congrArg Subtype.val ha.symm
  rw [hre] at he
  have hs : ∑ v,Complex.normSq (P i v)=(a:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    change (∑ v,P i v*(starRingEnd ℂ) (P i v))=((a:ℝ):ℂ) at he
    simpa only [← Complex.mul_conj] using he
  have hnon : 0≤(a:ℝ) := hs ▸ sum_nonneg (fun v _=>Complex.normSq_nonneg (P i v))
  have hn : a≠0 := by
    intro hz
    have hh := (mem_supportedModes A h i k.val).mp k.property
    apply hh
    rw [← ha,hz]
    rfl
  exact lt_of_le_of_ne hnon (by intro h0; apply hn; exact Subtype.ext h0.symm)

theorem return_weights (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i : n) (e : Option (Fin 2) ≃ supportedModes A h i) :
    ∃ a : Option (Fin 2)→RA, (∀ k,0<(a k:ℝ)) ∧
      (∀ k, realCA (a k)=coeff A h i e i k) := by
  choose a hp he using fun k : Option (Fin 2)=>return_positive A h i (e k)
  exact ⟨a,hp,he⟩

theorem uniform_positive_radius (i j : n) (hij : i≠j) :
    ∃ r : RA, 0<(r:ℝ) ∧ (r:ℝ)<1 ∧ (r:ℝ)^2=1/(Fintype.card n:ℝ) := by
  obtain ⟨b,hb,hs⟩ := uniform_radius i
  have hN : 1<Fintype.card n := Fintype.one_lt_card_iff.mpr ⟨i,j,hij⟩
  have hn : 1<(Fintype.card n:ℝ) := by exact_mod_cast hN
  have hlt : 1/(Fintype.card n:ℝ)<1 := (div_lt_one (by linarith)).mpr hn
  have hbn : (b:ℝ)≠0 := fun he=>hb (Subtype.ext he)
  rcases lt_or_gt_of_ne hbn with h|h
  · refine ⟨-b,?_,?_,?_⟩
    · change 0< -(b:ℝ); linarith
    · change -(b:ℝ)<1; nlinarith [hs, hlt]
    · change (-(b:ℝ))^2=_; simpa using hs
  · refine ⟨b,h,?_,hs⟩
    nlinarith [hs, hlt]

#print axioms row_three
#print axioms coeff_three_sum
#print axioms return_positive
#print axioms return_weights
#print axioms uniform_positive_radius
end CyclePilotThreeModeReadout
