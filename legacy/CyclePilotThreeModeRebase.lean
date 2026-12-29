import CyclePilotThreeModeReadout

/-! Changing the reference mode is an invertible integer change of
the two relative gaps, so preserves rational linear independence. -/
noncomputable section
namespace CyclePilotThreeModeRebase
open CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotThreeModeReadout

variable {n : Type} [Fintype n] [DecidableEq n]

theorem independent_shift0 (x y : ℝ) (h : LinearIndependent ℚ ![x,y]) :
    LinearIndependent ℚ ![-x,y-x] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t he
  have hh : (-s-t) • x+t • y=0 := by
    convert he using 1
    module
  obtain ⟨hs,ht⟩ := h (-s-t) t hh
  exact ⟨by linarith,ht⟩

theorem independent_shift1 (x y : ℝ) (h : LinearIndependent ℚ ![x,y]) :
    LinearIndependent ℚ ![x-y,-y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t he
  have hh : s • x+(-s-t) • y=0 := by
    convert he using 1
    module
  obtain ⟨hs,ht⟩ := h s (-s-t) hh
  exact ⟨hs,by linarith⟩

def rebase (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k : Fin 2) : Option (Fin 2) ≃ supportedModes A h i :=
  (Equiv.swap none (some k)).trans e

theorem rebase_none (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k : Fin 2) :
    rebase A h i e k none=e (some k) := by simp [rebase]

theorem rebase_selected (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k : Fin 2) :
    rebase A h i e k (some k)=e none := by simp [rebase]

theorem rebase_other (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k l : Fin 2) (hkl : l≠k) :
    rebase A h i e k (some l)=e (some l) := by
  simp [rebase,Equiv.swap_apply_def,hkl]

theorem rebase_independent (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (k : Fin 2)
    (hind : LinearIndependent ℚ (fun l=>(gaps A h i e l:ℝ))) :
    LinearIndependent ℚ (fun l=>(gaps A h i (rebase A h i e k) l:ℝ)) := by
  let x := (gaps A h i e 0:ℝ)
  let y := (gaps A h i e 1:ℝ)
  have hind' : LinearIndependent ℚ ![x,y] := by
    convert hind using 1
    funext l
    fin_cases l <;> rfl
  fin_cases k
  · change LinearIndependent ℚ (fun l=>(gaps A h i (rebase A h i e 0) l:ℝ))
    have he : (fun l=>(gaps A h i (rebase A h i e 0) l:ℝ))= ![-x,y-x] := by
      funext l
      fin_cases l
      · change (((rebase A h i e 0 (some 0)).val.val:ℝ)-((rebase A h i e 0 none).val.val:ℝ)) =
          -(((e (some 0)).val.val:ℝ)-((e none).val.val:ℝ))
        rw [rebase_selected,rebase_none]
        ring
      · change (((rebase A h i e 0 (some 1)).val.val:ℝ)-((rebase A h i e 0 none).val.val:ℝ)) =
          (((e (some 1)).val.val:ℝ)-((e none).val.val:ℝ))-(((e (some 0)).val.val:ℝ)-((e none).val.val:ℝ))
        rw [rebase_other A h i e 0 1 (by decide),rebase_none]
        ring
    rw [he]
    exact independent_shift0 x y hind'
  · change LinearIndependent ℚ (fun l=>(gaps A h i (rebase A h i e 1) l:ℝ))
    have he : (fun l=>(gaps A h i (rebase A h i e 1) l:ℝ))= ![x-y,-y] := by
      funext l
      fin_cases l
      · change (((rebase A h i e 1 (some 0)).val.val:ℝ)-((rebase A h i e 1 none).val.val:ℝ)) =
          (((e (some 0)).val.val:ℝ)-((e none).val.val:ℝ))-(((e (some 1)).val.val:ℝ)-((e none).val.val:ℝ))
        rw [rebase_other A h i e 1 0 (by decide),rebase_none]
        ring
      · change (((rebase A h i e 1 (some 1)).val.val:ℝ)-((rebase A h i e 1 none).val.val:ℝ)) =
          -(((e (some 1)).val.val:ℝ)-((e none).val.val:ℝ))
        rw [rebase_selected,rebase_none]
        ring
    rw [he]
    exact independent_shift1 x y hind'

#print axioms independent_shift0
#print axioms independent_shift1
#print axioms rebase_independent
end CyclePilotThreeModeRebase
