import CyclePilotTransverseHit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A nonzero directional derivative of a real factor at a zero implies
the local transverse bracket required by the exact-hit closure topology. -/
noncomputable section
namespace CyclePilotDerivativeHit
open Set Filter CyclePilotPhaseCriterion CyclePilotTransverseHit
open scoped Topology
variable {I : Type} [Fintype I]

theorem flow_zero (a : I → ℝ) (z : Phase (n := I)) :
    flow a z 0 = z := by
  funext i
  simp [flow,timePhase]

theorem crossing_of_pos_derivative (a : I → ℝ) (f : Phase (n := I) → ℝ)
    (z : Phase (n := I)) (hz : f z = 0) (d : ℝ) (hd : 0 < d)
    (hD : HasDerivAt (fun s=>f (flow a z s)) d 0) : Crossing a f z := by
  let F := fun s : ℝ=>f (flow a z s)
  have h0 : F 0 = 0 := by simpa [F,flow_zero] using hz
  have ht : ∀ᶠ s in 𝓝[≠] (0:ℝ), 0 < s⁻¹ * F s := by
    have H := hD.tendsto_slope_zero.eventually (Ioi_mem_nhds hd)
    simpa [F,zero_add,h0,flow_zero,hz,smul_eq_mul] using H
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  have hflow : Continuous (fun s : ℝ=>flow a z s) :=
    continuous_const.mul (timePhase_continuous a)
  intro ε hε
  obtain ⟨η,hη,hnear⟩ := Metric.continuousAt_iff.mp (hflow.continuousAt (x := 0)) ε hε
  let r := min δ η / 2
  have hr : 0<r := by dsimp [r]; positivity
  have hrδ : r<δ := by dsimp [r]; linarith [min_le_left δ η]
  have hrη : r<η := by dsimp [r]; linarith [min_le_right δ η]
  have hp : 0<r⁻¹*F r := hsmall (show dist r 0 < δ by simpa [Real.dist_eq,abs_of_pos hr] using hrδ)
    (by simpa using hr.ne')
  have hn : 0<(-r)⁻¹*F (-r) := hsmall (show dist (-r) 0 < δ by simpa [Real.dist_eq,abs_of_pos hr] using hrδ)
    (by simp [hr.ne'])
  have hfpos : 0<F r := by
    rcases mul_pos_iff.mp hp with ⟨_,h⟩ | ⟨h,_⟩
    · exact h
    · linarith [inv_pos.mpr hr]
  have hfneg : F (-r)<0 := by
    rcases mul_pos_iff.mp hn with ⟨h,_⟩ | ⟨_,h⟩
    · have hi := inv_lt_zero.mpr (neg_neg_of_pos hr)
      linarith
    · exact h
  refine ⟨-r,r,by linarith,hfneg,hfpos,?_⟩
  intro s hs
  have hdist : dist s 0 < η := by
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  simpa only [flow_zero] using hnear hdist

/-- Explicit algebraic cover target: real zero factors with a nonzero
derivative along the frequency flow. -/
def transverseRoots {J : Type} (a : I → ℝ) (f : J → Phase (n := I) → ℝ) :
    Set (Phase (n := I)) :=
  {z | legal a z ∧ ∃ j d, f j z=0 ∧ d≠0 ∧ HasDerivAt (fun s=>f j (flow a z s)) d 0}

/-- Under a verified zero-factor implication and actual-hit derivative
cover, exact temporal hit closure equals the closure of the transverse
factor zero set. All sign orientations are handled automatically. -/
theorem derivative_hit_closure {J : Type} (a : I → ℝ) (f : J → Phase (n := I) → ℝ)
    (P : Phase (n := I) → Prop) (B : ℝ) (hB : 0≤B)
    (hf : ∀ j,Continuous (f j))
    (hfactor : ∀ j z,f j z=0 → P z)
    (hcover : actualHits a P B ⊆ transverseRoots a f) :
    closure (actualHits a P B)=closure (transverseRoots a f) := by
  apply le_antisymm (closure_mono hcover)
  apply closure_minimal _ isClosed_closure
  rintro z ⟨hz,j,d,hzero,hd,hD⟩
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hcross := crossing_of_pos_derivative a (fun x=> -f j x) z (by simp [hzero]) (-d) (by linarith) hD.neg
    have h := crossing_in_actual_closure a (fun x=> -f j x) (hf j).neg z hz hcross B hB
    apply closure_mono _ h
    rintro y ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,hfactor j _ (neg_eq_zero.mp ht.2)⟩,rfl⟩
  · have hcross := crossing_of_pos_derivative a (f j) z hzero d hp hD
    have h := crossing_in_actual_closure a (f j) (hf j) z hz hcross B hB
    apply closure_mono _ h
    rintro y ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,hfactor j _ ht.2⟩,rfl⟩

#print axioms crossing_of_pos_derivative
#print axioms derivative_hit_closure
end CyclePilotDerivativeHit
