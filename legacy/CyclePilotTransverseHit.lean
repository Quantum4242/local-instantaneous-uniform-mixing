import CyclePilotOrbitClosure

/-! Topological local root-hit closure bridge. Algebraic factor coverage
and transverse-sign premises are explicit, not postulated globally. -/
noncomputable section
namespace CyclePilotTransverseHit
open Set Finset CyclePilotOrbitClosure CyclePilotPhaseCriterion CyclePilotApproxCriterion
variable {I : Type} [Fintype I]

def flow (a : I→ℝ) (z : Phase (n:=I)) (s : ℝ) : Phase (n:=I) :=
  z * timePhase a s

theorem flow_time (a : I→ℝ) (t s : ℝ) :
    flow a (timePhase a t) s = timePhase a (t+s) := by
  funext i
  simp [flow,timePhase,Pi.mul_apply,mul_add,Circle.exp_add]

theorem timePhase_continuous (a : I→ℝ) : Continuous (timePhase a) :=
  continuous_pi fun i=>Circle.exp.continuous.comp (continuous_const_mul _)

theorem flow_near (a : I→ℝ) (z y : Phase (n:=I)) (s ε : ℝ)
    (he : 0<ε) (h : dist y z<ε) : dist (flow a y s) (flow a z s)<ε := by
  rw [dist_pi_lt_iff he] at h ⊢
  intro i
  have hi := h i
  change dist (y i:ℂ) (z i:ℂ)<ε at hi
  change dist ((y i*timePhase a s i:Circle):ℂ) ((z i*timePhase a s i:Circle):ℂ)<ε
  rw [Circle.coe_mul,Circle.coe_mul,dist_eq_norm,←sub_mul,norm_mul,Circle.norm_coe,mul_one]
  rwa [dist_eq_norm] at hi

/-- Explicit robust transverse bracket along the short local flow.
The sign orientation is chosen once by replacing f with −f if necessary. -/
def Crossing (a : I→ℝ) (f : Phase (n:=I)→ℝ) (z : Phase (n:=I)) : Prop :=
  ∀ ε>0, ∃ u v : ℝ, u≤v ∧ f (flow a z u)<0 ∧ 0<f (flow a z v) ∧
    ∀ s∈Icc u v, dist (flow a z s) z<ε

def actualZeros (a : I→ℝ) (f : Phase (n:=I)→ℝ) (B : ℝ) : Set (Phase (n:=I)) :=
  (timePhase a) '' {t : ℝ | B<t ∧ f (timePhase a t)=0}

/-- Every legal local transverse root bracket is approached by genuine exact
zeros at arbitrarily late positive times. -/
theorem crossing_in_actual_closure (a : I→ℝ) (f : Phase (n:=I)→ℝ)
    (hf : Continuous f) (z : Phase (n:=I)) (hz : legal a z)
    (hc : Crossing a f z) (B : ℝ) (hB : 0≤B) :
    z∈closure (actualZeros a f B) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨u,v,huv,hu,hv,hnear⟩ := hc (ε/2) (by positivity)
  let U := {y : Phase (n:=I) | f (flow a y u)<0} ∩ {y | 0<f (flow a y v)}
  have hU : IsOpen U := by
    exact (isOpen_lt (hf.comp (continuous_id.mul continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const (hf.comp (continuous_id.mul continuous_const)))
  have hzU : z∈U := ⟨hu,hv⟩
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let B' := max B (B-u)
  have hB' : 0≤B' := le_trans hB (le_max_left _ _)
  have hcl : z∈closure ((timePhase a) '' Ioi B') := by
    rw [legal_phase_closure a B' hB']
    exact hz
  obtain ⟨_,⟨t,ht,rfl⟩,hclose⟩ := Metric.mem_closure_iff.mp hcl (min δ (ε/2))
    (lt_min hd (by positivity))
  have htz : dist (timePhase a t) z < min δ (ε/2) := by rwa [dist_comm] at hclose
  have hsign := hball (lt_of_lt_of_le htz (min_le_left _ _))
  change f (flow a (timePhase a t) u)<0 ∧ 0<f (flow a (timePhase a t) v) at hsign
  rw [flow_time,flow_time] at hsign
  obtain ⟨h1,h2⟩ := hsign
  have hcont : Continuous (fun s : ℝ=>f (timePhase a (t+s))) :=
    hf.comp ((timePhase_continuous a).comp (continuous_const.add continuous_id))
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc huv hcont.continuousOn
    (show (0:ℝ)∈Icc (f (timePhase a (t+u))) (f (timePhase a (t+v))) from ⟨h1.le,h2.le⟩)
  have htB : B<t+s := by
    have htb : B-u<t := lt_of_le_of_lt (le_max_right _ _) ht
    linarith [hs.1]
  refine ⟨timePhase a (t+s),⟨t+s,⟨htB,hzero⟩,rfl⟩,?_⟩
  rw [dist_comm,←flow_time]
  exact (dist_triangle _ (flow a z s) _).trans_lt
    (by have hleft := flow_near a z (timePhase a t) s (ε/2) (by positivity)
          (lt_of_lt_of_le htz (min_le_right _ _))
        linarith [hnear s hs])

def actualHits (a : I→ℝ) (P : Phase (n:=I)→Prop) (B : ℝ) : Set (Phase (n:=I)) :=
  (timePhase a) '' {t : ℝ | B<t ∧ P (timePhase a t)}

def factorCrossings {J : Type} (a : I→ℝ) (f : J→Phase (n:=I)→ℝ) :
    Set (Phase (n:=I)) :=
  {z | legal a z ∧ ∃ j, Crossing a (f j) z}

/-- Conditional exact-hit closure reduction. Factor zero sets must imply the
original equality target, and every actual hit must lie in a factor's local
crossing set. Those are the algebraic premises, not inferred from density. -/
theorem factor_hit_closure {J : Type} (a : I→ℝ) (f : J→Phase (n:=I)→ℝ)
    (P : Phase (n:=I)→Prop) (B : ℝ) (hB : 0≤B)
    (hf : ∀ j,Continuous (f j))
    (hfactor : ∀ j z,f j z=0 → P z)
    (hcover : actualHits a P B ⊆ factorCrossings a f) :
    closure (actualHits a P B)=closure (factorCrossings a f) := by
  apply le_antisymm (closure_mono hcover)
  apply closure_minimal _ isClosed_closure
  rintro z ⟨hz,j,hj⟩
  have h := crossing_in_actual_closure a (f j) (hf j) z hz hj B hB
  apply closure_mono _ h
  rintro y ⟨t,ht,rfl⟩
  exact ⟨t,⟨ht.1,hfactor j _ ht.2⟩,rfl⟩

#print axioms crossing_in_actual_closure
#print axioms factor_hit_closure
end CyclePilotTransverseHit
