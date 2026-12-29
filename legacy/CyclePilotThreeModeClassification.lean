import CyclePilotThreeModeClock

/-! Time-free complete three-supported-mode classification under
independent relative gaps. The exceptional ordering is existential,
including all possible antipodal pairs in the equal-weight case. -/
noncomputable section
namespace CyclePilotThreeModeClassification
open Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotSupportedReadout CyclePilotThreeModeReadout CyclePilotThreeModeRebase
  CyclePilotThreeModeClock CyclePilotThreeModePhase CyclePilotPhaseCriterion CyclePilotSchanuelRank
variable {n : Type} [Fintype n] [DecidableEq n]

def endpointCondition (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (r : RA) (j : n) : Prop :=
  let d := coeff A h i e j none
  let u := coeff A h i e j (some 0)
  let v := coeff A h i e j (some 1)
  (d=0 ∧ ‖((u-v:CA):ℂ)‖^2=(r:ℝ)^2) ∨ (u=v ∧ ‖(d:ℂ)‖^2=(r:ℝ)^2)

def specialWeights (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i) (r : RA) : Prop :=
  coeff A h i e i none=realCA r ∧ coeff A h i e i (some 0)=coeff A h i e i (some 1)

def criterion (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n) (r : RA) : Prop :=
  ∃ e : Option (Fin 2) ≃ supportedModes A h i,
    specialWeights A h i e r ∧ ∀ j,endpointCondition A h i e r j

theorem endpoint_of_antipodal (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (e : Option (Fin 2) ≃ supportedModes A h i)
    (hind : LinearIndependent ℚ (fun l=>(gaps A h i e l:ℝ))) (r : RA)
    (t : ℝ) (ht : t≠0)
    (hall : ∀ j,‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2=(r:ℝ)^2)
    (hxy : (timePhase (fun l=>(gaps A h i e l:ℝ)) t 0:ℂ)+
      (timePhase (fun l=>(gaps A h i e l:ℝ)) t 1:ℂ)=0) :
    ∀ j,endpointCondition A h i e r j := by
  intro j
  have hh := hall j
  rw [row_three A h i j e t] at hh
  exact (antipodal_iff _ _ hxy (phase_transcendental hSC _ hind t ht) _ _ _ r).mp hh

theorem sufficiency (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n)
    (r : RA) (hc : criterion A h i r) :
    ∃ t : ℝ,0<t ∧ ∀ j,‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2=(r:ℝ)^2 := by
  obtain ⟨e,hw,he⟩ := hc
  let β := gaps A h i e
  have hδ : (β 0:ℝ)≠(β 1:ℝ) := by
    intro hh
    change ((e (some 0)).val.val:ℝ)-((e none).val.val:ℝ)=
      ((e (some 1)).val.val:ℝ)-((e none).val.val:ℝ) at hh
    have heq : e (some 0)=e (some 1) := Subtype.ext (Subtype.ext (Subtype.ext (by linarith)))
    have hf := e.injective heq
    exact (by decide : (some (0:Fin 2))≠some 1) hf
  obtain ⟨t,ht,hxy⟩ := exp_antipodal (β 0:ℝ) (β 1:ℝ) hδ
  refine ⟨t,ht,?_⟩
  intro j
  rw [row_three A h i j e t]
  let x := timePhase (fun l=>(β l:ℝ)) t 0
  let y := timePhase (fun l=>(β l:ℝ)) t 1
  let d := coeff A h i e j none
  let u := coeff A h i e j (some 0)
  let v := coeff A h i e j (some 1)
  change ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=_
  have hxy' : (x:ℂ)+(y:ℂ)=0 := hxy
  have hf : (d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)=(d:ℂ)+((u-v:CA):ℂ)*(x:ℂ) := by
    change _=(d:ℂ)+((u:ℂ)-(v:ℂ))*(x:ℂ)
    linear_combination (v:ℂ)*hxy'
  rw [hf]
  have hj := he j
  change (d=0 ∧ ‖((u-v:CA):ℂ)‖^2=(r:ℝ)^2) ∨ (u=v ∧ ‖(d:ℂ)‖^2=(r:ℝ)^2) at hj
  rcases hj with ⟨hd,hn⟩|⟨huv,hn⟩
  · simpa [hd,norm_mul,Circle.norm_coe] using hn
  · simpa [huv] using hn

theorem special_necessity (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (e : Option (Fin 2) ≃ supportedModes A h i)
    (hind : LinearIndependent ℚ (fun l=>(gaps A h i e l:ℝ))) (r : RA) (hr : 0<(r:ℝ))
    (hw : specialWeights A h i e r)
    (t : ℝ) (ht : t≠0) (hall : ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=(r:ℝ)^2) :
    criterion A h i r := by
  let β := gaps A h i e
  let x := timePhase (fun l=>(β l:ℝ)) t 0
  let y := timePhase (fun l=>(β l:ℝ)) t 1
  obtain ⟨a,ha,hap⟩ := return_weights A h i e
  have h0 : a none=r := CyclePilotAlgebraicProjectors.realCA_injective ((hap none).trans hw.1)
  have h1 : a (some 0)=a (some 1) :=
    CyclePilotAlgebraicProjectors.realCA_injective ((hap (some 0)).trans (hw.2.trans (hap (some 1)).symm))
  have hret := hall i
  rw [row_three A h i i e t,← hap none,← hap (some 0),← hap (some 1),h0,← h1] at hret
  have hend := hall j
  rw [row_three A h i j e t] at hend
  have hs : coeff A h i e j none+coeff A h i e j (some 0)+coeff A h i e j (some 1)=0 := by
    simpa [hij] using coeff_three_sum A h i j e
  have hphase := special_phase x y (phase_transcendental hSC β hind t ht)
    (a (some 0)) r (ha _) hr _ _ _ hs hret hend
  rcases hphase with hxy|⟨he,hx|hy⟩
  · exact ⟨e,hw,endpoint_of_antipodal hSC A h i e hind r t ht hall hxy⟩
  · let e' := rebase A h i e 1
    have hallw (k : Option (Fin 2)) : coeff A h i e i k=realCA r := by
      rw [← hap k]
      cases k with
      | none => rw [h0]
      | some k => fin_cases k
                  · change realCA (a (some 0))=_; rw [he]
                  · change realCA (a (some 1))=_; rw [← h1,he]
    have hw' : specialWeights A h i e' r := by
      unfold specialWeights coeff
      change projector A h (rebase A h i e 1 none).val i i=realCA r ∧
        projector A h (rebase A h i e 1 (some 0)).val i i=projector A h (rebase A h i e 1 (some 1)).val i i
      rw [rebase_none,rebase_other A h i e 1 0 (by decide),rebase_selected]
      exact ⟨hallw _,(hallw _).trans (hallw _).symm⟩
    have hxy' : (timePhase (fun l=>(gaps A h i e' l:ℝ)) t 0:ℂ)+
        (timePhase (fun l=>(gaps A h i e' l:ℝ)) t 1:ℂ)=0 := by
      rw [phase_rebase A h i e 1 0 t,phase_rebase A h i e 1 1 t]
      simp only [show (0:Fin 2)≠1 by decide,if_false,if_pos rfl]
      change (x:ℂ)/(y:ℂ)+1/(y:ℂ)=0
      rw [← add_div,hx,neg_add_cancel,zero_div]
    exact ⟨e',hw',endpoint_of_antipodal hSC A h i e' (rebase_independent A h i e 1 hind) r t ht hall hxy'⟩
  · let e' := rebase A h i e 0
    have hallw (k : Option (Fin 2)) : coeff A h i e i k=realCA r := by
      rw [← hap k]
      cases k with
      | none => rw [h0]
      | some k => fin_cases k
                  · change realCA (a (some 0))=_; rw [he]
                  · change realCA (a (some 1))=_; rw [← h1,he]
    have hw' : specialWeights A h i e' r := by
      unfold specialWeights coeff
      change projector A h (rebase A h i e 0 none).val i i=realCA r ∧
        projector A h (rebase A h i e 0 (some 0)).val i i=projector A h (rebase A h i e 0 (some 1)).val i i
      rw [rebase_none,rebase_selected,rebase_other A h i e 0 1 (by decide)]
      exact ⟨hallw _,(hallw _).trans (hallw _).symm⟩
    have hxy' : (timePhase (fun l=>(gaps A h i e' l:ℝ)) t 0:ℂ)+
        (timePhase (fun l=>(gaps A h i e' l:ℝ)) t 1:ℂ)=0 := by
      rw [phase_rebase A h i e 0 0 t,phase_rebase A h i e 0 1 t]
      simp only [show (1:Fin 2)≠0 by decide,if_false,if_pos rfl]
      change 1/(x:ℂ)+(y:ℂ)/(x:ℂ)=0
      rw [← add_div,hy,add_neg_cancel,zero_div]
    exact ⟨e',hw',endpoint_of_antipodal hSC A h i e' (rebase_independent A h i e 0 hind) r t ht hall hxy'⟩

theorem three_mode_iff (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (e : Option (Fin 2) ≃ supportedModes A h i)
    (hind : LinearIndependent ℚ (fun l=>(gaps A h i e l:ℝ))) (r : RA)
    (hr : 0<(r:ℝ)) (hr1 : (r:ℝ)<1) :
    (∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=(r:ℝ)^2) ↔
      criterion A h i r := by
  constructor
  · rintro ⟨t,ht,hall⟩
    obtain ⟨a,ha,hap⟩ := return_weights A h i e
    have hs : realCA (a none)+realCA (a (some 0))+realCA (a (some 1))=1 := by
      simp_rw [hap]
      simpa using coeff_three_sum A h i i e
    have hret := hall i
    rw [row_three A h i i e t,← hap none,← hap (some 0),← hap (some 1)] at hret
    have hend := hall j
    rw [row_three A h i j e t] at hend
    have hd : coeff A h i e j none+coeff A h i e j (some 0)+coeff A h i e j (some 1)=0 := by
      simpa [hij] using coeff_three_sum A h i j e
    have hw := weight_boundary _ _ (phase_transcendental hSC _ hind t ht.ne') (a none) (a (some 0)) (a (some 1)) r
      (ha _) (ha _) (ha _) hr hr1 hs _ _ _ hd hret hend
    rcases hw with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · let e' := rebase A h i e 1
      have hw' : specialWeights A h i e' r := by
        unfold specialWeights coeff
        change projector A h (rebase A h i e 1 none).val i i=realCA r ∧
          projector A h (rebase A h i e 1 (some 0)).val i i=projector A h (rebase A h i e 1 (some 1)).val i i
        rw [rebase_none,rebase_other A h i e 1 0 (by decide),rebase_selected]
        change coeff A h i e i (some 1)=realCA r ∧ coeff A h i e i (some 0)=coeff A h i e i none
        simp_rw [← hap]
        rw [h₁,h₂]
        exact ⟨rfl,rfl⟩
      exact special_necessity hSC A h i j hij e' (rebase_independent A h i e 1 hind) r hr hw' t ht.ne' hall
    · have hw' : specialWeights A h i e r := by
        unfold specialWeights
        simp_rw [← hap]
        rw [h₁,h₂]
        exact ⟨rfl,rfl⟩
      exact special_necessity hSC A h i j hij e hind r hr hw' t ht.ne' hall
    · let e' := rebase A h i e 0
      have hw' : specialWeights A h i e' r := by
        unfold specialWeights coeff
        change projector A h (rebase A h i e 0 none).val i i=realCA r ∧
          projector A h (rebase A h i e 0 (some 0)).val i i=projector A h (rebase A h i e 0 (some 1)).val i i
        rw [rebase_none,rebase_selected,rebase_other A h i e 0 1 (by decide)]
        change coeff A h i e i (some 0)=realCA r ∧ coeff A h i e i none=coeff A h i e i (some 1)
        simp_rw [← hap]
        rw [h₁,h₂]
        exact ⟨rfl,rfl⟩
      exact special_necessity hSC A h i j hij e' (rebase_independent A h i e 0 hind) r hr hw' t ht.ne' hall
  · exact sufficiency A h i r

#print axioms endpoint_of_antipodal
#print axioms sufficiency
#print axioms special_necessity
#print axioms three_mode_iff
end CyclePilotThreeModeClassification
