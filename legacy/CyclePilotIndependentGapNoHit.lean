import CyclePilotActualNormNoHit

/-! A full-support return with at least four rationally independent-gap
spectral modes cannot have uniform local instantaneous mixing. The
coefficient theorem is reused without graph enumeration. -/
noncomputable section
namespace CyclePilotIndependentGapNoHit
open Finset Complex CyclePilotPhaseCriterion CyclePilotSpectralInput
  CyclePilotReturnContradiction CyclePilotActualCommonRoot CyclePilotActualNormNoHit
  CyclePilotAffineProducts CyclePilotSchanuelRank

variable {I : Type} [Fintype I] [DecidableEq I]

theorem split_sum {M : Type} [AddCommMonoid M] (g : Option I→M) (i₀ : I)
    {J : Type} [Fintype J] (e : Option J ≃ {i:I // i≠i₀}) :
    (∑ r,g r) = g (some i₀) + ∑ r : Option (Option J),g (r.map (fun j=>(e j).val)) := by
  rw [Fintype.sum_option,Fintype.sum_option]
  rw [← (Equiv.optionSubtypeNe i₀).sum_comp (fun i=>g (some i)),Fintype.sum_option]
  change g none + (g (some i₀) + ∑ i : {i:I // i≠i₀}, g (some i.val)) =
    g (some i₀) + (g none + ∑ j : Option J, g (some (e j).val))
  rw [e.sum_comp (fun i=>g (some i.val))]
  ac_rfl

theorem no_local_hit (hSC : SchanuelRank) (β : I→RA)
    (hβ : LinearIndependent ℚ (fun i=>(β i:ℝ)))
    (hm : 3 ≤ Fintype.card I) (a : Option I→RA) (ha : ∀ r,a r≠0)
    (d : Option I→CA) (hsuma : ∑ r,realCA (a r)=1) (hsumd : ∑ r,d r=0)
    (b : RA) (hb : b≠0) (t : ℝ) (ht : t≠0)
    (hret : ‖forward (timePhase (fun i=>(β i:ℝ)) t) (fun r=>realCA (a r))‖^2=(b:ℝ)^2)
    (hend : ‖forward (timePhase (fun i=>(β i:ℝ)) t) d‖^2=(b:ℝ)^2) : False := by
  classical
  let v := timePhase (fun i=>(β i:ℝ)) t
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀,hi⟩ := phase_rank_from_schanuel (K:=CA) hSC (fun i=>(β i:ℝ)) hβ t ht
    (fun i=>realCA (β i)*imaginaryCA) (fun i=>rfl)
  let K := {i:I // i≠i₀}
  let e₁ := Equiv.optionSubtypeNe i₀
  have hK : 2 ≤ Fintype.card K := by
    have hc := Fintype.card_congr e₁
    rw [Fintype.card_option] at hc
    change Fintype.card K + 1 = Fintype.card I at hc
    omega
  haveI : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  let j₀ : K := Classical.choice inferInstance
  let J := {j:K // j≠j₀}
  let e := Equiv.optionSubtypeNe j₀
  have hJ : 0 < Fintype.card J := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_option] at hc
    change Fintype.card J + 1 = Fintype.card K at hc
    omega
  haveI : Nonempty J := Fintype.card_pos_iff.mp hJ
  let y := v (e none).val
  let z : Phase (n:=J) := fun j=>v (e (some j)).val
  let ap : Option (Option J)→RA := fun r=>a (r.map (fun j=>(e j).val))
  let dp : Option (Option J)→CA := fun r=>d (r.map (fun j=>(e j).val))
  have hz : AlgebraicIndependent CA (fun j : Option J => (extendedPhase y z j:ℂ)) := by
    have hh := hi.comp e e.injective
    convert hh using 1
    funext j
    cases j <;> rfl
  have hs₁ : realCA (a (some i₀))+∑ r,realCA (ap r)=1 := by
    rw [split_sum (fun r=>realCA (a r)) i₀ e] at hsuma
    exact hsuma
  have hs₂ : d (some i₀)+∑ r,dp r=0 := by
    rw [split_sum d i₀ e] at hsumd
    exact hsumd
  have hread (c : Option I→CA) :
      forward v c = (c (some i₀):ℂ)*(v i₀:ℂ) +
        forward (extendedPhase y z) (fun r=>c (r.map (fun j=>(e j).val))) := by
    unfold forward
    rw [split_sum (fun r=>(c r:ℂ)*(modePhase v r:ℂ)) i₀ e]
    congr 1
    apply sum_congr rfl
    intro r _
    rcases r with _ | (_ | j) <;> rfl
  rw [show forward (timePhase (fun i=>(β i:ℝ)) t) (fun r=>realCA (a r)) =
      forward v (fun r=>realCA (a r)) from rfl,hread] at hret
  rw [show forward (timePhase (fun i=>(β i:ℝ)) t) d=forward v d from rfl,hread] at hend
  exact no_hit_norm (v i₀) y z hz (a (some i₀)) b (ha _) hb ap (fun r=>ha _)
    (d (some i₀)) dp hs₁ hs₂ hret hend

#print axioms no_local_hit
end CyclePilotIndependentGapNoHit
