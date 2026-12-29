import CyclePilotIndependentGapNoHit
import CyclePilotAlgebraicProjectors

/-! Exact matrix-evolution consequence, using the already certified
algebraic interpolation projector resolution (including multiplicities). -/
noncomputable section
namespace CyclePilotPhysicalGapNoHit
open Finset Complex CyclePilotPhaseCriterion CyclePilotSpectralInput
  CyclePilotReturnContradiction CyclePilotAffineProducts
  CyclePilotSchanuelRank CyclePilotIndependentGapNoHit CyclePilotAlgebraicProjectors

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

theorem physical_no_hit (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (e : Option I ≃ modes A h) (β : I→RA)
    (hβ : LinearIndependent ℚ (fun r=>(β r:ℝ))) (hm : 3 ≤ Fintype.card I)
    (hgap : ∀ r : I, ((e (some r)).val:ℝ)=((e none).val:ℝ)+(β r:ℝ))
    (i j : n) (hij : i≠j)
    (a : Option I→RA) (ha : ∀ r,a r≠0)
    (hproj : ∀ r,realCA (a r)=projector A h (e r) i i)
    (b : RA) (hb : b≠0)
    (t : ℝ) (ht : t≠0)
    (hret : ‖CyclePilotMatrix.evolution (complexMatrix A) t i i‖^2=(b:ℝ)^2)
    (hend : ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2=(b:ℝ)^2) : False := by
  classical
  let d : Option I→CA := fun r=>projector A h (e r) i j
  let v := timePhase (fun r=>(β r:ℝ)) t
  let base := ((e none).val:ℝ)
  have hs (u w : n) : ∑ r : Option I,projector A h (e r) u w =
      (if u=w then 1 else 0 : CA) := by
    apply Subtype.ext
    change (algebraMap CA ℂ) (∑ r : Option I,projector A h (e r) u w) = _
    rw [map_sum]
    have he := spectral_resolution A h 0 (u,w)
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at he
    rw [show CyclePilotMatrix.evolution (complexMatrix A) 0 = 1 by simp [CyclePilotMatrix.evolution],
      Matrix.one_apply] at he
    change (∑ r : Option I,(projector A h (e r) u w:ℂ)) = _
    rw [e.sum_comp (fun k=>(projector A h k u w:ℂ))]
    by_cases h : u=w <;> simp [h] at he ⊢ <;> exact he.symm
  have hread (u w : n) :
      CyclePilotMatrix.evolution (complexMatrix A) t u w =
        (Circle.exp (base*t):ℂ)*forward v (fun r=>projector A h (e r) u w) := by
    rw [spectral_resolution A h t (u,w),← e.sum_comp (fun k=>(projector A h k u w:ℂ) *
        Complex.exp (((k.val : ℝ) * t : ℝ) * Complex.I))]
    unfold forward
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    cases r with
    | none => simp [modePhase,base,Circle.coe_exp,mul_comm]
    | some r =>
      simp only [modePhase,Option.elim,v,timePhase,Circle.coe_exp]
      rw [hgap,add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
  have hnorm (u w : n) :
      ‖CyclePilotMatrix.evolution (complexMatrix A) t u w‖^2 =
        ‖forward v (fun r=>projector A h (e r) u w)‖^2 := by
    rw [hread,norm_mul]
    have hn : ‖(Circle.exp (base*t):ℂ)‖=1 := Circle.norm_coe _
    rw [hn,one_mul]
  rw [hnorm,show (fun r=>projector A h (e r) i i)=(fun r=>realCA (a r)) by funext r; exact (hproj r).symm] at hret
  rw [hnorm] at hend
  apply no_local_hit hSC β hβ hm a ha d _ _ b hb t ht hret hend
  · simp_rw [hproj]
    simpa using hs i i
  · simpa [d,hij] using hs i j

#print axioms physical_no_hit
end CyclePilotPhysicalGapNoHit
