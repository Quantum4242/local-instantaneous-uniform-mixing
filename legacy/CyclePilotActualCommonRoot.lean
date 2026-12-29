import CyclePilotActualReturnQuad
import CyclePilotReturnContradiction

/-! Physical independent-phase obstruction: the return quadratic and
an endpoint quadratic cannot share an actual unit phase. -/
noncomputable section
namespace CyclePilotActualCommonRoot
open Finset Complex IntermediateField Polynomial CyclePilotPhaseCriterion
  CyclePilotSpectralInput CyclePilotActualReturnQuad CyclePilotReturnContradiction
  CyclePilotIndependentLaurent CyclePilotQuadraticRank
  CyclePilotAffineProducts

variable {J : Type} [Fintype J] [Nonempty J]

def extendedPhase (y : Circle) (z : Phase (n:=J)) : Phase (n:=Option J) :=
  fun i => Option.elim i y z

/-- The coefficient field contains the fixed mode and every independent phase. -/
def liftedPhase (y : Circle) (z : Phase (n:=J)) (r : Option (Option J)) :
    (restField z)⟮(y:ℂ)⟯ :=
  match r with
  | none => 1
  | some none => AdjoinSimple.gen (restField z) (y:ℂ)
  | some (some j) => algebraMap (restField z) _ (restPhase z j)

theorem coe_liftedPhase (y : Circle) (z : Phase (n:=J)) (r : Option (Option J)) :
    (liftedPhase y z r : ℂ) = (modePhase (extendedPhase y z) r : ℂ) := by
  rcases r with _ | (_ | j) <;> rfl

def liftedForward (y : Circle) (z : Phase (n:=J)) (a : Option (Option J) → CA) :
    (restField z)⟮(y:ℂ)⟯ :=
  ∑ r, algebraMap CA _ (a r) * liftedPhase y z r

def liftedBackward (y : Circle) (z : Phase (n:=J)) (a : Option (Option J) → CA) :
    (restField z)⟮(y:ℂ)⟯ :=
  ∑ r, algebraMap CA _ (a r) / liftedPhase y z r

theorem coe_liftedForward (y : Circle) (z : Phase (n:=J)) (a : Option (Option J) → CA) :
    (liftedForward y z a : ℂ) = forward (extendedPhase y z) a := by
  change algebraMap _ ℂ (liftedForward y z a) = _
  rw [liftedForward,map_sum]
  unfold forward
  apply sum_congr rfl
  intro r _
  rw [map_mul]
  change (algebraMap CA ((restField z)⟮(y:ℂ)⟯) (a r) : ℂ) * (liftedPhase y z r : ℂ) = _
  rw [coe_liftedPhase]
  rfl

theorem coe_liftedBackward (y : Circle) (z : Phase (n:=J)) (a : Option (Option J) → CA) :
    (liftedBackward y z a : ℂ) = backward (extendedPhase y z) a := by
  change algebraMap _ ℂ (liftedBackward y z a) = _
  rw [liftedBackward,map_sum]
  unfold backward
  apply sum_congr rfl
  intro r _
  rw [map_div₀]
  change (algebraMap CA ((restField z)⟮(y:ℂ)⟯) (a r) : ℂ) / (liftedPhase y z r : ℂ) = _
  rw [coe_liftedPhase]
  rfl

theorem return_quad_lifted (y : Circle) (z : Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun j : Option J => (extendedPhase y z j : ℂ)))
    (a₁ b : RA) (ha₁ : a₁≠0) (hb : b≠0)
    (a : Option (Option J) → RA) (ha : ∀ r,a r≠0) :
    let E := (restField z)⟮(y:ℂ)⟯
    let A := liftedForward y z (fun r=>realCA (a r))
    let B := liftedBackward y z (fun r=>realCA (a r))
    Irreducible (quad (algebraMap CA E (realCA a₁)*B)
      ((algebraMap CA E (realCA a₁))^2+A*B-(algebraMap CA E (realCA b))^2)
      (algebraMap CA E (realCA a₁)*A)) := by
  let F := restField z
  let E := F⟮(y:ℂ)⟯
  let Y := AdjoinSimple.gen F (y:ℂ)
  have hA : liftedForward y z (fun r=>realCA (a r)) =
      algebraMap F E (plusForm z (a none) (fun j=>a (some (some j))))+
      algebraMap CA E (realCA (a (some none)))*Y := by
    apply Subtype.ext
    change (liftedForward y z (fun r=>realCA (a r)) : ℂ) =
      (plusForm z (a none) (fun j=>a (some (some j))) : ℂ) +
      ((a (some none):ℝ):ℂ)*(y:ℂ)
    rw [coe_liftedForward,coe_plusForm]
    unfold forward
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [modePhase,extendedPhase,Option.elim,Circle.coe_one,mul_one]
    have hreal (q : RA) : (realCA q : ℂ) = ((q:ℝ):ℂ) := rfl
    simp_rw [hreal]
    ring
  have hB : liftedBackward y z (fun r=>realCA (a r)) =
      algebraMap F E (minusForm z (a none) (fun j=>a (some (some j))))+
      algebraMap CA E (realCA (a (some none)))/Y := by
    apply Subtype.ext
    change (liftedBackward y z (fun r=>realCA (a r)) : ℂ) =
      (minusForm z (a none) (fun j=>a (some (some j))) : ℂ) +
      ((a (some none):ℝ):ℂ)/(y:ℂ)
    rw [coe_liftedBackward,coe_minusForm]
    unfold backward
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [modePhase,extendedPhase,Option.elim,Circle.coe_one,div_one]
    have hreal (q : RA) : (realCA q : ℂ) = ((q:ℝ):ℂ) := rfl
    simp_rw [hreal]
    ring
  dsimp only
  rw [hA,hB]
  have hz' : AlgebraicIndependent CA (fun j : Option J => Option.elim j (y:ℂ) (fun j=>(z j:ℂ))) := by
    convert hz using 1
    funext j
    cases j <;> rfl
  exact actual_return_irreducible y z hz' a₁ (a (some none)) (a none) b ha₁
    (ha (some none)) (ha none) hb (fun j=>a (some (some j))) (fun j=>ha _)

#print axioms return_quad_lifted
end CyclePilotActualCommonRoot
