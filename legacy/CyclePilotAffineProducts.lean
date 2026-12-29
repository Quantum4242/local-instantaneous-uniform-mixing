import CyclePilotIndependentLaurent
import CyclePilotFullSupportObstruction

/-! Coefficient readout for the affine phase forms appearing in the
high-rank obstruction. The relative coordinates have one fixed mode
indexed by none; every nonzero ordered frequency difference is unique.
-/
noncomputable section
namespace CyclePilotAffineProducts
open Finset Complex AddMonoidAlgebra CyclePilotLaurentTime CyclePilotLaurentShift
  CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra CyclePilotWindowConnect CyclePilotOrbitDensity
  CyclePilotIndependentLaurent
open scoped ComplexConjugate
variable {J K : Type} [Fintype J] [Field K] [Algebra K ℂ]

def modeWord (r : Option J) : J → ℤ := by
  classical
  exact fun j => if some j = r then 1 else 0

theorem sum_modeWord (r : Option J) :
    (∑ j, modeWord r j) = if r = none then 0 else 1 := by
  classical
  cases r with
  | none => simp [modeWord]
  | some i => simp [modeWord,eq_comm]

theorem word_difference_unique {r s u v : Option J} (hrs : r ≠ s)
    (he : modeWord r-modeWord s = modeWord u-modeWord v) : r=u ∧ s=v := by
  classical
  have hfull (i : Option J) :
      ((if i=r then 1 else 0):ℤ)-(if i=s then 1 else 0) =
        (if i=u then 1 else 0)-(if i=v then 1 else 0) := by
    cases i with
    | some j =>
      simpa [modeWord,Pi.sub_apply] using congrFun he j
    | none =>
      have hh := congrArg (fun f : J → ℤ => ∑ j, f j) he
      simp only [Pi.sub_apply,sum_sub_distrib,sum_modeWord] at hh
      simp only [eq_comm (a:=none)]
      split_ifs at hh ⊢ <;> omega
  have hr : r=u := by
    by_contra hn
    have h := hfull r
    simp [hrs,hn] at h
    split_ifs at h <;> omega
  have hs : s=v := by
    by_contra hn
    have h := hfull s
    simp [Ne.symm hrs,hn,hr] at h
  exact ⟨hr,hs⟩

def modePhase (z : Phase (n:=J)) (r : Option J) : Circle :=
  Option.elim r 1 z

theorem wordPhase_mode (z : Phase (n:=J)) (r : Option J) :
    wordPhase z (modeWord r)=modePhase z r := by
  classical
  cases r with
  | none => simp [modeWord,wordPhase,modePhase]
  | some i =>
    rw [show modeWord (some i)=singleWord i 1 by funext j; simp [modeWord,singleWord],
      wordPhase_single]
    rfl

def pairPoly (a b : Option J → K) : Laurent K J :=
  ∑ r, ∑ s, single (modeWord r-modeWord s) (a r*b s)

theorem pair_coeff (a b : Option J → K) {r s : Option J} (hrs : r ≠ s) :
    (pairPoly a b).coeff (modeWord r-modeWord s) = a r*b s := by
  classical
  let e : Laurent K J →+ K := (Finsupp.applyAddHom (modeWord r-modeWord s)).comp coeffAddEquiv.toAddMonoidHom
  change e (pairPoly a b) = _
  simp only [pairPoly,map_sum]
  change (∑ i, ∑ j, (single (modeWord i-modeWord j) (a i*b j) : Laurent K J).coeff
    (modeWord r-modeWord s)) = _
  simp only [coeff_single,Finsupp.single_apply]
  rw [sum_eq_single r]
  · rw [sum_eq_single s]
    · simp
    · intro j _ hne
      apply if_neg
      intro he
      exact hne ((word_difference_unique hrs he.symm).2.symm)
    · simp
  · intro i _ hne
    apply sum_eq_zero
    intro j _
    apply if_neg
    intro he
    exact hne ((word_difference_unique hrs he.symm).1.symm)
  · simp

/-- Evaluate the double coefficient sum on the genuine unit torus. -/
theorem eval_pair (z : Phase (n:=J)) (a b : Option J → K) :
    eval z (pairPoly a b) =
      (∑ r, algebraMap K ℂ (a r)*(modePhase z r : ℂ)) *
      (∑ s, algebraMap K ℂ (b s)/(modePhase z s : ℂ)) := by
  classical
  simp only [pairPoly,map_sum,sum_mul_sum,eval_single,map_mul,wordPhase_sub,wordPhase_mode,Circle.coe_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem pair_coeff_identity (z : Phase (n:=J))
    (hz : AlgebraicIndependent K (fun j => (z j : ℂ))) (a b c d : Option J → K)
    (h : eval z (pairPoly a b)=eval z (pairPoly c d))
    {r s : Option J} (hrs : r ≠ s) : a r*b s=c r*d s := by
  have he := eval_injective_of_independent z hz h
  have hc := congrArg (fun p : Laurent K J => p.coeff (modeWord r-modeWord s)) he
  rwa [pair_coeff _ _ hrs,pair_coeff _ _ hrs] at hc

#print axioms word_difference_unique
#print axioms pair_coeff
#print axioms eval_pair
#print axioms pair_coeff_identity
end CyclePilotAffineProducts
