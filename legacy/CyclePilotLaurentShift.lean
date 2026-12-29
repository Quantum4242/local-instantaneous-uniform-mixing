import CyclePilotLaurentTime
import CyclePilotOrbitDensity
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Eval

/-! Ordinary multivariate polynomials inject into the Laurent group
algebra, and every Laurent polynomial can be shifted by one invertible
monomial into that ordinary subring. No rational denominators are hidden. -/
noncomputable section
namespace CyclePilotLaurentShift
open Finset AddMonoidAlgebra CyclePilotLaurentTime CyclePilotPhaseCriterion
  CyclePilotWordPhaseAlgebra CyclePilotOrbitDensity CyclePilotWindowConnect
variable {I K : Type} [Fintype I] [Field K] [Algebra K ℂ]

def exponentCast : (I →₀ ℕ) →+ (I → ℤ) where
  toFun w i := (w i : ℤ)
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp

theorem exponentCast_injective : Function.Injective (exponentCast (I:=I)) := by
  intro a b h
  ext i
  have hh : (a i:ℤ)=(b i:ℤ) := congrFun h i
  exact_mod_cast hh

def toLaurent : MvPolynomial I K →+* Laurent K I :=
  AddMonoidAlgebra.mapDomainRingHom K exponentCast

theorem toLaurent_injective : Function.Injective (toLaurent (I:=I) (K:=K)) :=
  AddMonoidAlgebra.mapDomain_injective exponentCast_injective

@[simp] theorem toLaurent_monomial (w : I →₀ ℕ) (c : K) :
    toLaurent (MvPolynomial.monomial w c)=single (exponentCast w) c :=
  AddMonoidAlgebra.mapDomain_single

theorem eval_toLaurent (z : Phase (n := I)) (q : MvPolynomial I K) :
    eval z (toLaurent q)=MvPolynomial.aeval (fun i=>(z i:ℂ)) q := by
  classical
  have h : (eval z).toRingHom.comp (toLaurent (I:=I) (K:=K)) =
      (MvPolynomial.aeval (fun i=>(z i:ℂ))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval z (toLaurent (MvPolynomial.monomial 0 c))=MvPolynomial.aeval (fun i=>(z i:ℂ)) (MvPolynomial.C c)
      rw [toLaurent_monomial,map_zero,eval_single,MvPolynomial.aeval_C]
      simp [wordPhase]
    · intro i
      change eval z (toLaurent (MvPolynomial.monomial (Finsupp.single i 1) 1))=MvPolynomial.aeval (fun i=>(z i:ℂ)) (MvPolynomial.X i)
      rw [toLaurent_monomial,eval_single,map_one,one_mul,MvPolynomial.aeval_X]
      have he : exponentCast (Finsupp.single i 1)=singleWord i 1 := by
        funext j
        by_cases hj : j=i
        · subst j; simp [exponentCast,singleWord]
        · simp [exponentCast,singleWord,hj,Ne.symm hj,Finsupp.single_apply]
      rw [he,wordPhase_single]
  exact congrArg (fun f : MvPolynomial I K →+* ℂ=>f q) h

theorem monomial_shift_cancel (q : Laurent K I) (w : I → ℤ) :
    q*single w 1*single (-w) 1=q := by
  rw [mul_assoc,single_mul_single,add_neg_cancel,mul_one]
  exact mul_one q

/-- Every finite Laurent support can be made coordinatewise nonnegative
by a single shift. The shifted Laurent polynomial is an ordinary one. -/
theorem shift_to_ordinary (q : Laurent K I) :
    ∃ m : I → ℤ,∃ r : MvPolynomial I K,q*single m 1=toLaurent r := by
  classical
  let m : I → ℤ := fun i=>∑ w∈q.coeff.support,|w i|
  have hm (w : I → ℤ) (hw : w∈q.coeff.support) (i : I) : 0≤w i+m i := by
    have hh : |w i|≤m i := single_le_sum (fun v _=>abs_nonneg (v i)) hw
    linarith [neg_le_abs (w i)]
  let lift : (I → ℤ) → (I →₀ ℕ) := fun w =>
    Finsupp.equivFunOnFinite.symm (fun i=>Int.toNat (w i+m i))
  have hcast (w : I → ℤ) (hw : w∈q.coeff.support) : exponentCast (lift w)=w+m := by
    funext i
    change ((Finsupp.equivFunOnFinite.symm (fun j=>Int.toNat (w j + m j))) i : ℤ)=w i+m i
    have hh := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j=>Int.toNat (w j+m j))) i
    change (Finsupp.equivFunOnFinite.symm (fun j=>Int.toNat (w j+m j))) i=Int.toNat (w i+m i) at hh
    rw [hh,Int.toNat_of_nonneg (hm w hw i)]
  let r : MvPolynomial I K := ∑ w∈q.coeff.support,MvPolynomial.monomial (lift w) (q.coeff w)
  refine ⟨m,r,?_⟩
  have hsum : (∑ w∈q.coeff.support,single w (q.coeff w))=q := AddMonoidAlgebra.sum_coeff_single q
  calc
    q*single m 1 = (∑ w∈q.coeff.support,single w (q.coeff w))*single m 1 := by rw [hsum]
    _ = ∑ w∈q.coeff.support,single (w+m) (q.coeff w) := by rw [sum_mul]; simp [single_mul_single]
    _ = toLaurent r := by
      dsimp only [r]
      rw [map_sum]
      apply sum_congr rfl
      intro w hw
      rw [toLaurent_monomial,hcast w hw]

#print axioms toLaurent_injective
#print axioms eval_toLaurent
#print axioms shift_to_ordinary
end CyclePilotLaurentShift
