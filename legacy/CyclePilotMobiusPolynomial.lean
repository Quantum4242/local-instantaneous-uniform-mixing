import CyclePilotThreeModeBoundary

/-! Non-antipodal exceptional branch: the polynomial identity forced
by a constant endpoint modulus is itself impossible whenever the
equal return weight differs from the target radius. -/
noncomputable section
namespace CyclePilotMobiusPolynomial
open Polynomial Complex CyclePilotSpectralInput CyclePilotQuadraticRank
open scoped ComplexConjugate

theorem impossible_identity (a r : RA) (ha : 0<(a:ℝ)) (hr : 0<(r:ℝ)) (har : a≠r)
    (u v : CA)
    (h : quad (realCA r*u) ((realCA a-realCA r)*u-(realCA a+realCA r)*v)
          (-realCA a*u-(realCA a+realCA r)*v) *
        quad (-realCA a*conjCA u-(realCA a+realCA r)*conjCA v)
          ((realCA a-realCA r)*conjCA u-(realCA a+realCA r)*conjCA v) (realCA r*conjCA u) =
        C ((realCA r)^2)*X*(C (realCA r)*X+C (realCA a))*(C (realCA a)*X+C (realCA r))) : False := by
  let A := realCA a
  let R := realCA r
  let p := quad (R*u) ((A-R)*u-(A+R)*v) (-A*u-(A+R)*v)
  let q := quad (-A*conjCA u-(A+R)*conjCA v) ((A-R)*conjCA u-(A+R)*conjCA v) (R*conjCA u)
  let w := C (R^2)*X*(C R*X+C A)*(C A*X+C R)
  change p*q=w at h
  have hp₁ : p.eval 1= -2*(A+R)*v := by simp only [p,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]; ring
  have hq₁ : q.eval 1= -2*(A+R)*conjCA v := by simp only [q,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]; ring
  have hp₂ : p.eval (-1)= -2*(A-R)*u := by simp only [p,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]; ring
  have hq₂ : q.eval (-1)= -2*(A-R)*conjCA u := by simp only [q,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]; ring
  have hw₁ : w.eval 1=R^2*(A+R)^2 := by simp only [w,eval_add,eval_mul,eval_C,eval_X]; ring
  have hw₂ : w.eval (-1)=R^2*(A-R)^2 := by simp only [w,eval_add,eval_mul,eval_C,eval_X]; ring
  have hAR : A+R≠0 := by
    intro he
    have hh : ((a:ℝ):ℂ)+((r:ℝ):ℂ)=0 := congrArg Subtype.val he
    have hh' : (a:ℝ)+(r:ℝ)=0 := by exact_mod_cast hh
    linarith
  have hAr : A-R≠0 := sub_ne_zero.mpr (CyclePilotAlgebraicProjectors.realCA_injective.ne har)
  have hR : R≠0 := by
    intro he
    have hh : ((r:ℝ):ℂ)=0 := congrArg Subtype.val he
    exact hr.ne' (Complex.ofReal_injective hh)
  have hnormv : 4*v*conjCA v=R^2 := by
    have hh := congrArg (Polynomial.eval 1) h
    rw [eval_mul,hp₁,hq₁,hw₁] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hAR)
    linear_combination hh
  have hnormu : 4*u*conjCA u=R^2 := by
    have hh := congrArg (Polynomial.eval (-1)) h
    rw [eval_mul,hp₂,hq₂,hw₂] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hAr)
    linear_combination hh
  have hu : u≠0 := by intro he; rw [he,mul_zero,zero_mul] at hnormu; exact pow_ne_zero 2 hR hnormu.symm
  have hlead : -A*conjCA u-(A+R)*conjCA v=0 := by
    by_contra hn
    have hpd : p.natDegree=2 := natDegree_quad (mul_ne_zero hR hu)
    have hqd : q.natDegree=2 := natDegree_quad hn
    have hp0 : p≠0 := by intro he; rw [he,natDegree_zero] at hpd; omega
    have hq0 : q≠0 := by intro he; rw [he,natDegree_zero] at hqd; omega
    have hwd : w.natDegree≤3 := by
      dsimp [w]
      calc
        _ ≤ ((C (R^2)*X).natDegree+(C R*X+C A).natDegree)+(C A*X+C R).natDegree :=
          natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
        _ ≤ 3 := by
          have h₁ : (C R*X+C A).natDegree≤1 := (natDegree_add_le _ _).trans
            (max_le (natDegree_mul_le.trans (by simp)) (by simp))
          have h₂ : (C A*X+C R).natDegree≤1 := (natDegree_add_le _ _).trans
            (max_le (natDegree_mul_le.trans (by simp)) (by simp))
          have h₃ : (C (R^2)*X).natDegree≤1 := natDegree_mul_le.trans (by simp)
          omega
    rw [← h,natDegree_mul hp0 hq0,hpd,hqd] at hwd
    omega
  have hlead' : A*u=-(A+R)*v := by
    have hh := congrArg conjCA hlead
    simp only [map_sub,map_neg,map_mul,map_add,map_zero] at hh
    rw [show conjCA A=A from CyclePilotReturnContradiction.realCA_conj a,
      show conjCA R=R from CyclePilotReturnContradiction.realCA_conj r] at hh
    have hc (z : CA) : conjCA (conjCA z)=z := by apply Subtype.ext; exact Complex.conj_conj _
    rw [hc,hc] at hh
    linear_combination -hh
  have hlin : A*conjCA u=-(A+R)*conjCA v := by linear_combination -hlead
  have he : A^2*(u*conjCA u)=(A+R)^2*(v*conjCA v) := by
    linear_combination (A*conjCA u)*hlead' - ((A+R)*v)*hlin
  have he' : A^2*R^2=(A+R)^2*R^2 := by
    linear_combination 4*he-A^2*hnormu+(A+R)^2*hnormv
  have hh : A^2=(A+R)^2 := mul_right_cancel₀ (pow_ne_zero 2 hR) he'
  have hc' : ((a:ℝ):ℂ)^2=(((a:ℝ):ℂ)+((r:ℝ):ℂ))^2 := congrArg Subtype.val hh
  have hc'' : (a:ℝ)^2=((a:ℝ)+(r:ℝ))^2 := by exact_mod_cast hc'
  nlinarith [mul_pos ha hr]

#print axioms impossible_identity
end CyclePilotMobiusPolynomial
