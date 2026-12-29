import CyclePilotPhaseField
import CyclePilotUnivariateKernel

/-! Reusable consequences of independent phase coordinates and a single
irreducible quadratic. These are useful for a lighter maximal-gap proof
that compares coefficients over the field of the other phases directly. -/
noncomputable section
namespace CyclePilotIndependentLaurent
open Finset Polynomial AddMonoidAlgebra CyclePilotLaurentTime CyclePilotLaurentShift
  CyclePilotPhaseCriterion CyclePilotQuadraticRank

variable {K : Type} [Field K] [Algebra K ℂ]

theorem eval_injective_of_independent {I : Type} [Fintype I]
    (z : Phase (n := I)) (hz : AlgebraicIndependent K (fun i => (z i : ℂ))) :
    Function.Injective (eval z : Laurent K I →ₐ[K] ℂ) := by
  intro p q hpq
  let u := p-q
  have he : eval z u = 0 := by simp [u,hpq]
  obtain ⟨w,r,hr⟩ := shift_to_ordinary u
  have hz' : MvPolynomial.aeval (fun i => (z i : ℂ)) r = 0 := by
    rw [← eval_toLaurent,← hr,map_mul,he,zero_mul]
  have hr0 : r = 0 := (algebraicIndependent_iff_injective_aeval.mp hz)
    (by rw [hz',map_zero])
  have h := congrArg (fun v : Laurent K I => v*single (-w) 1) hr
  rw [monomial_shift_cancel,hr0,map_zero,zero_mul] at h
  exact sub_eq_zero.mp h

theorem affine_eval_nonzero {ι L : Type} [Fintype ι] [Field L] [Algebra K L]
    (z : ι → L) (hz : AlgebraicIndependent K z) (a₀ : K) (ha : a₀ ≠ 0)
    (a : ι → K) :
    algebraMap K L a₀ + ∑ i, algebraMap K L (a i)*z i ≠ 0 := by
  classical
  let p : MvPolynomial ι K := MvPolynomial.C a₀ +
    ∑ i, MvPolynomial.C (a i)*MvPolynomial.X i
  have hc : p.coeff 0 = a₀ := by
    simp [p,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  intro h
  have hp : MvPolynomial.aeval z p = 0 := by simpa [p] using h
  have hz' : p = 0 := (algebraicIndependent_iff_injective_aeval.mp hz)
    (hp.trans (map_zero _).symm)
  rw [hz',MvPolynomial.coeff_zero] at hc
  exact ha hc.symm

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L]

theorem natDegree_quad_le (a b c : F) : (quad a b c).natDegree ≤ 2 := by
  unfold quad
  apply (natDegree_add_le _ _).trans
  apply max_le
  · calc
      _ ≤ (C a).natDegree+(X^2 : F[X]).natDegree := natDegree_mul_le
      _ = 2 := by simp
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · calc
        _ ≤ (C b).natDegree+(X : F[X]).natDegree := natDegree_mul_le
        _ ≤ 2 := by simp
    · simp

/-- If an irreducible quadratic and any quadratic have a common root in
an extension field, their three coefficients are proportional. The zero
quadratic is included. -/
theorem common_quadratic_root (a b c d e f : F) (ha : a ≠ 0)
    (hp : Irreducible (quad a b c)) (x : L)
    (hpx : aeval x (quad a b c) = 0) (hqx : aeval x (quad d e f) = 0) :
    ∃ k : F, d = a*k ∧ e = b*k ∧ f = c*k := by
  obtain ⟨s,hs⟩ := (hp.dvd_iff_aeval_eq_zero hpx).mp hqx
  by_cases hzero : s = 0
  · rw [hzero,mul_zero] at hs
    have h2 := congrArg (fun p : Polynomial F => p.coeff 2) hs
    have h1 := congrArg (fun p : Polynomial F => p.coeff 1) hs
    have h0 := congrArg (fun p : Polynomial F => p.coeff 0) hs
    exact ⟨0,by simpa [quad,coeff_C_mul_X_pow,coeff_C_mul,coeff_X] using h2,
      by simpa [quad,coeff_C_mul_X_pow,coeff_C_mul,coeff_X] using h1,
      by simpa [quad,coeff_C_mul_X_pow,coeff_C_mul,coeff_X] using h0⟩
  · have hdeg := natDegree_quad_le d e f
    rw [hs,natDegree_mul hp.ne_zero hzero,natDegree_quad ha] at hdeg
    have hn : s.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hn] at hs
    let k := s.coeff 0
    have h2 := congrArg (fun p : Polynomial F => p.coeff 2) hs
    have h1 := congrArg (fun p : Polynomial F => p.coeff 1) hs
    have h0 := congrArg (fun p : Polynomial F => p.coeff 0) hs
    exact ⟨k,
      by simpa [quad,coeff_mul_C,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,k] using h2,
      by simpa [quad,coeff_mul_C,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,k] using h1,
      by simpa [quad,coeff_mul_C,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,k] using h0⟩

#print axioms eval_injective_of_independent
#print axioms affine_eval_nonzero
#print axioms common_quadratic_root
end CyclePilotIndependentLaurent
