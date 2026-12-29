import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.RingTheory.Algebraic.Integral

/-! Principal univariate evaluation kernel over a UFD with injective
coefficient evaluation. The proof uses the primitive part of an
irreducible vanishing factor, localization to the fraction field,
minimal polynomial divisibility and Gauss descent. -/
noncomputable section
namespace CyclePilotUnivariateKernel
open Polynomial
variable {R L : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field L]

/-- No transcendence-degree argument is needed once the coefficient ring
embeds into the target field: a nonzero univariate evaluation relation
gives a principal irreducible evaluation kernel. -/
theorem principal_kernel (f : R →+* L) (hf : Function.Injective f) (x : L)
    (hex : ∃ q : R[X],q≠0 ∧ q.eval₂ f x=0) :
    ∃ p : R[X],Irreducible p ∧ p.eval₂ f x=0 ∧ ∀ q : R[X],q.eval₂ f x=0 ↔ p∣q := by
  classical
  let e := Polynomial.eval₂RingHom f x
  let P := RingHom.ker e
  have hP : P.IsPrime := RingHom.ker_isPrime e
  have hP0 : P≠⊥ := by
    obtain ⟨q,hq,hz⟩ := hex
    intro h
    have hmem : q∈P := hz
    rw [h,Ideal.mem_bot] at hmem
    exact hq hmem
  obtain ⟨p,hp,hirr⟩ := hP.exists_mem_prime_of_ne_bot hP0
  have hpzero : p.eval₂ f x=0 := hp
  have hpdeg : p.natDegree≠0 := by
    intro hz
    have he := eq_C_of_natDegree_eq_zero hz
    rw [he,eval₂_C] at hpzero
    have hcoef : p.coeff 0=0 := hf (by rw [hpzero,map_zero])
    exact hirr.ne_zero (by rw [he,hcoef,C_0])
  have hpprim := hirr.irreducible.isPrimitive hpdeg
  let E := FractionRing R
  let g : E →+* L := IsFractionRing.lift hf
  letI : Algebra E L := g.toAlgebra
  have hg : g.comp (algebraMap R E)=f := by
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hEval (q : R[X]) : Polynomial.aeval x (q.map (algebraMap R E))=q.eval₂ f x := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    change Polynomial.eval₂ (g.comp (algebraMap R E)) x q=_
    rw [hg]
  have hpm : Irreducible (p.map (algebraMap R E)) :=
    (hpprim.irreducible_iff_irreducible_map_fraction_map (K:=E)).mp hirr.irreducible
  have hInt : IsIntegral E x := isAlgebraic_iff_isIntegral.mp
    ⟨p.map (algebraMap R E),hpm.ne_zero,by rw [hEval,hpzero]⟩
  have hm : minpoly E x∣p.map (algebraMap R E) := minpoly.dvd E x (by rw [hEval,hpzero])
  have hassoc := (minpoly.irreducible hInt).associated_of_dvd hpm hm
  refine ⟨p,hirr.irreducible,hpzero,?_⟩
  intro q
  constructor
  · intro hq
    have hd : minpoly E x∣q.map (algebraMap R E) := minpoly.dvd E x (by rw [hEval,hq])
    exact hpprim.dvd_of_fraction_map_dvd_fraction_map (hassoc.dvd'.trans hd)
  · rintro ⟨r,rfl⟩
    rw [eval₂_mul,hpzero,zero_mul]

#print axioms principal_kernel
end CyclePilotUnivariateKernel
