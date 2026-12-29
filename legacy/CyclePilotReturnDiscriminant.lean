import CyclePilotQuadraticRank
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Return-polynomial discriminant in a rational function field. The second
free phase makes both factors separable and coprime; multiply by a square
to reduce nonsquareness to the already checked polynomial lemma. -/
noncomputable section
namespace CyclePilotReturnDiscriminant
open Polynomial CyclePilotQuadraticRank
variable {F : Type} [Field F] [CharZero F]

def phaseProduct (a A B : F) : RatFunc F :=
  (RatFunc.C A + RatFunc.C a * RatFunc.X) *
    (RatFunc.C B + RatFunc.C a / RatFunc.X)

theorem mapped_phase_quad (a A B r : F) :
    algebraMap F[X] (RatFunc F) (quad (a*B) (A*B+a^2-r) (a*A)) =
      RatFunc.X * (phaseProduct a A B - RatFunc.C r) := by
  simp only [quad, map_add,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
    map_sub,phaseProduct]
  field_simp [RatFunc.X_ne_zero]
  <;> ring

/-- The product of the two shifted return factors is not a square when
the two quadratic discriminants in the second phase are nonzero. -/
theorem phase_discriminant_nonsquare (a A B r₁ r₂ : F)
    (ha : a ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hr : r₁ ≠ r₂)
    (hd₁ : 4*(a*B)*(a*A)-(A*B+a^2-r₁)^2 ≠ 0)
    (hd₂ : 4*(a*B)*(a*A)-(A*B+a^2-r₂)^2 ≠ 0) :
    ¬ IsSquare ((phaseProduct a A B - RatFunc.C r₁) *
      (phaseProduct a A B - RatFunc.C r₂)) := by
  intro hs
  have hn := quad_product_nonsquare (mul_ne_zero ha hB) (mul_ne_zero ha hA)
    (show A*B+a^2-r₁ ≠ A*B+a^2-r₂ by intro he; apply hr; linear_combination -he)
    hd₁ hd₂
  apply hn
  rw [map_mul,mapped_phase_quad,mapped_phase_quad]
  obtain ⟨s,hs⟩ := hs
  refine ⟨RatFunc.X*s,?_⟩
  calc
    _ = RatFunc.X*RatFunc.X*((phaseProduct a A B-RatFunc.C r₁)*
        (phaseProduct a A B-RatFunc.C r₂)) := by ring
    _ = _ := by rw [hs]; ring

/-- With a variable second phase, the two shifted factors certify
irreducibility of the quadratic in the first phase. -/
theorem return_quadratic_irreducible (a₁ a₂ A B b : F)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hb : b ≠ 0)
    (hBy : RatFunc.C B + RatFunc.C a₂ / RatFunc.X ≠ 0)
    (hd₁ : 4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁+b)^2)^2 ≠ 0)
    (hd₂ : 4*(a₂*B)*(a₂*A)-(A*B+a₂^2-(a₁-b)^2)^2 ≠ 0) :
    Irreducible (quad
      (RatFunc.C a₁*(RatFunc.C B+RatFunc.C a₂/RatFunc.X))
      ((RatFunc.C a₁)^2+phaseProduct a₂ A B-(RatFunc.C b)^2)
      (RatFunc.C a₁*(RatFunc.C A+RatFunc.C a₂*RatFunc.X))) := by
  apply quad_irreducible_of_nonsquare
    (mul_ne_zero (by simpa using RatFunc.C_injective.ne ha₁) hBy)
  have hr : (a₁+b)^2 ≠ (a₁-b)^2 := by
    intro he
    have h : 4*a₁*b = 0 := by linear_combination he
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha₁) hb h
  have hn := phase_discriminant_nonsquare a₂ A B _ _ ha₂ hA hB hr hd₁ hd₂
  convert hn using 1
  simp only [phaseProduct,map_pow,map_add,map_sub]
  ring

/-- Nondegeneracy of the quadratic in the second phase is automatic
if the product of its remaining two Laurent linear forms is
transcendental over the coefficient field. -/
theorem discriminant_nonzero_of_transcendental
    {K : Type} [Field K] [CharZero K] [Algebra K F] (a r : K) (v : F)
    (hv : Transcendental K v) :
    4*(algebraMap K F a)^2*v-(v+(algebraMap K F a)^2-algebraMap K F r)^2 ≠ 0 := by
  intro h
  apply hv
  let p : Polynomial K := quad 1 ((2:K)*(a^2-r)-4*a^2) ((a^2-r)^2)
  have hp : p ≠ 0 := by
    intro he
    have hdeg := natDegree_quad (a:= (1:K)) (b:= ((2:K)*(a^2-r)-4*a^2))
      (c:=((a^2-r)^2)) one_ne_zero
    change p.natDegree = 2 at hdeg
    rw [he,natDegree_zero] at hdeg
    omega
  refine ⟨p,hp,?_⟩
  simp only [p,quad,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one,one_mul,map_ofNat]
  linear_combination -h

#print axioms mapped_phase_quad
#print axioms phase_discriminant_nonsquare
#print axioms return_quadratic_irreducible
#print axioms discriminant_nonzero_of_transcendental
end CyclePilotReturnDiscriminant
