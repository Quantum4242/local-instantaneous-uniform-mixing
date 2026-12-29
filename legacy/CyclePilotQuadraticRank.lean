import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Squarefree.Basic

/-! Algebraic core of the maximal independent-gap obstruction: two
separable quadratics with identical nonzero end coefficients and different
middle coefficients give a nonsquare discriminant in a rational function
field. No factorization algorithm or sampling is used. -/
noncomputable section
namespace CyclePilotQuadraticRank
open Polynomial
variable {F : Type} [Field F] [CharZero F]

def quad (a b c : F) : Polynomial F :=
  C a * X ^ 2 + (C b * X + C c)

theorem natDegree_quad {a b c : F} (ha : a ≠ 0) :
    (quad a b c).natDegree = 2 := by
  rw [quad,natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X_pow 2 a ha
  · rw [natDegree_C_mul_X_pow 2 a ha]
    have hb : (C b * X : F[X]).natDegree ≤ 1 := by
      calc
        _ ≤ (C b).natDegree + (X : F[X]).natDegree := natDegree_mul_le
        _ = 1 := by simp
    exact lt_of_le_of_lt ((natDegree_add_le (C b * X) (C c)).trans (max_le hb (by simp))) (by norm_num)

theorem derivative_quad (a b c : F) :
    derivative (quad a b c) = C (2*a) * X + C b := by
  simp only [quad,derivative_add,derivative_C_mul,derivative_X_pow,derivative_X,derivative_C,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,add_zero,map_mul]
  ring

theorem quad_separable {a b c : F} (hd : 4*a*c-b^2 ≠ 0) :
    (quad a b c).Separable := by
  rw [separable_def']
  let d := 4*a*c-b^2
  have he : C (4*a) * quad a b c - derivative (quad a b c)^2 = C d := by
    rw [derivative_quad]
    simp only [quad,d,map_mul,map_sub,map_pow,map_ofNat]
    ring
  refine ⟨C d⁻¹ * C (4*a), -C d⁻¹ * derivative (quad a b c),?_⟩
  calc
    _ = C d⁻¹ * (C (4*a)*quad a b c - derivative (quad a b c)^2) := by ring
    _ = 1 := by rw [he,← map_mul,inv_mul_cancel₀ hd,map_one]

/-- Different middle coefficients and a nonzero common constant term
force relative primality. -/
theorem quad_relPrime {a b₁ b₂ c : F} (hb : b₁ ≠ b₂) (hc : c ≠ 0) :
    IsRelPrime (quad a b₁ c) (quad a b₂ c) := by
  intro d h₁ h₂
  have hd : d ∣ quad a b₁ c - quad a b₂ c := dvd_sub h₁ h₂
  have he : quad a b₁ c - quad a b₂ c = C (b₁-b₂)*X := by
    simp only [quad,map_sub]; ring
  rw [he] at hd
  have hX : d ∣ (X : F[X]) := by
    rw [mul_comm] at hd
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb))).dvd_mul_right.mp hd
  have hC : d ∣ C c := by
    have he' : quad a b₁ c - X*(C a*X+C b₁) = C c := by unfold quad; ring
    rw [← he']
    exact dvd_sub h₁ (dvd_mul_of_dvd_left hX _)
  exact isUnit_of_dvd_unit hC (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))

/-- A squarefree, nonunit polynomial is not a square in its rational
function field. Reduced numerator and denominator make this immediate. -/
theorem squarefree_nonsquare_ratFunc (f : Polynomial F)
    (hs : Squarefree f) (hu : ¬ IsUnit f) :
    ¬ IsSquare (algebraMap (Polynomial F) (RatFunc F) f) := by
  rintro ⟨x,hx⟩
  have hd : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
    by simpa using (RatFunc.algebraMap_injective F).ne x.denom_ne_zero
  have he : f * x.denom^2 = x.num^2 := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul,map_pow,map_pow]
    rw [← RatFunc.num_div_denom x] at hx
    field_simp [hd] at hx
    simpa [pow_two,mul_assoc] using hx
  have hnum : f ∣ x.num := (hs.dvd_pow_iff_dvd two_ne_zero).mp ⟨x.denom^2,he.symm⟩
  have hden : f ∣ x.denom := (hs.dvd_pow_iff_dvd two_ne_zero).mp
    (hs.dvd_of_isSquare_mul ⟨x.num,by simpa [pow_two] using he⟩)
  exact hu (x.isCoprime_num_denom.isRelPrime hnum hden)

/-- Nondegenerate distinct quadratic factors produce a nonsquare even
after allowing arbitrary rational-function square roots. -/
theorem quad_product_nonsquare {a b₁ b₂ c : F}
    (ha : a ≠ 0) (hc : c ≠ 0) (hb : b₁ ≠ b₂)
    (hd₁ : 4*a*c-b₁^2 ≠ 0) (hd₂ : 4*a*c-b₂^2 ≠ 0) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) (quad a b₁ c * quad a b₂ c)) := by
  have hs₁ := (quad_separable hd₁).squarefree
  have hs₂ := (quad_separable hd₂).squarefree
  have hs := squarefree_mul_iff.mpr ⟨quad_relPrime hb hc,hs₁,hs₂⟩
  have hu : ¬ IsUnit (quad a b₁ c * quad a b₂ c) := by
    intro he
    have h := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left he)
    rw [natDegree_quad ha] at h
    omega
  exact squarefree_nonsquare_ratFunc _ hs hu

theorem quad_irreducible_of_nonsquare {a b c : F}
    (ha : a ≠ 0) (h : ¬ IsSquare (b^2-4*a*c)) :
    Irreducible (quad a b c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quad ha]
    decide
  · intro x hx
    have hz : a*x*x+b*x+c=0 := by simpa [IsRoot,quad,pow_two,mul_assoc,add_assoc] using hx
    apply h
    refine ⟨2*a*x+b,?_⟩
    linear_combination -4*a*hz

#print axioms quad_separable
#print axioms quad_relPrime
#print axioms squarefree_nonsquare_ratFunc
#print axioms quad_product_nonsquare
#print axioms quad_irreducible_of_nonsquare
end CyclePilotQuadraticRank
