import CyclePilotWordPhaseAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Half-angle realification of a star-reciprocal Laurent factor.
The functional star-reciprocity identity is an explicit premise.
Deriving it from irreducibility and Schanuel is not asserted. -/
noncomputable section
namespace CyclePilotHalfAngle
open Finset CyclePilotWordPhaseAlgebra CyclePilotPhaseCriterion
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def squarePhase (z : Phase (n := I)) : Phase (n := I) := fun i=>z i ^ 2

theorem square_word (y : Phase (n := I)) (k : I → ℤ) :
    wordPhase (squarePhase y) k = wordPhase y k ^ 2 := by
  unfold wordPhase squarePhase
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]

theorem square_time (a : I → ℝ) (t : ℝ) :
    squarePhase (timePhase (fun i=>a i/2) t) = timePhase a t := by
  funext i
  simp only [squarePhase,timePhase,pow_two,← Circle.exp_add]
  congr 1
  ring

theorem exists_square_root (a : Circle) : ∃ c : Circle,c ^ 2 = a := by
  obtain ⟨s,rfl⟩ := Circle.exp_surjective a
  refine ⟨Circle.exp (s/2),?_⟩
  rw [pow_two,←Circle.exp_add]
  congr 1
  ring

def realified (h : Phase (n := I) → ℂ) (k : I → ℤ) (c : Circle)
    (y : Phase (n := I)) : ℂ :=
  (c : ℂ)*(wordPhase y k : ℂ)*h (squarePhase y)

/-- If conjugation sends a factor to its monomial multiple, the lifted
factor becomes genuinely real-valued after one phase square-root. -/
theorem realified_self_conj (h : Phase (n := I) → ℂ) (k : I → ℤ)
    (a c : Circle) (hc : c ^ 2 = a)
    (hstar : ∀ z,conj (h z) = (a : ℂ)*(wordPhase z k : ℂ)*h z)
    (y : Phase (n := I)) :
    conj (realified h k c y) = realified h k c y := by
  unfold realified
  rw [map_mul,map_mul,hstar,square_word,← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,
    ← hc,Circle.coe_pow,Circle.coe_pow]
  have h1 : ((c⁻¹ : Circle) : ℂ)*(c : ℂ) = 1 := by rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have h2 : (((wordPhase y k)⁻¹ : Circle) : ℂ)*(wordPhase y k : ℂ) = 1 := by
    rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  calc
    _ = (((c⁻¹ : Circle) : ℂ)*(c : ℂ)) *
        ((((wordPhase y k)⁻¹ : Circle) : ℂ)*(wordPhase y k : ℂ)) *
        ((c : ℂ)*(wordPhase y k : ℂ)*h (squarePhase y)) := by ring
    _ = _ := by rw [h1,h2,one_mul,one_mul]

theorem realified_zero_iff (h : Phase (n := I) → ℂ) (k : I → ℤ)
    (a c : Circle) (hc : c ^ 2 = a)
    (hstar : ∀ z,conj (h z) = (a : ℂ)*(wordPhase z k : ℂ)*h z)
    (y : Phase (n := I)) :
    (realified h k c y).re = 0 ↔ h (squarePhase y) = 0 := by
  constructor
  · intro hre
    have him : (realified h k c y).im = 0 := by
      have hh := congrArg Complex.im (realified_self_conj h k a c hc hstar y)
      rw [Complex.conj_im] at hh
      linarith
    have hz : realified h k c y = 0 := by
      apply Complex.ext <;> simp [hre,him]
    simpa [realified, mul_eq_zero, Circle.coe_ne_zero] using hz
  · intro hz
    simp [realified,hz]

theorem realified_continuous (h : Phase (n := I) → ℂ) (hh : Continuous h)
    (k : I → ℤ) (c : Circle) :
    Continuous (fun y => (realified h k c y).re) := by
  apply Complex.continuous_re.comp
  unfold realified
  have hw : Continuous (fun y : Phase (n := I) => wordPhase y k) := by
    unfold wordPhase
    exact continuous_finsetProd _ (fun i _=> (continuous_apply i).zpow _)
  have hs : Continuous (squarePhase (I := I)) :=
    continuous_pi fun i=> (continuous_apply i).pow 2
  exact (continuous_const.mul (continuous_subtype_val.comp hw)).mul (hh.comp hs)

/-- At all genuine times half-frequency realification detects precisely
the original complex factor zero. -/
theorem actual_realified_zero_iff (h : Phase (n := I) → ℂ) (k : I → ℤ)
    (a c : Circle) (hc : c ^ 2 = a)
    (hstar : ∀ z,conj (h z) = (a : ℂ)*(wordPhase z k : ℂ)*h z)
    (freqs : I → ℝ) (t : ℝ) :
    (realified h k c (timePhase (fun i=>freqs i/2) t)).re=0 ↔ h (timePhase freqs t)=0 := by
  rw [realified_zero_iff h k a c hc hstar,square_time]

#print axioms realified_self_conj
#print axioms realified_zero_iff
#print axioms actual_realified_zero_iff
#print axioms realified_continuous
end CyclePilotHalfAngle
