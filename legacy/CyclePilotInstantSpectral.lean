import CyclePilotExactSign
import CyclePilotMatrix

/-! Connect the time-free Laurent sign criterion to actual matrix evolution. -/
noncomputable section
namespace CyclePilotInstantSpectral
open Finset Complex AddMonoidAlgebra
open CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra CyclePilotCharacterWindow
  CyclePilotLaurentTime CyclePilotLaurentHit CyclePilotExactSign CyclePilotSchanuelRank
open scoped ComplexConjugate
variable {I K n : Type} [Fintype I] [Field K] [Algebra K ℂ] [Fintype n]

def amplitude (c : n → K) (w : n → I → ℤ) : Laurent K I :=
  ∑ j, single (w j) (c j)

def amplitudeStar (σ : K ≃+* K) (c : n → K) (w : n → I → ℤ) : Laurent K I :=
  ∑ j, single (-w j) (σ (c j))

def probabilityTarget (σ : K ≃+* K) (c : n → K) (w : n → I → ℤ)
    (d : K) : Laurent K I :=
  amplitude c w * amplitudeStar σ c w - single 0 d

theorem eval_amplitude (z : Phase (n := I)) (c : n → K) (w : n → I → ℤ) :
    eval z (amplitude c w) = ∑ j, algebraMap K ℂ (c j) * (wordPhase z (w j) : ℂ) := by
  simp [amplitude, map_sum, eval_single]

theorem eval_amplitudeStar (σ : K ≃+* K)
    (hσ : ∀ x, algebraMap K ℂ (σ x) = conj (algebraMap K ℂ x))
    (z : Phase (n := I)) (c : n → K) (w : n → I → ℤ) :
    eval z (amplitudeStar σ c w) = conj (eval z (amplitude c w)) := by
  rw [eval_amplitude, map_sum]
  simp only [amplitudeStar, map_sum, eval_single, hσ, map_mul]
  apply sum_congr rfl
  intro j _
  rw [show -w j = 0 - w j by simp, wordPhase_sub]
  rw [show wordPhase z 0 = 1 by simp [wordPhase], one_div, Circle.coe_inv_eq_conj]

theorem eval_probabilityTarget (σ : K ≃+* K)
    (hσ : ∀ x, algebraMap K ℂ (σ x) = conj (algebraMap K ℂ x))
    (z : Phase (n := I)) (c : n → K) (w : n → I → ℤ) (d : K) :
    eval z (probabilityTarget σ c w d) =
      (Complex.normSq (eval z (amplitude c w)) : ℂ) - algebraMap K ℂ d := by
  rw [probabilityTarget, map_sub, map_mul, eval_amplitudeStar σ hσ, Complex.mul_conj, eval_single]
  simp [wordPhase]

variable [DecidableEq n]

theorem evolution_normSq (H : Matrix n n ℂ) (U : (Matrix n n ℂ)ˣ)
    (lam : n → ℝ) (hH : H = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun j => (lam j : ℂ)) * (↑U⁻¹ : Matrix n n ℂ))
    (β : I → ℝ) (w : n → I → ℤ) (base : ℝ)
    (hw : ∀ j, lam j = base + freq β (w j))
    (c : (n × n) → n → K)
    (hc : ∀ ij j, algebraMap K ℂ (c ij j) =
      (U : Matrix n n ℂ) ij.1 j * (↑U⁻¹ : Matrix n n ℂ) j ij.2)
    (t : ℝ) (ij : n × n) :
    Complex.normSq (CyclePilotMatrix.evolution H t ij.1 ij.2) =
      Complex.normSq (eval (timePhase β t) (amplitude (c ij) w)) := by
  have he : CyclePilotMatrix.evolution H t ij.1 ij.2 =
      (Circle.exp (base*t) : ℂ) * eval (timePhase β t) (amplitude (c ij) w) := by
    rw [CyclePilotMatrix.evolution_entry H U _ hH, eval_amplitude, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hc, wordPhase_time, Circle.coe_exp, Circle.coe_exp, hw, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_mul]
    rw [show Complex.I * (t : ℂ) * ((base : ℂ) + (freq β (w j) : ℂ)) =
      (base : ℂ) * (t : ℂ) * Complex.I + (freq β (w j) : ℂ) * (t : ℂ) * Complex.I by ring,
      Complex.exp_add]
    ring
  rw [he, map_mul]
  rw [Circle.normSq_coe, one_mul]

variable [Algebra ℚ K] [IsScalarTower ℚ K ℂ] [Algebra.IsAlgebraic ℚ K] [Nonempty I]

theorem instant_uniform_iff_spectral_sign (hSC : SchanuelRank)
    (σ : K ≃+* K) (hσ : ∀ x, algebraMap K ℂ (σ x) = conj (algebraMap K ℂ x))
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (ν : I → K) (hν : ∀ i, algebraMap K ℂ (ν i) = (β i : ℂ)*Complex.I)
    (μ : (I → ℤ) → K) (hμ : ∀ w, algebraMap K ℂ (μ w) = (freq β w : ℂ))
    (H : Matrix n n ℂ) (U : (Matrix n n ℂ)ˣ)
    (lam : n → ℝ) (hH : H = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun j => (lam j : ℂ)) * (↑U⁻¹ : Matrix n n ℂ))
    (w : n → I → ℤ) (base : ℝ) (hw : ∀ j, lam j = base + freq β (w j))
    (c : (n × n) → n → K)
    (hc : ∀ ij j, algebraMap K ℂ (c ij j) =
      (U : Matrix n n ℂ) ij.1 j * (↑U⁻¹ : Matrix n n ℂ) j ij.2)
    (d : K) (hd : algebraMap K ℂ d = ((1 / (Fintype.card n : ℝ) : ℝ) : ℂ)) :
    (∃ t : ℝ, 0 < t ∧ ∀ i j, ‖CyclePilotMatrix.evolution H t i j‖ ^ 2 =
      1 / (Fintype.card n : ℝ)) ↔
    (∀ ij : n × n, probabilityTarget σ (c ij) w d = 0) ∨
      SignCertificate (fun ij : n × n => probabilityTarget σ (c ij) w d) := by
  rw [← exact_sign_iff hSC σ hσ β hβ ν hν μ hμ]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  constructor
  · intro ht ij
    rw [eval_probabilityTarget σ hσ, hd,
      ← evolution_normSq H U lam hH β w base hw c hc t ij, ← Complex.sq_norm, ht]
    simp
  · intro ht i j
    have h := ht (i,j)
    rw [eval_probabilityTarget σ hσ, hd,
      ← evolution_normSq H U lam hH β w base hw c hc t (i,j), ← Complex.sq_norm] at h
    exact Complex.ofReal_injective (sub_eq_zero.mp h)

#print axioms eval_probabilityTarget
#print axioms evolution_normSq
#print axioms instant_uniform_iff_spectral_sign
end CyclePilotInstantSpectral
