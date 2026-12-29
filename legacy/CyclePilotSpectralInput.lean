import CyclePilotInstantSpectral
import CyclePilotSchanuelAdapter
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Automatic independent integral frequency coordinates from a finite algebraic
real spectrum. Adjoin a single dummy rational generator 1 to cover rank zero
without a second analytic proof. No new spectral assumptions are introduced. -/
noncomputable section
namespace CyclePilotSpectralInput
open Finset Complex CyclePilotCharacterWindow
open scoped ComplexConjugate

abbrev RA := algebraicClosure ℚ ℝ
abbrev CA := algebraicClosure ℚ ℂ

theorem clear_denominators {J : Type} [Fintype J] (q : J → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : J → ℤ, ∀ j, (a j : ℚ) = (D : ℚ) * q j := by
  classical
  let D := ∏ j, (q j).den
  have hD : 0 < D := Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (q j).den_nz)
  have hex (j : J) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * q j := by
    have hd : (q j).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (mem_univ j)
    obtain ⟨e,he⟩ := hd
    refine ⟨(e : ℤ) * (q j).num, ?_⟩
    rw [he, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hn : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
    calc
      _ = ((q j).den : ℚ) * (e : ℚ) * ((q j).num / ((q j).den : ℚ)) := by field_simp
      _ = _ := by rw [Rat.num_div_den] 
  choose a ha using hex
  exact ⟨D,hD,a,ha⟩

theorem integral_frequency_coordinates {n : Type} [Fintype n]
    (l : n → RA) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → RA, ∃ w : n → Fin d → ℤ,
      LinearIndependent ℚ (fun i => (b i : ℝ)) ∧
      ∀ j, (l j : ℝ) = freq (fun i => (b i : ℝ)) (w j) := by
  classical
  let S : Submodule ℚ RA := Submodule.span ℚ (insert 1 (Set.range l))
  let : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ
    (Set.finite_insert.mpr (Set.finite_range l))
  let oneS : S := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  have hone : oneS ≠ 0 := by intro h; exact one_ne_zero (congrArg Subtype.val h)
  let : Nontrivial S := ⟨⟨oneS,0,hone⟩⟩
  let d := Module.finrank ℚ S
  have hd : 0 < d := Module.finrank_pos_iff.mpr inferInstance
  let B := Module.finBasis ℚ S
  let x : n → S := fun j => ⟨l j, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  let q : n × Fin d → ℚ := fun ji => B.repr (x ji.1) ji.2
  obtain ⟨D,hD,a,ha⟩ := clear_denominators q
  let v : Fin d → RA := fun i => B i
  let b : Fin d → RA := fun i => v i / (D : RA)
  let w : n → Fin d → ℤ := fun j i => a (j,i)
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  let f : S →ₗ[ℚ] ℝ := (algebraicClosure ℚ ℝ).val.toLinearMap.comp S.subtype
  have hfinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hv : LinearIndependent ℚ (fun i => (v i : ℝ)) :=
    B.linearIndependent.map' f (LinearMap.ker_eq_bot_of_injective hfinj)
  have hscaled := hv.map' (LinearMap.mulRight ℚ ((D : ℝ)⁻¹))
    (LinearMap.ker_eq_bot_of_injective (mul_left_injective₀ (inv_ne_zero hDreal)))
  refine ⟨d,hd,b,w,?_,?_⟩
  · convert hscaled using 1
    funext i
    change ((v i / (D : RA) : RA) : ℝ) = (v i : ℝ) * (D : ℝ)⁻¹
    simp [div_eq_mul_inv]
  · intro j
    have hs := congrArg f (B.sum_repr (x j))
    simp only [map_sum, map_smul] at hs
    have hs' : (∑ i, (q (j,i) : ℝ) * (v i : ℝ)) = (l j : ℝ) := hs
    rw [← hs', freq]
    apply sum_congr rfl
    intro i _
    have hi := congrArg (fun r : ℚ => (r : ℝ)) (ha (j,i))
    push_cast at hi
    change (q (j,i) : ℝ) * (v i : ℝ) = (a (j,i) : ℝ) * ((v i / (D : RA) : RA) : ℝ)
    rw [hi]
    change (q (j,i) : ℝ) * (v i : ℝ) = ((D : ℝ) * (q (j,i) : ℝ)) * ((v i : ℝ) / (D : ℝ))
    field_simp



/-- The natural coefficient field is closed under complex conjugation. -/
def conjCA : CA ≃+* CA where
  toFun x := ⟨conj (x : ℂ), (map_mem_algebraicClosure_iff
    (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr x.property⟩
  invFun x := ⟨conj (x : ℂ), (map_mem_algebraicClosure_iff
    (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr x.property⟩
  left_inv _x := Subtype.ext (Complex.conj_conj _)
  right_inv _x := Subtype.ext (Complex.conj_conj _)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

def realCA (r : RA) : CA :=
  ⟨((r : ℝ) : ℂ), mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp r.property).algebraMap (A := ℂ))⟩

def imaginaryCA : CA := by
  refine ⟨Complex.I, mem_algebraicClosure_iff.mpr ?_⟩
  exact ⟨Polynomial.X ^ 2 + Polynomial.C 1,
    (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, by simp⟩

def freqCA {I : Type} [Fintype I] (b : I → RA) (w : I → ℤ) : CA :=
  ∑ i, (w i : CA) * realCA (b i)

theorem freqCA_eq {I : Type} [Fintype I] (b : I → RA) (w : I → ℤ) :
    algebraMap CA ℂ (freqCA b w) = (freq (fun i => (b i : ℝ)) w : ℂ) := by
  simp [freqCA, freq, map_sum, map_mul, realCA]


/-- An input spectral resolution has finitely many modes; the number of
modes can differ from the number of vertices. The Laurent target is computed
from the spectral projectors, so repeated eigenspaces require no arbitrary
choice of algebraic eigenvectors. -/
theorem spectral_resolution_sign {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (hSC : CyclePilotSchanuelAdapter.StandardSchanuel)
    (H : Matrix n n ℂ) (lam : m → RA) (c : (n × n) → m → CA)
    (hE : ∀ t : ℝ, ∀ ij : n × n,
      CyclePilotMatrix.evolution H t ij.1 ij.2 =
        ∑ k, (c ij k : ℂ) * Complex.exp (((lam k : ℝ) * t : ℝ) * Complex.I)) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → RA, ∃ w : m → Fin d → ℤ,
      LinearIndependent ℚ (fun i => (b i : ℝ)) ∧
      (∀ k, (lam k : ℝ) = freq (fun i => (b i : ℝ)) (w k)) ∧
      ((∃ t : ℝ, 0 < t ∧ ∀ i j, ‖CyclePilotMatrix.evolution H t i j‖ ^ 2 =
        1 / (Fintype.card n : ℝ)) ↔
        (∀ ij, CyclePilotInstantSpectral.probabilityTarget conjCA (c ij) w
          (1 / (Fintype.card n : CA)) = 0) ∨
        CyclePilotExactSign.SignCertificate (fun ij => CyclePilotInstantSpectral.probabilityTarget
          conjCA (c ij) w (1 / (Fintype.card n : CA)))) := by
  classical
  obtain ⟨d,hd,b,w,hb,hw⟩ := integral_frequency_coordinates lam
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let β := fun i => (b i : ℝ)
  let target := fun ij => CyclePilotInstantSpectral.probabilityTarget conjCA (c ij) w
    (1 / (Fintype.card n : CA))
  have hsig := CyclePilotExactSign.exact_sign_iff
    (CyclePilotSchanuelAdapter.schanuelRank_of_standard hSC)
    conjCA (fun _ => rfl) β hb
    (fun i => realCA (b i) * imaginaryCA) (fun _ => rfl)
    (freqCA b) (freqCA_eq b) target
  refine ⟨d,hd,b,w,hb,hw,?_⟩
  change _ ↔ (∀ ij, target ij = 0) ∨ CyclePilotExactSign.SignCertificate target
  rw [← hsig]
  have hamp (t : ℝ) (ij : n × n) :
      CyclePilotLaurentTime.eval (CyclePilotPhaseCriterion.timePhase β t)
        (CyclePilotInstantSpectral.amplitude (c ij) w) =
      CyclePilotMatrix.evolution H t ij.1 ij.2 := by
    rw [CyclePilotInstantSpectral.eval_amplitude, hE]
    apply sum_congr rfl
    intro k _
    rw [CyclePilotLaurentTime.wordPhase_time, Circle.coe_exp, hw]
    rfl
  have heval (t : ℝ) (ij : n × n) :
      CyclePilotLaurentTime.eval (CyclePilotPhaseCriterion.timePhase β t) (target ij) =
        ((‖CyclePilotMatrix.evolution H t ij.1 ij.2‖ ^ 2 : ℝ) : ℂ) -
        ((1 / (Fintype.card n : ℝ) : ℝ) : ℂ) := by
    unfold target
    rw [CyclePilotInstantSpectral.eval_probabilityTarget conjCA (fun _ => rfl),
      hamp, Complex.sq_norm]
    simp
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  constructor
  · intro h ij
    rw [heval, h, sub_self]
  · intro h i j
    have hh := h (i,j)
    rw [heval] at hh
    exact Complex.ofReal_injective (sub_eq_zero.mp hh)

#print axioms freqCA_eq
#print axioms spectral_resolution_sign
#print axioms clear_denominators
#print axioms integral_frequency_coordinates
end CyclePilotSpectralInput
