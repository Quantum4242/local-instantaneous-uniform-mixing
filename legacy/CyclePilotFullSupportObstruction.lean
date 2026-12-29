import CyclePilotSchanuelRank

/-! Application of the principal Laurent kernel and support-rigidity lemmas.
The new return-polynomial irreducibility lemma is a separate analytic input.
This file certifies the remaining coefficient obstruction, also for local
mixing; it does not assume independent coherence variables. -/
noncomputable section
namespace CyclePilotFullSupportObstruction
open Complex AddMonoidAlgebra CyclePilotPhaseCriterion CyclePilotLaurentTime
  CyclePilotLaurentDegree CyclePilotSchanuelRank CyclePilotFiniteRelations CyclePilotWordPhaseAlgebra
open scoped ComplexConjugate
variable {I K : Type} [Fintype I] [Nonempty I] [Field K] [Algebra K ℂ]
  [Algebra ℚ K] [IsScalarTower ℚ K ℂ] [Algebra.IsAlgebraic ℚ K]

/-- At a common actual hit, an irreducible target and another nonzero
target supported inside it are necessarily scalar multiples. -/
theorem constant_multiple_of_hit (hSC : SchanuelRank)
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (ν : I → K) (hν : ∀ i, algebraMap K ℂ (ν i) = (β i : ℂ)*Complex.I)
    (t : ℝ) (ht : t ≠ 0) (p q : Laurent K I) (hp : Irreducible p) (hq : q ≠ 0)
    (hsub : q.coeff.support ⊆ p.coeff.support)
    (hpz : eval (timePhase β t) p = 0) (hqz : eval (timePhase β t) q = 0) :
    ∃ a : K, q = p * single 0 a := by
  obtain ⟨g,hg,_,hker⟩ := principal_kernel_of_schanuel hSC β hβ t ht ν hν
    ⟨p,hp.ne_zero,hpz⟩
  have hassoc := hg.associated_of_dvd hp (hker p hpz)
  obtain ⟨s,hs⟩ := hassoc.dvd'.trans (hker q hqz)
  have hs0 : s ≠ 0 := by intro h; exact hq (by rw [hs,h,mul_zero])
  have hs' : (p*s).coeff.support ⊆ p.coeff.support := hs ▸ hsub
  have he := quotient_support_zero (frequencyLinear β).toAddMonoidHom
    (freq_injective β hβ) p s hp.ne_zero hs0 hs'
  exact ⟨s.coeff 0,by rwa [← he]⟩

/-- A negative constant times three positive pair products cannot be the
three pairwise coherences of three complex amplitudes. -/
theorem no_negative_triangle (r a₁ a₂ a₃ : ℝ)
    (hr : 0 < r) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (b₁ b₂ b₃ : ℂ)
    (h12 : b₁ * conj b₂ = ((-r*a₁*a₂ : ℝ) : ℂ))
    (h23 : b₂ * conj b₃ = ((-r*a₂*a₃ : ℝ) : ℂ))
    (h13 : b₁ * conj b₃ = ((-r*a₁*a₃ : ℝ) : ℂ)) : False := by
  have e : (b₁ * conj b₂) * (b₂ * conj b₃) =
      (b₂ * conj b₂) * (b₁ * conj b₃) := by ring
  rw [h12,h23,h13,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_mul] at e
  have er := Complex.ofReal_injective e
  have hl : 0 < (-r*a₁*a₂) * (-r*a₂*a₃) :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) h₁) h₂)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) h₂) h₃)
  have hr' : Complex.normSq b₂ * (-r*a₁*a₃) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) h₁.le) h₃.le)
  linarith

/-- Formal no-hit rule after the return target's irreducibility and
three coefficients are supplied. The ratio is read from the all-one phase.
The coefficients can represent a single start and two distinct endpoints. -/
theorem irreducible_return_no_hit (hSC : SchanuelRank)
    (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (ν : I → K) (hν : ∀ i, algebraMap K ℂ (ν i) = (β i : ℂ)*Complex.I)
    (p q : Laurent K I) (hp : Irreducible p) (hq : q ≠ 0)
    (hsub : q.coeff.support ⊆ p.coeff.support)
    (z₀ : Phase (n := I)) (hz₀ : eval z₀ p ≠ 0)
    (r a₁ a₂ a₃ : ℝ) (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hratio : eval z₀ q = (-r : ℝ) * eval z₀ p)
    (b₁ b₂ b₃ : ℂ) (w12 w23 w13 : I → ℤ)
    (hp12 : algebraMap K ℂ (p.coeff w12) = ((a₁*a₂ : ℝ) : ℂ))
    (hp23 : algebraMap K ℂ (p.coeff w23) = ((a₂*a₃ : ℝ) : ℂ))
    (hp13 : algebraMap K ℂ (p.coeff w13) = ((a₁*a₃ : ℝ) : ℂ))
    (hq12 : algebraMap K ℂ (q.coeff w12) = b₁ * conj b₂)
    (hq23 : algebraMap K ℂ (q.coeff w23) = b₂ * conj b₃)
    (hq13 : algebraMap K ℂ (q.coeff w13) = b₁ * conj b₃) :
    ¬ ∃ t : ℝ, 0 < t ∧ eval (timePhase β t) p = 0 ∧ eval (timePhase β t) q = 0 := by
  rintro ⟨t,ht,hpz,hqz⟩
  obtain ⟨a,ha⟩ := constant_multiple_of_hit hSC β hβ ν hν t ht.ne' p q hp hq hsub hpz hqz
  rw [ha,map_mul,eval_single] at hratio
  rw [show wordPhase z₀ 0 = 1 by simp [wordPhase],Circle.coe_one,mul_one] at hratio
  have hscalar : algebraMap K ℂ a = (-r : ℝ) := by
    apply mul_left_cancel₀ hz₀
    exact hratio.trans (mul_comm _ _)
  have hcoeff (w : I → ℤ) : algebraMap K ℂ (q.coeff w) =
      algebraMap K ℂ (p.coeff w) * ((-r : ℝ) : ℂ) := by
    rw [ha,coeff_mul_single_zero,map_mul,hscalar]
  apply no_negative_triangle r a₁ a₂ a₃ hr ha₁ ha₂ ha₃ b₁ b₂ b₃
  · rw [← hq12,hcoeff,hp12]
    push_cast
    ring
  · rw [← hq23,hcoeff,hp23]
    push_cast
    ring
  · rw [← hq13,hcoeff,hp13]
    push_cast
    ring

#print axioms constant_multiple_of_hit
#print axioms no_negative_triangle
#print axioms irreducible_return_no_hit
end CyclePilotFullSupportObstruction
