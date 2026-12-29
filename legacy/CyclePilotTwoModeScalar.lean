import CyclePilotSupportedReadout

/-! For one nonzero gap the time parameter is replaced exactly by the
single real variable D=2(1-cos βt), ranging over (0,4] at nontrivial times. -/
noncomputable section
namespace CyclePilotTwoModeScalar
open Complex
open scoped ComplexConjugate

def distance (x : ℝ) : ℝ := 2*(1-Real.cos x)

theorem exp_re (x : ℝ) : (Circle.exp x:ℂ).re=Real.cos x := by
  rw [Circle.coe_exp,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem distance_bounds (x : ℝ) : 0≤distance x ∧ distance x≤4 := by
  unfold distance
  constructor <;> linarith [Real.cos_le_one x,Real.neg_one_le_cos x]

theorem distance_realize (β D : ℝ) (hβ : β≠0) (hD : 0<D) (hD4 : D≤4) :
    ∃ t : ℝ, 0<t ∧ distance (β*t)=D := by
  let θ := Real.arccos (1-D/2)
  have hθ : 0<θ := Real.arccos_pos.mpr (by linarith)
  have hc : Real.cos θ=1-D/2 := Real.cos_arccos (by linarith) (by linarith)
  refine ⟨θ/|β|,div_pos hθ (abs_pos.mpr hβ),?_⟩
  have harg : β*(θ/|β|)=θ ∨ β*(θ/|β|) = -θ := by
    by_cases hp : 0≤β
    · left
      rw [abs_of_nonneg hp]
      field_simp
    · right
      rw [abs_of_neg (lt_of_not_ge hp)]
      field_simp
  rcases harg with he|he <;> rw [he,distance] <;> simp only [Real.cos_neg,hc] <;> ring

theorem return_norm (a x : ℝ) :
    ‖((1-a:ℝ):ℂ)+(a:ℂ)*(Circle.exp x:ℂ)‖^2 =
      1-a*(1-a)*distance x := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_mul,
    Circle.normSq_coe,mul_one,Complex.normSq_ofReal,Complex.normSq_ofReal,map_mul,
    Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [exp_re,distance]
  ring

theorem endpoint_norm (w : ℂ) (x : ℝ) :
    ‖-w+w*(Circle.exp x:ℂ)‖^2 = distance x*‖w‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    show -w+w*(Circle.exp x:ℂ)=w*((Circle.exp x:ℂ)-1) by ring,Complex.normSq_mul,
    Complex.normSq_sub,Circle.normSq_coe,Complex.normSq_one,map_one,mul_one,exp_re,distance]
  ring

#print axioms distance_realize
#print axioms return_norm
#print axioms endpoint_norm
end CyclePilotTwoModeScalar
