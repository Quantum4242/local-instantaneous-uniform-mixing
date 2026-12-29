import CyclePilotThreeModeCoefficients

/-! A common constant proportionality of the return and endpoint
polynomials would give three incompatible negative coherences. -/
noncomputable section
namespace CyclePilotThreeModeNoScalar
open Polynomial Complex CyclePilotSpectralInput CyclePilotThreeModeCoefficients
  CyclePilotQuadraticRank CyclePilotFullSupportObstruction
open scoped ComplexConjugate

theorem no_scalar (a b c r : RA)
    (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) (hc : 0<(c:ℝ))
    (hr : 0<(r:ℝ)) (hr1 : (r:ℝ)<1)
    (hsum : realCA a+realCA b+realCA c=1)
    (d₀ d₁ d₂ s : CA) (hsumd : d₀+d₁+d₂=0)
    (hL : leading d₀ d₁ d₂ (conjCA d₀) (conjCA d₂) =
      leading (realCA a) (realCA b) (realCA c) (realCA a) (realCA c)*C s)
    (hM : middle d₀ d₁ d₂ (conjCA d₀) (conjCA d₁) (conjCA d₂) ((realCA r)^2) =
      middle (realCA a) (realCA b) (realCA c) (realCA a) (realCA b) (realCA c) ((realCA r)^2)*C s)
    (hC : constant d₀ d₂ (conjCA d₁)=constant (realCA a) (realCA c) (realCA b)*C s) :
    False := by
  let A := realCA a
  let B := realCA b
  let D := realCA c
  let R := realCA r
  have hsconj : conjCA d₀+conjCA d₁+conjCA d₂=0 := by
    simpa only [map_add,map_zero] using congrArg conjCA hsumd
  have hp := sum_eval_one A B D A B D (R^2)
  have hq := sum_eval_one d₀ d₁ d₂ (conjCA d₀) (conjCA d₁) (conjCA d₂) (R^2)
  change A+B+D=1 at hsum
  rw [hsum,one_mul] at hp
  rw [hsumd,hsconj,zero_mul,zero_sub] at hq
  change leading d₀ d₁ d₂ (conjCA d₀) (conjCA d₂)=leading A B D A D*C s at hL
  change middle d₀ d₁ d₂ (conjCA d₀) (conjCA d₁) (conjCA d₂) (R^2)=middle A B D A B D (R^2)*C s at hM
  change constant d₀ d₂ (conjCA d₁)=constant A D B*C s at hC
  rw [hL,hM,hC] at hq
  simp only [eval_mul,eval_C] at hq
  rw [← add_mul,← add_mul,hp] at hq
  have hsC : (1-((r:ℝ):ℂ)^2)*(s:ℂ)=-((r:ℝ):ℂ)^2 := by
    -- The two occurrences of the real algebraic radius are embedded in C.
    exact congrArg Subtype.val hq
  let ρ := (r:ℝ)^2/(1-(r:ℝ)^2)
  have hden : 0<1-(r:ℝ)^2 := by nlinarith
  have hρ : 0<ρ := div_pos (sq_pos_of_pos hr) hden
  have hdenC : (1-((r:ℝ):ℂ)^2)≠0 := by
    change (1:ℂ)-((r:ℝ):ℂ)^2≠0
    exact_mod_cast hden.ne'
  have hs : (s:ℂ)=(-(ρ:ℝ):ℂ) := by
    apply mul_left_cancel₀ hdenC
    rw [hsC]
    dsimp [ρ]
    push_cast
    field_simp [hdenC]
  have hd₁ := congrArg (fun p : CA[X]=>p.coeff 1) hL
  have hd₂ := congrArg (fun p : CA[X]=>p.coeff 2) hC
  have hd₃ := congrArg (fun p : CA[X]=>p.coeff 2) hM
  have h10 : d₁*conjCA d₀=B*A*s := by
    simpa [leading,coeff_mul_C,coeff_add,coeff_C_mul,coeff_X] using hd₁
  have h21 : conjCA d₁*d₂=B*D*s := by
    simp only [constant,coeff_mul_C,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X] at hd₂
    norm_num at hd₂
    exact hd₂
  have h20 : d₂*conjCA d₀=D*A*s := by
    simp only [middle,quad,coeff_mul_C,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] at hd₃
    norm_num at hd₃
    exact hd₃
  apply no_negative_triangle ρ (c:ℝ) (b:ℝ) (a:ℝ) hρ hc hb ha (d₂:ℂ) (d₁:ℂ) (d₀:ℂ)
  · have hh := congrArg Subtype.val h21
    change conj (d₁:ℂ)*(d₂:ℂ)=((b:ℝ):ℂ)*((c:ℝ):ℂ)*(s:ℂ) at hh
    rw [hs] at hh
    push_cast
    linear_combination hh
  · have hh := congrArg Subtype.val h10
    change (d₁:ℂ)*conj (d₀:ℂ)=((b:ℝ):ℂ)*((a:ℝ):ℂ)*(s:ℂ) at hh
    rw [hs] at hh
    push_cast
    linear_combination hh
  · have hh := congrArg Subtype.val h20
    change (d₂:ℂ)*conj (d₀:ℂ)=((c:ℝ):ℂ)*((a:ℝ):ℂ)*(s:ℂ) at hh
    rw [hs] at hh
    push_cast
    linear_combination hh

#print axioms no_scalar
end CyclePilotThreeModeNoScalar
