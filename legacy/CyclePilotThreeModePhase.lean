import CyclePilotMobiusBridge
import CyclePilotSchanuelRank

/-! Physical norm equations and the two exceptional branches, including
the all-equal case. -/
noncomputable section
namespace CyclePilotThreeModePhase
open Complex CyclePilotSpectralInput CyclePilotSchanuelRank CyclePilotPhaseCriterion
  CyclePilotThreeModeBoundary
open scoped ComplexConjugate

theorem triple_product (x y : Circle) (d u v : CA) (r : RA)
    (h : ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=(r:ℝ)^2) :
    ((d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ))*
      ((conjCA d:ℂ)+(conjCA u:ℂ)/(x:ℂ)+(conjCA v:ℂ)/(y:ℂ))= ((r:ℝ):ℂ)^2 := by
  have hc : ((conjCA d:ℂ)+(conjCA u:ℂ)/(x:ℂ)+(conjCA v:ℂ)/(y:ℂ)) =
      conj ((d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)) := by
    rw [map_add,map_add,map_mul,map_mul,← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,
      Circle.coe_inv,Circle.coe_inv,div_eq_mul_inv,div_eq_mul_inv]
    rfl
  rw [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h,Complex.ofReal_pow]

theorem real_triple_product (x y : Circle) (a b c r : RA)
    (h : ‖((a:ℝ):ℂ)+((b:ℝ):ℂ)*(x:ℂ)+((c:ℝ):ℂ)*(y:ℂ)‖^2=(r:ℝ)^2) :
    (((a:ℝ):ℂ)+((b:ℝ):ℂ)*(x:ℂ)+((c:ℝ):ℂ)*(y:ℂ))*
      (((a:ℝ):ℂ)+((b:ℝ):ℂ)/(x:ℂ)+((c:ℝ):ℂ)/(y:ℂ))= ((r:ℝ):ℂ)^2 := by
  have hh := triple_product x y (realCA a) (realCA b) (realCA c) r h
  simp only [CyclePilotReturnContradiction.realCA_conj] at hh
  exact hh

theorem weight_boundary (x y : Circle) (ht : Transcendental CA (x:ℂ) ∨ Transcendental CA (y:ℂ))
    (a b c r : RA) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) (hc : 0<(c:ℝ))
    (hr : 0<(r:ℝ)) (hr1 : (r:ℝ)<1)
    (hsum : realCA a+realCA b+realCA c=1)
    (d u v : CA) (hs : d+u+v=0)
    (hret : ‖((a:ℝ):ℂ)+((b:ℝ):ℂ)*(x:ℂ)+((c:ℝ):ℂ)*(y:ℂ)‖^2=(r:ℝ)^2)
    (hend : ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=(r:ℝ)^2) :
    (b=a ∧ r=c) ∨ (b=c ∧ r=a) ∨ (a=c ∧ b=r) := by
  classical
  by_contra hn
  have hR := real_triple_product x y a b c r hret
  have hE := triple_product x y d u v r hend
  rcases ht with hx|hy
  · refine CyclePilotThreeModeNonboundary.no_hit y x hx a c b r ha hc hb hr hr1 ?_ ?_ d v u ?_ ?_ ?_
    · linear_combination hsum
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · exact hn (Or.inr (Or.inr ⟨h₁.symm,h₂.symm⟩))
      · exact hn (Or.inr (Or.inl ⟨h₁.symm,h₂⟩))
      · exact hn (Or.inl ⟨h₁.symm,h₂.symm⟩)
    · linear_combination hs
    · convert hR using 1 <;> ring
    · convert hE using 1 <;> ring
  · exact CyclePilotThreeModeNonboundary.no_hit x y hy a b c r ha hb hc hr hr1 hsum hn d u v hs hR hE

theorem special_phase (x y : Circle) (ht : Transcendental CA (x:ℂ) ∨ Transcendental CA (y:ℂ))
    (a r : RA) (ha : 0<(a:ℝ)) (hr : 0<(r:ℝ))
    (d u v : CA) (hs : d+u+v=0)
    (hret : ‖((r:ℝ):ℂ)+((a:ℝ):ℂ)*(x:ℂ)+((a:ℝ):ℂ)*(y:ℂ)‖^2=(r:ℝ)^2)
    (hend : ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=(r:ℝ)^2) :
    (x:ℂ)+(y:ℂ)=0 ∨ (a=r ∧ ((x:ℂ)= -1 ∨ (y:ℂ)= -1)) := by
  have hp := real_triple_product x y r a a r hret
  have ha0 : ((a:ℝ):ℂ)≠0 := by exact_mod_cast ha.ne'
  rcases return_split ((a:ℝ):ℂ) ((r:ℝ):ℂ) (x:ℂ) (y:ℂ) ha0 (Circle.coe_ne_zero x) (Circle.coe_ne_zero y) hp with h|h
  · exact Or.inl h
  · by_cases he : a=r
    · right
      refine ⟨he,?_⟩
      rw [← he] at h
      have hf : ((a:ℝ):ℂ)*(1+(x:ℂ))*(1+(y:ℂ))=0 := by linear_combination h
      by_cases h₁ : 1+(x:ℂ)=0
      · left; linear_combination h₁
      · right
        have h₂ := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero ha0 h₁)
        linear_combination h₂
    · exfalso
      rcases ht with hx|hy
      · exact CyclePilotMobiusBridge.no_endpoint a r ha hr he x y hx h d u v hs hend
      · refine CyclePilotMobiusBridge.no_endpoint a r ha hr he y x hy ?_ d v u ?_ ?_
        · convert h using 1 <;> ring
        · linear_combination hs
        · convert hend using 2 <;> ring

theorem antipodal_iff (x y : Circle) (hxy : (x:ℂ)+(y:ℂ)=0)
    (ht : Transcendental CA (x:ℂ) ∨ Transcendental CA (y:ℂ))
    (d u v : CA) (r : RA) :
    ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=(r:ℝ)^2 ↔
      (d=0 ∧ ‖((u-v:CA):ℂ)‖^2=(r:ℝ)^2) ∨
      (u=v ∧ ‖(d:ℂ)‖^2=(r:ℝ)^2) := by
  have hx : Transcendental CA (x:ℂ) := by
    rcases ht with h|h
    · exact h
    · intro hx'
      apply h
      have he : (y:ℂ)=-(x:ℂ) := by linear_combination hxy
      rw [he]
      exact hx'.neg
  have he : (d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)=(d:ℂ)+((u-v:CA):ℂ)*(x:ℂ) := by
    change _=(d:ℂ)+((u:ℂ)-(v:ℂ))*(x:ℂ)
    linear_combination (v:ℂ)*hxy
  rw [he,antipodal_endpoint x hx d (u-v) r,sub_eq_zero]

/-- Exact time phases for two independent gaps cannot both be algebraic. -/
theorem phase_transcendental (hSC : SchanuelRank) (β : Fin 2→RA)
    (hβ : LinearIndependent ℚ (fun i=>(β i:ℝ))) (t : ℝ) (ht : t≠0) :
    Transcendental CA (timePhase (fun i=>(β i:ℝ)) t 0:ℂ) ∨
      Transcendental CA (timePhase (fun i=>(β i:ℝ)) t 1:ℂ) := by
  obtain ⟨i,hi⟩ := phase_rank_from_schanuel (K:=CA) hSC (fun i=>(β i:ℝ)) hβ t ht
    (fun i=>realCA (β i)*imaginaryCA) (fun i=>rfl)
  fin_cases i
  · right
    exact hi.transcendental ⟨1,by decide⟩
  · left
    exact hi.transcendental ⟨0,by decide⟩

#print axioms weight_boundary
#print axioms special_phase
#print axioms antipodal_iff
#print axioms phase_transcendental
end CyclePilotThreeModePhase
