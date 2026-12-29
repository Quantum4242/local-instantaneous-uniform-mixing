import CyclePilotLinearMultiplier
import CyclePilotFullSupportObstruction
import CyclePilotReturnContradiction

/-! The two-variable return and endpoint coefficients after clearing
one reciprocal phase. The return coefficient vector has no common
root except on the already isolated degenerate boundary. -/
noncomputable section
namespace CyclePilotThreeModeCoefficients
open Polynomial CyclePilotQuadraticRank CyclePilotSpectralInput
variable {F : Type} [Field F]

def leading (u v w u' w' : F) : F[X] := C (v*u')*X+C (v*w')
def middle (u v w u' v' w' q : F) : F[X] :=
  quad (w*u') (u*u'+v*v'+w*w'-q) (u*w')
def constant (u w v' : F) : F[X] := C (v'*w)*X^2+C (v'*u)*X

theorem sum_eval_one (u v w u' v' w' q : F) :
    (leading u v w u' w').eval 1+(middle u v w u' v' w' q).eval 1+
      (constant u w v').eval 1=(u+v+w)*(u'+v'+w')-q := by
  simp [leading,middle,constant,quad]
  ring

theorem root_separated (a b c r : F) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hac : a+c≠0) (hbr : b+r≠0)
    (hneq : a≠c ∨ b≠r) :
    (middle a b c a b c (r^2)).eval (-(b*c)/(b*a))≠0 ∨
      (constant a c b).eval (-(b*c)/(b*a))≠0 := by
  have hz : -(b*c)/(b*a)= -c/a := by field_simp [ha,hb]
  rw [hz]
  by_cases he : a=c
  · left
    have hbr' : b≠r := hneq.resolve_left (fun h=>h he)
    have hw : -c/a=(-1:F) := by rw [← he]; field_simp [ha]
    rw [hw,← he]
    simp only [middle,quad,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    intro hh
    have hf : (b-r)*(b+r)=0 := by linear_combination -hh
    exact mul_ne_zero (sub_ne_zero.mpr hbr') hbr hf
  · right
    intro hh
    simp only [constant,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hh
    field_simp [ha] at hh
    have hf : b*c*(c-a)*(c+a)=0 := by
      linear_combination hh
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) (sub_ne_zero.mpr (Ne.symm he)))
      (by rwa [add_comm]) hf

#print axioms sum_eval_one
#print axioms root_separated
end CyclePilotThreeModeCoefficients
