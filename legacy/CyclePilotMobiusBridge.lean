import CyclePilotMobiusPolynomial

/-! Convert the actual second branch of the return factorization
into the certified impossible polynomial identity. -/
noncomputable section
namespace CyclePilotMobiusBridge
open Polynomial Complex CyclePilotSpectralInput CyclePilotQuadraticRank
  CyclePilotMobiusPolynomial
open scoped ComplexConjugate

theorem no_endpoint (a r : RA) (ha : 0<(a:ℝ)) (hr : 0<(r:ℝ)) (har : a≠r)
    (x y : Circle) (hx : Transcendental CA (x:ℂ))
    (hrel : ((a:ℝ):ℂ)*((x:ℂ)+(y:ℂ))+((r:ℝ):ℂ)*(1+(x:ℂ)*(y:ℂ))=0)
    (d u v : CA) (hs : d+u+v=0)
    (h : ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=(r:ℝ)^2) : False := by
  let A := realCA a
  let R := realCA r
  let p := quad (R*u) ((A-R)*u-(A+R)*v) (-A*u-(A+R)*v)
  let q := quad (-A*conjCA u-(A+R)*conjCA v) ((A-R)*conjCA u-(A+R)*conjCA v) (R*conjCA u)
  let w := C (R^2)*X*(C R*X+C A)*(C A*X+C R)
  let X₀ := (x:ℂ)
  let Y₀ := (y:ℂ)
  let U := (u:ℂ)*(X₀-1)+(v:ℂ)*(Y₀-1)
  let V := (conjCA u:ℂ)*(1/X₀-1)+(conjCA v:ℂ)*(1/Y₀-1)
  have hsC : (d:ℂ)+(u:ℂ)+(v:ℂ)=0 := congrArg Subtype.val hs
  have hU : U=(d:ℂ)+(u:ℂ)*X₀+(v:ℂ)*Y₀ := by dsimp [U]; linear_combination -hsC
  have hV : V=conj U := by
    dsimp [U,V]
    rw [map_add,map_mul,map_mul,map_sub,map_sub,map_one]
    change (conjCA u:ℂ)*(1/X₀-1)+(conjCA v:ℂ)*(1/Y₀-1)=_
    have hx' : conj X₀=1/X₀ := by rw [one_div,← Circle.coe_inv, Circle.coe_inv_eq_conj]
    have hy' : conj Y₀=1/Y₀ := by rw [one_div,← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [hx',hy']
    rfl
  have hUV : U*V=(R:ℂ)^2 := by
    rw [hV,Complex.mul_conj,Complex.normSq_eq_norm_sq,hU]
    change ((‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2:ℝ):ℂ)=_
    rw [h,Complex.ofReal_pow]
    rfl
  have hrel' : (A:ℂ)*(X₀+Y₀)+(R:ℂ)*(1+X₀*Y₀)=0 := hrel
  have hx0 : X₀≠0 := Circle.coe_ne_zero x
  have hy0 : Y₀≠0 := Circle.coe_ne_zero y
  have hP : aeval X₀ p = ((R:ℂ)*X₀+(A:ℂ))*U := by
    simp only [p,quad,map_add,map_mul,map_sub,map_neg,map_pow,aeval_C,aeval_X]
    change (R:ℂ)*(u:ℂ)*X₀^2+
      ((((A:ℂ)-(R:ℂ))*(u:ℂ)-((A:ℂ)+(R:ℂ))*(v:ℂ))*X₀+
      (-(A:ℂ)*(u:ℂ)-((A:ℂ)+(R:ℂ))*(v:ℂ)))=_
    dsimp only [U]
    linear_combination -(v:ℂ)*hrel'
  have hQ : aeval X₀ q = X₀*((A:ℂ)*X₀+(R:ℂ))*V := by
    simp only [q,quad,map_add,map_mul,map_sub,map_neg,map_pow,aeval_C,aeval_X]
    change (-(A:ℂ)*(conjCA u:ℂ)-((A:ℂ)+(R:ℂ))*(conjCA v:ℂ))*X₀^2+
      ((((A:ℂ)-(R:ℂ))*(conjCA u:ℂ)-((A:ℂ)+(R:ℂ))*(conjCA v:ℂ))*X₀+
      (R:ℂ)*(conjCA u:ℂ))=_
    dsimp only [V]
    field_simp [hx0,hy0]
    linear_combination -(conjCA v:ℂ)*X₀*hrel'
  have hW : aeval X₀ w = (R:ℂ)^2*X₀*((R:ℂ)*X₀+(A:ℂ))*((A:ℂ)*X₀+(R:ℂ)) := by
    simp only [w,map_mul,map_add,map_pow,aeval_C,aeval_X]
    rfl
  have hpoly : p*q=w := by
    apply (transcendental_iff_injective.mp hx)
    rw [map_mul,hP,hQ,hW]
    calc
      _ = (U*V)*X₀*((R:ℂ)*X₀+(A:ℂ))*((A:ℂ)*X₀+(R:ℂ)) := by ring
      _ = _ := by rw [hUV]
  exact impossible_identity a r ha hr har u v hpoly

#print axioms no_endpoint
end CyclePilotMobiusBridge
