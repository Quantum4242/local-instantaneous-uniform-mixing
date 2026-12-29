import CyclePilotThreeModeIrreducible

/-! A rational-function multiplier becomes constant if the source
linear coefficient has a root where another coefficient does not
vanish. This avoids constructing or factoring multivariate Laurent
polynomials. -/
noncomputable section
namespace CyclePilotLinearMultiplier
open Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem constant_multiplier (y : L) (hy : Transcendental F y)
    (a b d e : F) (ha : a≠0) (p q P Q : F[X])
    (hsep : p.eval (-b/a)≠0 ∨ q.eval (-b/a)≠0)
    (k : L)
    (hlin : aeval y (C d*X+C e) = aeval y (C a*X+C b)*k)
    (hp : aeval y P=aeval y p*k) (hq : aeval y Q=aeval y q*k) :
    ∃ s : F, C d*X+C e = (C a*X+C b)*C s ∧ P=p*C s ∧ Q=q*C s := by
  let l : F[X] := C a*X+C b
  let L' : F[X] := C d*X+C e
  have hlin' : aeval y L'=aeval y l*k := hlin
  have hinj := transcendental_iff_injective.mp hy
  have hP : L'*p=l*P := by
    apply hinj
    simp only [map_mul,hlin',hp]
    ring
  have hQ : L'*q=l*Q := by
    apply hinj
    simp only [map_mul,hlin',hq]
    ring
  let z := -b/a
  have hlz : l.eval z=0 := by
    simp only [l,eval_add,eval_mul,eval_C,eval_X,z]
    field_simp [ha]
    ring
  have hLz : L'.eval z=0 := by
    rcases hsep with h|h
    · have he := congrArg (Polynomial.eval z) hP
      simp only [eval_mul,hlz,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right h
    · have he := congrArg (Polynomial.eval z) hQ
      simp only [eval_mul,hlz,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right h
  let s := d/a
  have he : e=b*s := by
    simp only [L',eval_add,eval_mul,eval_C,eval_X,z] at hLz
    dsimp [s]
    field_simp [ha] at hLz ⊢
    linear_combination hLz
  have hd : d=a*s := by dsimp [s]; field_simp [ha]
  have hpoly : L'=l*C s := by
    simp only [L',l,hd,he,map_mul]
    ring
  have hl0 : l≠0 := by
    intro h
    have hh := congrArg (fun p : F[X]=>p.coeff 1) h
    simpa [l,ha] using hh
  have hly : aeval y l≠0 := by
    intro hz
    apply hl0
    exact hinj (by rw [hz,map_zero])
  have hk : algebraMap F L s=k := by
    apply mul_left_cancel₀ hly
    rw [← hlin',hpoly,map_mul,aeval_C]
  refine ⟨s,?_,?_,?_⟩
  · exact hpoly
  · apply hinj
    rw [map_mul,aeval_C,hk,hp]
  · apply hinj
    rw [map_mul,aeval_C,hk,hq]

#print axioms constant_multiplier
end CyclePilotLinearMultiplier
