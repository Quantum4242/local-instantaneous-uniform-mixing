import CyclePilotPhysicalGapNoHit

/-! Discharge the return coefficient and target-square witnesses using
Hermitian spectral projectors and algebraicity of the real square root. -/
noncomputable section
namespace CyclePilotPhysicalUniformGap
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSchanuelRank CyclePilotPhysicalGapNoHit

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

theorem projector_return_real (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i : n) : ∃ a : RA, realCA a = projector A h k i i := by
  classical
  let Q : Matrix n n ℂ := Matrix.diagonal (fun j=>if mode A h j=k then 1 else 0)
  have hQ : star Q=Q := by
    ext u v
    by_cases huv : u=v
    · subst v
      simp [Q,Matrix.star_eq_conjTranspose]
    · simp [Q,Matrix.star_eq_conjTranspose,Matrix.diagonal_apply,huv,Ne.symm huv]
  have hP : (complexMatrix (projector A h k)).IsHermitian := by
    change star (complexMatrix (projector A h k))=_
    rw [projector_diagonal]
    change star ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary) Q)=_
    rw [← map_star,hQ]
  let c := projector A h k i i
  have hr : ((c:ℂ).re:ℂ)=(c:ℂ) := by
    apply Complex.conj_eq_iff_re.mp
    exact hP.apply i i
  have hA : (c:ℂ).re ∈ RA := by
    apply (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp
    change ((c:ℂ).re:ℂ) ∈ CA
    rw [hr]
    exact c.property
  exact ⟨⟨(c:ℂ).re,hA⟩,Subtype.ext hr⟩

theorem no_instant_uniform_start (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (e : Option I ≃ modes A h) (β : I→RA)
    (hβ : LinearIndependent ℚ (fun r=>(β r:ℝ))) (hm : 3 ≤ Fintype.card I)
    (hgap : ∀ r : I, ((e (some r)).val:ℝ)=((e none).val:ℝ)+(β r:ℝ))
    (i j : n) (hij : i≠j)
    (hsupport : ∀ k : modes A h,projector A h k i i≠0) :
    ¬ ∃ t : ℝ, 0<t ∧ ∀ v : n, ‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2 =
      1/(Fintype.card n:ℝ) := by
  classical
  rintro ⟨t,ht,hall⟩
  choose a ha using fun r : Option I => projector_return_real A h (e r) i
  let b₀ : RA := 1/(Fintype.card n:RA)
  haveI : Nonempty n := ⟨i⟩
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  have hp : 0 < 1/(Fintype.card n:ℝ) := one_div_pos.mpr hn
  have hc : (b₀:ℝ)=1/(Fintype.card n:ℝ) := by simp [b₀]
  let s := Real.sqrt (1/(Fintype.card n:ℝ))
  have hs : s^2 = 1/(Fintype.card n:ℝ) := Real.sq_sqrt hp.le
  have hsa : s ∈ RA := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [hs,← hc]
    exact mem_algebraicClosure_iff.mp b₀.property
  let b : RA := ⟨s,hsa⟩
  have hb : b≠0 := by
    intro he
    have hzero : s=0 := congrArg Subtype.val he
    rw [hzero,zero_pow two_ne_zero] at hs
    exact hp.ne' hs.symm
  have hret := hall i
  have hend := hall j
  rw [← hs] at hret hend
  exact physical_no_hit hSC A h e β hβ hm hgap i j hij a
    (fun r he=>hsupport (e r) (by rw [← ha r,he]; rfl)) ha b hb t ht.ne' hret hend

#print axioms projector_return_real
#print axioms no_instant_uniform_start
end CyclePilotPhysicalUniformGap
