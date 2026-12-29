import CyclePilotThreeModeSquare

/-! Finite group averaging certificate for relative spectral independence.
The underlying Galois relation principle is classical (J. D. Dixon,
Polynomials with nontrivial relations between their roots, Acta Arith.
82 (1997), Theorem 1'). This proof works directly with the invariant
rational relations and an elementary Gram matrix. -/
noncomputable section
namespace CyclePilotDoubleTransitiveGaps
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]

def gram (ρ : G→*Equiv.Perm I) (lam : I→ℝ) (i j : I) : ℝ :=
  ∑ g, lam (ρ g i)*lam (ρ g j)

theorem gram_invariant (ρ : G→*Equiv.Perm I) (lam : I→ℝ) (g : G) (i j : I) :
    gram ρ lam (ρ g i) (ρ g j)=gram ρ lam i j := by
  unfold gram
  have hh := Equiv.sum_comp (Equiv.mulRight g) (fun h=>lam (ρ h i)*lam (ρ h j))
  change (∑ h:G,lam (ρ (h*g) i)*lam (ρ (h*g) j))=∑ h:G,lam (ρ h i)*lam (ρ h j) at hh
  simpa only [map_mul,Equiv.Perm.mul_apply] using hh

theorem zero_sum_relation (ρ : G→*Equiv.Perm I) (lam : I→ℝ)
    (hcard : 1<Fintype.card I) (hinj : Function.Injective lam)
    (htrans : ∀ i j k l : I, i≠j → k≠l → ∃ g : G,ρ g i=k ∧ ρ g j=l)
    (hinv : ∀ c : I→ℚ, (∑ i,(c i:ℝ)*lam i)=0 → ∀ g : G, (∑ i,(c i:ℝ)*lam (ρ g i))=0)
    (c : I→ℚ) (hs : (∑ i,c i)=0) (hz : (∑ i,(c i:ℝ)*lam i)=0) :
    ∀ i,c i=0 := by
  classical
  intro i
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  let D := gram ρ lam i i
  let B := gram ρ lam i j
  have hdiag : gram ρ lam j j=D := by
    obtain ⟨g,hg,hg'⟩ := htrans i j j i hji.symm hji
    have hh := gram_invariant ρ lam g i i
    rw [hg] at hh
    exact hh
  have hoff (k : I) (hk : k≠i) : gram ρ lam i k=B := by
    obtain ⟨g,hg,hg'⟩ := htrans i j i k hji.symm hk.symm
    have hh := gram_invariant ρ lam g i j
    rw [hg,hg'] at hh
    exact hh
  have hpos : 0<D-B := by
    have hsum : ∑ g:G,(lam (ρ g i)-lam (ρ g j))^2=2*(D-B) := by
      calc
        _ = ∑ g:G,(lam (ρ g i)*lam (ρ g i)+lam (ρ g j)*lam (ρ g j)-2*(lam (ρ g i)*lam (ρ g j))) := by
          apply sum_congr rfl; intro g _; ring
        _ = D+gram ρ lam j j-2*B := by
          simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,gram,D,B]
        _ = _ := by rw [hdiag]; ring
    have hsmall : 0<(lam (ρ (1:G) i)-lam (ρ (1:G) j))^2 := by
      rw [map_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hinj.ne hji.symm))
    have hle := single_le_sum (fun g _=>sq_nonneg (lam (ρ g i)-lam (ρ g j))) (mem_univ (1:G))
    linarith
  have hgram : ∑ k,(c k:ℝ)*gram ρ lam i k=0 := by
    calc
      _ = ∑ k,∑ g:G,(c k:ℝ)*(lam (ρ g i)*lam (ρ g k)) := by simp only [gram,mul_sum]
      _ = ∑ g:G,∑ k, (c k:ℝ)*(lam (ρ g i)*lam (ρ g k)) := sum_comm
      _ = ∑ g:G, lam (ρ g i)*∑ k,(c k:ℝ)*lam (ρ g k) := by
        apply sum_congr rfl
        intro g _
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = 0 := by simp [hinv c hz]
  have hsr : ∑ k,(c k:ℝ)=0 := by exact_mod_cast hs
  have hcalc : ∑ k,(c k:ℝ)*gram ρ lam i k=(c i:ℝ)*(D-B) := by
    rw [← Finset.sum_erase_add univ (fun k=>(c k:ℝ)*gram ρ lam i k) (mem_univ i)]
    have hh : ∑ k ∈ univ.erase i,(c k:ℝ)*gram ρ lam i k=
        ∑ k ∈ univ.erase i,(c k:ℝ)*B := by
      apply sum_congr rfl
      intro k hk
      rw [hoff k (mem_erase.mp hk).1]
    rw [hh,← sum_mul,sum_erase_eq_sub (mem_univ i),hsr,zero_sub]
    change -(c i:ℝ)*B+(c i:ℝ)*D=_
    ring
  rw [hcalc] at hgram
  exact_mod_cast (mul_eq_zero.mp hgram).resolve_right hpos.ne'

theorem independent_gaps (ρ : G→*Equiv.Perm I) (lam : I→ℝ)
    (hcard : 1<Fintype.card I) (hinj : Function.Injective lam)
    (htrans : ∀ i j k l : I,i≠j→k≠l→∃ g : G,ρ g i=k ∧ ρ g j=l)
    (hinv : ∀ c : I→ℚ,(∑ i,(c i:ℝ)*lam i)=0→∀ g : G,(∑ i,(c i:ℝ)*lam (ρ g i))=0)
    (i₀ : I) :
    LinearIndependent ℚ (fun k : {k:I // k≠i₀}=>lam k.val-lam i₀) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  let c : I→ℚ := fun i=>if hi : i=i₀ then -(∑ j,g j) else g ⟨i,hi⟩
  have hcs : ∑ i,c i=0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne c i₀]
    have h₀ : c i₀= -(∑ j,g j) := by simp [c]
    have h₁ (j : {j:I // j≠i₀}) : c j.val=g j := by simp [c,j.property]
    simp only [h₀,h₁,neg_add_cancel]
  have hcz : ∑ i,(c i:ℝ)*lam i=0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun i=>(c i:ℝ)*lam i) i₀]
    have h₀ : c i₀= -(∑ j,g j) := by simp [c]
    have h₁ (j : {j:I // j≠i₀}) : c j.val=g j := by simp [c,j.property]
    simp only [h₀,h₁,Rat.cast_neg,Rat.cast_sum,neg_mul,sum_mul]
    change ∑ j,(g j:ℝ)*(lam j.val-lam i₀)=0 at hg
    simp_rw [mul_sub] at hg
    rw [sum_sub_distrib] at hg
    linear_combination hg
  have hh := zero_sum_relation ρ lam hcard hinj htrans hinv c hcs hcz k.val
  simpa [c,k.property] using hh

#print axioms gram_invariant
#print axioms zero_sum_relation
#print axioms independent_gaps
end CyclePilotDoubleTransitiveGaps
