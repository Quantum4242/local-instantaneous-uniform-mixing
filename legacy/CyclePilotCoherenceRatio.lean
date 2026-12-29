import CyclePilotAffineProducts
import CyclePilotSpectralInput

/-! A single quadratic common-root relation forces every other spectral
amplitude to have the same ratio to its return weight. At least three
other modes are essential. -/
noncomputable section
namespace CyclePilotCoherenceRatio
open Finset Complex CyclePilotAffineProducts CyclePilotSpectralInput CyclePilotLaurentTime
open scoped ComplexConjugate

theorem constant_ratio {M K : Type} [Fintype M] [Field K]
    (σ : K ≃+* K) (a d : M → K) (e : K)
    (hm : 3 ≤ Fintype.card M) (ha : ∀ r,a r ≠ 0) (he : e ≠ 0)
    (h : ∀ r s, r ≠ s → a r*(e*σ (d s)) = (σ e*d r)*a s)
    (r₀ : M) :
    ∃ T : K, ∀ r, d r = T*a r := by
  classical
  have hσe : σ e ≠ 0 := by simpa using σ.injective.ne he
  have hrat (r s : M) (hrs : r ≠ s) :
      d r / a r = (e*σ (d s))/(σ e*a s) := by
    apply (div_eq_div_iff (ha r) (mul_ne_zero hσe (ha s))).2
    calc
      _ = (σ e*d r)*a s := by ring
      _ = a r*(e*σ (d s)) := (h r s hrs).symm
      _ = _ := by ring
  have hsame (r u : M) : d r/a r=d u/a u := by
    have hc : ({r,u} : Finset M).card < (univ : Finset M).card := by
      have hle := card_insert_le r ({u}:Finset M)
      simp only [card_singleton] at hle
      rw [card_univ]
      omega
    obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_card_lt_card hc
    have hsr : s ≠ r := by intro h'; apply hs; simp [h']
    have hsu : s ≠ u := by intro h'; apply hs; simp [h']
    exact (hrat r s hsr.symm).trans (hrat u s hsu.symm).symm
  refine ⟨d r₀/a r₀,?_⟩
  intro r
  exact (div_eq_iff (ha r)).mp (hsame r r₀)

/-- Three or more distinct modes force a constant ratio from the
evaluated cross identity, without enumerating phases. -/
theorem constant_ratio_from_cross {J : Type} [Fintype J]
    (z : CyclePilotPhaseCriterion.Phase (n:=J))
    (hz : AlgebraicIndependent CA (fun i => (z i : ℂ)))
    (a d : Option J → CA) (e : CA)
    (hm : 2 ≤ Fintype.card J) (ha : ∀ r,a r ≠ 0) (he : e ≠ 0)
    (hc : eval z (pairPoly a (fun s => e*conjCA (d s))) =
      eval z (pairPoly (fun r => conjCA e*d r) a)) :
    ∃ T : CA, ∀ r, d r = T*a r := by
  apply constant_ratio conjCA a d e (by rw [Fintype.card_option]; omega) ha he _ none
  intro r s hrs
  exact pair_coeff_identity z hz _ _ _ _ hc hrs

#print axioms constant_ratio
#print axioms constant_ratio_from_cross
end CyclePilotCoherenceRatio
