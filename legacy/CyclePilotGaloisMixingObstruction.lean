import CyclePilotDoubleTransitiveGaps

/-! A reusable bridge from a certified doubly transitive Galois action
on real supported eigenvalues to the independent-gap mixing obstruction.
The permutation representation and algebraic conjugation data are
explicit inputs; this does not implement a Galois group solver. -/
noncomputable section
namespace CyclePilotGaloisMixingObstruction
open Finset CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction
  CyclePilotSchanuelRank CyclePilotDoubleTransitiveGaps
  CyclePilotSupportedGapNoHit CyclePilotThreeModeSquare

variable {I G K : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
  [Field K] [Algebra ℚ K]

theorem conjugate_relations (φ : K→ₐ[ℚ]ℝ) (roots : I→K)
    (ρ : G→*Equiv.Perm I) (σ : G→(K≃ₐ[ℚ]K))
    (hcompat : ∀ g i,σ g (roots i)=roots (ρ g i))
    (c : I→ℚ) (hz : (∑ i,(c i:ℝ)*φ (roots i))=0) (g : G) :
    (∑ i,(c i:ℝ)*φ (roots (ρ g i)))=0 := by
  have hK : ∑ i,(algebraMap ℚ K (c i))*roots i=0 := by
    apply φ.injective
    simp only [map_sum,map_mul,map_zero]
    change (∑ x,φ (algebraMap ℚ K (c x))*φ (roots x))=0
    simp only [AlgHom.commutes]
    exact hz
  have hg := congrArg (σ g) hK
  simp only [map_sum,map_mul,map_zero,AlgEquiv.commutes,hcompat] at hg
  have hp := congrArg φ hg
  simp only [map_sum,map_mul,map_zero,AlgHom.commutes] at hp
  exact hp

theorem galois_independent (φ : K→ₐ[ℚ]ℝ) (roots : I→K)
    (hinj : Function.Injective roots) (hcard : 1<Fintype.card I)
    (ρ : G→*Equiv.Perm I) (σ : G→(K≃ₐ[ℚ]K))
    (hcompat : ∀ g i,σ g (roots i)=roots (ρ g i))
    (htrans : ∀ i j k l : I,i≠j→k≠l→∃ g : G,ρ g i=k ∧ ρ g j=l)
    (i₀ : I) :
    LinearIndependent ℚ (fun k : {k:I // k≠i₀}=>φ (roots k.val)-φ (roots i₀)) :=
  independent_gaps ρ (fun k=>φ (roots k)) hcard (φ.injective.comp hinj) htrans
    (conjugate_relations φ roots ρ σ hcompat) i₀

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The Galois certificate completely excludes local instantaneous
uniformity when it covers four or more supported eigenvalues, or at
least three on a nonsquare Hilbert-space dimension. -/
theorem galois_no_uniform (hSC : SchanuelRank)
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (φ : K→ₐ[ℚ]ℝ) (roots : supportedModes A h i→K)
    (hroots : ∀ k, φ (roots k)=(k.val.val:ℝ))
    (ρ : G→*Equiv.Perm (supportedModes A h i)) (σ : G→(K≃ₐ[ℚ]K))
    (hcompat : ∀ g k,σ g (roots k)=roots (ρ g k))
    (htrans : ∀ k l m p : supportedModes A h i,k≠l→m≠p→∃ g : G,ρ g k=m ∧ ρ g l=p)
    (hcard : 4≤Fintype.card (supportedModes A h i) ∨
      (3≤Fintype.card (supportedModes A h i) ∧ ¬∃ m : ℕ,m^2=Fintype.card n)) :
    ¬ ∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ) := by
  have hinj : Function.Injective roots := by
    intro k l he
    have hh := congrArg φ he
    rw [hroots,hroots] at hh
    exact Subtype.ext (Subtype.ext (Subtype.ext hh))
  have hm : 1<Fintype.card (supportedModes A h i) := by rcases hcard with h|⟨h,_⟩ <;> omega
  have hind := galois_independent φ roots hinj hm ρ σ hcompat htrans k₀
  simp_rw [hroots] at hind
  rcases hcard with h4|⟨h3,hn⟩
  · exact no_uniform_supported_reference hSC A h i j hij k₀ h4 hind
  · exact nonsquare_obstruction hSC A h i j hij k₀ hind h3 hn

#print axioms conjugate_relations
#print axioms galois_independent
#print axioms galois_no_uniform
end CyclePilotGaloisMixingObstruction
