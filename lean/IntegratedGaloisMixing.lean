module
public import LocalSchanuel
public import CyclePilotGaloisMixingObstruction

/-! Linked unconditional arithmetic consequences of the independent-gap
classification. The Galois action certificate remains an explicit input. -/
public section
noncomputable section
namespace IntegratedGaloisMixing
open CyclePilotSpectralInput CyclePilotAlgebraicProjectors CyclePilotSupportReduction

theorem nonsquare_obstruction {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (hβ : LinearIndependent ℚ (fun k : {k : supportedModes A h i // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ)))
    (hcard : 3≤Fintype.card (supportedModes A h i))
    (hn : ¬∃ m : ℕ,m^2=Fintype.card n) :
    ¬∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ) :=
  CyclePilotThreeModeSquare.nonsquare_obstruction LocalSchanuel.rank A h i j hij k₀ hβ hcard hn

theorem galois_no_uniform {n G K : Type} [Fintype n] [DecidableEq n]
    [Group G] [Fintype G] [Field K] [Algebra ℚ K]
    (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i j : n) (hij : i≠j)
    (k₀ : supportedModes A h i)
    (φ : K→ₐ[ℚ]ℝ) (roots : supportedModes A h i→K)
    (hroots : ∀ k,φ (roots k)=(k.val.val:ℝ))
    (ρ : G→*Equiv.Perm (supportedModes A h i)) (σ : G→(K≃ₐ[ℚ]K))
    (hcompat : ∀ g k,σ g (roots k)=roots (ρ g k))
    (htrans : ∀ k l m p : supportedModes A h i,k≠l→m≠p→∃ g : G,ρ g k=m ∧ ρ g l=p)
    (hcard : 4≤Fintype.card (supportedModes A h i) ∨
      (3≤Fintype.card (supportedModes A h i) ∧ ¬∃ m : ℕ,m^2=Fintype.card n)) :
    ¬∃ t : ℝ,0<t ∧ ∀ v,‖CyclePilotMatrix.evolution (complexMatrix A) t i v‖^2=
      1/(Fintype.card n:ℝ) :=
  CyclePilotGaloisMixingObstruction.galois_no_uniform LocalSchanuel.rank A h i j hij
    k₀ φ roots hroots ρ σ hcompat htrans hcard

#print axioms nonsquare_obstruction
#print axioms galois_no_uniform
end IntegratedGaloisMixing
