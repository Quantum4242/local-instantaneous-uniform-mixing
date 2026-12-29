import CyclePilotPhysicalUniformGap

/-! Restrict a physical spectral expansion to the actual starting
vertex's support. A vanishing diagonal of an orthogonal projector
forces its entire row to vanish. -/
noncomputable section
namespace CyclePilotSupportReduction
open Finset Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors

variable {n : Type} [Fintype n] [DecidableEq n]

theorem projector_orthogonal (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) :
    let P := complexMatrix (projector A h k)
    P.IsHermitian ∧ P*P=P := by
  classical
  let Q : Matrix n n ℂ := Matrix.diagonal (fun j=>if mode A h j=k then 1 else 0)
  let g := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.eigenvectorUnitary
  have hQ : star Q=Q := by
    ext u v
    by_cases huv : u=v
    · subst v; simp [Q]
    · simp [Q,huv,Ne.symm huv]
  have hQ2 : Q*Q=Q := by
    rw [show Q=Matrix.diagonal (fun j=>if mode A h j=k then (1:ℂ) else 0) from rfl,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : mode A h j=k <;> simp [hj]
  dsimp only
  rw [projector_diagonal]
  change (g Q).IsHermitian ∧ g Q*g Q=g Q
  constructor
  · change star (g Q)=g Q
    rw [← map_star,hQ]
  · rw [← map_mul,hQ2]

theorem projector_row_zero (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i j : n) (hz : projector A h k i i=0) :
    projector A h k i j=0 := by
  classical
  let P := complexMatrix (projector A h k)
  obtain ⟨hP,hP2⟩ := projector_orthogonal A h k
  have he : ∑ v, P i v * star (P i v)=P i i := by
    have hh := congrArg (fun M : Matrix n n ℂ=>M i i) hP2
    change (P*P) i i=P i i at hh
    rw [Matrix.mul_apply] at hh
    calc
      _ = ∑ v,P i v*P v i := by
        apply sum_congr rfl
        intro v _
        rw [hP.apply v i]
      _ = _ := hh
  have hii : P i i=0 := by
    change (algebraMap CA ℂ) (projector A h k i i)=0
    rw [hz,map_zero]
  rw [hii] at he
  have he' : ∑ v,Complex.normSq (P i v)=0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    change (∑ v, P i v * (starRingEnd ℂ) (P i v)) = 0 at he
    simpa only [← Complex.mul_conj] using he
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun v _=>Complex.normSq_nonneg (P i v))).mp he' j (mem_univ j)
  have hj := Complex.normSq_eq_zero.mp hzero
  exact (algebraMap CA ℂ).injective (by simpa [P,complexMatrix] using hj)

def supportedModes (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n) :
    Finset (modes A h) :=
  univ.filter fun k=>projector A h k i i≠0

theorem mem_supportedModes (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i : n) (k : modes A h) : k ∈ supportedModes A h i ↔ projector A h k i i≠0 := by
  simp [supportedModes]

theorem spectral_resolution_supported (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i j : n) (t : ℝ) :
    CyclePilotMatrix.evolution (complexMatrix A) t i j =
      ∑ k : supportedModes A h i, (projector A h k.val i j : ℂ) *
        Complex.exp (((k.val.val : ℝ) * t : ℝ) * Complex.I) := by
  classical
  rw [spectral_resolution A h t (i,j)]
  let f := fun k : modes A h => (projector A h k i j:ℂ) *
    Complex.exp (((k.val : ℝ)*t:ℝ)*Complex.I)
  change (∑ k,f k) = ∑ k : supportedModes A h i,f k.val
  rw [← Finset.sum_subtype (supportedModes A h i) (fun k=>Iff.rfl) f]
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ hk
  have hz : projector A h k i i=0 := by
    rw [mem_supportedModes] at hk
    exact not_not.mp hk
  simp [f,projector_row_zero A h k i j hz]

#print axioms projector_orthogonal
#print axioms projector_row_zero
#print axioms spectral_resolution_supported
end CyclePilotSupportReduction
