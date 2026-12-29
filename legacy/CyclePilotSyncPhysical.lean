import CyclePilotSyncPair
import CyclePilotIndependentGapClassification

/-! Physical synchronization of all successful starts in the independent-
gap sector. No new transcendence hypothesis beyond the local classification. -/
noncomputable section
namespace SyncPhysical
open Complex CyclePilotSpectralInput CyclePilotAlgebraicProjectors
  CyclePilotSupportReduction CyclePilotSupportedReadout
  CyclePilotIndependentGapClassification CyclePilotTwoModePhysical
  CyclePilotTwoModeScalar CyclePilotThreeModeClassification CyclePilotThreeModeReadout
  CyclePilotPhaseCriterion CyclePilotSchanuelRank
variable {n : Type} [Fintype n] [DecidableEq n]

def W (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i j : n) : ℝ := ‖(projector A h k i j : ℂ)‖^2

def Flat (A : Matrix n n CA) (t : ℝ) (i : n) : Prop :=
  ∀ j, ‖CyclePilotMatrix.evolution (complexMatrix A) t i j‖^2 = 1/(Fintype.card n:ℝ)

abbrev Clock (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian) (i : n) :=
  SyncPair.Clock (W A h) (fun k : modes A h => (k.val : ℝ)) (1/(Fintype.card n:ℝ)) (Flat A) i

theorem W_symm (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i j : n) : W A h k i j = W A h k j i := by
  obtain ⟨hp,_⟩ := projector_orthogonal A h k
  have hh := hp.apply i j
  change star (projector A h k j i : ℂ) = (projector A h k i j : ℂ) at hh
  unfold W
  rw [← hh,norm_star]

theorem W_absent (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (k : modes A h) (i j : n) (hk : k ∉ supportedModes A h i) :
    W A h k i j = 0 := by
  have hz := projector_row_zero A h k i j (by
    simpa [mem_supportedModes] using hk)
  simp [W,hz]

theorem two_clock (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i j : n) (hij : i≠j) (hc : twoCriterion A h i j) : Nonempty (Clock A h i) := by
  classical
  obtain ⟨e,hc⟩ := hc
  let p := (e (some PUnit.unit)).val
  let r := (e none).val
  let q : ℝ := 1/(Fintype.card n:ℝ)
  let w := ‖(coeff A h i e j (some PUnit.unit):ℂ)‖^2
  let a := returnWeight A h i e
  change q≤4*w ∧ (1-q)*w=q*a*(1-a) ∧
      ∀ v : n,i≠v→‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=w at hc
  obtain ⟨hq4,ha,hw⟩ := hc
  have hn : 1<Fintype.card n := Fintype.one_lt_card_iff.mpr ⟨i,j,hij⟩
  have hn' : 2≤(Fintype.card n:ℝ) := by exact_mod_cast hn
  have hq : 0<q := one_div_pos.mpr (by linarith)
  have hq2 : q≤1/2 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hw0 : 0<w := by linarith
  have hwq : w<q := by
    by_contra hn
    have h1 : (1-q)*q ≤ (1-q)*w :=
      mul_le_mul_of_nonneg_left (le_of_not_gt hn) (by linarith)
    have h2 : a*(1-a)≤1/4 := by nlinarith [sq_nonneg (a-1/2)]
    have h3 := mul_le_mul_of_nonneg_left h2 hq.le
    have h4 : q/2 ≤ (1-q)*q := by
      nlinarith [mul_nonneg hq.le (show 0≤1/2-q by linarith)]
    nlinarith
  have hpr : p≠r := by
    intro he
    have hh : e (some PUnit.unit)=e none := Subtype.ext he
    cases e.injective hh
  refine ⟨⟨p,r,hpr,w,hw0,hwq,hq4,?_,?_,?_⟩⟩
  · intro v hiv
    have hs := coeff_sum A h i v e
    rw [Fintype.sum_option,Fintype.sum_unique,ite_eq_right hiv] at hs
    have hsC : (coeff A h i e v none:ℂ)+(coeff A h i e v (some PUnit.unit):ℂ)=0 :=
      congrArg Subtype.val hs
    have hz : (coeff A h i e v none:ℂ)=-(coeff A h i e v (some PUnit.unit):ℂ) := by
      linear_combination hsC
    change ‖(coeff A h i e v (some PUnit.unit):ℂ)‖^2=w ∧
      ‖(coeff A h i e v none:ℂ)‖^2=w
    exact ⟨hw v hiv,by rw [hz,norm_neg,hw v hiv]⟩
  · intro k v hiv hp hr
    have hk : k ∉ supportedModes A h i := by
      intro hk
      let x : supportedModes A h i := ⟨k,hk⟩
      have e' := e.apply_symm_apply x
      cases he : e.symm x with
      | none =>
        rw [he] at e'
        exact hr (congrArg Subtype.val e').symm
      | some u =>
        cases u
        rw [he] at e'
        exact hp (congrArg Subtype.val e').symm
    exact Or.inl (W_absent A h k i v hk)
  · intro t ht
    change distance ((refGap A h i e:ℝ)*t)=q/w at ht
    intro v
    by_cases hiv : i=v
    · subst v
      rw [return_formula A h i e t,ht]
      change 1-a*(1-a)*(q/w)=q
      have hret : a*(1-a)*(q/w)=1-q := by
        apply (mul_right_cancel₀ hw0.ne')
        calc
          a*(1-a)*(q/w)*w = a*(1-a)*q := by
            rw [mul_assoc,div_mul_cancel₀ _ hw0.ne']
          _ = (1-q)*w := by linear_combination -ha
      linarith
    · rw [endpoint_formula A h i v hiv e t,ht,hw v hiv]
      change q/w*w=q
      field_simp

theorem three_half (d u v : ℂ) (q : ℝ) (hs : d+u+v=0)
    (hc : (d=0 ∧ ‖u-v‖^2=q) ∨ (u=v ∧ ‖d‖^2=q)) :
    ‖u‖^2=q/4 ∧ ‖v‖^2=q/4 ∧ (‖d‖^2=0 ∨ ‖d‖^2=q) := by
  rcases hc with ⟨hd,huv⟩ | ⟨he,hd⟩
  · have hv : v = -u := by rw [hd,zero_add] at hs; linear_combination hs
    rw [hv,show u- -u = (2:ℂ)*u by ring,norm_mul] at huv
    norm_num at huv
    refine ⟨by nlinarith,?_,Or.inl (by simp [hd])⟩
    rw [hv,norm_neg]
    nlinarith
  · subst v
    have he : d = -(2:ℂ)*u := by linear_combination hs
    have hd' := hd
    rw [he,norm_mul] at hd'
    norm_num at hd'
    exact ⟨by nlinarith,by nlinarith,Or.inr hd⟩

theorem antipodal_of_distance (u v t : ℝ)
    (h : distance ((u-v)*t)=4) :
    (Circle.exp (u*t):ℂ)+(Circle.exp (v*t):ℂ)=0 := by
  have hcos : Real.cos ((u-v)*t) = -1 := by unfold distance at h; linarith
  let z : ℂ := Circle.exp ((u-v)*t)
  have hre : z.re = -1 := by exact (CyclePilotTwoModeScalar.exp_re _).trans hcos
  have hn : Complex.normSq z=1 := Circle.normSq_coe _
  have him : z.im=0 := by rw [Complex.normSq_apply,hre] at hn; nlinarith
  have he : z=-1 := by apply Complex.ext <;> simp [hre,him]
  have hexp : Complex.exp ((((u-v)*t:ℝ):ℂ)*Complex.I)=-1 := by
    simpa only [z,Circle.coe_exp] using he
  rw [Circle.coe_exp,Circle.coe_exp,
    show ((u*t:ℝ):ℂ)*Complex.I=(((u-v)*t:ℝ):ℂ)*Complex.I+((v*t:ℝ):ℂ)*Complex.I by
      push_cast; ring,Complex.exp_add,hexp]
  ring

#print axioms W_symm
#print axioms two_clock
#print axioms three_half
#print axioms antipodal_of_distance
theorem three_clock (A : Matrix n n CA) (h : (complexMatrix A).IsHermitian)
    (i : n) (hc : threeCriterion A h i) : Nonempty (Clock A h i) := by
  classical
  obtain ⟨b,hb,hb1,hb2,e,hw,he⟩ := hc
  let p := (e (some 0)).val
  let r := (e (some 1)).val
  let q : ℝ := 1/(Fintype.card n:ℝ)
  have hq : 0<q := by change 0 < 1/(Fintype.card n:ℝ); rw [← hb2]; positivity
  have hpr : p≠r := by
    intro ee
    have hmode : e (some 0)=e (some 1) := Subtype.ext ee
    exact (by decide : (some (0:Fin 2))≠some 1) (e.injective hmode)
  have hvals (j : n) (hij : i≠j) :
      W A h p i j = q/4 ∧ W A h r i j = q/4 ∧
        (W A h (e none).val i j=0 ∨ W A h (e none).val i j=q) := by
    have hs := coeff_three_sum A h i j e
    rw [ite_eq_right hij] at hs
    have hsC : (coeff A h i e j none:ℂ)+(coeff A h i e j (some 0):ℂ)+
      (coeff A h i e j (some 1):ℂ)=0 := congrArg Subtype.val hs
    have hce := he j
    change (coeff A h i e j none=0 ∧
      ‖((coeff A h i e j (some 0)-coeff A h i e j (some 1):CA):ℂ)‖^2=(b:ℝ)^2) ∨
      (coeff A h i e j (some 0)=coeff A h i e j (some 1) ∧
      ‖(coeff A h i e j none:ℂ)‖^2=(b:ℝ)^2) at hce
    have hce' : ((coeff A h i e j none:ℂ)=0 ∧
      ‖(coeff A h i e j (some 0):ℂ)-(coeff A h i e j (some 1):ℂ)‖^2=q) ∨
      ((coeff A h i e j (some 0):ℂ)=(coeff A h i e j (some 1):ℂ) ∧
      ‖(coeff A h i e j none:ℂ)‖^2=q) := by
      rcases hce with ⟨hd,hv⟩ | ⟨hh,hd⟩
      · left
        exact ⟨by rw [hd]; rfl,by exact hv.trans hb2⟩
      · right
        exact ⟨congrArg Subtype.val hh,hd.trans hb2⟩
    exact three_half _ _ _ q hsC hce'
  refine ⟨⟨p,r,hpr,q/4,by positivity,by linarith,by change q ≤ 4*(q/4); linarith,?_,?_,?_⟩⟩
  · intro j hij
    exact ⟨(hvals j hij).1,(hvals j hij).2.1⟩
  · intro k j hij hp hr
    by_cases hk : k ∈ supportedModes A h i
    · let x : supportedModes A h i := ⟨k,hk⟩
      have e' := e.apply_symm_apply x
      cases hh : e.symm x with
      | none =>
        rw [hh] at e'
        have hk' : (e none).val=k := congrArg Subtype.val e'
        rw [← hk']
        exact (hvals j hij).2.2
      | some a =>
        fin_cases a
        · rw [hh] at e'
          exact (hp (congrArg Subtype.val e').symm).elim
        · rw [hh] at e'
          exact (hr (congrArg Subtype.val e').symm).elim
    · exact Or.inl (W_absent A h k i j hk)
  · intro t ht
    have hdiv : q/(q/4)=4 := by field_simp [hq.ne']
    rw [hdiv] at ht
    have hd : (gaps A h i e 0:ℝ)-(gaps A h i e 1:ℝ) = (p.val:ℝ)-(r.val:ℝ) := by
      change (((e (some 0)).val.val:ℝ)-((e none).val.val:ℝ)) -
          (((e (some 1)).val.val:ℝ)-((e none).val.val:ℝ)) = _
      dsimp [p,r]; ring
    have hx := antipodal_of_distance (gaps A h i e 0:ℝ) (gaps A h i e 1:ℝ) t
      (by rw [hd]; exact ht)
    intro j
    rw [row_three A h i j e t]
    let x := timePhase (fun l=>(gaps A h i e l:ℝ)) t 0
    let y := timePhase (fun l=>(gaps A h i e l:ℝ)) t 1
    let d := coeff A h i e j none
    let u := coeff A h i e j (some 0)
    let v := coeff A h i e j (some 1)
    change ‖(d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)‖^2=q
    have hxy : (x:ℂ)+(y:ℂ)=0 := hx
    have hf : (d:ℂ)+(u:ℂ)*(x:ℂ)+(v:ℂ)*(y:ℂ)=(d:ℂ)+((u-v:CA):ℂ)*(x:ℂ) := by
      change _=(d:ℂ)+((u:ℂ)-(v:ℂ))*(x:ℂ)
      linear_combination (v:ℂ)*hxy
    rw [hf]
    change _ = 1/(Fintype.card n:ℝ)
    rw [← hb2]
    have hj := he j
    change (d=0 ∧ ‖((u-v:CA):ℂ)‖^2=(b:ℝ)^2) ∨ (u=v ∧ ‖(d:ℂ)‖^2=(b:ℝ)^2) at hj
    rcases hj with ⟨hd,hn⟩|⟨huv,hn⟩
    · simpa [hd,norm_mul,Circle.norm_coe] using hn
    · simpa [huv] using hn

theorem synchronized (hSC : SchanuelRank) (A : Matrix n n CA)
    (h : (complexMatrix A).IsHermitian) (S : Set n) (i : n) (hi : i∈S)
    (hn : 1<Fintype.card n)
    (hind : ∀ j∈S, ∃ k₀ : supportedModes A h j,
      LinearIndependent ℚ (fun k : {k : supportedModes A h j // k≠k₀} =>
      (k.val.val.val:ℝ)-(k₀.val.val:ℝ))) :
    (∀ j∈S, ∃ t : ℝ, 0<t ∧ Flat A t j) ↔
      ∃ t : ℝ, 0<t ∧ ∀ j∈S, Flat A t j := by
  constructor
  · intro hl
    obtain ⟨u,v,huv⟩ := Fintype.one_lt_card_iff.mp hn
    letI : Nontrivial n := ⟨⟨u,v,huv⟩⟩
    have hclocks (j : n) (hj : j∈S) : Nonempty (Clock A h j) := by
      obtain ⟨k,hkj⟩ := exists_ne j
      obtain ⟨k₀,hgap⟩ := hind j hj
      rcases (CyclePilotIndependentGapClassification.classify hSC A h j k hkj.symm k₀ hgap).mp
        (hl j hj) with htwo | hthree
      · exact two_clock A h j k hkj.symm htwo
      · exact three_clock A h j hthree
    apply SyncPair.common_time S i hi hclocks (W_symm A h)
    · intro a b hh
      exact Subtype.ext (Subtype.ext hh)
    · have hN : 0<(Fintype.card n:ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
      exact one_div_pos.mpr hN
  · rintro ⟨t,ht,hflat⟩ j hj
    exact ⟨t,ht,hflat j hj⟩

#print axioms three_clock
#print axioms synchronized
end SyncPhysical
