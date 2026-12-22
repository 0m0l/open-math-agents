import OMAReductions.R_mo_314983_R2

-- Step mo-314983.R2.H2: hypothesis H2 of reduction mo-314983.R2
-- Credit: @minimumnz

/-! Cramer parameters on the two open segments. In general position two
distinct edges cannot be collinear, and strict inequalities eliminate
all shared endpoints. Pass the signs down to rational determinants. -/
open OMA.S_mo_314983

lemma fraction (u z : ℝ) :
    ((0<u ∧ u<z) ∨ (z<u ∧ u<0)) ↔ z ≠ 0 ∧ u/z ∈ Set.Ioo (0:ℝ) 1 := by
  rcases lt_trichotomy z 0 with h|h|h
  · simp only [Set.mem_Ioo,div_lt_one_of_neg h,div_pos_iff]
    grind
  · subst z
    simp
    grind
  · simp only [Set.mem_Ioo,div_lt_one h,div_pos_iff]
    grind

lemma cramer (a b c d : Plane) :
    let u := (c 0-a 0)*(d 1-a 1)-(c 1-a 1)*(d 0-a 0)
    let v := (c 0-a 0)*(b 1-a 1)-(c 1-a 1)*(b 0-a 0)
    let z := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
    (v ≠ 0 ∨ v-z ≠ 0) →
    ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      ((0<u ∧ u<z) ∨ (z<u ∧ u<0)) ∧ ((0<v ∧ v<z) ∨ (z<v ∧ v<0))) := by
  intro u v z h
  rw [fraction,fraction,openSegment_eq_image',openSegment_eq_image']
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,s,hs,eq⟩
    have E (i : Fin 2) : c i+s*(d i-c i) = a i+t*(b i-a i) := by
      simpa only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] using
        congrArg (fun p : Plane => p i) eq
    have hu : u = t*z := by
      dsimp [u,z]
      linear_combination (d 1-c 1)*E 0 - (d 0-c 0)*E 1
    have hv : v = s*z := by
      dsimp [v,z]
      linear_combination (b 1-a 1)*E 0 - (b 0-a 0)*E 1
    have hn : z ≠ 0 := by
      intro he
      rw [he,mul_zero] at hv
      simp [hv,he] at h
    exact ⟨⟨hn,by rwa [hu,mul_div_cancel_right₀ _ hn]⟩,
      ⟨hn,by rwa [hv,mul_div_cancel_right₀ _ hn]⟩⟩
  · rintro ⟨⟨hn,ht⟩,_,hs⟩
    refine ⟨_,⟨_,ht,rfl⟩,_,hs,?_⟩
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    field_simp
    dsimp [u,v,z]
    fin_cases i <;> norm_num <;> ring

lemma transfer (a b c d : Fin 2 → ℤ) :
    let pos (x : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => ((x i : ℚ) : ℝ)
    let ori (x y z : Fin 2 → ℤ) : ℚ :=
      ((y 0:ℚ)-x 0)*((z 1:ℚ)-x 1)-((y 1:ℚ)-x 1)*((z 0:ℚ)-x 0)
    let inside (u z : ℚ) := (0<u ∧ u<z) ∨ (z<u ∧ u<0)
    let z := ((b 0:ℚ)-a 0)*((d 1:ℚ)-c 1)-((b 1:ℚ)-a 1)*((d 0:ℚ)-c 0)
    (ori a c b ≠ 0 ∨ ori a d b ≠ 0) →
    ((openSegment ℝ (pos a) (pos b) ∩ openSegment ℝ (pos c) (pos d)).Nonempty ↔
      inside (ori a c d) z ∧ inside (ori a c b) z) := by
  intro pos ori inside z h
  have hh : ori a c b ≠ 0 ∨ ori a c b-z ≠ 0 := by
    rwa [show ori a c b-z = ori a d b by dsimp [ori,z];ring]
  have hcast : (ori a c b:ℝ) ≠ 0 ∨ (ori a c b:ℝ)-z ≠ 0 := by exact_mod_cast hh
  have eq := cramer (pos a) (pos b) (pos c) (pos d)
  dsimp [pos,WithLp.toLp] at eq
  dsimp [ori,z] at hcast
  push_cast at hcast
  rw [eq hcast]
  dsimp [inside,ori,z]
  norm_cast

lemma off {n : ℕ} (p : Fin n → Plane) (inj : Function.Injective p)
    (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (p j 0-p i 0)*(p k 1-p i 1)-(p j 1-p i 1)*(p k 0-p i 0) ≠ 0)
    (i j : Fin n) (h : i ≠ j) :
    Disjoint (openSegment ℝ (p i) (p j)) (Set.range p) := by
  rw [Set.disjoint_left]
  rintro _ hs ⟨k,rfl⟩
  rw [openSegment_eq_image'] at hs
  obtain ⟨t,ht,he⟩ := hs
  have hi : i ≠ k := by
    rintro rfl
    have hh : t • (p j-p i) = 0 := add_left_cancel (he.trans (add_zero _).symm)
    exact h (inj (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left ht.1.ne')).symm)
  have hj : j ≠ k := by
    rintro rfl
    have hh : (t-1) • (p j-p i) = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact eq_sub_of_add_eq' he
    exact h (inj (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht.2.ne))).symm)
  apply hg i j k h hi hj
  rw [← he]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_mo_314983_R2.H2 := by
  unfold OMA.R_mo_314983_R2.H2
  intro pos ori gen inside meet valid n G B
  let p := pos ∘ B
  by_cases hg : gen B
  swap
  · exact iff_of_false (fun h => hg h.1) (fun h => hg h.1)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    apply hg.1 i j ne
    have hh := congrArg (fun a : Plane => a 0) eq
    change (((B i 0 : ℚ) : ℝ)) = ((B j 0 : ℚ) : ℝ) at hh
    exact_mod_cast hh
  have ho := off p inj (by
    intro i j k hij hik hjk
    have hh := hg.2 i j k hij hik hjk
    dsimp [p,Function.comp,pos,WithLp.toLp]
    dsimp [ori] at hh
    exact_mod_cast hh)
  have test (i j k l : Fin n) (ij : G.Adj i j) (kl : G.Adj k l) :
      meet B i j k l ↔ s(k,l) ≠ s(i,j) ∧
        (edgeInterior p s(i,j) ∩ edgeInterior p s(k,l)).Nonempty := by
    let z := ((B j 0:ℚ)-B i 0)*((B l 1:ℚ)-B k 1)-((B j 1:ℚ)-B i 1)*((B l 0:ℚ)-B k 0)
    constructor
    · rintro ⟨ik,il,jk,jl,ht,hs⟩
      refine ⟨by rw [Ne,Sym2.eq_iff];grind,?_⟩
      exact (transfer (B i) (B j) (B k) (B l) (.inl (hg.2 i k j ik ij.ne jk.symm))).mpr ⟨ht,hs⟩
    · rintro ⟨hn,hc⟩
      have aux : ori (B i) (B k) (B j) ≠ 0 ∨ ori (B i) (B l) (B j) ≠ 0 := by
        by_contra! h
        have aux' (r : Fin n) (hr : ori (B i) (B r) (B j) = 0) : r = i ∨ r = j := by
          by_contra! ht
          exact hg.2 i r j ht.1.symm ij.ne ht.2 hr
        have hh := aux' k h.1
        have hh' := aux' l h.2
        have := kl.ne
        rw [Ne,Sym2.eq_iff] at hn
        grind
      obtain ⟨ht,hs⟩ := (transfer (B i) (B j) (B k) (B l) aux).mp hc
      change inside (ori (B i) (B k) (B j)) z at hs
      have ha : ori (B i) (B k) (B j) ≠ 0 := by unfold inside at hs;rcases hs with h|h <;> linarith
      have hb : ori (B i) (B l) (B j) ≠ 0 := by
        rw [show ori (B i) (B l) (B j) = ori (B i) (B k) (B j)-z by dsimp [ori,z];ring]
        unfold inside at hs
        rcases hs with h|h <;> linarith
      refine ⟨?_,?_,?_,?_,ht,hs⟩
      · rintro rfl;apply ha;dsimp [ori];ring
      · rintro rfl;apply hb;dsimp [ori];ring
      · rintro rfl;apply ha;dsimp [ori];ring
      · rintro rfl;apply hb;dsimp [ori];ring
  constructor
  · intro hv
    refine ⟨hg,inj,?_⟩
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      intro hij
      refine ⟨ho i j ((G.mem_edgeSet.mp hij).ne),Set.ncard_le_one_iff_subsingleton.mpr ?_⟩
      rintro f hf g hgg
      induction f using Sym2.ind with
      | _ k l =>
        induction g using Sym2.ind with
        | _ u v =>
          exact hv.2 i j k l u v hij hf.1 hgg.1
            ((test i j k l hij hf.1).mpr hf.2) ((test i j u v hij hgg.1).mpr hgg.2)
  · rintro ⟨_,_,hd⟩
    refine ⟨hg,?_⟩
    intro i j k l u v hij hkl huv h1 h2
    exact (Set.ncard_le_one_iff_subsingleton.mp (hd s(i,j) hij).2)
      ⟨hkl,(test i j k l hij hkl).mp h1⟩ ⟨huv,(test i j u v hij huv).mp h2⟩
