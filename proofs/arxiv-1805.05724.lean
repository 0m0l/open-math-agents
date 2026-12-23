import OMAStatements.S_arxiv_1805_05724
import Mathlib

open scoped Matrix

private lemma idempotent_mul_entry_pos_trans {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ I i j) (hid : I * I = I) {i j k : Fin n}
    (hij : 0 < I i j) (hjk : 0 < I j k) : 0 < I i k := by
  have heq : I i k = ∑ m : Fin n, I i m * I m k := by
    simpa [Matrix.mul_apply] using (congr_fun (congr_fun hid i) k).symm
  rw [heq]
  have hle : I i j * I j k ≤ ∑ m : Fin n, I i m * I m k :=
    Finset.single_le_sum (fun m _ => mul_nonneg (hnn i m) (hnn m k)) (Finset.mem_univ j)
  exact lt_of_lt_of_le (mul_pos hij hjk) hle

private lemma idempotent_exists_step {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ I i j) (hid : I * I = I) {i k : Fin n}
    (hik : 0 < I i k) : ∃ m : Fin n, 0 < I i m ∧ 0 < I m k := by
  have heq : ∑ m : Fin n, I i m * I m k = I i k := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hid i) k
  by_contra h
  push Not at h
  have hzero : ∑ m : Fin n, I i m * I m k = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rcases eq_or_lt_of_le (hnn i m) with hm0 | hmpos
    · rw [← hm0, zero_mul]
    · have hk0 : I m k = 0 := le_antisymm (h m hmpos) (hnn m k)
      rw [hk0, mul_zero]
  linarith

private lemma idempotent_exists_diag_pos_between {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ I i j) (hid : I * I = I) {i k : Fin n}
    (hik : 0 < I i k) : ∃ t : Fin n, 0 < I t t ∧ 0 < I i t ∧ 0 < I t k := by
  by_contra hno
  push Not at hno
  have hstep : ∀ x : Fin n, 0 < I i x → 0 < I x k → ∃ y : Fin n, 0 < I i y ∧ 0 < I x y ∧ 0 < I y k := by
    intro x hix hxk
    obtain ⟨y, hxy, hyk⟩ := idempotent_exists_step hnn hid hxk
    exact ⟨y, idempotent_mul_entry_pos_trans hnn hid hix hxy, hxy, hyk⟩
  have hchain : ∀ s : ℕ, ∃ f : Fin (s + 1) → Fin n,
      (∀ r : Fin (s + 1), 0 < I i (f r) ∧ 0 < I (f r) k) ∧
      (∀ r : Fin s, 0 < I (f r.castSucc) (f r.succ)) := by
    intro s
    induction s with
    | zero =>
      obtain ⟨m, him, hmk⟩ := idempotent_exists_step hnn hid hik
      exact ⟨fun _ => m, fun _ => ⟨him, hmk⟩, fun r => r.elim0⟩
    | succ s ih =>
      obtain ⟨f, hfb, hfc⟩ := ih
      obtain ⟨y, hiy, hfy, hyk⟩ := hstep (f (Fin.last s)) (hfb _).1 (hfb _).2
      let g : Fin (s + 2) → Fin n := fun r =>
        if h : r.val < s + 1 then f ⟨r.val, h⟩ else y
      refine ⟨g, ?_, ?_⟩
      · intro r
        by_cases h : r.val < s + 1
        · have hg : g r = f ⟨r.val, h⟩ := dif_pos h
          rw [hg]; exact hfb ⟨r.val, h⟩
        · have hg : g r = y := dif_neg h
          rw [hg]; exact ⟨hiy, hyk⟩
      · intro r
        by_cases h : r.val < s
        · have h1 : r.castSucc.val < s + 1 := by simp; omega
          have h2 : r.succ.val < s + 1 := by simp; omega
          have hg1 : g r.castSucc = f (⟨r.val, h⟩ : Fin s).castSucc := by
            show (if h' : r.castSucc.val < s + 1 then f ⟨r.castSucc.val, h'⟩ else y) = _
            rw [dif_pos h1]; rfl
          have hg2 : g r.succ = f (⟨r.val, h⟩ : Fin s).succ := by
            show (if h' : r.succ.val < s + 1 then f ⟨r.succ.val, h'⟩ else y) = _
            rw [dif_pos h2]; rfl
          rw [hg1, hg2]; exact hfc ⟨r.val, h⟩
        · have hval : r.val = s := by omega
          have h1 : r.castSucc.val < s + 1 := by simp; omega
          have h2 : ¬ r.succ.val < s + 1 := by simp; omega
          have hg1 : g r.castSucc = f (Fin.last s) := by
            show (if h' : r.castSucc.val < s + 1 then f ⟨r.castSucc.val, h'⟩ else y) = _
            rw [dif_pos h1]; congr 1; ext; simp [hval]
          have hg2 : g r.succ = y := by
            show (if h' : r.succ.val < s + 1 then f ⟨r.succ.val, h'⟩ else y) = _
            rw [dif_neg h2]
          rw [hg1, hg2]; exact hfy
  obtain ⟨f, hfb, hfc⟩ := hchain n
  have htrans : ∀ (a b : Fin (n + 1)), a.val < b.val → 0 < I (f a) (f b) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
    induction d generalizing b with
    | zero =>
      have hsub : a.val < n := by omega
      have ha : a = (⟨a.val, hsub⟩ : Fin n).castSucc := by ext; rfl
      have hb : b = (⟨a.val, hsub⟩ : Fin n).succ := by ext; simp [hd]
      rw [ha, hb]
      exact hfc ⟨a.val, hsub⟩
    | succ d ih =>
      have hmid_lt : a.val + d + 1 < n + 1 := by omega
      let mid : Fin (n + 1) := ⟨a.val + d + 1, hmid_lt⟩
      have h1 : 0 < I (f a) (f mid) := ih mid (by simp [mid]) (by simp [mid])
      have hsub : a.val + d + 1 < n := by omega
      have hmid_eq : mid = (⟨a.val + d + 1, hsub⟩ : Fin n).castSucc := by ext; rfl
      have hb_eq : b = (⟨a.val + d + 1, hsub⟩ : Fin n).succ := by ext; simp [hd]; omega
      have h2 : 0 < I (f mid) (f b) := by
        rw [hmid_eq, hb_eq]; exact hfc ⟨a.val + d + 1, hsub⟩
      exact idempotent_mul_entry_pos_trans hnn hid h1 h2
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · have hpos := htrans a b hlt
    rw [hab_eq] at hpos
    exact absurd (hfb b).2 (not_lt.mpr (hno (f b) hpos (hfb b).1))
  · have hpos := htrans b a hgt
    rw [← hab_eq] at hpos
    exact absurd (hfb a).2 (not_lt.mpr (hno (f a) hpos (hfb a).1))

private lemma class_idempotent {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ I i j) (hid : I * I = I) (a : Fin n) :
    let Ca : Finset (Fin n) := Finset.univ.filter fun x => 0 < I a x ∧ 0 < I x a
    ∀ x ∈ Ca, ∀ y ∈ Ca, ∑ m ∈ Ca, I x m * I m y = I x y := by
  intro Ca x hx y hy
  simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have heq : ∑ m : Fin n, I x m * I m y = I x y := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hid x) y
  rw [← heq]
  apply Finset.sum_subset (Finset.subset_univ Ca)
  intro m _ hm
  simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hm
  by_cases hxm : I x m = 0
  · rw [hxm, zero_mul]
  · by_cases hmy : I m y = 0
    · rw [hmy, mul_zero]
    · have hxm' : 0 < I x m := lt_of_le_of_ne (hnn x m) (Ne.symm hxm)
      have hmy' : 0 < I m y := lt_of_le_of_ne (hnn m y) (Ne.symm hmy)
      have ham : 0 < I a m := idempotent_mul_entry_pos_trans hnn hid hx.1 hxm'
      have hma : 0 < I m a := idempotent_mul_entry_pos_trans hnn hid hmy' hy.2
      rcases hm with h1 | h2 <;> linarith

private lemma idempotent_pos_symm {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ I i j) (hid : I * I = I) {a b : Fin n}
    (ha : 0 < I a a) (hb : 0 < I b b) (hab : 0 < I a b) : 0 < I b a := by
  by_contra hba
  have hba0 : I b a = 0 := le_antisymm (not_lt.mp hba) (hnn b a)
  let Ca : Finset (Fin n) := Finset.univ.filter fun x => 0 < I a x ∧ 0 < I x a
  let Cb : Finset (Fin n) := Finset.univ.filter fun y => 0 < I b y ∧ 0 < I y b
  have hdisj : Disjoint Ca Cb := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Ca, Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    have := idempotent_mul_entry_pos_trans hnn hid hxb.1 hxa.2
    linarith
  have haCa : a ∈ Ca := by simp [Ca, ha]
  have hbCb : b ∈ Cb := by simp [Cb, hb]
  have hCa_id := class_idempotent hnn hid a
  have hCb_id := class_idempotent hnn hid b
  let S : ℝ := ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * I x y * I y b
  have hS_pos : 0 < S := by
    have hle1 : I a a * I a b * I b b ≤ ∑ y ∈ Cb, I a a * I a y * I y b :=
      Finset.single_le_sum (fun y _ => mul_nonneg (mul_nonneg (hnn a a) (hnn a y)) (hnn y b)) hbCb
    have hle2 : ∑ y ∈ Cb, I a a * I a y * I y b ≤ S :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hnn a x) (hnn x y)) (hnn y b)) haCa
    exact lt_of_lt_of_le (mul_pos (mul_pos ha hab) hb) (hle1.trans hle2)
  have hterm1 : ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Ca, I x m * I m y) * I y b = S := by
    have h1 : ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Ca, I x m * I m y) * I y b =
        ∑ m ∈ Ca, ∑ y ∈ Cb, (∑ x ∈ Ca, I a x * I x m) * I m y * I y b := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ y ∈ Cb, ∑ x ∈ Ca, ∑ m ∈ Ca, I a x * (I x m * I m y) * I y b
            = ∑ y ∈ Cb, ∑ m ∈ Ca, ∑ x ∈ Ca, I a x * (I x m * I m y) * I y b := by
                apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
        _ = ∑ m ∈ Ca, ∑ y ∈ Cb, ∑ x ∈ Ca, I a x * (I x m * I m y) * I y b := Finset.sum_comm
        _ = ∑ m ∈ Ca, ∑ y ∈ Cb, ∑ x ∈ Ca, I a x * I x m * I m y * I y b := by
              apply Finset.sum_congr rfl; intro m _
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro x _; ring
    rw [h1]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro y _
    rw [hCa_id a haCa m hm]
  have hterm2 : ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Cb, I x m * I m y) * I y b = S := by
    have h1 : ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Cb, I x m * I m y) * I y b =
        ∑ x ∈ Ca, ∑ m ∈ Cb, I a x * I x m * (∑ y ∈ Cb, I m y * I y b) := by
      apply Finset.sum_congr rfl; intro x _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro m hm
    rw [hCb_id m hm b hbCb]
  have hle_sum : ∀ x ∈ Ca, ∀ y ∈ Cb,
      (∑ m ∈ Ca, I x m * I m y) + (∑ m ∈ Cb, I x m * I m y) ≤ I x y := by
    intro x _ y _
    have heq : ∑ m : Fin n, I x m * I m y = I x y := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hid x) y
    rw [← heq, ← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun m => mul_nonneg (hnn x m) (hnn m y)
  have h2S_le : S + S ≤ S := by
    calc
      S + S = (∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Ca, I x m * I m y) * I y b) +
              (∑ x ∈ Ca, ∑ y ∈ Cb, I a x * (∑ m ∈ Cb, I x m * I m y) * I y b) := by
                rw [hterm1, hterm2]
      _ = ∑ x ∈ Ca, ∑ y ∈ Cb,
            I a x * ((∑ m ∈ Ca, I x m * I m y) + (∑ m ∈ Cb, I x m * I m y)) * I y b := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro x _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro y _; ring
      _ ≤ ∑ x ∈ Ca, ∑ y ∈ Cb, I a x * I x y * I y b := by
              apply Finset.sum_le_sum; intro x hx
              apply Finset.sum_le_sum; intro y hy
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hle_sum x hx y hy) (hnn a x)) (hnn y b)
  linarith

private lemma pos_idemp_rank_one_and_trace_one {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hpos : ∀ i j, 0 < K i j) (hid : K * K = K) :
    K.rank = 1 ∧ K.trace = 1 := by
  let i0 : Fin m := ⟨0, hm⟩
  let v : Fin m → ℝ := fun i => K i i0
  have hv_pos : ∀ i, 0 < v i := fun i => hpos i i0
  have hv_ne : v ≠ 0 := fun h0 => by
    have := congr_fun h0 i0
    simp only [Pi.zero_apply] at this; linarith [hv_pos i0]
  have hcol : ∀ j : Fin m, ∃ t : ℝ, (fun i => K i j) = t • v := by
    intro j
    let c : Fin m → ℝ := fun i => K i j
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => c i / v i) hne
    let t : ℝ := c imin / v imin
    let d : Fin m → ℝ := c - t • v
    have hd_nn : ∀ i, 0 ≤ d i := by
      intro i
      have hle : t ≤ c i / v i := hmin i (Finset.mem_univ _)
      have hmul : t * v i ≤ c i := (le_div_iff₀ (hv_pos i)).mp hle
      change 0 ≤ c i - t * v i
      linarith
    have hd_min : d imin = 0 := by
      change c imin - (c imin / v imin) * v imin = 0
      rw [div_mul_cancel₀ _ (ne_of_gt (hv_pos imin))]
      ring
    have hKd : K *ᵥ d = d := by
      have hKc : K *ᵥ c = c := by
        ext i; simpa [c, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
          congr_fun (congr_fun hid i) j
      have hKv : K *ᵥ v = v := by
        ext i; simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
          congr_fun (congr_fun hid i) i0
      simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, hKc, hKv]
    have hsum0 : ∑ l : Fin m, K imin l * d l = 0 := by
      have := congr_fun hKd imin
      simpa [Matrix.mulVec, dotProduct, hd_min] using this
    have hd0 : d = 0 := by
      ext l
      have hmul0 : K imin l * d l = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (le_of_lt (hpos imin r)) (hd_nn r)).mp
          hsum0 l (Finset.mem_univ l)
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (hpos imin l))
    exact ⟨t, sub_eq_zero.mp hd0⟩
  choose t ht using hcol
  have htrace : K.trace = 1 := by
    have hK00 : (K * K) i0 i0 = K i0 i0 := congr_fun (congr_fun hid i0) i0
    have hcalc : (K * K) i0 i0 = (∑ l : Fin m, t l * v l) * K i0 i0 := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _
      have h1 : K i0 l = t l * v i0 := congr_fun (ht l) i0
      have h2 : K l i0 = v l := rfl
      have h3 : K i0 i0 = v i0 := rfl
      rw [h1, h2, h3]; ring
    rw [hcalc] at hK00
    have hsum1 : ∑ l : Fin m, t l * v l = 1 := by
      have := mul_right_cancel₀ (ne_of_gt (hv_pos i0)) (hK00.trans (one_mul _).symm)
      exact this
    rw [Matrix.trace]; simp only [Matrix.diag_apply]
    calc
      ∑ l : Fin m, K l l = ∑ l : Fin m, t l * v l := by
        apply Finset.sum_congr rfl; intro l _
        exact congr_fun (ht l) l
      _ = 1 := hsum1
  have hrank : K.rank = 1 := by
    have hrange : LinearMap.range K.mulVecLin = Submodule.span ℝ {v} := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        have hw : K *ᵥ w = ∑ j : Fin m, w j • (fun i => K i j) := by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        change K *ᵥ w ∈ Submodule.span ℝ {v}
        rw [hw]
        apply Submodule.sum_mem
        intro j _
        rw [ht j]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨Pi.single i0 1, ?_⟩
        ext i; simp [Matrix.mulVec_single, v]
    rw [Matrix.rank, hrange, finrank_span_singleton hv_ne]
  exact ⟨hrank, htrace⟩

private lemma idempotent_trace_eq_rank {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ} (hid : I * I = I) :
    I.trace = (I.rank : ℝ) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := I.mulVecLin
  have hff : ∀ x, f (f x) = f x := by
    intro x
    change I *ᵥ (I *ᵥ x) = I *ᵥ x
    rw [Matrix.mulVec_mulVec, hid]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨y, rfl⟩, hx⟩
        rw [hff] at hx; exact hx
      · rintro rfl; exact ⟨⟨0, map_zero f⟩, map_zero f⟩
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top,
        iff_true]
      exact ⟨f x, ⟨x, rfl⟩, x - f x, by rw [map_sub, hff, sub_self], by abel⟩
  let b1 := Module.finBasis ℝ (LinearMap.range f)
  let b2 := Module.finBasis ℝ (LinearMap.ker f)
  let e : (LinearMap.range f × LinearMap.ker f) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
  let b := (b1.prod b2).map e
  have htr1 : LinearMap.trace ℝ (Fin n → ℝ) f = I.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)) f]
    have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) f = I := by
      ext i j
      simp [f, Matrix.mulVec_single]
    rw [hm]
  rw [← htr1, LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]
  have hdiag : ∀ i, LinearMap.toMatrix b b f i i = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) i := by
    intro i
    rw [LinearMap.toMatrix_apply]
    cases i with
    | inl j =>
      have hbi : b (Sum.inl j) = (b1 j : Fin n → ℝ) := by
        simp [b, e, Module.Basis.prod_apply]
      have hfbi : f (b (Sum.inl j)) = b (Sum.inl j) := by
        rw [hbi]
        obtain ⟨y, hy⟩ := (b1 j).2
        rw [← hy, hff]
      rw [hfbi, b.repr_self, Finsupp.single_eq_same]
      rfl
    | inr j =>
      have hbi : b (Sum.inr j) = (b2 j : Fin n → ℝ) := by
        simp [b, e, Module.Basis.prod_apply]
      have hfbi : f (b (Sum.inr j)) = 0 := by
        rw [hbi]; exact (b2 j).2
      rw [hfbi, map_zero, Finsupp.zero_apply]
      rfl
  change ∑ i : Fin (Module.finrank ℝ (LinearMap.range f)) ⊕
      Fin (Module.finrank ℝ (LinearMap.ker f)), LinearMap.toMatrix b b f i i =
    (Module.finrank ℝ (LinearMap.range f) : ℝ)
  simp [hdiag, Fintype.sum_sum_type]

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_05724.main := by
  classical
  intro n k I hnn hid hrank
  let Tset : Finset (Fin n) := Finset.univ.filter fun i => 0 < I i i
  let S1set : Finset (Fin n) := Finset.univ.filter fun i => i ∉ Tset ∧ ∃ t ∈ Tset, 0 < I i t
  let S3set : Finset (Fin n) := Finset.univ.filter fun i => i ∉ Tset ∧ ¬ ∃ t ∈ Tset, 0 < I i t
  have hmemT : ∀ i, i ∈ Tset ↔ 0 < I i i := fun i => by simp [Tset]
  have hmemS1 : ∀ i, i ∈ S1set ↔ ¬ 0 < I i i ∧ ∃ t : Fin n, 0 < I t t ∧ 0 < I i t := fun i => by
    simp [S1set, Tset]
  have hmemS3 : ∀ i, i ∈ S3set ↔ ¬ 0 < I i i ∧ ∀ t : Fin n, 0 < I t t → ¬ 0 < I i t := fun i => by
    simp [S3set, Tset]
  have hpart : ∀ i : Fin n, i ∈ S1set ∨ i ∈ Tset ∨ i ∈ S3set := by
    intro i
    by_cases hT : i ∈ Tset
    · exact Or.inr (Or.inl hT)
    · by_cases hE : ∃ t ∈ Tset, 0 < I i t
      · exact Or.inl (by simp [S1set, hT, hE])
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hE⟩))
  have hdisj12 : Disjoint S1set Tset := by
    rw [Finset.disjoint_left]; intro i hi; exact (Finset.mem_filter.mp hi).2.1
  have hdisj13 : Disjoint S1set S3set := by
    rw [Finset.disjoint_left]; intro i hi1 hi3
    exact (Finset.mem_filter.mp hi3).2.2 (Finset.mem_filter.mp hi1).2.2
  have hdisj23 : Disjoint Tset S3set := by
    rw [Finset.disjoint_left]; intro i hi2 hi3
    exact (Finset.mem_filter.mp hi3).2.1 hi2
  -- Equivalence relation on Tset
  let rel : {i : Fin n // i ∈ Tset} → {i : Fin n // i ∈ Tset} → Prop :=
    fun x y => 0 < I x.1 y.1
  let setoidT : Setoid {i : Fin n // i ∈ Tset} :=
    { r := rel
      iseqv :=
        { refl := fun x => (hmemT x.1).mp x.2
          symm := fun {x y} hxy =>
            idempotent_pos_symm hnn hid ((hmemT x.1).mp x.2) ((hmemT y.1).mp y.2) hxy
          trans := fun {x y z} hxy hyz => idempotent_mul_entry_pos_trans hnn hid hxy hyz } }
  let Q := Quotient setoidT
  let m : ℕ := Fintype.card Q
  let eQ : Q ≃ Fin m := Fintype.equivFin Q
  let s : Fin m → ℕ := fun c => Fintype.card {x : {i : Fin n // i ∈ Tset} // eQ (Quotient.mk setoidT x) = c}
  have hs_pos : ∀ c : Fin m, 0 < s c := by
    intro c
    obtain ⟨x, hx⟩ := Quotient.exists_rep (eQ.symm c)
    have : Nonempty {x : {i : Fin n // i ∈ Tset} // eQ (Quotient.mk setoidT x) = c} :=
      ⟨⟨x, by rw [hx, eQ.apply_symm_apply]⟩⟩
    exact Fintype.card_pos
  let p : ℕ := S1set.card
  let q : ℕ := Tset.card
  let r : ℕ := S3set.card
  have hpqr : p + q + r = n := by
    have hunion : S1set ∪ Tset ∪ S3set = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hdisj12_3 : Disjoint (S1set ∪ Tset) S3set :=
      Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    calc
      p + q + r = (S1set ∪ Tset).card + S3set.card := by
        rw [Finset.card_union_of_disjoint hdisj12]
      _ = (S1set ∪ Tset ∪ S3set).card := (Finset.card_union_of_disjoint hdisj12_3).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
      _ = n := by simp
  let eS1 : Fin p ≃ {i : Fin n // i ∈ S1set} := (S1set.equivFin).symm
  let eS3 : Fin r ≃ {i : Fin n // i ∈ S3set} := (S3set.equivFin).symm
  let eCls : ∀ c : Fin m, Fin (s c) ≃ {x : {i : Fin n // i ∈ Tset} // eQ (Quotient.mk setoidT x) = c} :=
    fun c => (Fintype.equivFin _).symm
  let eSigmaT : (Σ c : Fin m, Fin (s c)) ≃ {i : Fin n // i ∈ Tset} :=
    (Equiv.sigmaCongrRight eCls).trans
      { toFun := fun ⟨_, y⟩ => y.1
        invFun := fun x => ⟨eQ (Quotient.mk setoidT x), ⟨x, rfl⟩⟩
        left_inv := fun ⟨c, ⟨x, hx⟩⟩ => by subst hx; rfl
        right_inv := fun _ => rfl }
  let eT : {i : Fin n // i ∈ Tset} ≃ Fin q := by
    have : Fintype.card {i : Fin n // i ∈ Tset} = q := Fintype.card_coe Tset
    exact (Fintype.equivFin _).trans (finCongr this)
  let eJ : (Σ c : Fin m, Fin (s c)) ≃ Fin q := eSigmaT.trans eT
  have hsq : ∑ c : Fin m, s c = q := by
    have := Fintype.card_congr eJ
    simpa [Fintype.card_sigma, s] using this
  let ePart : (Fin p ⊕ Fin q ⊕ Fin r) ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl i => (eS1 i).1
        | Sum.inr (Sum.inl j) => (eT.symm j).1
        | Sum.inr (Sum.inr l) => (eS3 l).1
      invFun := fun i =>
        if h1 : i ∈ S1set then Sum.inl (eS1.symm ⟨i, h1⟩)
        else if h2 : i ∈ Tset then Sum.inr (Sum.inl (eT ⟨i, h2⟩))
        else
          have h3 : i ∈ S3set := by
            rcases hpart i with ha | hb | hc
            · exact (h1 ha).elim
            · exact (h2 hb).elim
            · exact hc
          Sum.inr (Sum.inr (eS3.symm ⟨i, h3⟩))
      left_inv := fun x => by
        cases x with
        | inl i =>
          have hi : (eS1 i).1 ∈ S1set := (eS1 i).2
          simp [hi]
        | inr y => cases y with
          | inl j =>
            have hjT : (eT.symm j).1 ∈ Tset := (eT.symm j).2
            have hj1 : (eT.symm j).1 ∉ S1set := Finset.disjoint_right.mp hdisj12 hjT
            simp [hj1, hjT]
          | inr l =>
            have hl3 : (eS3 l).1 ∈ S3set := (eS3 l).2
            have hl1 : (eS3 l).1 ∉ S1set := Finset.disjoint_right.mp hdisj13 hl3
            have hl2 : (eS3 l).1 ∉ Tset := Finset.disjoint_right.mp hdisj23 hl3
            simp [hl1, hl2]
      right_inv := fun i => by
        by_cases h1 : i ∈ S1set
        · simp [h1]
        · by_cases h2 : i ∈ Tset
          · simp [h1, h2]
          · simp [h1, h2] }
  let e : (Fin p ⊕ Fin q ⊕ Fin r) ≃ Fin n :=
    ((Equiv.sumAssoc (Fin p) (Fin q) (Fin r)).symm.trans
      (finSumFinEquiv.sumCongr (Equiv.refl (Fin r)))).trans
      (finSumFinEquiv.trans (finCongr hpqr))
  let σ : Equiv.Perm (Fin n) := ePart.symm.trans e
  -- Zero blocks
  have hzero_S1_S1 : ∀ i ∈ S1set, ∀ j ∈ S1set, I i j = 0 := by
    intro i _ j hj
    refine le_antisymm ?_ (hnn i j)
    by_contra hpos
    obtain ⟨t, htT, _, htj⟩ := idempotent_exists_diag_pos_between hnn hid (lt_of_not_ge hpos)
    obtain ⟨hj_nT, t', ht'T, hjt'⟩ := (hmemS1 j).mp hj
    have htt' : 0 < I t t' := idempotent_mul_entry_pos_trans hnn hid htj hjt'
    have ht't : 0 < I t' t := idempotent_pos_symm hnn hid htT ht'T htt'
    have hjj : 0 < I j j := idempotent_mul_entry_pos_trans hnn hid hjt'
      (idempotent_mul_entry_pos_trans hnn hid ht't htj)
    exact hj_nT hjj
  have hzero_T_S1 : ∀ i ∈ Tset, ∀ j ∈ S1set, I i j = 0 := by
    intro i hi j hj
    refine le_antisymm ?_ (hnn i j)
    by_contra hpos
    have hiT : 0 < I i i := (hmemT i).mp hi
    obtain ⟨hj_nT, t', ht'T, hjt'⟩ := (hmemS1 j).mp hj
    have hit' : 0 < I i t' := idempotent_mul_entry_pos_trans hnn hid (lt_of_not_ge hpos) hjt'
    have ht'i : 0 < I t' i := idempotent_pos_symm hnn hid hiT ht'T hit'
    have hjj : 0 < I j j := idempotent_mul_entry_pos_trans hnn hid hjt'
      (idempotent_mul_entry_pos_trans hnn hid ht'i (lt_of_not_ge hpos))
    exact hj_nT hjj
  have hzero_S3_S1 : ∀ i ∈ S3set, ∀ j ∈ S1set, I i j = 0 := by
    intro i hi j hj
    refine le_antisymm ?_ (hnn i j)
    by_contra hpos
    obtain ⟨_, t', ht'T, hjt'⟩ := (hmemS1 j).mp hj
    have hit' : 0 < I i t' := idempotent_mul_entry_pos_trans hnn hid (lt_of_not_ge hpos) hjt'
    exact ((hmemS3 i).mp hi).2 t' ht'T hit'
  have hzero_S3_T : ∀ i ∈ S3set, ∀ j ∈ Tset, I i j = 0 := by
    intro i hi j hj
    refine le_antisymm ?_ (hnn i j)
    by_contra hpos
    exact ((hmemS3 i).mp hi).2 j ((hmemT j).mp hj) (lt_of_not_ge hpos)
  have hzero_S3_S3 : ∀ i ∈ S3set, ∀ j ∈ S3set, I i j = 0 := by
    intro i hi j _
    refine le_antisymm ?_ (hnn i j)
    by_contra hpos
    obtain ⟨t, htT, hit, _⟩ := idempotent_exists_diag_pos_between hnn hid (lt_of_not_ge hpos)
    exact ((hmemS3 i).mp hi).2 t htT hit
  -- Blocks Jblk
  let Jblk : ∀ c : Fin m, Matrix (Fin (s c)) (Fin (s c)) ℝ :=
    fun c a b => I (eCls c a).1.1 (eCls c b).1.1
  have hJblk_pos : ∀ c a b, 0 < Jblk c a b := by
    intro c a b
    have hq : Quotient.mk setoidT (eCls c a).1 = Quotient.mk setoidT (eCls c b).1 :=
      eQ.injective ((eCls c a).2.trans (eCls c b).2.symm)
    exact Quotient.exact hq
  have hJblk_id : ∀ c, Jblk c * Jblk c = Jblk c := by
    intro c
    ext a b
    have heq : ∑ l : Fin n, I (eCls c a).1.1 l * I l (eCls c b).1.1 =
        I (eCls c a).1.1 (eCls c b).1.1 := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hid (eCls c a).1.1) (eCls c b).1.1
    rw [Matrix.mul_apply]
    change ∑ l : Fin (s c), I (eCls c a).1.1 (eCls c l).1.1 * I (eCls c l).1.1 (eCls c b).1.1 = I (eCls c a).1.1 (eCls c b).1.1
    rw [← heq]
    let fc : Fin (s c) → Fin n := fun l => (eCls c l).1.1
    have hfc_inj : Function.Injective fc := by
      intro x y hxy
      exact (eCls c).injective (Subtype.ext (Subtype.ext hxy))
    rw [show ∑ l : Fin (s c), Jblk c a l * Jblk c l b =
        ∑ l ∈ Finset.univ.image fc, I (eCls c a).1.1 l * I l (eCls c b).1.1 by
      rw [Finset.sum_image (fun x _ y _ h => hfc_inj h)]]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    by_cases h1 : I (eCls c a).1.1 l = 0
    · rw [h1, zero_mul]
    · by_cases h2 : I l (eCls c b).1.1 = 0
      · rw [h2, mul_zero]
      · have h1p : 0 < I (eCls c a).1.1 l := lt_of_le_of_ne (hnn _ _) (Ne.symm h1)
        have h2p : 0 < I l (eCls c b).1.1 := lt_of_le_of_ne (hnn _ _) (Ne.symm h2)
        have hba : 0 < I (eCls c b).1.1 (eCls c a).1.1 :=
          idempotent_pos_symm hnn hid ((hmemT _).mp (eCls c a).1.2)
            ((hmemT _).mp (eCls c b).1.2) (hJblk_pos c a b)
        have hll : 0 < I l l := idempotent_mul_entry_pos_trans hnn hid h2p
          (idempotent_mul_entry_pos_trans hnn hid hba h1p)
        have hlT : l ∈ Tset := (hmemT l).mpr hll
        have hcl : eQ (Quotient.mk setoidT ⟨l, hlT⟩) = c := by
          have : Quotient.mk setoidT (eCls c a).1 = Quotient.mk setoidT ⟨l, hlT⟩ :=
            Quotient.sound h1p
          rw [← this, (eCls c a).2]
        exfalso; apply hl
        rw [Finset.mem_image]
        exact ⟨(eCls c).symm ⟨⟨l, hlT⟩, hcl⟩, Finset.mem_univ _, by simp [fc]⟩
  have hJblk_rt : ∀ c, (Jblk c).rank = 1 ∧ (Jblk c).trace = 1 :=
    fun c => pos_idemp_rank_one_and_trace_one (hs_pos c) (hJblk_pos c) (hJblk_id c)
  let J : Matrix (Fin q) (Fin q) ℝ := fun i j =>
    match eJ.symm i, eJ.symm j with
    | ⟨c₁, a₁⟩, ⟨c₂, a₂⟩ =>
      if h : c₁ = c₂ then Jblk c₁ a₁ (h ▸ a₂) else 0
  have hJ_apply : ∀ (x y : Σ c : Fin m, Fin (s c)),
      J (eJ x) (eJ y) = if h : x.1 = y.1 then Jblk x.1 x.2 (h ▸ y.2) else 0 := by
    intro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
    dsimp only [J]
    rw [eJ.symm_apply_apply, eJ.symm_apply_apply]
  have hJ_eq : ∀ i j : Fin q, J i j = I (eT.symm i).1 (eT.symm j).1 := by
    intro i j
    rw [show i = eJ (eJ.symm i) from (eJ.apply_symm_apply i).symm,
      show j = eJ (eJ.symm j) from (eJ.apply_symm_apply j).symm]
    rcases eJ.symm i with ⟨c₁, a₁⟩
    rcases eJ.symm j with ⟨c₂, a₂⟩
    rw [hJ_apply]
    have hvi : (eT.symm (eJ ⟨c₁, a₁⟩)).1 = (eCls c₁ a₁).1.1 := by simp [eJ, eSigmaT]
    have hvj : (eT.symm (eJ ⟨c₂, a₂⟩)).1 = (eCls c₂ a₂).1.1 := by simp [eJ, eSigmaT]
    rw [hvi, hvj]
    by_cases hc : c₁ = c₂
    · subst hc; simp [Jblk]
    · simp only [hc, ↓reduceDIte]
      symm
      refine le_antisymm ?_ (hnn _ _)
      by_contra hpos
      have hq : Quotient.mk setoidT (eCls c₁ a₁).1 = Quotient.mk setoidT (eCls c₂ a₂).1 :=
        Quotient.sound (lt_of_not_ge hpos)
      have := congr_arg eQ hq
      rw [(eCls c₁ a₁).2, (eCls c₂ a₂).2] at this
      exact hc this
  let A : Matrix (Fin p) (Fin q) ℝ := fun i j => I (eS1 i).1 (eT.symm j).1
  let B : Matrix (Fin q) (Fin r) ℝ := fun i j => I (eT.symm i).1 (eS3 j).1
  have hsum_T : ∀ {x y : Fin n},
      (∀ l ∈ S1set, I x l = 0 ∨ I l y = 0) →
      (∀ l ∈ S3set, I x l = 0 ∨ I l y = 0) →
      ∑ j : Fin q, I x (eT.symm j).1 * I (eT.symm j).1 y = I x y := by
    intro x y h1 h3
    have heq : ∑ l : Fin n, I x l * I l y = I x y := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hid x) y
    rw [← heq]
    let fT : Fin q → Fin n := fun j => (eT.symm j).1
    have hfT_inj : Function.Injective fT := by
      intro a b hab; exact eT.symm.injective (Subtype.ext hab)
    rw [show ∑ j : Fin q, I x (eT.symm j).1 * I (eT.symm j).1 y =
        ∑ l ∈ Finset.univ.image fT, I x l * I l y by
      rw [Finset.sum_image (fun a _ b _ h => hfT_inj h)]]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    rcases hpart l with hl1 | hl2 | hl3
    · rcases h1 l hl1 with hx | hy
      · simp [hx]
      · simp [hy]
    · exfalso; apply hl
      rw [Finset.mem_image]
      exact ⟨eT ⟨l, hl2⟩, Finset.mem_univ _, by simp [fT]⟩
    · rcases h3 l hl3 with hx | hy
      · simp [hx]
      · simp [hy]
  have hAJ : A * J = fun i j => I (eS1 i).1 (eT.symm j).1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hJ_eq]
    exact hsum_T (fun l hl => Or.inl (hzero_S1_S1 _ (eS1 i).2 l hl))
      (fun l hl => Or.inr (hzero_S3_T l hl _ (eT.symm j).2))
  have hJB : J * B = fun i j => I (eT.symm i).1 (eS3 j).1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hJ_eq]
    exact hsum_T (fun l hl => Or.inl (hzero_T_S1 _ (eT.symm i).2 l hl))
      (fun l hl => Or.inr (hzero_S3_S3 l hl _ (eS3 j).2))
  have hAJB : A * J * B = fun i j => I (eS1 i).1 (eS3 j).1 := by
    rw [hAJ]
    ext i j
    change ∑ l : Fin q, I (eS1 i).1 (eT.symm l).1 * I (eT.symm l).1 (eS3 j).1 = I (eS1 i).1 (eS3 j).1
    exact hsum_T (fun l hl => Or.inl (hzero_S1_S1 _ (eS1 i).2 l hl))
      (fun l hl => Or.inr (hzero_S3_S3 l hl _ (eS3 j).2))
  let P : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ
  have hP_inv : P⁻¹ = σ⁻¹.permMatrix ℝ := by
    apply Matrix.inv_eq_right_inv
    simp [P, ← Matrix.permMatrix_mul]
  have hconj : Matrix.reindex e.symm e.symm (P⁻¹ * I * P) =
      Matrix.fromBlocks 0
        (Matrix.of fun (i : Fin p) (jk : Fin q ⊕ Fin r) =>
          Sum.elim ((A * J) i) ((A * J * B) i) jk)
        0
        (Matrix.fromBlocks J (J * B) 0 0) := by
    ext a b
    have hPI : (P⁻¹ * I * P) (e a) (e b) = I (σ⁻¹ (e a)) (σ⁻¹ (e b)) := by
      have hvec : ((P⁻¹ * I * P) *ᵥ Pi.single (e b) (1 : ℝ)) (e a) = (P⁻¹ * I * P) (e a) (e b) := by
        simp [Matrix.mulVec_single]
      rw [← hvec, hP_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change ((σ⁻¹.permMatrix ℝ *ᵥ (I *ᵥ (σ.permMatrix ℝ *ᵥ Pi.single (e b) (1 : ℝ)))) (e a)) = _
      rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
      have hsingle : (Pi.single (e b) (1 : ℝ) ∘ σ) = Pi.single (σ⁻¹ (e b)) (1 : ℝ) := by
        ext x
        simp only [Function.comp_apply, Pi.single_apply]
        by_cases h : x = σ⁻¹ (e b)
        · subst h; simp
        · have h' : σ x ≠ e b := fun he => h (by rw [← he]; simp)
          simp [h']; exact h
      simp [Function.comp_apply, hsingle, Matrix.mulVec_single]
    change (P⁻¹ * I * P) (e a) (e b) = _
    rw [hPI]
    have hσinv : ∀ x, σ⁻¹ (e x) = ePart x := fun x => by
      simp [σ]
    rw [hσinv a, hσinv b]
    cases a with
    | inl i =>
      cases b with
      | inl j => exact hzero_S1_S1 _ (eS1 i).2 _ (eS1 j).2
      | inr jk => cases jk with
        | inl j => simp [ePart, hAJ]
        | inr j => simp [ePart, hAJB]
    | inr a' => cases a' with
      | inl i =>
        cases b with
        | inl j => exact hzero_T_S1 _ (eT.symm i).2 _ (eS1 j).2
        | inr jk => cases jk with
          | inl j => simp [ePart, hJ_eq]
          | inr j => simp [ePart, hJB]; rfl
      | inr i =>
        cases b with
        | inl j => exact hzero_S3_S1 _ (eS3 i).2 _ (eS1 j).2
        | inr jk => cases jk with
          | inl j => exact hzero_S3_T _ (eS3 i).2 _ (eT.symm j).2
          | inr j => exact hzero_S3_S3 _ (eS3 i).2 _ (eS3 j).2
  -- Show m = k using trace = rank for idempotents
  have hmk : m = k := by
    have htr_conj : (Matrix.reindex e.symm e.symm (P⁻¹ * I * P)).trace = I.trace := by
      calc
        (Matrix.reindex e.symm e.symm (P⁻¹ * I * P)).trace
            = (P⁻¹ * I * P).trace := by
                simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.symm_symm]
                exact e.sum_comp (fun i => (P⁻¹ * I * P) i i)
        _ = (P * (P⁻¹ * I)).trace := Matrix.trace_mul_comm _ _
        _ = ((P * P⁻¹) * I).trace := by rw [Matrix.mul_assoc]
        _ = I.trace := by
              rw [hP_inv]
              simp [P, ← Matrix.permMatrix_mul]
    have htr_M : (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ)
        (Matrix.of fun (i : Fin p) (jk : Fin q ⊕ Fin r) =>
          Sum.elim ((A * J) i) ((A * J * B) i) jk)
        0
        (Matrix.fromBlocks J (J * B) 0 0)).trace = (m : ℝ) := by
      have hJtr : J.trace = (m : ℝ) := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply]
        rw [← eJ.sum_comp]
        rw [Fintype.sum_sigma]
        calc
          ∑ c : Fin m, ∑ a : Fin (s c), J (eJ ⟨c, a⟩) (eJ ⟨c, a⟩)
              = ∑ c : Fin m, (Jblk c).trace := by
                  apply Finset.sum_congr rfl; intro c _
                  rw [Matrix.trace]; simp only [Matrix.diag_apply, hJ_apply, ↓reduceDIte]
          _ = ∑ _c : Fin m, (1 : ℝ) := by
                apply Finset.sum_congr rfl; intro c _; exact (hJblk_rt c).2
          _ = (m : ℝ) := by simp
      have hJsum : ∑ i : Fin q, J i i = (m : ℝ) := by simpa [Matrix.trace, Matrix.diag_apply] using hJtr
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, hJsum]
    have hreal : (m : ℝ) = (k : ℝ) := by
      rw [← htr_M, ← hconj, htr_conj, idempotent_trace_eq_rank hid, hrank]
    exact_mod_cast hreal
  subst hmk
  exact ⟨p, q, r, hpqr, s, hs_pos, hsq, eJ, Jblk, A, B, σ,
    fun c a b => le_of_lt (hJblk_pos c a b),
    hJblk_id,
    fun c => (hJblk_rt c).1,
    fun i j => hnn _ _,
    fun i j => hnn _ _,
    hconj⟩
