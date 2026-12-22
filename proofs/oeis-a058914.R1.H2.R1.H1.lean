import OMAReductions.R_oeis_a058914_R1_H2_R1

/-!
# Confinement of the lower-half fixed points of Minkowski's question-mark function

Source: https://oeis.org/A058914
Credit: @William7743

Continuity and the two functional equations bound the range. Iterating the
equations contracts any violation of monotonicity by powers of one half.
Reciprocal inputs control the two ends of the lower half. On the remaining
intervals, monotonicity and exact rational endpoint values exclude fixed points.
-/

open Set

private theorem lower_parent (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    x/(1-x) ∈ Icc (0 : ℝ) 1 ∧ f x = f (x/(1-x))/2 := by
  have hd : 0 < 1-x := by linarith [hx.2]
  have hp : x/(1-x) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hd.le, (div_le_one hd).mpr (by linarith [hx.2])⟩
  have h := left _ hp
  rw [div_add_one hd.ne', div_div_div_cancel_right₀ hd.ne'] at h
  exact ⟨hp, by simpa using h⟩

private theorem unit_range (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) :
    MapsTo f (Icc 0 1) (Icc 0 1) := by
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hf
  have lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f c ≤ f x := hmin hx
  have upper {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ 1-f c := by
    have h := lower (x := 1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [refl _ hx] at h
    linarith
  have hc₀ : 0 ≤ f c := by
    by_cases h : c ≤ 1/2
    · obtain ⟨hp, he⟩ := lower_parent f left ⟨hc.1, h⟩
      linarith [lower hp]
    · obtain ⟨hp, he⟩ := lower_parent f left (x := 1-c) ⟨by linarith [hc.2], by linarith⟩
      rw [refl _ hc] at he
      linarith [upper hp]
  intro x hx
  exact ⟨hc₀.trans (lower hx), by linarith [upper hx]⟩

/-- On each half, the functional equations divide every order defect by two. -/
private theorem unit_mono (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) :
    MonotoneOn f (Icc 0 1) := by
  have range := unit_range f hf left refl
  have bounds (n : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      f x - f y ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      intro x hx y hy _
      rw [pow_zero]
      linarith [(range hx).2, (range hy).1]
    | succ n ih =>
      have low {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) (1/2)) (hv : v ∈ Icc (0 : ℝ) (1/2))
          (huv : u ≤ v) : f u-f v ≤ (1/2 : ℝ)^(n+1) := by
        obtain ⟨hpu, eu⟩ := lower_parent f left hu
        obtain ⟨hpv, ev⟩ := lower_parent f left hv
        have h := ih _ hpu _ hpv ((div_le_div_iff₀ (by linarith [hu.2]) (by linarith [hv.2])).mpr
          (by nlinarith))
        rw [pow_succ]
        linarith
      intro x hx y hy hxy
      by_cases h₁ : y ≤ 1/2
      · exact low ⟨hx.1, hxy.trans h₁⟩ ⟨hy.1, h₁⟩ hxy
      by_cases h₂ : 1/2 ≤ x
      · have h := low (u := 1-y) (v := 1-x)
          ⟨by linarith [hy.2], by linarith⟩ ⟨by linarith [hx.2], by linarith⟩ (by linarith)
        rw [refl _ hy, refl _ hx] at h
        linarith
      · obtain ⟨hp, he⟩ := lower_parent f left (x := x) ⟨hx.1, by linarith⟩
        obtain ⟨hq, hd⟩ := lower_parent f left (x := 1-y) ⟨by linarith [hy.2], by linarith⟩
        rw [refl _ hy] at hd
        have pos : 0 ≤ (1/2 : ℝ)^(n+1) := by positivity
        linarith [(range hp).2, (range hq).2]
  intro x hx y hy hxy
  by_contra! h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/2 : ℝ) < 1)
  linarith [bounds n x hx y hy hxy]

private theorem endpoint_bounds (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    (mono : MonotoneOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) (fix : f x = x) :
    x ∈ Icc (1/5 : ℝ) (4/9) := by
  have zero_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have fzero : f 0 = 0 := by
    have h := left 0 zero_mem
    simp at h
    linarith
  have fone : f 1 = 1 := by simpa [fzero] using refl 0 zero_mem
  have grid_mem (k : ℕ) : 1/((k : ℝ)+1) ∈ Icc (0 : ℝ) 1 := by
    have hk : (0 : ℝ) ≤ k := by positivity
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have grid (k : ℕ) : f (1/((k : ℝ)+1)) = 1/(2 : ℝ)^k := by
    induction k with
    | zero => simpa using fone
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k := by positivity
      have harg : (1/((k : ℝ)+1)) / (1/((k : ℝ)+1)+1) =
          1/((↑(k+1) : ℝ)+1) := by
        push_cast
        field_simp
        ring
      rw [← harg, left _ (grid_mem k), ih, pow_succ]
      ring
  have growth (k : ℕ) : 2*((k : ℝ)+6) ≤ (2 : ℝ)^(k+4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ+4 = (k+4)+1 by omega, pow_succ, Nat.cast_succ]
      have hk : (0 : ℝ) ≤ k := by positivity
      linarith
  have small {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/5) : f y < y/2 := by
    have hyi : 5 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
    have hf : 5 ≤ ⌊1/y⌋₊ := Nat.le_floor (by exact_mod_cast hyi)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have hfloor : (k : ℝ)+5 ≤ 1/y := by
      have h := Nat.floor_le (show 0 ≤ 1/y by positivity)
      rw [hk] at h
      push_cast at h
      linarith
    have hnext : 1/y < (k : ℝ)+6 := by
      have h := Nat.lt_floor_add_one (1/y)
      rw [hk] at h
      push_cast at h
      linarith
    have upper : y ≤ 1/((↑(k+4) : ℝ)+1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hm := (le_div_iff₀ hy).mp hfloor
      push_cast
      nlinarith
    have lower : 1/((k : ℝ)+6) < y :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hy).mp hnext])
    have dyadic : 1/(2 : ℝ)^(k+4) ≤ (1/((k : ℝ)+6))/2 := by
      have hp : (0 : ℝ) < (2 : ℝ)^(k+4) := by positivity
      rw [div_div]
      exact (div_le_div_iff₀ hp (by positivity)).mpr (by nlinarith [growth k])
    have hmono := mono ⟨hy.le, by linarith⟩ (grid_mem (k+4)) upper
    rw [grid] at hmono
    linarith
  constructor
  · by_contra! h
    linarith [hx.1, small hx.1 h.le]
  · by_contra! h
    have hd : 0 < 1-x := by linarith [hx.2]
    obtain ⟨hp, he⟩ := lower_parent f left ⟨hx.1.le, hx.2.le⟩
    let t : ℝ := 1-x/(1-x)
    have ht : t = (1-2*x)/(1-x) := by
      dsimp [t]
      field_simp
      ring
    have htpos : 0 < t := by
      rw [ht]
      exact div_pos (by linarith [hx.2]) hd
    have htbound : t ≤ 1/5 := by
      rw [ht]
      exact (div_le_iff₀ hd).mpr (by linarith)
    have hft : f t = 1-2*x := by
      dsimp [t]
      rw [refl _ hp]
      linarith
    have htprod : t*(1-x) = 1-2*x := (eq_div_iff hd.ne').mp ht
    have hprod : t/2 ≤ t*(1-x) := by
      have hm := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ 1-x by linarith [hx.2]) htpos.le
      simpa [div_eq_mul_inv] using hm
    linarith [small htpos htbound]

/-- Monotonicity and rational endpoint values exclude the two outer intervals. -/
private theorem grid_confinement (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    (mono : MonotoneOn f (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (1/5 : ℝ) (4/9)) (fix : f x = x) :
    x ∈ Icc (5/12 : ℝ) (3/7) := by
  have lo {p q a b : ℝ} (hq : q ∈ Icc 0 1) (hp : q/(q+1) = p)
      (hf : f q = a) (hb : a/2 = b) : f p = b := by
    rw [← hp, left _ hq, hf, hb]
  have hi {p q a b : ℝ} (hq : q ∈ Icc 0 1) (hp : 1 - q/(q+1) = p)
      (hf : f q = a) (hb : 1-a/2 = b) : f p = b := by
    have hpos : 0 < q+1 := by linarith [hq.1]
    have hr : q/(q+1) ∈ Icc 0 1 :=
      ⟨div_nonneg hq.1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    rw [← hp, refl _ hr, left _ hq, hf, hb]
  have v1_2 : f (1/2) = 1/2 := by
    have hr := refl (1/2) (by norm_num [mem_Icc])
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hr
    linarith
  have v2_3 : f (2/3) = 3/4 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v1_2 (by norm_num)
  have v2_5 : f (2/5) = 3/8 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v2_3 (by norm_num)
  have v2_7 : f (2/7) = 3/16 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v2_5 (by norm_num)
  have v1_3 : f (1/3) = 1/4 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v1_2 (by norm_num)
  have v3_5 : f (3/5) = 5/8 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v2_3 (by norm_num)
  have v3_8 : f (3/8) = 5/16 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v3_5 (by norm_num)
  have v5_8 : f (5/8) = 11/16 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v3_5 (by norm_num)
  have v5_13 : f (5/13) = 11/32 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v5_8 (by norm_num)
  have v3_4 : f (3/4) = 7/8 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v1_3 (by norm_num)
  have v3_7 : f (3/7) = 7/16 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v3_4 (by norm_num)
  have v7_10 : f (7/10) = 25/32 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v3_7 (by norm_num)
  have v7_17 : f (7/17) = 25/64 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v7_10 (by norm_num)
  have v5_7 : f (5/7) = 13/16 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v2_5 (by norm_num)
  have v5_12 : f (5/12) = 13/32 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v5_7 (by norm_num)
  have v3_10 : f (3/10) = 7/32 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v3_7 (by norm_num)
  have v10_13 : f (10/13) = 57/64 :=
    hi (by norm_num [mem_Icc]) (by norm_num) v3_10 (by norm_num)
  have v10_23 : f (10/23) = 57/128 :=
    lo (by norm_num [mem_Icc]) (by norm_num) v10_13 (by norm_num)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have excludeBelow {p q v : ℝ} (hq : q ∈ Icc 0 1) (hf : f q = v)
      (hv : v < p) (hpx : p ≤ x) (hxq : x ≤ q) : False := by
    have h := mono hx01 hq hxq
    rw [fix, hf] at h
    linarith
  have excludeAbove {p q v : ℝ} (hp : p ∈ Icc 0 1) (hf : f p = v)
      (hv : q < v) (hpx : p ≤ x) (hxq : x ≤ q) : False := by
    have h := mono hp hx01 hpx
    rw [fix, hf] at h
    linarith
  constructor
  · by_contra! bound
    by_cases h27 : x ≤ 2/7
    · exact excludeBelow (by norm_num [mem_Icc]) v2_7 (by norm_num) hx.1 h27
    by_cases h13 : x ≤ 1/3
    · exact excludeBelow (by norm_num [mem_Icc]) v1_3 (by norm_num) (le_of_not_ge h27) h13
    by_cases h38 : x ≤ 3/8
    · exact excludeBelow (by norm_num [mem_Icc]) v3_8 (by norm_num) (le_of_not_ge h13) h38
    by_cases h513 : x ≤ 5/13
    · exact excludeBelow (by norm_num [mem_Icc]) v5_13 (by norm_num) (le_of_not_ge h38) h513
    by_cases h25 : x ≤ 2/5
    · exact excludeBelow (by norm_num [mem_Icc]) v2_5 (by norm_num) (le_of_not_ge h513) h25
    by_cases h717 : x ≤ 7/17
    · exact excludeBelow (by norm_num [mem_Icc]) v7_17 (by norm_num) (le_of_not_ge h25) h717
    exact excludeBelow (by norm_num [mem_Icc]) v5_12 (by norm_num)
      (le_of_not_ge h717) bound.le
  · by_contra! bound
    by_cases h : x ≤ 10/23
    · exact excludeAbove (by norm_num [mem_Icc]) v3_7 (by norm_num) bound.le h
    exact excludeAbove (by norm_num [mem_Icc]) v10_23 (by norm_num) (le_of_not_ge h) hx.2

theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1.H1 := by
  intro f hf left refl x hx _ fix
  have mono := unit_mono f hf left refl
  exact grid_confinement f left refl mono (endpoint_bounds f left refl mono hx fix) fix
