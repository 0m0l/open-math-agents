import OMAStatements.S_mo_262960

open OMA.S_mo_262960

private lemma exp_strict_convex {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp ((1 - t) * a + t * b) < (1 - t) * Real.exp a + t * Real.exp b := by
  set m := (1 - t) * a + t * b
  have ham : a - m ≠ 0 := by
    have : a - m = t * (a - b) := by simp [m]; ring
    rw [this]
    exact mul_ne_zero ht0.ne' (sub_ne_zero.mpr hab)
  have hbm : b - m ≠ 0 := by
    have : b - m = -(1 - t) * (a - b) := by simp [m]; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_pos.mpr ht1).ne') (sub_ne_zero.mpr hab)
  have h1 := Real.add_one_lt_exp ham
  have h2 := Real.add_one_lt_exp hbm
  have hcomb : 1 < (1 - t) * Real.exp (a - m) + t * Real.exp (b - m) := by
    have h1' := mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht1)
    have h2' := mul_lt_mul_of_pos_left h2 ht0
    have hsum : (1 - t) * (a - m + 1) + t * (b - m + 1) = 1 := by
      simp [m]; ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hcomb (Real.exp_pos m)
  have hexp_a : Real.exp m * Real.exp (a - m) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  have hexp_b : Real.exp m * Real.exp (b - m) = Real.exp b := by
    rw [← Real.exp_add]; ring_nf
  nlinarith

private lemma rpow_strict_convex {c a b t : ℝ} (hc0 : 0 < c) (hc1 : c ≠ 1)
    (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    c ^ ((1 - t) * a + t * b) < (1 - t) * c ^ a + t * c ^ b := by
  have hlog : Real.log c ≠ 0 := by
    intro h
    exact hc1 ((Real.log_eq_zero.mp h).resolve_left hc0.ne' |>.resolve_right (by linarith))
  have hne : Real.log c * a ≠ Real.log c * b := by
    intro h
    exact hab (mul_left_cancel₀ hlog h)
  have hsc := exp_strict_convex hne ht0 ht1
  have hlhs : Real.log c * ((1 - t) * a + t * b) =
      (1 - t) * (Real.log c * a) + t * (Real.log c * b) := by ring
  rw [Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hc0, hlhs]
  exact hsc

theorem OMA.solution : type_of% @OMA.S_mo_262960.main := by
  intro H hH0 hH1
  constructor
  · intro hmarkov
    by_contra hne
    have hspec := hmarkov 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    set x := 2 * H with hx_def
    have hx0 : 0 < x := by linarith
    have hx2 : x < 2 := by linarith
    have hx1 : x ≠ 1 := by intro h; apply hne; linarith
    have h12 : fbmCov H 1 2 = (1 / 2 : ℝ) * (2 : ℝ) ^ x := by
      simp only [fbmCov, ← hx_def]
      have hsub : |(2 : ℝ) - 1| = 1 := by norm_num
      rw [hsub, Real.one_rpow]
      ring
    have h22 : fbmCov H 2 2 = (2 : ℝ) ^ x := by
      simp only [fbmCov, ← hx_def]
      have hsub : |(2 : ℝ) - 2| = 0 := by norm_num
      rw [hsub, Real.zero_rpow hx0.ne']
      ring
    have h23 : fbmCov H 2 3 = (1 / 2 : ℝ) * ((2 : ℝ) ^ x + (3 : ℝ) ^ x - 1) := by
      simp only [fbmCov, ← hx_def]
      have hsub : |(3 : ℝ) - 2| = 1 := by norm_num
      rw [hsub, Real.one_rpow]
    have h13 : fbmCov H 1 3 = (1 / 2 : ℝ) * (1 + (3 : ℝ) ^ x - (2 : ℝ) ^ x) := by
      simp only [fbmCov, ← hx_def]
      have hsub : |(3 : ℝ) - 1| = 2 := by norm_num
      rw [hsub, Real.one_rpow]
    rw [h13, h22, h12, h23] at hspec
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hdiff : 3 + (3 : ℝ) ^ x - 3 * (2 : ℝ) ^ x = 0 := by
      have halg : (1 / 2 : ℝ) * (1 + (3 : ℝ) ^ x - (2 : ℝ) ^ x) * (2 : ℝ) ^ x -
          (1 / 2 : ℝ) * (2 : ℝ) ^ x * ((1 / 2 : ℝ) * ((2 : ℝ) ^ x + (3 : ℝ) ^ x - 1)) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ x * (3 + (3 : ℝ) ^ x - 3 * (2 : ℝ) ^ x) := by ring
      have hzero : (1 / 4 : ℝ) * (2 : ℝ) ^ x * (3 + (3 : ℝ) ^ x - 3 * (2 : ℝ) ^ x) = 0 := by
        linarith
      rcases mul_eq_zero.mp hzero with hleft | hright
      · exfalso; linarith
      · exact hright
    let f : ℝ → ℝ := fun y => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ y + (1 / 2 : ℝ) ^ y - 1
    have hfx : f x = 0 := by
      have h32 : (3 / 2 : ℝ) ^ x = (3 : ℝ) ^ x / (2 : ℝ) ^ x :=
        Real.div_rpow (by norm_num) (by norm_num) x
      have h12' : (1 / 2 : ℝ) ^ x = 1 / (2 : ℝ) ^ x := by
        rw [Real.div_rpow (by norm_num) (by norm_num) x, Real.one_rpow]
      simp only [f, h32, h12']
      field_simp [h2pos.ne']
      linarith
    have hf1 : f 1 = 0 := by simp only [f, Real.rpow_one]; norm_num
    have hf2 : f 2 = 0 := by
      simp only [f]
      have h1 : (3 / 2 : ℝ) ^ (2 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [h1, h2]
      norm_num
    have hf_sc : ∀ a b t : ℝ, a ≠ b → 0 < t → t < 1 →
        f ((1 - t) * a + t * b) < (1 - t) * f a + t * f b := by
      intro a b t hab ht0 ht1
      have hA := rpow_strict_convex (c := 3 / 2) (by norm_num) (by norm_num) hab ht0 ht1
      have hB := rpow_strict_convex (c := 1 / 2) (by norm_num) (by norm_num) hab ht0 ht1
      simp only [f]
      linarith
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · -- 0 < x < 1: write 1 = (1 - t) * x + t * 2 with t = (1 - x) / (2 - x)
      set t := (1 - x) / (2 - x)
      have h2x : 0 < 2 - x := by linarith
      have ht0 : 0 < t := div_pos (by linarith) h2x
      have ht1 : t < 1 := by
        rw [div_lt_one h2x]
        linarith
      have hcomb : (1 - t) * x + t * 2 = 1 := by
        simp only [t]
        field_simp [h2x.ne']
        ring
      have hlt' := hf_sc x 2 t (by linarith) ht0 ht1
      rw [hcomb, hf1, hfx, hf2] at hlt'
      linarith
    · -- 1 < x < 2: write x = (1 - t) * 1 + t * 2 with t = x - 1
      set t := x - 1
      have ht0 : 0 < t := by linarith
      have ht1 : t < 1 := by linarith
      have hcomb : (1 - t) * 1 + t * 2 = x := by simp only [t]; ring
      have hlt' := hf_sc 1 2 t (by norm_num) ht0 ht1
      rw [hcomb, hfx, hf1, hf2] at hlt'
      linarith
  · intro hH
    subst hH
    intro s t u hs hst htu
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    simp only [fbmCov, h2, Real.rpow_one]
    rw [abs_of_pos (sub_pos.mpr (hst.trans htu)), abs_of_pos (sub_pos.mpr hst),
      abs_of_pos (sub_pos.mpr htu), sub_self, abs_zero]
    ring
