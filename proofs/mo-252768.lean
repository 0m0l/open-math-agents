import OMAStatements.S_mo_252768

open OMA.S_mo_252768

private lemma sqrt_lipschitz_of_lower_bound {m u v : ℝ}
    (hm : 0 < m) (hmu : m ≤ u) (hmv : m ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u - v| / (2 * Real.sqrt m) := by
  have hu : 0 ≤ u := hm.le.trans hmu
  have hv : 0 ≤ v := hm.le.trans hmv
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hsum : 2 * Real.sqrt m ≤ Real.sqrt u + Real.sqrt v := by
    have h₁ : Real.sqrt m ≤ Real.sqrt u := Real.sqrt_le_sqrt hmu
    have h₂ : Real.sqrt m ≤ Real.sqrt v := Real.sqrt_le_sqrt hmv
    linarith
  have hnonneg : 0 ≤ Real.sqrt u + Real.sqrt v := by
    positivity
  have hid :
      (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    have hu_sq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
    have hv_sq : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv
    nlinarith
  have hid_abs :
      |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
    calc
      |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) =
          |(Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v)| := by
            rw [abs_mul, abs_of_nonneg hnonneg]
      _ = |u - v| := by rw [hid]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt m)).2
  calc
    |Real.sqrt u - Real.sqrt v| * (2 * Real.sqrt m) ≤
        |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |u - v| := hid_abs

theorem OMA.solution : type_of% @OMA.S_mo_252768.main := by
  constructor
  · intro d hd hd2 x y
    have hd4 : d ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd2)]
    have hrad : 0 ≤ 1 - d ^ 2 / 4 := by
      linarith
    have hheight : (height d) ^ 2 = 1 - d ^ 2 / 4 := by
      exact Real.sq_sqrt hrad
    constructor
    · rintro ⟨h₁, h₂, hy⟩
      have hxprod : d * x = d * (d / 2) := by
        nlinarith [h₁, h₂]
      have hx : x = d / 2 := mul_left_cancel₀ hd.ne' hxprod
      have hy2 : y ^ 2 = 1 - d ^ 2 / 4 := by
        rw [hx] at h₁
        nlinarith
      refine ⟨hx, ?_⟩
      calc
        y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy).symm
        _ = Real.sqrt (1 - d ^ 2 / 4) := by rw [hy2]
        _ = height d := rfl
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, Real.sqrt_nonneg _⟩
      · nlinarith [hheight]
      · nlinarith [hheight]
  constructor
  · intro d hd hd2
    let e : ℝ := (d + 2) / 2
    let m : ℝ := 1 - e ^ 2 / 4
    have hepos : 0 < e := by
      dsimp [e]
      linarith
    have he2 : e < 2 := by
      dsimp [e]
      linarith
    have hm : 0 < m := by
      have hprod : 0 < (2 - e) * (2 + e) :=
        mul_pos (by linarith) (by positivity)
      dsimp [m]
      nlinarith
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
    have hden : 0 < 2 * Real.sqrt m := by
      linarith
    have hC : 0 ≤ 1 / (2 * Real.sqrt m) := by
      exact div_nonneg (by norm_num) hden.le
    refine ⟨(2 - d) / 2, 1 / (2 * Real.sqrt m), by linarith, hC, ?_⟩
    intro a b ha ha2 hb hb2 had hbd
    have hae : a < e := by
      have hlt := (abs_lt.mp had).2
      dsimp [e]
      linarith
    have hbe : b < e := by
      have hlt := (abs_lt.mp hbd).2
      dsimp [e]
      linarith
    have hae_sq : a ^ 2 ≤ e ^ 2 := by
      nlinarith [
        mul_nonneg (sub_nonneg.mpr hae.le) (add_nonneg ha.le hepos.le)
      ]
    have hbe_sq : b ^ 2 ≤ e ^ 2 := by
      nlinarith [
        mul_nonneg (sub_nonneg.mpr hbe.le) (add_nonneg hb.le hepos.le)
      ]
    have hma : m ≤ 1 - a ^ 2 / 4 := by
      dsimp [m]
      nlinarith
    have hmb : m ≤ 1 - b ^ 2 / 4 := by
      dsimp [m]
      nlinarith
    have hsqrt :
        |height a - height b| ≤
          |(1 - a ^ 2 / 4) - (1 - b ^ 2 / 4)| / (2 * Real.sqrt m) := by
      simpa [height] using sqrt_lipschitz_of_lower_bound hm hma hmb
    have huv :
        |(1 - a ^ 2 / 4) - (1 - b ^ 2 / 4)| = |a - b| * (a + b) / 4 := by
      have hrew :
          (1 - a ^ 2 / 4) - (1 - b ^ 2 / 4) = (b - a) * (a + b) / 4 := by
        ring
      rw [hrew, abs_div, abs_mul,
        abs_of_nonneg (add_nonneg ha.le hb.le),
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm b a]
    have hab4 : a + b ≤ 4 := by
      linarith
    have hpoly : |(1 - a ^ 2 / 4) - (1 - b ^ 2 / 4)| ≤ |a - b| := by
      rw [huv]
      have hmul := mul_le_mul_of_nonneg_left hab4 (abs_nonneg (a - b))
      nlinarith
    calc
      |height a - height b| ≤
          |(1 - a ^ 2 / 4) - (1 - b ^ 2 / 4)| / (2 * Real.sqrt m) := hsqrt
      _ = (1 / (2 * Real.sqrt m)) *
          |(1 - a ^ 2 / 4) - (1 - b ^ 2 / 4)| := by ring
      _ ≤ (1 / (2 * Real.sqrt m)) * |a - b| :=
        mul_le_mul_of_nonneg_left hpoly hC
  constructor
  · intro r C hr hC
    have hden : 0 < 2 * (C ^ 2 + 1) := by
      positivity
    let t : ℝ := min (r / 2) (1 / (2 * (C ^ 2 + 1)))
    have ht : 0 < t := by
      dsimp [t]
      exact lt_min (by linarith) (one_div_pos.mpr hden)
    have htrle : t ≤ r / 2 := by
      dsimp [t]
      exact min_le_left _ _
    have htr : t < r := by
      linarith
    have htsmall : t ≤ 1 / (2 * (C ^ 2 + 1)) := by
      dsimp [t]
      exact min_le_right _ _
    have htprod : t * (2 * (C ^ 2 + 1)) ≤ 1 := by
      exact (le_div_iff₀ hden).1 htsmall
    have hnon : 0 ≤ t * C ^ 2 := mul_nonneg ht.le (sq_nonneg C)
    have hthalf : t ≤ 1 / 2 := by
      nlinarith [htprod, hnon]
    have hrad : 0 ≤ 1 - (2 - t) ^ 2 / 4 := by
      have hprod : 0 ≤ t * (1 / 2 - t) :=
        mul_nonneg ht.le (sub_nonneg.mpr hthalf)
      nlinarith
    have hkey : C ^ 2 * t + t / 4 < 1 := by
      nlinarith [htprod, hnon, ht]
    have hsq : (C * t) ^ 2 < (height (2 - t)) ^ 2 := by
      have hs := mul_lt_mul_of_pos_left hkey ht
      have hh : (height (2 - t)) ^ 2 = 1 - (2 - t) ^ 2 / 4 :=
        Real.sq_sqrt hrad
      nlinarith [hs, hh]
    have hCt : 0 ≤ C * t := mul_nonneg hC ht.le
    have hht : 0 ≤ height (2 - t) := Real.sqrt_nonneg _
    have hgoal : C * t < height (2 - t) := by
      by_contra h
      have hle : height (2 - t) ≤ C * t := le_of_not_gt h
      have hprod :
          0 ≤ (C * t - height (2 - t)) * (C * t + height (2 - t)) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hCt hht)
      nlinarith [hsq, hprod]
    have habs : |(2 - t) - 2| = t := by
      rw [show (2 - t) - 2 = -t by ring, abs_neg, abs_of_pos ht]
    have h2 : height 2 = 0 := by
      norm_num [height]
    refine ⟨2 - t, by linarith, by linarith, ?_, ?_⟩
    · rw [habs]
      exact htr
    · calc
        C * |(2 - t) - 2| = C * t := by rw [habs]
        _ < height (2 - t) := hgoal
        _ = |height (2 - t) - height 2| := by
          rw [h2, sub_zero, abs_of_nonneg hht]
  · intro f g A B hAB hf hg x y
    calc
      |g (f x) - g (f y)| ≤ B * |f x - f y| := hg _ _
      _ ≤ B * (A * |x - y|) :=
        mul_le_mul_of_nonneg_left (hf x y) hAB.2
      _ = (B * A) * |x - y| := by ring
