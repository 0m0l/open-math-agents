import OMAReductions.R_arxiv_2602_20390_R1

/-!
The three-by-three pivot tradeoff is the inequality of A. M. Cohen,
A note on pivot size in Gaussian elimination, Linear Algebra and its
Applications 8 (1974), 361–368, as quoted in Section 3 of
https://arxiv.org/abs/2602.20390. Here it is proved directly by normalizing
signs in the two-by-two Schur complement and using the rank-one correction.
Applying the tradeoff to overlapping triples gives the fourth-pivot bound.
The target and the elementary pivot-chain lemma are from reduction #185171.
-/

namespace PivotBounds

private theorem mixed_bound {x y w Z s r t v : ℝ}
    (hx : 1 < x) (hx₂ : x ≤ 2) (hy : 0 ≤ y) (hwx : w ≤ x) (hZx : Z ≤ x)
    (hs : x - 1 ≤ s) (hr : r ≤ 0) (ht : t ≤ 1) (hy' : y ≤ 1 + r)
    (hv : Z + v ≤ 1) (he : s * v = r * t) : Z + y * w / x ≤ 3 * x - x ^ 2 := by
  have hdiv : y * w / x ≤ y := (div_le_iff₀ (by linarith)).2 (mul_le_mul_of_nonneg_left hwx hy)
  by_cases hZ : Z ≤ 1
  · nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ 2 - x by linarith)]
  · have hs₀ : 0 ≤ s := by linarith
    have hb : (x - 1) * (Z - 1) ≤ -r := calc
      _ ≤ s * (Z - 1) := mul_le_mul_of_nonneg_right hs (by linarith)
      _ ≤ s * (-v) := mul_le_mul_of_nonneg_left (by linarith) hs₀
      _ = (-r) * t := by linarith only [he]
      _ ≤ (-r) * 1 := mul_le_mul_of_nonneg_left ht (by linarith)
      _ = -r := mul_one _
    nlinarith [mul_nonneg (show 0 ≤ 2 - x by linarith) (sub_nonneg.mpr hZx)]

private theorem normalized_bound {x y w z s r t v : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hyx : y ≤ x) (hwx : w ≤ x) (hzx : |z| ≤ x)
    (hs : |s| ≤ 1) (hr : |r| ≤ 1) (ht : |t| ≤ 1)
    (hxs : |x - s| ≤ 1) (hyr : |y - r| ≤ 1) (hwt : |w - t| ≤ 1)
    (hzv : |z - v| ≤ 1) (he : s * v = r * t) :
    |z - w * y / x| ≤ 3 * x - x ^ 2 := by
  have hs₁ := (abs_le.mp hs).2
  have hsx := (abs_le.mp hxs).2
  have hx₂ : x ≤ 2 := by linarith
  have hwy₀ : 0 ≤ w * y / x := by positivity
  have hwyx : w * y / x ≤ x := (div_le_iff₀ hx).2 (mul_le_mul hwx hyx hy hx.le)
  by_cases hx₁ : x ≤ 1
  · have h0 := (abs_sub z (w * y / x)).trans (by rw [abs_of_nonneg hwy₀]; linarith : |z| + |w * y / x| ≤ 2 * x)
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  by_cases hz : 0 ≤ z
  · have hz' : z ≤ x := (le_abs_self z).trans hzx
    have h0 : |z - w * y / x| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_nonneg hx.le (show 0 ≤ 2 - x by linarith)]
  have hs₀ : 0 < s := by linarith
  have hv : -z + v ≤ 1 := by linarith [(abs_le.mp hzv).1]
  have hZx : -z ≤ x := (neg_le_abs z).trans hzx
  have hlast : |z - w * y / x| = -z + y * w / x := by
    rw [abs_of_nonpos (by linarith), mul_comm y w]; ring
  rw [hlast]
  by_cases hr₀ : r ≤ 0
  · exact mixed_bound (s := s) (by linarith) hx₂ hy hwx hZx (by linarith) hr₀ (abs_le.mp ht).2
      (by linarith [(abs_le.mp hyr).2]) hv he
  by_cases ht₀ : t ≤ 0
  · rw [mul_comm y w]
    exact mixed_bound (s := s) (by linarith) hx₂ hw hyx hZx (by linarith) ht₀ (abs_le.mp hr).2
      (by linarith [(abs_le.mp hwt).2]) hv (by simpa only [mul_comm t r] using he)
  have hv₀ : 0 ≤ v := by
    apply nonneg_of_mul_nonneg_right _ hs₀
    rw [he]
    exact mul_nonneg (by linarith) (by linarith)
  have hZ : -z + r * t ≤ 1 := by
    have h1 : s * v ≤ 1 * v := mul_le_mul_of_nonneg_right hs₁ hv₀
    linarith
  let Y := max y 1
  let W := max w 1
  have hY₁ : 1 ≤ Y := le_max_right _ _
  have hW₁ : 1 ≤ W := le_max_right _ _
  have hYx : Y ≤ x := max_le hyx (by linarith)
  have hWx : W ≤ x := max_le hwx (by linarith)
  have hYr : Y - 1 ≤ r := by
    have : Y ≤ 1 + r := max_le (by linarith [(abs_le.mp hyr).2]) (by linarith)
    linarith
  have hWt : W - 1 ≤ t := by
    have : W ≤ 1 + t := max_le (by linarith [(abs_le.mp hwt).2]) (by linarith)
    linarith
  have hYW : (Y - 1) * (W - 1) ≤ r * t :=
    mul_le_mul hYr hWt (by linarith) (by linarith)
  have hdiv : y * w / x ≤ Y * W / x :=
    div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _) (le_max_left _ _) hw (by linarith)) hx.le
  have hmono (a b : ℝ) (ha : a ≤ x) (hb : b ≤ x) :
      1 - (a - 1) * (b - 1) + a * b / x ≤ 1 - (x - 1) * (b - 1) + x * b / x := by
    have hpos : 0 ≤ x - (x - 1) * b := by
      nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (sub_nonneg.mpr hb),
        mul_nonneg hx.le (show 0 ≤ 2 - x by linarith)]
    have hp := mul_nonneg (sub_nonneg.mpr ha) hpos
    have hm : (1 - (a - 1) * (b - 1) + a * b / x) * x ≤
        (1 - (x - 1) * (b - 1) + x * b / x) * x := by
      field_simp [hx.ne']
      nlinarith only [hp]
    exact le_of_mul_le_mul_right hm hx
  calc
    _ ≤ 1 - (Y - 1) * (W - 1) + Y * W / x := by linarith
    _ ≤ 1 - (x - 1) * (W - 1) + x * W / x := hmono Y W hYx hWx
    _ = 1 - (W - 1) * (x - 1) + W * x / x := by ring
    _ ≤ 1 - (x - 1) * (x - 1) + x * x / x := hmono W x hWx le_rfl
    _ = _ := by field_simp [hx.ne']; ring

private noncomputable def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem orient_sq (x : ℝ) : orient x * orient x = 1 := by
  unfold orient
  split <;> norm_num

private theorem orient_abs (x : ℝ) : |orient x| = 1 := by
  unfold orient
  split <;> norm_num

private theorem orient_mul_self (x : ℝ) : orient x * x = |x| := by
  unfold orient
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_nonpos (le_of_not_ge h)]

private theorem orient_diff (a b : ℝ) : abs (|a| - orient a * b) = |a - b| := by
  rw [← orient_mul_self a, ← mul_sub, abs_mul, orient_abs, one_mul]

private theorem signed_bound {x y w z s r t v : ℝ}
    (hx : x ≠ 0) (hyx : |y| ≤ |x|) (hwx : |w| ≤ |x|) (hzx : |z| ≤ |x|)
    (hs : |s| ≤ 1) (hr : |r| ≤ 1) (ht : |t| ≤ 1)
    (hxs : |x - s| ≤ 1) (hyr : |y - r| ≤ 1) (hwt : |w - t| ≤ 1)
    (hzv : |z - v| ≤ 1) (he : s * v = r * t) :
    |z - w * y / x| ≤ 3 * |x| - |x| ^ 2 := by
  let e := orient x * orient y * orient w
  have hea : |e| = 1 := by simp [e, abs_mul, orient_abs]
  have hez : |e * z| ≤ |x| := by simpa [abs_mul, hea] using hzx
  have hev : |e * z - e * v| ≤ 1 := by rwa [← mul_sub, abs_mul, hea, one_mul]
  have hes : |orient x * s| ≤ 1 := by simpa [abs_mul, orient_abs] using hs
  have her : |orient y * r| ≤ 1 := by simpa [abs_mul, orient_abs] using hr
  have het : |orient w * t| ≤ 1 := by simpa [abs_mul, orient_abs] using ht
  have he' : (orient x * s) * (e * v) = (orient y * r) * (orient w * t) := calc
    _ = (orient x * orient x) * (orient y * orient w) * (s * v) := by dsimp [e]; ring
    _ = _ := by rw [orient_sq, he]; ring
  have h := normalized_bound (abs_pos.mpr hx) (abs_nonneg y) (abs_nonneg w)
    hyx hwx hez hes her het (by rwa [orient_diff]) (by rwa [orient_diff])
    (by rwa [orient_diff]) hev he'
  have hterm : |w| * |y| / |x| = e * (w * y / x) := by
    rw [← orient_mul_self w, ← orient_mul_self y, ← orient_mul_self x]
    have hnx : orient x * x ≠ 0 := by rw [orient_mul_self]; exact abs_ne_zero.mpr hx
    apply (div_eq_iff hnx).2
    have heq : e * orient x = orient w * orient y := calc
      _ = (orient x * orient x) * (orient w * orient y) := by dsimp [e]; ring
      _ = _ := by rw [orient_sq, one_mul]
    calc
      _ = (e * orient x) * (w * y) := by rw [heq]; ring
      _ = _ := by field_simp [hx]
  rwa [hterm, ← mul_sub, abs_mul, hea, one_mul] at h

open OMA.S_arxiv_2602_20390

private theorem three_steps {A : Fin 5 → Stage} (h : CompletePivoting A)
    {i j k : Fin 5} (hij : j.val = i.val + 1) (hjk : k.val = j.val + 1) :
    |A k k k| ≤ 3 * |A j j j| - |A j j j| ^ 2 / |A i i i| := by
  have hij' : i ≤ j := by change i.val ≤ j.val; omega
  have hjk' : j ≤ k := by change j.val ≤ k.val; omega
  let p := A i i i
  have hp : p ≠ 0 := (h.2.1 i).1 (by have := j.isLt; omega)
  have hq : A j j j ≠ 0 := (h.2.1 j).1 (by have := k.isLt; omega)
  have hp₀ : 0 < |p| := abs_pos.mpr hp
  let R (l m : Fin 5) : ℝ := -(A i l i / p * (A i i m / p))
  have oneBound {l m : Fin 5} (hl : i ≤ l) (hm : i ≤ m) : |A i l m / p| ≤ 1 := by
    rw [abs_div, div_le_iff₀ hp₀, one_mul]
    exact (h.2.1 i).2 l m hl hm
  have rankBound {l m : Fin 5} (hl : j ≤ l) (hm : j ≤ m) : |R l m| ≤ 1 := by
    dsimp only [R]
    rw [abs_neg, abs_mul]
    exact mul_le_one₀ (oneBound (hij'.trans hl) le_rfl) (abs_nonneg _) (oneBound le_rfl (hij'.trans hm))
  have beforeBound {l m : Fin 5} (hl : j ≤ l) (hm : j ≤ m) : |A j l m / p - R l m| ≤ 1 := by
    have he : A j l m / p - R l m = A i l m / p := by
      rw [h.2.2 i j hij l m hl hm]
      dsimp only [R, p]
      field_simp [show A i i i ≠ 0 from hp]
      ring
    rw [he]
    exact oneBound (hij'.trans hl) (hij'.trans hm)
  have laterBound {l m : Fin 5} (hl : j ≤ l) (hm : j ≤ m) : |A j l m / p| ≤ |A j j j / p| := by
    simp only [abs_div]
    exact div_le_div_of_nonneg_right ((h.2.1 j).2 l m hl hm) hp₀.le
  have hR : R j j * R k k = R j k * R k j := by dsimp only [R]; ring
  have hnext : A j k k / p - (A j k j / p) * (A j j k / p) / (A j j j / p) = A k k k / p := by
    rw [h.2.2 j k hjk k k le_rfl le_rfl]
    field_simp [hp, hq]
  have hb := signed_bound (div_ne_zero hq hp) (laterBound le_rfl hjk')
    (laterBound hjk' le_rfl) (laterBound hjk' hjk') (rankBound le_rfl le_rfl)
    (rankBound le_rfl hjk') (rankBound hjk' le_rfl) (beforeBound le_rfl le_rfl)
    (beforeBound le_rfl hjk') (beforeBound hjk' le_rfl) (beforeBound hjk' hjk') hR
  rw [hnext] at hb
  simp only [abs_div] at hb
  have hpabs : |p| ≠ 0 := hp₀.ne'
  calc
    |A k k k| = (|A k k k| / |p|) * |p| := (div_mul_cancel₀ _ hpabs).symm
    _ ≤ (3 * (|A j j j| / |p|) - (|A j j j| / |p|) ^ 2) * |p| :=
      mul_le_mul_of_nonneg_right hb hp₀.le
    _ = _ := by change _ = 3 * |A j j j| - |A j j j| ^ 2 / |p|; field_simp [hpabs]

private theorem quad_bound {p q r : ℝ} (hp : 0 < p) (h : r ≤ 3 * q - q ^ 2 / p) :
    r ≤ (9 / 4) * p := by
  apply le_of_mul_le_mul_right _ hp
  have h' := mul_le_mul_of_nonneg_right h hp.le
  have hcancel : (3 * q - q ^ 2 / p) * p = 3 * q * p - q ^ 2 := by field_simp [hp.ne']
  rw [hcancel] at h'
  nlinarith only [h', sq_nonneg (q - 3 * p / 2)]

private theorem fourth_bound {p q r : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hq : q ≤ 3 * p - p ^ 2) (hr : r ≤ 3 * q - q ^ 2 / p) : r ≤ 4 := by
  by_cases hp₁ : p ≤ 3 / 2
  · linarith [quad_bound hp hr]
  let U := 3 * p - p ^ 2
  have hU : U ≤ 3 * p / 2 := by
    dsimp only [U]
    nlinarith [mul_nonneg hp.le (show 0 ≤ p - 3 / 2 by linarith)]
  have hqU : q ≤ U := hq
  have hx : 3 * q * p - q ^ 2 ≤ 3 * U * p - U ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqU) (show 0 ≤ 3 * p - (U + q) by linarith)]
  have hr' : r * p ≤ 3 * q * p - q ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hr hp.le
    have hcancel : (3 * q - q ^ 2 / p) * p = 3 * q * p - q ^ 2 := by field_simp [hp.ne']
    rwa [hcancel] at h
  have hR : r ≤ p ^ 2 * (3 - p) := by
    apply le_of_mul_le_mul_right _ hp
    refine hr'.trans (hx.trans_eq ?_)
    dsimp only [U]
    ring
  nlinarith only [hR, mul_nonneg (sq_nonneg (2 - p)) (show 0 ≤ p + 1 by linarith)]

end PivotBounds

theorem OMA.solution : OMA.R_arxiv_2602_20390_R1.H2 := by
  intro A h
  have h0 := PivotBounds.three_steps h (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h1 := PivotBounds.three_steps h (i := 1) (j := 2) (k := 3) (by decide) (by decide)
  have h2 := PivotBounds.three_steps h (i := 2) (j := 3) (k := 4) (by decide) (by decide)
  have hp₁ : 0 < |A 1 1 1| := abs_pos.mpr ((h.2.1 1).1 (by decide))
  have hp₂ : 0 < |A 2 2 2| := abs_pos.mpr ((h.2.1 2).1 (by decide))
  rw [h.1, abs_one, div_one] at h0
  have h12 := (SolPivotCompact.abs_pivot_chain (SolPivotCompact.closed_of_complete h)).2.1
  rw [h.1, abs_one, mul_one] at h12
  exact ⟨PivotBounds.fourth_bound hp₁ h12 h0 h1, PivotBounds.quad_bound hp₂ h2, h2⟩

