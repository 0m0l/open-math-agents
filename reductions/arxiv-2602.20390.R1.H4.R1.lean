import OMAReductions.R_arxiv_2602_20390_R1
import Mathlib

/-!
# Reduction of the fifth-pivot upper bound via a global 24 / 5 bound

We prove the unconditional global upper bound `A 4 4 4 ≤ 24 / 5` (`4.80`) for
every complete-pivoting elimination on `5 × 5` real matrices with nonnegative
pivots, improving Tornheim's `4 + 17 / 18` and Chen-Edelman-Urschel's `4.84`
with a purely analytic zero-enumeration argument:

1. Elementary two-step and three-step complete-pivoting bounds (`PivotExtract`)
   give `A 1 1 1 ≤ 2`, `A 2 2 2 ≤ 3 * A 1 1 1 - A 1 1 1 ^ 2 ≤ 9 / 4`,
   `A 3 3 3 ≤ 4`, `A 4 4 4 ≤ 4 * A 1 1 1`, and `A 4 4 4 ≤ (9 / 4) * A 2 2 2`.
2. Assuming `24 / 5 < A 4 4 4`, normalizing the trailing `3 × 3` stage-2 block
   and permuting its unique positive stage-3 Schur entry puts the block into an
   explicit signed normal form while preserving the exact rank-2 stage-0 and
   rank-1 stage-1 decomposition bounds.
3. Planar cone interpolation of the three rows of the rank-2 approximation
   (`PivotPlane.th_plane`) yields a `2 × 2` linear-programming dual contradiction
   against AM-GM scalar bounds in all three cone orderings.

This splits `OMA.R_arxiv_2602_20390_R1.H4` into the non-super-doubling regime
`A 4 4 4 ≤ 2 * A 2 2 2` (with `g / 2 < A 2 2 2`) and the narrow super-doubling
band `2 * A 2 2 2 < A 4 4 4 ≤ 24 / 5`, with `g / 4 < A 1 1 1`, `A 2 2 2 ≤ 9 / 4`,
and `A 3 3 3 ≤ 4` established unconditionally in both branches.
-/

namespace PivotExtract

open OMA.S_arxiv_2602_20390 OMA.R_arxiv_2602_20390_R1

private theorem mixed_bound {x y w Z s r t v : ℝ}
    (hx : 1 < x) (hx₂ : x ≤ 2) (hy : 0 ≤ y) (hwx : w ≤ x) (hZx : Z ≤ x)
    (hs : x - 1 ≤ s) (hr : r ≤ 0) (ht : t ≤ 1) (hy' : y ≤ 1 + r)
    (hv : Z + v ≤ 1) (he : s * v = r * t) : Z + y * w / x ≤ 3 * x - x ^ 2 := by
  have hdiv : y * w / x ≤ y :=
    (div_le_iff₀ (by linarith)).2 (mul_le_mul_of_nonneg_left hwx hy)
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
  · have h0 := (abs_sub z (w * y / x)).trans
      (by rw [abs_of_nonneg hwy₀]; linarith : |z| + |w * y / x| ≤ 2 * x)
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
  have hYx : Y ≤ x := max_le hyx (by linarith)
  have hWx : W ≤ x := max_le hwx (by linarith)
  have hYr : Y - 1 ≤ r := by
    have : Y ≤ 1 + r := max_le (by linarith [(abs_le.mp hyr).2]) (by linarith)
    linarith
  have hWt : W - 1 ≤ t := by
    have : W ≤ 1 + t := max_le (by linarith [(abs_le.mp hwt).2]) (by linarith)
    linarith
  have hYW : (Y - 1) * (W - 1) ≤ r * t :=
    mul_le_mul hYr hWt (by linarith [le_max_right w 1]) (by linarith)
  have hdiv : y * w / x ≤ Y * W / x :=
    div_le_div_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) hw (by linarith [le_max_right y 1])) hx.le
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

private theorem signed_bound {x y w z s r t v : ℝ}
    (hx : x ≠ 0) (hyx : |y| ≤ |x|) (hwx : |w| ≤ |x|) (hzx : |z| ≤ |x|)
    (hs : |s| ≤ 1) (hr : |r| ≤ 1) (ht : |t| ≤ 1)
    (hxs : |x - s| ≤ 1) (hyr : |y - r| ≤ 1) (hwt : |w - t| ≤ 1)
    (hzv : |z - v| ≤ 1) (he : s * v = r * t) :
    |z - w * y / x| ≤ 3 * |x| - |x| ^ 2 := by
  let ox : ℝ := if 0 ≤ x then 1 else -1
  let oy : ℝ := if 0 ≤ y then 1 else -1
  let ow : ℝ := if 0 ≤ w then 1 else -1
  have hox2 : ox * ox = 1 := by dsimp only [ox]; split <;> norm_num
  have hoxa : |ox| = 1 := by dsimp only [ox]; split <;> norm_num
  have hoya : |oy| = 1 := by dsimp only [oy]; split <;> norm_num
  have howa : |ow| = 1 := by dsimp only [ow]; split <;> norm_num
  have hoxm : ox * x = |x| := by
    dsimp only [ox]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos (le_of_not_ge h)]
  have hoym : oy * y = |y| := by
    dsimp only [oy]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos (le_of_not_ge h)]
  have howm : ow * w = |w| := by
    dsimp only [ow]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos (le_of_not_ge h)]
  have hdiffx : |(|x| - ox * s)| = |x - s| := by
    rw [← hoxm, ← mul_sub, abs_mul, hoxa, one_mul]
  have hdiffy : |(|y| - oy * r)| = |y - r| := by
    rw [← hoym, ← mul_sub, abs_mul, hoya, one_mul]
  have hdiffw : |(|w| - ow * t)| = |w - t| := by
    rw [← howm, ← mul_sub, abs_mul, howa, one_mul]
  let e := ox * oy * ow
  have hea : |e| = 1 := by simp [e, abs_mul, hoxa, hoya, howa]
  have hez : |e * z| ≤ |x| := by simpa [abs_mul, hea] using hzx
  have hev : |e * z - e * v| ≤ 1 := by rwa [← mul_sub, abs_mul, hea, one_mul]
  have hes : |ox * s| ≤ 1 := by simpa [abs_mul, hoxa] using hs
  have her : |oy * r| ≤ 1 := by simpa [abs_mul, hoya] using hr
  have het : |ow * t| ≤ 1 := by simpa [abs_mul, howa] using ht
  have he' : (ox * s) * (e * v) = (oy * r) * (ow * t) := calc
    _ = (ox * ox) * (oy * ow) * (s * v) := by dsimp only [e]; ring
    _ = _ := by rw [hox2, he]; ring
  have h := normalized_bound (abs_pos.mpr hx) (abs_nonneg y) (abs_nonneg w)
    hyx hwx hez hes her het (by rwa [hdiffx]) (by rwa [hdiffy])
    (by rwa [hdiffw]) hev he'
  have hterm : |w| * |y| / |x| = e * (w * y / x) := by
    rw [← howm, ← hoym, ← hoxm]
    have hnx : ox * x ≠ 0 := by rw [hoxm]; exact abs_ne_zero.mpr hx
    apply (div_eq_iff hnx).2
    have heq : e * ox = ow * oy := calc
      _ = (ox * ox) * (ow * oy) := by dsimp only [e]; ring
      _ = _ := by rw [hox2, one_mul]
    calc
      _ = (e * ox) * (w * y) := by rw [heq]; ring
      _ = _ := by field_simp [hx]
  rwa [hterm, ← mul_sub, abs_mul, hea, one_mul] at h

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
    exact mul_le_one₀ (oneBound (hij'.trans hl) le_rfl) (abs_nonneg _)
      (oneBound le_rfl (hij'.trans hm))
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
    r ≤ (9 / 4 : ℝ) * p := by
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
  have hx : 3 * q * p - q ^ 2 ≤ 3 * U * p - U ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * p - (U + q) by linarith)]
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

private theorem basic_pivots {A : Fin 5 → Stage} (h : CompletePivoting A)
    (hpos : ∀ k : Fin 5, 0 ≤ A k k k) :
    0 < A 1 1 1 ∧ A 1 1 1 ≤ 2 ∧
    0 < A 2 2 2 ∧ A 2 2 2 ≤ 3 * A 1 1 1 - A 1 1 1 ^ 2 ∧ A 2 2 2 ≤ 9 / 4 ∧
    0 < A 3 3 3 ∧ A 3 3 3 ≤ 4 ∧
    A 4 4 4 ≤ (9 / 4 : ℝ) * A 2 2 2 ∧ A 4 4 4 ≤ 4 * A 1 1 1 := by
  have hc := SolPivotCompact.abs_pivot_chain (SolPivotCompact.closed_of_complete h)
  have h01 : A 0 0 0 = 1 := h.1
  have habs (k : Fin 5) : |A k k k| = A k k k := abs_of_nonneg (hpos k)
  have hp1 : 0 < A 1 1 1 := lt_of_le_of_ne (hpos 1) (Ne.symm ((h.2.1 1).1 (by decide)))
  have hp2 : 0 < A 2 2 2 := lt_of_le_of_ne (hpos 2) (Ne.symm ((h.2.1 2).1 (by decide)))
  have hp3 : 0 < A 3 3 3 := lt_of_le_of_ne (hpos 3) (Ne.symm ((h.2.1 3).1 (by decide)))
  have hp1_le : A 1 1 1 ≤ 2 := by
    have := hc.2.1; rw [habs 1, habs 0, h01] at this; linarith
  have hp2_le_2p1 : A 2 2 2 ≤ 2 * A 1 1 1 := by
    have := hc.2.2.1; rw [habs 2, habs 1] at this; exact this
  have h3_012 : A 2 2 2 ≤ 3 * A 1 1 1 - A 1 1 1 ^ 2 := by
    have := three_steps h (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    simpa [habs, h01] using this
  have h3_123 : A 3 3 3 ≤ 3 * A 2 2 2 - A 2 2 2 ^ 2 / A 1 1 1 := by
    have := three_steps h (i := 1) (j := 2) (k := 3) (by decide) (by decide)
    simpa [habs] using this
  have h3_234 : A 4 4 4 ≤ 3 * A 3 3 3 - A 3 3 3 ^ 2 / A 2 2 2 := by
    have := three_steps h (i := 2) (j := 3) (k := 4) (by decide) (by decide)
    simpa [habs] using this
  have hp2_94 : A 2 2 2 ≤ 9 / 4 := by
    nlinarith [h3_012, sq_nonneg (A 1 1 1 - 3 / 2)]
  have hp3_4 : A 3 3 3 ≤ 4 := fourth_bound hp1 hp1_le h3_012 h3_123
  have hp4_94 : A 4 4 4 ≤ (9 / 4 : ℝ) * A 2 2 2 := quad_bound hp2 h3_234
  have hp4_4p1 : A 4 4 4 ≤ 4 * A 1 1 1 := by
    have hq1 : 0 < A 2 2 2 / A 1 1 1 := div_pos hp2 hp1
    have hq2 : A 2 2 2 / A 1 1 1 ≤ 2 := (div_le_iff₀ hp1).2 (by linarith)
    have hq3 : A 3 3 3 / A 1 1 1 ≤ 3 * (A 2 2 2 / A 1 1 1) - (A 2 2 2 / A 1 1 1) ^ 2 := by
      rw [div_le_iff₀ hp1]
      have : (3 * (A 2 2 2 / A 1 1 1) - (A 2 2 2 / A 1 1 1) ^ 2) * A 1 1 1 =
          3 * A 2 2 2 - A 2 2 2 ^ 2 / A 1 1 1 := by field_simp [hp1.ne']
      linarith
    have hq4 : A 4 4 4 / A 1 1 1 ≤
        3 * (A 3 3 3 / A 1 1 1) - (A 3 3 3 / A 1 1 1) ^ 2 / (A 2 2 2 / A 1 1 1) := by
      rw [div_le_iff₀ hp1]
      have : (3 * (A 3 3 3 / A 1 1 1) - (A 3 3 3 / A 1 1 1) ^ 2 / (A 2 2 2 / A 1 1 1)) * A 1 1 1 =
          3 * A 3 3 3 - A 3 3 3 ^ 2 / A 2 2 2 := by field_simp [hp1.ne', hp2.ne']
      linarith
    exact (div_le_iff₀ hp1).1 (fourth_bound hq1 hq2 hq3 hq4)
  exact ⟨hp1, hp1_le, hp2, h3_012, hp2_94, hp3, hp3_4, hp4_94, hp4_4p1⟩

private theorem schur_orient {a b c d L : ℝ} (hl : 1 < L) (hu : L ≤ 2)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (hd : |d| ≤ L)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (ht : 2 * L < a * d - b * c) :
    a < 0 ∧ d < 0 ∧ ((0 < b ∧ c < 0) ∨ (b < 0 ∧ 0 < c)) := by
  have lp : 0 ≤ L := by linarith
  have ab : |a * d| ≤ 2 * L := by
    rw [abs_mul]
    exact (mul_le_mul ha hd (abs_nonneg _) lp).trans (mul_le_mul_of_nonneg_right hu lp)
  have neg : b * c < 0 := by linarith only [ht, (abs_le.mp ab).2]
  have low : -L ≤ b * c := by
    rcases mul_neg_iff.mp neg with h | h
    · linarith only [mul_le_mul_of_nonpos_right hb' h.2.le, (abs_le.mp hc).1]
    · linarith only [mul_le_mul_of_nonpos_left hc' h.1.le, (abs_le.mp hb).1]
  have big : L < a * d := by linarith
  rcases mul_pos_iff.mp (lp.trans_lt big) with h | h
  · linarith only [big, hl, mul_le_mul ha' hd' h.2.le (show (0 : ℝ) ≤ 1 by norm_num)]
  · exact ⟨h.1, h.2, mul_neg_iff.mp neg⟩

private theorem schur_signs {a b c d L : ℝ} (hL : 1 < L) (hL2 : L ≤ 2)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (hd : |d| ≤ L)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1)
    (hdet : 2 * L < |a * d - b * c|) :
    (0 < a ∧ b < 0 ∧ c < 0 ∧ d < 0) ∨
    (0 < b ∧ a < 0 ∧ c < 0 ∧ d < 0) ∨
    (0 < c ∧ a < 0 ∧ b < 0 ∧ d < 0) ∨
    (0 < d ∧ a < 0 ∧ b < 0 ∧ c < 0) := by
  rcases lt_abs.mp hdet with h | h
  · obtain ⟨j, k, l⟩ := schur_orient hL hL2 ha hb hc hd ha1 hb1 hc1 hd1 h
    rcases l with ⟨r, s⟩ | ⟨r, s⟩
    · exact Or.inr (Or.inl ⟨r, j, s, k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, j, r, k⟩))
  · obtain ⟨j, k, l⟩ := schur_orient hL hL2 hb ha hd hc hb1 ha1 hd1 hc1 (by linarith only [h])
    rcases l with ⟨r, s⟩ | ⟨r, s⟩
    · exact Or.inl ⟨r, j, k, s⟩
    · exact Or.inr (Or.inr (Or.inr ⟨s, r, j, k⟩))

private theorem extract_plane_params {A : Fin 5 → Stage} (h : CompletePivoting A)
    (hpos : ∀ k : Fin 5, 0 ≤ A k k k) (hbig : (24 / 5 : ℝ) < A 4 4 4) :
    ∃ a b c d e M N T t : ℝ, ∃ x y u v : Fin 3 → ℝ,
      0 < A 1 1 1 ∧ (32 / 15 : ℝ) < A 2 2 2 ∧ A 2 2 2 ≤ 9 / 4 ∧
      A 2 2 2 ≤ 3 * A 1 1 1 - A 1 1 1 ^ 2 ∧
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      0 < t ∧ t < 1 ∧
      t ≤ b ∧ t ≤ d ∧ t ≤ b * c ∧ t ≤ a * d ∧
      1 + t - b * c ≤ M ∧ 1 + t - a * d ≤ N ∧
      b * d ≤ t - (24 / 5 / A 2 2 2 - 2) ∧
      24 / 5 / A 2 2 2 - 1 - t + b * d ≤ T ∧ T ≤ 1 ∧
      24 / 5 / A 2 2 2 ≤ 1 + t + (a * c + e) * (1 - t) ∧
      (∀ i, |x i| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧ (∀ i, |u i| ≤ 1) ∧ (∀ i, |v i| ≤ 1) ∧
      ∀ i j : Fin 3,
        let z := A 2 2 2 * !![-b, a, 1; M, -e, c; T, N, -d] i j
        |z - A 1 1 1 * x i * y j| ≤ A 1 1 1 ∧
          |z - A 1 1 1 * x i * y j - u i * v j| ≤ 1 := by
  obtain ⟨hp1, _, hp2, hq_cohen, hq_le, hp3, _, hp4_94, _⟩ := basic_pivots h hpos
  let p := A 1 1 1
  let q := A 2 2 2
  have hq_gt : (32 / 15 : ℝ) < q := by dsimp only [q]; linarith
  have h01 : A 0 0 0 = 1 := h.1
  have habs0 : |A 0 0 0| = 1 := by rw [h01, abs_one]
  have habs1 : |A 1 1 1| = p := abs_of_nonneg (hpos 1)
  have habs2 : |A 2 2 2| = q := abs_of_nonneg (hpos 2)
  have habs3 : |A 3 3 3| = A 3 3 3 := abs_of_nonneg (hpos 3)
  let idx : Fin 3 → Fin 5 := fun i ↦ ⟨i.val + 2, by omega⟩
  let x0 : Fin 3 → ℝ := fun i ↦ -(A 1 (idx i) 1 / p)
  let y0 : Fin 3 → ℝ := fun j ↦ A 1 1 (idx j) / p
  let u0 : Fin 3 → ℝ := fun i ↦ -(A 0 (idx i) 0)
  let v0 : Fin 3 → ℝ := fun j ↦ A 0 0 (idx j)
  have hidx2 (i : Fin 3) : (2 : Fin 5) ≤ idx i := by change 2 ≤ i.val + 2; omega
  have hidx1 (i : Fin 3) : (1 : Fin 5) ≤ idx i := by change 1 ≤ i.val + 2; omega
  have hidx0 (i : Fin 3) : (0 : Fin 5) ≤ idx i := by change 0 ≤ i.val + 2; omega
  have hx0 : ∀ i, |x0 i| ≤ 1 := fun i ↦ by
    dsimp only [x0]
    rw [abs_neg, abs_div, abs_of_pos hp1, div_le_one hp1]
    simpa [habs1] using (h.2.1 1).2 (idx i) 1 (hidx1 i) le_rfl
  have hy0 : ∀ j, |y0 j| ≤ 1 := fun j ↦ by
    dsimp only [y0]
    rw [abs_div, abs_of_pos hp1, div_le_one hp1]
    simpa [habs1] using (h.2.1 1).2 1 (idx j) le_rfl (hidx1 j)
  have hu0 : ∀ i, |u0 i| ≤ 1 := fun i ↦ by
    dsimp only [u0]
    rw [abs_neg]
    simpa [habs0] using (h.2.1 0).2 (idx i) 0 (hidx0 i) le_rfl
  have hv0 : ∀ j, |v0 j| ≤ 1 := fun j ↦ by
    dsimp only [v0]
    simpa [habs0] using (h.2.1 0).2 0 (idx j) le_rfl (hidx0 j)
  have hdecomp0 (i j : Fin 3) :
      |A 2 (idx i) (idx j) - p * x0 i * y0 j| ≤ p ∧
        |A 2 (idx i) (idx j) - p * x0 i * y0 j - u0 i * v0 j| ≤ 1 := by
    have h12 : A 2 (idx i) (idx j) - p * x0 i * y0 j = A 1 (idx i) (idx j) := by
      rw [h.2.2 1 2 (by decide) (idx i) (idx j) (hidx2 i) (hidx2 j)]
      dsimp only [x0, y0, p]
      field_simp [hp1.ne']
      ring
    have h01' : A 1 (idx i) (idx j) - u0 i * v0 j = A 0 (idx i) (idx j) := by
      rw [h.2.2 0 1 (by decide) (idx i) (idx j) (hidx1 i) (hidx1 j)]
      dsimp only [u0, v0]
      rw [h01]
      ring
    constructor
    · rw [h12]
      simpa [habs1] using (h.2.1 1).2 (idx i) (idx j) (hidx1 i) (hidx1 j)
    · rw [h12, h01']
      simpa [habs0] using (h.2.1 0).2 (idx i) (idx j) (hidx0 i) (hidx0 j)
  -- Normalized 3x3 stage-2 block C0 and 2x2 stage-3 Schur complement S0
  let C0 : Fin 3 → Fin 3 → ℝ := fun i j ↦ A 2 (idx i) (idx j) / q
  have hC0_00 : C0 0 0 = 1 := div_self hp2.ne'
  have hC0_le (i j : Fin 3) : |C0 i j| ≤ 1 := by
    dsimp only [C0]
    rw [abs_div, abs_of_pos hp2, div_le_one hp2]
    simpa [habs2] using (h.2.1 2).2 (idx i) (idx j) (hidx2 i) (hidx2 j)
  let L := A 3 3 3 / q
  have hL_pos : 0 < L := div_pos hp3 hp2
  let γ := A 4 4 4 / q
  have hγ_gt_s : (24 / 5 : ℝ) / q < γ := div_lt_div_of_pos_right hbig hp2
  have hγ_gt_2 : (2 : ℝ) < γ := by
    have : (2 : ℝ) < (24 / 5 : ℝ) / q := by rw [lt_div_iff₀ hp2]; linarith
    linarith
  let S0 : Fin 2 → Fin 2 → ℝ := fun i j ↦ C0 i.succ j.succ - C0 i.succ 0 * C0 0 j.succ
  have hS0_eq (i j : Fin 2) : q * S0 i j = A 3 (idx i.succ) (idx j.succ) := by
    have h3 : (3 : Fin 5) ≤ idx i.succ := by change 3 ≤ i.val + 1 + 2; omega
    have h3' : (3 : Fin 5) ≤ idx j.succ := by change 3 ≤ j.val + 1 + 2; omega
    rw [h.2.2 2 3 (by decide) (idx i.succ) (idx j.succ) h3 h3']
    dsimp only [S0, C0, idx, q]
    have hi0 : (⟨(0 : Fin 3).val + 2, by omega⟩ : Fin 5) = 2 := rfl
    rw [hi0]
    field_simp [hp2.ne']
  have hS0_le (i j : Fin 2) : |S0 i j| ≤ L := by
    have h3 : (3 : Fin 5) ≤ idx i.succ := by change 3 ≤ i.val + 1 + 2; omega
    have h3' : (3 : Fin 5) ≤ idx j.succ := by change 3 ≤ j.val + 1 + 2; omega
    have hbd := (h.2.1 3).2 (idx i.succ) (idx j.succ) h3 h3'
    rw [← hS0_eq i j, abs_mul, abs_of_pos hp2, habs3] at hbd
    exact (le_div_iff₀ hp2).2 (by linarith)
  have hS0_det : |S0 0 0 * S0 1 1 - S0 0 1 * S0 1 0| = L * γ := by
    have h34 : A 4 4 4 = A 3 4 4 - A 3 4 3 * A 3 3 4 / A 3 3 3 :=
      h.2.2 3 4 (by decide) 4 4 le_rfl le_rfl
    have heq : S0 0 0 * S0 1 1 - S0 0 1 * S0 1 0 = L * γ := by
      have hidx1 : idx 1 = 3 := rfl
      have hidx2 : idx 2 = 4 := rfl
      have h00 : S0 0 0 = A 3 3 3 / q := by
        have h1 := hS0_eq 0 0; rw [show (0 : Fin 2).succ = 1 from rfl, hidx1] at h1
        exact (eq_div_iff hp2.ne').2 (by linarith)
      have h01 : S0 0 1 = A 3 3 4 / q := by
        have h1 := hS0_eq 0 1; rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl, hidx1, hidx2] at h1
        exact (eq_div_iff hp2.ne').2 (by linarith)
      have h10 : S0 1 0 = A 3 4 3 / q := by
        have h1 := hS0_eq 1 0; rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl, hidx1, hidx2] at h1
        exact (eq_div_iff hp2.ne').2 (by linarith)
      have h11 : S0 1 1 = A 3 4 4 / q := by
        have h1 := hS0_eq 1 1; rw [show (1 : Fin 2).succ = 2 from rfl, hidx2] at h1
        exact (eq_div_iff hp2.ne').2 (by linarith)
      rw [h00, h01, h10, h11]
      dsimp only [L, γ]
      rw [h34]
      field_simp [hp2.ne', hp3.ne']
    rw [heq, abs_of_pos (mul_pos hL_pos (by linarith))]
  have hL_le_2 : L ≤ 2 := by
    have h00 : S0 0 0 = L := by
      have h1 := hS0_eq 0 0
      rw [show (0 : Fin 2).succ = 1 from rfl, show idx 1 = 3 from rfl] at h1
      exact (eq_div_iff hp2.ne').2 (by linarith)
    have hbd : |S0 0 0| ≤ 2 := by
      dsimp only [S0]
      rw [show (0 : Fin 2).succ = 1 from rfl]
      have h1 := hC0_le 1 1
      have h2 := hC0_le 1 0
      have h3 := hC0_le 0 1
      have hm : |C0 1 0 * C0 0 1| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h2 (abs_nonneg _) h3
      exact (abs_sub _ _).trans (by linarith)
    rwa [h00, abs_of_pos hL_pos] at hbd
  -- Sign flips making first row and col of C nonnegative
  let sr : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if 0 ≤ C0 i 0 then 1 else -1
  let sc : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else if 0 ≤ C0 0 j then 1 else -1
  have hsr_abs (i : Fin 3) : |sr i| = 1 := by
    dsimp only [sr]; split_ifs <;> norm_num
  have hsc_abs (j : Fin 3) : |sc j| = 1 := by
    dsimp only [sc]; split_ifs <;> norm_num
  have hsr_sq (i : Fin 3) : sr i * sr i = 1 := by
    dsimp only [sr]; split_ifs <;> norm_num
  have hsc_sq (j : Fin 3) : sc j * sc j = 1 := by
    dsimp only [sc]; split_ifs <;> norm_num
  have hsr0 : sr 0 = 1 := by simp [sr]
  have hsc0 : sc 0 = 1 := by simp [sc]
  let C1 : Fin 3 → Fin 3 → ℝ := fun i j ↦ sr i * sc j * C0 i j
  let x1 : Fin 3 → ℝ := fun i ↦ sr i * x0 i
  let y1 : Fin 3 → ℝ := fun j ↦ sc j * y0 j
  let u1 : Fin 3 → ℝ := fun i ↦ sr i * u0 i
  let v1 : Fin 3 → ℝ := fun j ↦ sc j * v0 j
  have hC1_00 : C1 0 0 = 1 := by simp [C1, hsr0, hsc0, hC0_00]
  have hC1_le (i j : Fin 3) : |C1 i j| ≤ 1 := by
    dsimp only [C1]
    rw [abs_mul, abs_mul, hsr_abs, hsc_abs, one_mul, one_mul]
    exact hC0_le i j
  have hC1_col0 (i : Fin 3) : 0 ≤ C1 i 0 := by
    dsimp only [C1, sr]
    rw [hsc0, mul_one]
    split_ifs with h0 hge
    · subst h0; rw [one_mul, hC0_00]; norm_num
    · rw [one_mul]; exact hge
    · linarith [not_le.mp hge]
  have hC1_row0 (j : Fin 3) : 0 ≤ C1 0 j := by
    dsimp only [C1, sc]
    rw [hsr0, one_mul]
    split_ifs with h0 hge
    · subst h0; rw [one_mul, hC0_00]; norm_num
    · rw [one_mul]; exact hge
    · linarith [not_le.mp hge]
  have hdecomp1 (i j : Fin 3) :
      |q * C1 i j - p * x1 i * y1 j| ≤ p ∧
        |q * C1 i j - p * x1 i * y1 j - u1 i * v1 j| ≤ 1 := by
    have hqC : q * C0 i j = A 2 (idx i) (idx j) := mul_div_cancel₀ _ hp2.ne'
    have he1 : q * C1 i j - p * x1 i * y1 j =
        (sr i * sc j) * (A 2 (idx i) (idx j) - p * x0 i * y0 j) := by
      dsimp only [C1, x1, y1]; rw [← hqC]; ring
    have he2 : q * C1 i j - p * x1 i * y1 j - u1 i * v1 j =
        (sr i * sc j) * (A 2 (idx i) (idx j) - p * x0 i * y0 j - u0 i * v0 j) := by
      dsimp only [C1, x1, y1, u1, v1]; rw [← hqC]; ring
    constructor
    · rw [he1, abs_mul, abs_mul, hsr_abs, hsc_abs, one_mul, one_mul]
      exact (hdecomp0 i j).1
    · rw [he2, abs_mul, abs_mul, hsr_abs, hsc_abs, one_mul, one_mul]
      exact (hdecomp0 i j).2
  let S1 : Fin 2 → Fin 2 → ℝ := fun i j ↦ C1 i.succ j.succ - C1 i.succ 0 * C1 0 j.succ
  have hS1_eq (i j : Fin 2) : S1 i j = sr i.succ * sc j.succ * S0 i j := by
    dsimp only [S1, S0, C1]; rw [hsr0, hsc0]; ring
  have hS1_le_L (i j : Fin 2) : |S1 i j| ≤ L := by
    rw [hS1_eq, abs_mul, abs_mul, hsr_abs, hsc_abs, one_mul, one_mul]
    exact hS0_le i j
  have hS1_le_1 (i j : Fin 2) : S1 i j ≤ 1 := by
    dsimp only [S1]
    have h1 := (abs_le.mp (hC1_le i.succ j.succ)).2
    have h2 := mul_nonneg (hC1_col0 i.succ) (hC1_row0 j.succ)
    linarith
  have hS1_det : |S1 0 0 * S1 1 1 - S1 0 1 * S1 1 0| = L * γ := by
    have heq : S1 0 0 * S1 1 1 - S1 0 1 * S1 1 0 =
        (sr 1 * sr 2 * sc 1 * sc 2) * (S0 0 0 * S0 1 1 - S0 0 1 * S0 1 0) := by
      rw [hS1_eq 0 0, hS1_eq 1 1, hS1_eq 0 1, hS1_eq 1 0,
        show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
      ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, hsr_abs, hsr_abs, hsc_abs, hsc_abs,
      one_mul, one_mul, one_mul, one_mul, hS0_det]
  have hL_gt_1 : 1 < L := by
    have hd : |S1 0 0 * S1 1 1 - S1 0 1 * S1 1 0| ≤ 2 * L ^ 2 := by
      have hm1 : |S1 0 0 * S1 1 1| ≤ L ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hS1_le_L 0 0) (hS1_le_L 1 1) (abs_nonneg _) hL_pos.le
      have hm2 : |S1 0 1 * S1 1 0| ≤ L ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hS1_le_L 0 1) (hS1_le_L 1 0) (abs_nonneg _) hL_pos.le
      exact (abs_sub _ _).trans (by linarith)
    rw [hS1_det] at hd
    nlinarith only [hd, hL_pos, hγ_gt_2]
  -- Find the unique positive entry among the four entries of S1
  have hS1_signs :
      (0 < S1 0 0 ∧ S1 0 1 < 0 ∧ S1 1 0 < 0 ∧ S1 1 1 < 0) ∨
      (0 < S1 0 1 ∧ S1 0 0 < 0 ∧ S1 1 0 < 0 ∧ S1 1 1 < 0) ∨
      (0 < S1 1 0 ∧ S1 0 0 < 0 ∧ S1 0 1 < 0 ∧ S1 1 1 < 0) ∨
      (0 < S1 1 1 ∧ S1 0 0 < 0 ∧ S1 0 1 < 0 ∧ S1 1 0 < 0) :=
    schur_signs hL_gt_1 hL_le_2 (hS1_le_L 0 0) (hS1_le_L 0 1) (hS1_le_L 1 0) (hS1_le_L 1 1)
      (hS1_le_1 0 0) (hS1_le_1 0 1) (hS1_le_1 1 0) (hS1_le_1 1 1)
      (by rw [hS1_det]; nlinarith only [hL_pos, hγ_gt_2])
  -- Permute rows {1,2} and cols {1,2} so the unique positive entry of S1 moves to (1,1)
  have hperm : ∃ pr pc : Fin 3 → Fin 3,
      pr 0 = 0 ∧ pc 0 = 0 ∧
      (let C2 : Fin 3 → Fin 3 → ℝ := fun i j ↦ C1 (pr i) (pc j)
       let S2 : Fin 2 → Fin 2 → ℝ := fun i j ↦ C2 i.succ j.succ - C2 i.succ 0 * C2 0 j.succ
       S2 0 0 < 0 ∧ S2 0 1 < 0 ∧ S2 1 0 < 0 ∧ 0 < S2 1 1 ∧
       (∀ i j, |S2 i j| ≤ L) ∧
       |S2 0 0 * S2 1 1 - S2 0 1 * S2 1 0| = L * γ) := by
    let sw : Fin 3 → Fin 3 := ![0, 2, 1]
    have hsw0 : sw 0 = 0 := rfl
    have hsw1 : sw (Fin.succ 0) = Fin.succ 1 := rfl
    have hsw2 : sw (Fin.succ 1) = Fin.succ 0 := rfl
    rcases hS1_signs with ⟨h00, h01, h10, h11⟩ | ⟨h01, h00, h10, h11⟩ |
      ⟨h10, h00, h01, h11⟩ | ⟨h11, h00, h01, h10⟩
    · refine ⟨sw, sw, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change C1 (sw (Fin.succ 0)) (sw (Fin.succ 0)) - C1 (sw (Fin.succ 0)) (sw 0) * C1 (sw 0) (sw (Fin.succ 0)) < 0
        rw [hsw0, hsw1]; exact h11
      · change C1 (sw (Fin.succ 0)) (sw (Fin.succ 1)) - C1 (sw (Fin.succ 0)) (sw 0) * C1 (sw 0) (sw (Fin.succ 1)) < 0
        rw [hsw0, hsw1, hsw2]; exact h10
      · change C1 (sw (Fin.succ 1)) (sw (Fin.succ 0)) - C1 (sw (Fin.succ 1)) (sw 0) * C1 (sw 0) (sw (Fin.succ 0)) < 0
        rw [hsw0, hsw1, hsw2]; exact h01
      · change 0 < C1 (sw (Fin.succ 1)) (sw (Fin.succ 1)) - C1 (sw (Fin.succ 1)) (sw 0) * C1 (sw 0) (sw (Fin.succ 1))
        rw [hsw0, hsw2]; exact h00
      · intro i j; fin_cases i <;> fin_cases j
        · exact hS1_le_L 1 1
        · exact hS1_le_L 1 0
        · exact hS1_le_L 0 1
        · exact hS1_le_L 0 0
      · dsimp only; rw [hsw0, hsw1, hsw2]
        convert hS1_det using 1; congr 1; dsimp only [S1]; ring
    · refine ⟨sw, id, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change C1 (sw (Fin.succ 0)) (Fin.succ 0) - C1 (sw (Fin.succ 0)) 0 * C1 (sw 0) (Fin.succ 0) < 0
        rw [hsw0, hsw1]; exact h10
      · change C1 (sw (Fin.succ 0)) (Fin.succ 1) - C1 (sw (Fin.succ 0)) 0 * C1 (sw 0) (Fin.succ 1) < 0
        rw [hsw0, hsw1]; exact h11
      · change C1 (sw (Fin.succ 1)) (Fin.succ 0) - C1 (sw (Fin.succ 1)) 0 * C1 (sw 0) (Fin.succ 0) < 0
        rw [hsw0, hsw2]; exact h00
      · change 0 < C1 (sw (Fin.succ 1)) (Fin.succ 1) - C1 (sw (Fin.succ 1)) 0 * C1 (sw 0) (Fin.succ 1)
        rw [hsw0, hsw2]; exact h01
      · intro i j; fin_cases i <;> fin_cases j
        · exact hS1_le_L 1 0
        · exact hS1_le_L 1 1
        · exact hS1_le_L 0 0
        · exact hS1_le_L 0 1
      · dsimp only [id]; rw [hsw0, hsw1, hsw2, ← abs_neg]
        convert hS1_det using 1; congr 1; dsimp only [S1]; ring
    · refine ⟨id, sw, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change C1 (Fin.succ 0) (sw (Fin.succ 0)) - C1 (Fin.succ 0) (sw 0) * C1 0 (sw (Fin.succ 0)) < 0
        rw [hsw0, hsw1]; exact h01
      · change C1 (Fin.succ 0) (sw (Fin.succ 1)) - C1 (Fin.succ 0) (sw 0) * C1 0 (sw (Fin.succ 1)) < 0
        rw [hsw0, hsw2]; exact h00
      · change C1 (Fin.succ 1) (sw (Fin.succ 0)) - C1 (Fin.succ 1) (sw 0) * C1 0 (sw (Fin.succ 0)) < 0
        rw [hsw0, hsw1]; exact h11
      · change 0 < C1 (Fin.succ 1) (sw (Fin.succ 1)) - C1 (Fin.succ 1) (sw 0) * C1 0 (sw (Fin.succ 1))
        rw [hsw0, hsw2]; exact h10
      · intro i j; fin_cases i <;> fin_cases j
        · exact hS1_le_L 0 1
        · exact hS1_le_L 0 0
        · exact hS1_le_L 1 1
        · exact hS1_le_L 1 0
      · dsimp only [id]; rw [hsw0, hsw1, hsw2, ← abs_neg]
        convert hS1_det using 1; congr 1; dsimp only [S1]; ring
    · refine ⟨id, id, rfl, rfl, h00, h01, h10, h11, hS1_le_L, hS1_det⟩
  obtain ⟨pr, pc, hpr0, hpc0, hS2_00, hS2_01, hS2_10, hS2_11, hS2_le, hS2_det⟩ := hperm
  let C2 : Fin 3 → Fin 3 → ℝ := fun i j ↦ C1 (pr i) (pc j)
  let S2 : Fin 2 → Fin 2 → ℝ := fun i j ↦ C2 i.succ j.succ - C2 i.succ 0 * C2 0 j.succ
  have hC2_00 : C2 0 0 = 1 := by simp [C2, hpr0, hpc0, hC1_00]
  have hC2_le (i j : Fin 3) : |C2 i j| ≤ 1 := hC1_le (pr i) (pc j)
  let a := C2 0 1
  let b := C2 0 2
  let c := C2 1 0
  let d := C2 2 0
  let e := -C2 1 1
  let M := -C2 1 2
  let N := -C2 2 1
  let T := C2 2 2
  have ha : 0 ≤ a := by dsimp only [a, C2]; rw [hpr0]; exact hC1_row0 (pc 1)
  have hb0 : 0 ≤ b := by dsimp only [b, C2]; rw [hpr0]; exact hC1_row0 (pc 2)
  have hc : 0 ≤ c := by dsimp only [c, C2]; rw [hpc0]; exact hC1_col0 (pr 1)
  have hd0 : 0 ≤ d := by dsimp only [d, C2]; rw [hpc0]; exact hC1_col0 (pr 2)
  have ha' : a ≤ 1 := (abs_le.mp (hC2_le 0 1)).2
  have hb' : b ≤ 1 := (abs_le.mp (hC2_le 0 2)).2
  have hc' : c ≤ 1 := (abs_le.mp (hC2_le 1 0)).2
  have hd' : d ≤ 1 := (abs_le.mp (hC2_le 2 0)).2
  have hM' : M ≤ 1 := by dsimp only [M]; linarith [(abs_le.mp (hC2_le 1 2)).1]
  have hN' : N ≤ 1 := by dsimp only [N]; linarith [(abs_le.mp (hC2_le 2 1)).1]
  have hT' : T ≤ 1 := (abs_le.mp (hC2_le 2 2)).2
  let P := -S2 0 0
  let m := -S2 0 1
  let n := -S2 1 0
  let l := S2 1 1
  have hP_pos : 0 < P := neg_pos.mpr hS2_00
  have hm_pos : 0 < m := neg_pos.mpr hS2_01
  have hn_pos : 0 < n := neg_pos.mpr hS2_10
  have hl_pos : 0 < l := hS2_11
  have hP_eq : P = a * c + e := by
    dsimp only [P, S2, a, c, e]; rw [show (0 : Fin 2).succ = 1 from rfl]; ring
  have hm_eq : m = M + b * c := by
    dsimp only [m, S2, M, b, c]
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]; ring
  have hn_eq : n = N + a * d := by
    dsimp only [n, S2, N, a, d]
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]; ring
  have hl_eq : l = T - b * d := by
    dsimp only [l, S2, T, b, d]; rw [show (1 : Fin 2).succ = 2 from rfl]; ring
  have hP_le : P ≤ L := by dsimp only [P]; linarith [(abs_le.mp (hS2_le 0 0)).1]
  have hm_le : m ≤ L := by dsimp only [m]; linarith [(abs_le.mp (hS2_le 0 1)).1]
  have hn_le : n ≤ L := by dsimp only [n]; linarith [(abs_le.mp (hS2_le 1 0)).1]
  have hγ_eq : P * l + m * n = L * γ := by
    have heq : S2 0 0 * S2 1 1 - S2 0 1 * S2 1 0 = -(P * l + m * n) := by
      dsimp only [P, m, n, l]; ring
    rw [heq, abs_neg, abs_of_pos (by nlinarith only [hP_pos, hl_pos, hm_pos, hn_pos])] at hS2_det
    exact hS2_det
  let t := min m n - 1
  have h1t_le_m : 1 + t ≤ m := by dsimp only [t]; linarith [min_le_left m n]
  have h1t_le_n : 1 + t ≤ n := by dsimp only [t]; linarith [min_le_right m n]
  have hmn_le : m * n ≤ L * (1 + t) := by
    by_cases hmn : m ≤ n
    · have ht_eq : 1 + t = m := by dsimp only [t]; rw [min_eq_left hmn]; ring
      rw [ht_eq]; nlinarith only [hn_le, hm_pos]
    · have ht_eq : 1 + t = n := by dsimp only [t]; rw [min_eq_right (le_of_not_ge hmn)]; ring
      rw [ht_eq]; nlinarith only [hm_le, hn_pos]
  have hγ_le_l : γ ≤ l + (1 + t) := by
    have h1 : L * γ ≤ L * (l + (1 + t)) := by nlinarith only [hγ_eq, hP_le, hl_pos, hmn_le]
    exact le_of_mul_le_mul_left h1 hL_pos
  have hbd : b * d ≤ t - (24 / 5 / q - 2) := by linarith only [hγ_le_l, hγ_gt_s, hl_eq, hT']
  have hT : 24 / 5 / q - 1 - t + b * d ≤ T := by linarith only [hγ_le_l, hγ_gt_s, hl_eq]
  have ht : 0 < t := by
    have hs : 0 < 24 / 5 / q - 2 := by rw [sub_pos, lt_div_iff₀ hp2]; linarith only [hq_le]
    have hbd0 : 0 ≤ b * d := mul_nonneg hb0 hd0
    linarith only [hbd, hs, hbd0]
  have hbc : t ≤ b * c := by linarith only [h1t_le_m, hm_eq, hM']
  have had : t ≤ a * d := by linarith only [h1t_le_n, hn_eq, hN']
  have hb : t ≤ b := by nlinarith only [hbc, hb0, hc']
  have hd : t ≤ d := by nlinarith only [had, hd0, ha']
  have ht' : t < 1 := by
    have hs : 0 < 24 / 5 / q - 2 := by rw [sub_pos, lt_div_iff₀ hp2]; linarith only [hq_le]
    have hbd_t2 : t ^ 2 ≤ b * d := by nlinarith only [hb, hd, ht]
    nlinarith only [hbd, hs, hbd_t2]
  have hM : 1 + t - b * c ≤ M := by linarith only [h1t_le_m, hm_eq]
  have hN : 1 + t - a * d ≤ N := by linarith only [h1t_le_n, hn_eq]
  have he : 24 / 5 / q ≤ 1 + t + (a * c + e) * (1 - t) := by
    have h1t_le_L : 1 + t ≤ L := by linarith only [h1t_le_m, hm_le]
    have hl_le : l ≤ (1 - t) * (1 + t) := by
      have hbd_t2 : t ^ 2 ≤ b * d := by nlinarith only [hb, hd, ht]
      nlinarith only [hl_eq, hT', hbd_t2]
    have hPl : P * l ≤ L * (P * (1 - t)) := by
      have h1 : P * l ≤ P * ((1 - t) * (1 + t)) := mul_le_mul_of_nonneg_left hl_le hP_pos.le
      have h2 : P * ((1 - t) * (1 + t)) = (1 + t) * (P * (1 - t)) := by ring
      have h3 : (1 + t) * (P * (1 - t)) ≤ L * (P * (1 - t)) :=
        mul_le_mul_of_nonneg_right h1t_le_L (mul_nonneg hP_pos.le (by linarith only [ht']))
      linarith only [h1, h2, h3]
    have hLγ : L * γ ≤ L * (1 + t + P * (1 - t)) := by nlinarith only [hγ_eq, hPl, hmn_le]
    have hγ_le : γ ≤ 1 + t + P * (1 - t) := le_of_mul_le_mul_left hLγ hL_pos
    rw [hP_eq] at hγ_le
    linarith only [hγ_le, hγ_gt_s]
  -- Final sign flip on index 2 and column reversal
  let fr : Fin 3 → ℝ := ![1, 1, -1]
  let rev : Fin 3 → Fin 3 := ![2, 1, 0]
  have hfr_abs (i : Fin 3) : |fr i| = 1 := by fin_cases i <;> norm_num [fr]
  let xf : Fin 3 → ℝ := fun i ↦ fr i * x1 (pr i)
  let yf : Fin 3 → ℝ := fun j ↦ fr (rev j) * y1 (pc (rev j))
  let uf : Fin 3 → ℝ := fun i ↦ fr i * u1 (pr i)
  let vf : Fin 3 → ℝ := fun j ↦ fr (rev j) * v1 (pc (rev j))
  have hxf (i : Fin 3) : |xf i| ≤ 1 := by
    dsimp only [xf, x1]; rw [abs_mul, abs_mul, hfr_abs, hsr_abs, one_mul, one_mul]; exact hx0 _
  have hyf (j : Fin 3) : |yf j| ≤ 1 := by
    dsimp only [yf, y1]; rw [abs_mul, abs_mul, hfr_abs, hsc_abs, one_mul, one_mul]; exact hy0 _
  have huf (i : Fin 3) : |uf i| ≤ 1 := by
    dsimp only [uf, u1]; rw [abs_mul, abs_mul, hfr_abs, hsr_abs, one_mul, one_mul]; exact hu0 _
  have hvf (j : Fin 3) : |vf j| ≤ 1 := by
    dsimp only [vf, v1]; rw [abs_mul, abs_mul, hfr_abs, hsc_abs, one_mul, one_mul]; exact hv0 _
  have hmat (i j : Fin 3) :
      !![-b, a, 1; M, -e, c; T, N, -d] i j = fr i * fr (rev j) * C2 i (rev j) := by
    fin_cases i <;> fin_cases j <;> simp [fr, rev, a, b, c, d, e, M, N, T, hC2_00]
  have hz (i j : Fin 3) :
      let z := q * !![-b, a, 1; M, -e, c; T, N, -d] i j
      |z - p * xf i * yf j| ≤ p ∧ |z - p * xf i * yf j - uf i * vf j| ≤ 1 := by
    dsimp only
    rw [hmat i j]
    have h1 : q * (fr i * fr (rev j) * C2 i (rev j)) - p * xf i * yf j =
        (fr i * fr (rev j)) * (q * C1 (pr i) (pc (rev j)) - p * x1 (pr i) * y1 (pc (rev j))) := by
      dsimp only [C2, xf, yf]; ring
    have h2 : q * (fr i * fr (rev j) * C2 i (rev j)) - p * xf i * yf j - uf i * vf j =
        (fr i * fr (rev j)) *
          (q * C1 (pr i) (pc (rev j)) - p * x1 (pr i) * y1 (pc (rev j)) -
            u1 (pr i) * v1 (pc (rev j))) := by
      dsimp only [C2, xf, yf, uf, vf]; ring
    constructor
    · rw [h1, abs_mul, abs_mul, hfr_abs, hfr_abs, one_mul, one_mul]
      exact (hdecomp1 (pr i) (pc (rev j))).1
    · rw [h2, abs_mul, abs_mul, hfr_abs, hfr_abs, one_mul, one_mul]
      exact (hdecomp1 (pr i) (pc (rev j))).2
  exact ⟨a, b, c, d, e, M, N, T, t, xf, yf, uf, vf,
    hp1, hq_gt, hq_le, hq_cohen, ha, ha', hc, hc', ht, ht', hb, hd, hbc, had,
    hM, hN, hbd, hT, hT', he, hxf, hyf, huf, hvf, hz⟩

end PivotExtract

namespace PivotPlane

section PivotTheory

set_option maxHeartbeats 1800000 in
private lemma pt_am (a b x y k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k^2 ≤ 4*a*b*x*y) :
    k ≤ a*x + b*y := by
  nlinarith only [hk, sq_nonneg (a*x-b*y), mul_nonneg ha hx, mul_nonneg hb hy]

set_option maxHeartbeats 1800000 in
private lemma pt_scalar (h q s t : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 345/1000)
    (hq : q = 9/4-h^2) (hw : q*s = 3/10+2*h^2)
    (hs : 0 < s) (ht : s < t) (ht' : t < 1) :
    let U := q-1
    let V := 1-q*s
    let F := 5/2+h+V
    U*(U+(q*(t^2/(t-s))-1)) > (1-q*t)*F ∧
    U^2+(q*(t+s/t)-1)^2 > (1-q*s/(1-t))*F := by
  intro U V F
  have hh : h^2 ≤ (345/1000:ℝ)^2 := by nlinarith
  have q0 : 213/100 < q := by linarith
  have u : 113/100 < U := by unfold U; linarith
  have w : 3/10 ≤ q*s := by nlinarith only [hw, sq_nonneg h]
  have f : 32/10 ≤ F := by unfold F V; nlinarith
  have f0 : 0 ≤ F := by linarith
  have vf : V*F ≤ 224/100+7/10*h-7*h^2 := by
    unfold F V
    rw [hw]
    nlinarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ h from h0),
      mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh), sq_nonneg h]
  have qpos : 0 < q := by linarith
  have tpos : 0 < t := by linarith
  constructor
  · have u0 : 17/16 ≤ U*(2*(q*s)+U-1) := by
      unfold U
      rw [hw,hq]
      nlinarith only [sq_nonneg h, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh)]
    have vf' : V*F ≤ 227/100 := by nlinarith only [vf, sq_nonneg (h-1/20)]
    let z := q*(t-s)
    have zp : 0 < z := mul_pos qpos (sub_pos.mpr ht)
    have hprod : (q*s)^2 = z * ((q*s)^2/z) := (mul_div_cancel₀ _ zp.ne').symm
    have low := pt_am (U+F) U z ((q*s)^2/z) (13/10)
      (by linarith) (by linarith) zp.le (by positivity) (by
        rw [mul_assoc (4*(U+F)*U), ← hprod]
        have hl : 433/100 * (113/100:ℝ) ≤ (U+F)*U :=
          mul_le_mul (by linarith) u.le (by norm_num) (by linarith)
        have hsq : (3/10:ℝ)^2 ≤ (q*s)^2 := by nlinarith only [w]
        linarith only [mul_le_mul hl hsq (by positivity) (by positivity)])
    have key : q*(t^2/(t-s)) = z+2*(q*s)+(q*s)^2/z := by
      dsimp [z]
      have hts : t-s ≠ 0 := by linarith
      field_simp
      ring
    have vz : 1-q*t = V-z := by unfold V z; ring
    rw [key, vz]
    linarith only [u0,vf',low]
  · have v2 : 25/16 - 5/2*h^2 ≤ U^2 := by
      unfold U
      rw [hq]
      nlinarith only [sq_nonneg (h^2)]
    have z1 : 396/100 ≤ 4/3*q+F*(q*s) := by
      have u1 : 32/10*(q*s) ≤ F*(q*s) := mul_le_mul_of_nonneg_right f (by positivity)
      linarith only [u1,hw,hq,sq_nonneg h]
    have z2 : 4/10 ≤ 4/3*(q*s) := by linarith
    have low := pt_am (4/3*q+F*(q*s)) (4/3*(q*s)) t (1/t) (251/100)
      (by linarith) (by linarith) tpos.le (by positivity) (by
        rw [mul_assoc (4*_*_), mul_one_div_cancel tpos.ne', mul_one]
        linarith only [mul_le_mul z1 z2 (by norm_num) (by linarith)])
    have e : (1-q*s/(1-t))*F ≤ (V-q*s*t)*F := by
      apply mul_le_mul_of_nonneg_right _ f0
      unfold V
      have tt : 0 < 1-t := by linarith
      have hdiv : q*s + q*s*t ≤ q*s/(1-t) := by
        rw [le_div_iff₀ tt]
        linarith only [mul_nonneg (mul_nonneg qpos.le hs.le) (sq_nonneg t)]
      linarith
    have m : (q*(t+s/t)-1)^2 ≥ 4/3*(q*(t+s/t)-1)-4/9 := by
      nlinarith only [sq_nonneg (q*(t+s/t)-1-2/3)]
    rw [show s/t = s*(1/t) by ring] at m ⊢
    linarith only [v2, vf, m, low, e, sq_nonneg (h-7/90)]

end PivotTheory


section PivotDual

set_option maxHeartbeats 1500000 in
private lemma pt_lp (D V K X Y A B r z : ℝ)
    (hx : V*Y ≤ D*X) (hy : K*X ≤ D*Y)
    (ha : A ≤ V*r+D*z) (hb : B ≤ D*r+K*z) :
    (D*X-V*Y)*B+(D*Y-K*X)*A ≤ (D^2-V*K)*(X*r+Y*z) := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hx)]

set_option maxHeartbeats 1500000 in
private lemma pt_weights {D V U X : ℝ}
    (hd : 5/2 ≤ D) (hv : 0 ≤ V) (hv' : V ≤ 7/10)
    (hu : 11/10 ≤ U) (hu' : U ≤ 5/4) (hx : 6/10 ≤ X) (hx' : X ≤ U) :
    V*X ≤ D*U ∧ V*U ≤ D*X ∧ D*U-V*X ≤ 7/10*(D^2-V^2) := by
  have up : 0 ≤ U := by linarith
  have dp : 0 ≤ D := by linarith
  have xp : 0 ≤ X := by linarith
  have a := mul_le_mul hv' hu' up (by norm_num)
  have b := mul_le_mul hd hx (by norm_num) dp
  refine ⟨?_, by linarith, ?_⟩
  · linarith only [a,b,mul_le_mul_of_nonneg_left hx' hv,mul_le_mul_of_nonneg_left hx' dp]
  · nlinarith only [mul_le_mul_of_nonneg_left hu' dp, mul_nonneg hv xp,
      mul_nonneg (sub_nonneg.mpr hd) dp,hd,mul_le_mul hv' hv' hv (by norm_num)]

set_option maxHeartbeats 1500000 in
private lemma pt_center (D V U E B a c r z q : ℝ)
    (hd : 5/2 ≤ D) (hv : 0 ≤ V) (hv' : V ≤ 7/10)
    (hu : 11/10 ≤ U) (hu' : U ≤ 5/4) (hx : 6/10 ≤ B) (hx' : B ≤ U)
    (hq : 0 < q) (huq : U = q-1) (hev : E ≤ V)
    (ap : 0 ≤ a) (cp : 0 ≤ c) (ha : a ≤ 1) (hc : c ≤ 1) (hac : 1/2 ≤ a*c)
    (hz : 0 ≤ z)
    (hcost : (q*a-1)*r+B*z ≤ E-q*(1-a*c))
    (h1 : B ≤ V*r+D*z) (h2 : q*c-1 ≤ D*r+V*z)
    (hscalar : E*(D+V) < U^2+B^2) : False := by
  obtain ⟨j,k,l⟩ := pt_weights hd hv hv' hu hu' hx hx'
  have dp : 0 < D-V := by linarith
  have det : 0 < D^2-V^2 := by nlinarith
  have hqa : 0 < q*a-1 := by
    have := mul_le_mul_of_nonneg_left (show 1/2 ≤ a from hac.trans (mul_le_of_le_one_right ap hc)) hq.le
    linarith
  have rb : r ≤ 7/10 := by
    apply le_of_mul_le_mul_left _ hqa
    linarith only [hcost,hev,hv',mul_nonneg (show 0 ≤ B by linarith) hz,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ap hc) hq.le,
      mul_le_mul_of_nonneg_left ha hq.le,huq,hu]
  have pay : 7/10*q*(1-a)+7/10*q*(1-c) ≤ q*(1-a*c) := by
    have h : 7/10*(1-a)+7/10*(1-c) ≤ 1-a*c := by
      have lb : 14/10 ≤ a+c := by nlinarith [sq_nonneg (a-c)]
      nlinarith only [sq_nonneg (a-c), mul_nonneg (sub_nonneg.mpr lb) (show 0 ≤ 2-a-c by linarith),
        ha,hc]
    linarith only [mul_le_mul_of_nonneg_left h hq.le]
  have lp := pt_lp D V V U B B (q*c-1) r z j k h1 h2
  have hcst : U*r+B*z + 7/10*q*(1-c) ≤ E := by
    rw [huq]
    linarith only [pay,hcost,mul_le_mul_of_nonneg_left rb (mul_nonneg hq.le (sub_nonneg.mpr ha))]
  have move := mul_le_mul_of_nonneg_right l (mul_nonneg hq.le (sub_nonneg.mpr hc))
  have cut : (D*U-V*B)*U+(D*B-V*U)*B ≤ (D^2-V^2)*E := by
    rw [huq] at lp hcst move ⊢
    linarith only [lp,move,mul_le_mul_of_nonneg_left hcst det.le]
  linarith only [cut,mul_lt_mul_of_pos_left hscalar dp,mul_nonneg hv (sq_nonneg (U-B))]

set_option maxHeartbeats 1500000 in
private lemma pt_outer (D V U S A H L : ℝ)
    (hd : 5/2 ≤ D) (hv : 0 ≤ V) (hv' : V ≤ 7/10)
    (hu : 11/10 ≤ U) (hau : A ≤ U) (hhu : H ≤ U)
    (hl : L ≤ A) (hloss : U-H ≤ 49/100*(A-L))
    (hscalar : S*(D+V) < U*(U+L))
    (h : D*(U^2+H*A)-V*U*(H+A) ≤ (D^2-V^2)*S) : False := by
  have up : 0 ≤ U := by linarith
  have dp : 0 ≤ D := by linarith
  have z : 0 ≤ U*(A-L)*(51/100*D-V) :=
    mul_nonneg (mul_nonneg up (sub_nonneg.mpr hl)) (by linarith)
  linarith only [h, mul_lt_mul_of_pos_left hscalar (show 0 < D-V by linarith),
    z, mul_le_mul_of_nonneg_left hloss (mul_nonneg dp up),
    mul_nonneg dp (mul_nonneg (sub_nonneg.mpr hhu) (sub_nonneg.mpr hau)),
    mul_nonneg (mul_nonneg hv up) (sub_nonneg.mpr hhu)]

set_option maxHeartbeats 1500000 in
private lemma pt_left (D V U S A H g r z : ℝ)
    (hd : 5/2 ≤ D) (hv : 0 ≤ V) (hv' : V ≤ 7/10)
    (hu : 11/10 ≤ U) (hu' : U ≤ 5/4) (hx : 6/10 ≤ H) (hx' : H ≤ U)
    (hs : S ≤ 1) (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hc : 0 ≤ S-g) (hcost : (U-g)*r+H*z ≤ S-g)
    (h1 : A ≤ V*r+D*z) (h2 : U ≤ D*r+V*z) :
    D*(U^2+H*A)-V*U*(H+A) ≤ (D^2-V^2)*S := by
  obtain ⟨j,k,_⟩ := pt_weights hd hv hv' hu hu' hx hx'
  have r1 : r ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < U-g by linarith)
    linarith only [hcost,hs,hu,mul_nonneg (show 0 ≤ H by linarith) hz]
  have cost : U*r+H*z ≤ S := by linarith only [hcost,mul_le_mul_of_nonneg_left r1 hg]
  have lp := pt_lp D V V U H A U r z j k h1 h2
  linarith only [lp,mul_le_mul_of_nonneg_left cost (show 0 ≤ D^2-V^2 by nlinarith)]

set_option maxHeartbeats 1500000 in
private lemma pt_right (D V U S A H g r z : ℝ)
    (hd : 5/2 ≤ D) (hv : 0 ≤ V) (hv' : V ≤ 7/10)
    (hu : 11/10 ≤ U) (hu' : U ≤ 5/4) (hx : 6/10 ≤ H) (hx' : H ≤ U)
    (ha : 0 ≤ A) (ha' : A ≤ U) (hg : 0 ≤ g)
    (hcost : U*r+A*z ≤ S-g)
    (h1 : H ≤ V*r+D*z) (h2 : U-g ≤ D*r+min V A*z) :
    D*(U^2+H*A)-V*U*(H+A) ≤ (D^2-V^2)*S := by
  let K := min V A
  have kv : K ≤ V := min_le_left _ _
  have ka : K ≤ A := min_le_right _ _
  have dp : 0 < D := by linarith
  have up : 0 ≤ U := by linarith
  have hk : V*K ≤ V^2 := by linarith only [mul_le_mul_of_nonneg_left kv hv]
  have dn : 0 < D^2-V*K := by nlinarith
  have j : V*A ≤ D*U := mul_le_mul (by linarith) ha' ha dp.le
  have k : K*U ≤ D*A := (mul_le_mul_of_nonneg_right ka up).trans
    (by linarith only [mul_le_mul_of_nonneg_left (show U ≤ D by linarith) ha])
  have p : D*U-V*A ≤ D^2-V*K := by
    nlinarith only [hk, mul_nonneg hv ha,mul_le_mul_of_nonneg_left hu' dp.le,
      mul_le_mul hv' hv' hv (by norm_num),hd,mul_nonneg (sub_nonneg.mpr hd) dp.le]
  have lp := pt_lp D V K U A H (U-g) r z j k h1 h2
  have cut : D*(U^2+H*A)-V*A*U-K*U*H ≤ (D^2-V*K)*S := by
    linarith only [lp,mul_le_mul_of_nonneg_left hcost dn.le,mul_le_mul_of_nonneg_right p hg]
  apply le_of_mul_le_mul_left _ dn
  have w := (pt_weights hd hv hv' hu hu' hx hx').2.1
  linarith only [mul_le_mul_of_nonneg_left cut (show 0 ≤ D^2-V^2 by nlinarith),
    mul_nonneg (sub_nonneg.mpr kv) (mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr w))]

end PivotDual


section PivotCone

set_option maxHeartbeats 1300000 in
private lemma pt_inter (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ∃ r z : ℝ, 0 ≤ r ∧ 0 ≤ z ∧ r+z=1 ∧ b=r*a+z*c := by
  by_cases e : c = a
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hn : 0 < c-a := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) (Ne.symm e))
  refine ⟨(c-b)/(c-a),(b-a)/(c-a),div_nonneg (by linarith) hn.le,
    div_nonneg (by linarith) hn.le,?_,?_⟩
  · rw [← add_div,div_eq_iff hn.ne']
    ring
  · field_simp
    ring

set_option maxHeartbeats 1300000 in
private lemma pt_mix (p : ℝ) (x y u v : Fin 3 → ℝ)
    (R : Fin 3 → Fin 3 → ℝ)
    (he : ∀ i j, R i j = p*x i*y j+u i*v j)
    (i j k : Fin 3) (hj : 0 < x i * x j) (hk : 0 < x i * x k)
    (hm : (u j/x j ≤ u i/x i ∧ u i/x i ≤ u k/x k) ∨
          (u k/x k ≤ u i/x i ∧ u i/x i ≤ u j/x j)) :
    ∃ r z : ℝ, 0 ≤ r ∧ 0 ≤ z ∧ ∀ l, R i l = R j l*r+R k l*z := by
  obtain ⟨a,b,ha,hb,hs,hbary⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
      u i/x i = a*(u j/x j)+b*(u k/x k) := by
    rcases hm with hm|hm
    · exact pt_inter _ _ _ hm.1 hm.2
    · obtain ⟨a,b,h1,h2,h3,h4⟩ := pt_inter _ _ _ hm.1 hm.2
      exact ⟨b,a,h2,h1,by linarith,by linarith⟩
  have xi := left_ne_zero_of_mul hj.ne'
  have xj := right_ne_zero_of_mul hj.ne'
  have xk := right_ne_zero_of_mul hk.ne'
  have ratio (s : Fin 3) (h : 0 < x i * x s) : 0 < x i/x s := by
    rw [div_eq_mul_inv]
    rcases mul_pos_iff.mp h with h | h
    · exact mul_pos h.1 (inv_pos.mpr h.2)
    · exact mul_pos_of_neg_of_neg h.1 (inv_lt_zero.mpr h.2)
  refine ⟨a*(x i/x j),b*(x i/x k),mul_nonneg ha (ratio j hj).le,
    mul_nonneg hb (ratio k hk).le,?_⟩
  have xx : x i = x j*(a*(x i/x j))+x k*(b*(x i/x k)) := by
    field_simp
    linarith only [congrArg (fun r : ℝ => r*x i*x j*x k) hs,hs,
      congrArg (fun r : ℝ => r*x i) hs]
  have uu : u i = u j*(a*(x i/x j))+u k*(b*(x i/x k)) := by
    field_simp at hbary ⊢
    linarith only [hbary]
  intro l
  rw [he,he,he]
  linarith only [congrArg (fun z : ℝ => p*z*y l) xx,congrArg (fun z : ℝ => z*v l) uu]

set_option maxHeartbeats 1300000 in
private lemma pt_link (a b c : ℝ) (ha : 0 < a*c) (hb : 0 < b*c) : 0 < a*b := by
  have hn := right_ne_zero_of_mul ha.ne'
  apply pos_of_mul_pos_left _ (sq_nonneg c)
  linarith only [mul_pos ha hb]

set_option maxHeartbeats 1300000 in
private lemma pt_cone (p : ℝ) (x y u v : Fin 3 → ℝ)
    (R : Fin 3 → Fin 3 → ℝ)
    (he : ∀ i j, R i j = p*x i*y j+u i*v j)
    (h02 : 0 < x 0*y 2) (h10 : 0 < x 1*y 0)
    (h20 : 0 < x 2*y 0) (h21 : 0 < x 2*y 1)
    (heither : 0 < x 0*y 1 ∨ 0 < x 1*y 2) :
    (∃ r z : ℝ, 0 ≤ r ∧ 0 ≤ z ∧ ∀ l, R 0 l = R 1 l*r+R 2 l*z) ∨
    (∃ r z : ℝ, 0 ≤ r ∧ 0 ≤ z ∧ ∀ l, R 1 l = R 0 l*r+R 2 l*z) ∨
    (∃ r z : ℝ, 0 ≤ r ∧ 0 ≤ z ∧ ∀ l, R 2 l = R 0 l*r+R 1 l*z) := by
  have h := pt_link _ _ _ h10 h20
  have h' : 0 < x 0*x 1 := by
    rcases heither with j|j
    · exact pt_link _ _ _ (pt_link _ _ _ j h21) h
    · exact pt_link _ _ _ h02 j
  have ht := pt_link _ _ _ h' (show 0 < x 2*x 1 by rwa [mul_comm])
  let a := u 0/x 0
  let b := u 1/x 1
  let c := u 2/x 2
  have cases : ((b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b)) ∨
      ((a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) ∨
      ((a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a)) := by
    rcases le_total a b with hab|hab <;> rcases le_total b c with hbc|hbc <;>
      rcases le_total a c with hac|hac <;> tauto
  rcases cases with m|m|m
  · exact Or.inl (pt_mix p x y u v R he 0 1 2 h' ht m)
  · exact Or.inr (Or.inl (pt_mix p x y u v R he 1 0 2 (by rwa [mul_comm]) h m))
  · exact Or.inr (Or.inr (pt_mix p x y u v R he 2 0 1 (by rwa [mul_comm]) (by rwa [mul_comm]) m))

end PivotCone


section PivotGeo

set_option maxHeartbeats 1300000 in
private lemma pt_loss (q s t m b T a : ℝ)
    (hq : 0 < q) (hw : 3/10 ≤ q*s) (hs : 0 < s) (ht : s < t)
    (hm : 1/2 ≤ m) (ha : m ≤ a) (hm' : t^2 ≤ m*b)
    (hb : b ≤ t-s) (hT : 1+s-t+b ≤ T) (hS : 0 ≤ 1-q*t) :
    (q-1)-(q*T-1) ≤ 49/100*((q*a-1)-(q*(t^2/(t-s))-1)) := by
  have mp : 0 < m := by linarith
  have tp : 0 < t := by linarith
  have ts : 0 < t-s := by linarith
  have bound : t^2 ≤ m*(t-s) := hm'.trans (mul_le_mul_of_nonneg_left hb mp.le)
  have he := (div_le_iff₀ ts).mpr bound
  have ht1 : t-s ≤ 7/10*t := by
    linarith only [mul_le_mul_of_nonneg_right hw tp.le,
      mul_nonneg hs.le hS]
  have ht2 : t-s ≤ 49/100*m := by
    apply le_of_mul_le_mul_right _ ts
    linarith only [bound,mul_le_mul ht1 ht1 ts.le (by linarith)]
  have heq : (t-s)*(t^2/(t-s)) = t^2 := mul_div_cancel₀ _ ts.ne'
  have hr : 1-T ≤ 49/100*(a-t^2/(t-s)) := by
    apply le_of_mul_le_mul_left _ mp
    linarith only [mul_le_mul_of_nonneg_left hT mp.le,hm',heq,
      mul_le_mul_of_nonneg_right ht2 (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_left ha mp.le]
  linarith only [mul_le_mul_of_nonneg_left hr hq.le]

set_option maxHeartbeats 1300000 in
private lemma pt_mins (q s t h : ℝ)
    (hq : 32/15 < q) (hq' : q = 9/4-h^2) (hw : q*s = 3/10+2*h^2)
    (hh : 0 ≤ h) (hh' : h ≤ 345/1000) (ht : 0 < t) (hs : 0 < s) :
    3/2+h < q*(t+s/t) ∧ 6/10 ≤ q*(t+s/t)-1 ∧
    (3/2+h)^2 < q^2*(4*s) := by
  have qp : 0 < q := by linarith
  have h2 : h^2 ≤ (345/1000:ℝ)^2 := by nlinarith only [hh,hh']
  have h3 : 27/10+15*h^2 ≤ 4*q*(q*s) := by
    rw [hw,hq']
    linarith only [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h2),sq_nonneg h]
  have h4 : 4*q*(q*s) ≤ (q*(t+s/t))^2 := by
    have e : t*(s/t) = s := mul_div_cancel₀ _ ht.ne'
    linarith only [sq_nonneg (q*(t-s/t)),congrArg (fun z : ℝ => q^2*z) e]
  have hp : 0 < q*(t+s/t) := by positivity
  have h5 : (3/2+h)^2 < 4*q*(q*s) := by linarith only [h3,sq_nonneg (h-3/28)]
  refine ⟨?_,?_,by linarith only [h5]⟩
  · nlinarith only [hp,hh,h5,h4]
  · nlinarith only [hp,h4,h3,sq_nonneg h]

set_option maxHeartbeats 1300000 in
private lemma pt_entry (q p D c x y u v : ℝ)
    (hp : 0 < p) (hpd : p+1 ≤ D)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : |q*c-p*x*y| ≤ p ∧ |q*c-p*x*y-u*v| ≤ 1) :
    (p < q*c → 0 < x*y) ∧ q*c-1 ≤ p*x*y+u*v ∧ p*x*y+u*v ≤ q*c+1 ∧ p*x*y+u*v ≤ D := by
  have a : |p*x*y| ≤ p := by
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_right (by positivity) hy).trans (mul_le_of_le_one_right hp.le hx)
  have b : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  obtain ⟨_,h1⟩ := abs_le.mp h.1
  obtain ⟨h2,h3⟩ := abs_le.mp h.2
  refine ⟨fun h0 => ?_,by linarith,by linarith,?_⟩
  · apply pos_of_mul_pos_right _ hp.le
    linarith
  · linarith [(abs_le.mp a).2,(abs_le.mp b).2]

end PivotGeo

section PivotCombine
set_option maxHeartbeats 3200000 in
private lemma pt_data (p q a b c d e M N T t s h : ℝ)
    (hq : 32/15 < q) (hq' : q ≤ 9/4)
    (hs : s = 24/5 / q - 2) (hh : h = Real.sqrt (9/4-q))
    (hpq : q ≤ 3*p - p^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 < t) (ht' : t < 1)
    (hb : t ≤ b) (hd : t ≤ d) (hbc : t ≤ b*c) (had : t ≤ a*d)
    (hM : 1+t-b*c ≤ M) (hN : 1+t-a*d ≤ N)
    (hbd : b*d ≤ t - s) (hT : 1+s-t+b*d ≤ T) (hT' : T ≤ 1)
    (he : 2+s ≤ 1+t+(a*c+e)*(1-t)) :
    let U := q-1
    let V := 1-q*s
    let D := 5/2+h
    let E := 1-q*s/(1-t)
    let L := q*(t^2/(t-s))-1
    let B := q*(t+s/t)-1
    0 < s ∧ s < t ∧ 3/10 ≤ q*s ∧ 0 ≤ V ∧ V ≤ 7/10 ∧ 5/2 ≤ D ∧ p+1 ≤ D ∧
    1/2 ≤ a*c ∧ t^2 ≤ a*c*(b*d) ∧ 0 ≤ L ∧ L ≤ q*(a*c)-1 ∧
    6/10 ≤ B ∧ B ≤ U ∧ B ≤ q*M-1 ∧ B ≤ q*N-1 ∧
    6/10 ≤ q*T-1 ∧ q*T-1 ≤ U ∧ E ≤ V ∧ 1-q*e ≤ E-q*(1-a*c) ∧
    p < q ∧ p < q*M ∧ p < q*N ∧ p < q*T ∧ (p < q*a ∨ p < q*c) ∧
    (1-q*t)*(D+V) < U*(U+L) ∧ E*(D+V) < U^2+B^2 := by
  intro U V D E L B
  have qp : 0 < q := by linarith only [hq]
  have h0 : 0 ≤ h := by rw [hh]; exact Real.sqrt_nonneg _
  have hsq : q = 9/4-h^2 := by rw [hh,Real.sq_sqrt (sub_nonneg.mpr hq')]; ring
  have h1 : h ≤ 345/1000 := by nlinarith only [hsq,hq]
  have pd : p ≤ 3/2+h := by nlinarith only [hpq,hsq,h0,sq_nonneg (p-3/2-h)]
  have w : q*s = 3/10+2*h^2 := by
    rw [hs,mul_sub,mul_div_cancel₀ _ qp.ne',hsq]
    ring
  have w0 : 3/10 ≤ q*s := by linarith only [w,sq_nonneg h]
  have w1 : q*s ≤ 1 := by linarith only [w,hsq,hq]
  have sp : 0 < s := pos_of_mul_pos_right (by linarith only [w0] : 0 < q*s) qp.le
  have s0 : 2/15 ≤ s := by
    apply le_of_mul_le_mul_left _ qp
    linarith only [w0,hq']
  have bp := ht.trans_le hb
  have dp := ht.trans_le hd
  have tt : t^2 ≤ b*d := by linarith only [mul_le_mul hb hd ht.le bp.le]
  have st : s < t := by linarith only [hbd,mul_pos bp dp]
  have ts := sub_pos.mpr st
  have ac := mul_nonneg ha hc
  have prod : t^2 ≤ a*c*(b*d) := by linarith only [mul_le_mul hbc had ht.le (ht.trans_le hbc).le]
  have ac1 : t^2/(t-s) ≤ a*c := (div_le_iff₀ ts).mpr
    (prod.trans (mul_le_mul_of_nonneg_left hbd ac))
  have ac2 : 4*s ≤ t^2/(t-s) := by
    rw [le_div_iff₀ ts]
    linarith only [sq_nonneg (t-2*s)]
  have ac3 : 1/2 ≤ a*c := by linarith only [ac1,ac2,s0]
  have a0 := mul_le_of_le_one_left hc ha'
  have c0 := mul_le_of_le_one_right ha hc'
  have m : t+s/t ≤ M := by
    have hm : b*c ≤ (t-s)/t := (mul_le_of_le_one_right bp.le hc').trans
      ((le_div_iff₀ ht).mpr ((mul_le_mul_of_nonneg_left hd bp.le).trans hbd))
    rw [sub_div,div_self ht.ne'] at hm
    linarith only [hM,hm]
  have n : t+s/t ≤ N := by
    have hn : a*d ≤ (t-s)/t := (mul_le_of_le_one_left dp.le ha').trans
      ((le_div_iff₀ ht).mpr (by linarith only [mul_le_mul_of_nonneg_right hb dp.le,hbd]))
    rw [sub_div,div_self ht.ne'] at hn
    linarith only [hN,hn]
  have t0 : t+s/t ≤ 1 := by
    have hst : s/t ≤ 1-t := (div_le_iff₀ ht).mpr (by linarith only [tt,hbd])
    linarith only [hst]
  have ee : s/(1-t) ≤ a*c+e-1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-t)]
    linarith only [he]
  have ev : E ≤ V := by
    unfold E V
    have hle : q*s ≤ q*s/(1-t) := by
      rw [le_div_iff₀ (by linarith : 0 < 1-t)]
      linarith only [mul_pos (mul_pos qp sp) ht]
    linarith only [hle]
  have ea : 1-q*e ≤ E-q*(1-a*c) := by
    unfold E
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left ee qp.le]
  obtain ⟨pq,blo,disc⟩ := pt_mins q s t h hq hsq w h0 h1 ht sp
  have orp : p < q*a ∨ p < q*c := by
    by_contra! hle
    have q1 := mul_nonneg qp.le ha
    have q2 := mul_nonneg qp.le hc
    have hp := q1.trans hle.1
    linarith only [disc,mul_le_mul hle.1 hle.2 q2 hp,
      mul_le_mul pd pd hp (hp.trans pd),
      mul_le_mul_of_nonneg_left (ac2.trans ac1) (sq_nonneg q)]
  have t1 : 3/4+s ≤ T := by linarith only [hT,tt,sq_nonneg (t-1/2)]
  have tq : 3/4*q+q*s ≤ q*T := by linarith only [mul_le_mul_of_nonneg_left t1 qp.le]
  have tscl := pt_scalar h q s t h0 h1 hsq w sp st ht'
  refine ⟨sp,st,w0,sub_nonneg.mpr w1,?_,?_,?_,ac3,prod,?_,?_,blo,?_,?_,?_,?_,?_,ev,ea,
    ?_,?_,?_,?_,orp,tscl.1,tscl.2⟩
  · unfold V; linarith only [w0]
  · unfold D; linarith only [h0]
  · unfold D; linarith only [pd]
  · unfold L; linarith only [w0,mul_le_mul_of_nonneg_left ac2 qp.le]
  · unfold L; linarith only [mul_le_mul_of_nonneg_left ac1 qp.le]
  · unfold B U; linarith only [mul_le_mul_of_nonneg_left t0 qp.le]
  · unfold B; linarith only [mul_le_mul_of_nonneg_left m qp.le]
  · unfold B; linarith only [mul_le_mul_of_nonneg_left n qp.le]
  · linarith only [hq,w0,tq]
  · unfold U; linarith only [mul_le_mul_of_nonneg_left hT' qp.le]
  · linarith only [hq,h1,pd]
  · exact (pd.trans_lt pq).trans_le (mul_le_mul_of_nonneg_left m qp.le)
  · exact (pd.trans_lt pq).trans_le (mul_le_mul_of_nonneg_left n qp.le)
  · linarith only [hq,h1,pd,tq,w0]

set_option maxHeartbeats 3200000 in
private lemma th_plane (p q a b c d e M N T t : ℝ)
    (hp : 0 < p) (hq : 32/15 < q) (hq' : q ≤ 9/4)
    (hpq : q ≤ 3*p - p^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 < t) (ht' : t < 1)
    (hb : t ≤ b) (hd : t ≤ d) (hbc : t ≤ b*c) (had : t ≤ a*d)
    (hM : 1+t-b*c ≤ M) (hN : 1+t-a*d ≤ N)
    (hbd : b*d ≤ t - (24/5 / q - 2))
    (hT : 24/5 / q - 1 - t + b*d ≤ T) (hT' : T ≤ 1)
    (he : 24/5 / q ≤ 1+t+(a*c+e)*(1-t))
    (x y u v : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hz : ∀ i j : Fin 3,
      let z := q * !![-b, a, 1; M, -e, c; T, N, -d] i j
      |z - p*x i*y j| ≤ p ∧ |z - p*x i*y j - u i*v j| ≤ 1) :
    False := by
  let s := 24/5 / q - 2
  let h := Real.sqrt (9/4-q)
  let U := q-1
  let V := 1-q*s
  let D := 5/2+h
  let E := 1-q*s/(1-t)
  let L := q*(t^2/(t-s))-1
  let B := q*(t+s/t)-1
  let S := 1-q*t
  let H := q*T-1
  let R (i j : Fin 3) := p*x i*y j+u i*v j
  have ht0 : 1+s-t+b*d ≤ T := by unfold s; linarith only [hT]
  obtain ⟨sp,st,w0,v0,v1,d0,pd,ac2,prod,l0,la,b0,b1,bM,bN,t0,t1,ev,ee,pq,pm,pn,pt,
    por,sc1,sc2⟩ := pt_data p q a b c d e M N T t s h hq hq' rfl rfl hpq ha ha' hc hc' ht ht'
      hb hd hbc had hM hN hbd ht0 hT' (by unfold s; linarith only [he])
  have qp : 0 < q := by linarith only [hq]
  have u0 : 11/10 ≤ U := by unfold U; linarith only [hq]
  have u1 : U ≤ 5/4 := by unfold U; linarith only [hq']
  have sv : S ≤ V := by unfold S V; linarith only [mul_le_mul_of_nonneg_left st.le qp.le]
  have a1 := mul_le_of_le_one_left hc ha'
  have c1 := mul_le_of_le_one_right ha hc'
  have a2 : L ≤ q*a-1 := by linarith only [la,mul_le_mul_of_nonneg_left c1 qp.le]
  have c2 : L ≤ q*c-1 := by linarith only [la,mul_le_mul_of_nonneg_left a1 qp.le]
  have a3 : q*a-1 ≤ U := by unfold U; linarith only [mul_le_mul_of_nonneg_left ha' qp.le]
  have c3 : q*c-1 ≤ U := by unfold U; linarith only [mul_le_mul_of_nonneg_left hc' qp.le]
  have entry (i j : Fin 3) :
      let C := !![-b, a, 1; M, -e, c; T, N, -d] i j
      (p < q*C → 0 < x i*y j) ∧ q*C-1 ≤ R i j ∧ R i j ≤ q*C+1 ∧ R i j ≤ D :=
    pt_entry q p D _ _ _ _ _ hp pd (hx i) (hy j) (hu i) (hv j) (hz i j)
  have e00 : (p < q*(-b) → 0 < x 0*y 0) ∧ q*(-b)-1 ≤ R 0 0 ∧ R 0 0 ≤ q*(-b)+1 ∧ R 0 0 ≤ D := entry 0 0
  have e01 : (p < q*a → 0 < x 0*y 1) ∧ q*a-1 ≤ R 0 1 ∧ R 0 1 ≤ q*a+1 ∧ R 0 1 ≤ D := entry 0 1
  have e02 : (p < q*1 → 0 < x 0*y 2) ∧ q*1-1 ≤ R 0 2 ∧ R 0 2 ≤ q*1+1 ∧ R 0 2 ≤ D := entry 0 2
  have e10 : (p < q*M → 0 < x 1*y 0) ∧ q*M-1 ≤ R 1 0 ∧ R 1 0 ≤ q*M+1 ∧ R 1 0 ≤ D := entry 1 0
  have e11 : (p < q*(-e) → 0 < x 1*y 1) ∧ q*(-e)-1 ≤ R 1 1 ∧ R 1 1 ≤ q*(-e)+1 ∧ R 1 1 ≤ D := entry 1 1
  have e12 : (p < q*c → 0 < x 1*y 2) ∧ q*c-1 ≤ R 1 2 ∧ R 1 2 ≤ q*c+1 ∧ R 1 2 ≤ D := entry 1 2
  have e20 : (p < q*T → 0 < x 2*y 0) ∧ q*T-1 ≤ R 2 0 ∧ R 2 0 ≤ q*T+1 ∧ R 2 0 ≤ D := entry 2 0
  have e21 : (p < q*N → 0 < x 2*y 1) ∧ q*N-1 ≤ R 2 1 ∧ R 2 1 ≤ q*N+1 ∧ R 2 1 ≤ D := entry 2 1
  have e22 : (p < q*(-d) → 0 < x 2*y 2) ∧ q*(-d)-1 ≤ R 2 2 ∧ R 2 2 ≤ q*(-d)+1 ∧ R 2 2 ≤ D := entry 2 2
  have z00 : R 0 0 ≤ S-q*(b-t) := by unfold S; linarith only [e00.2.2.1]
  have z11 : R 1 1 ≤ E-q*(1-a*c) := by linarith only [ee,e11.2.2.1]
  have z22 : R 2 2 ≤ S-q*(d-t) := by unfold S; linarith only [e22.2.2.1]
  have gb := mul_nonneg qp.le (sub_nonneg.mpr hb)
  have gd := mul_nonneg qp.le (sub_nonneg.mpr hd)
  have v00 : R 0 0 ≤ V := by linarith only [z00,gb,sv]
  have v11 : R 1 1 ≤ V := by
    linarith only [z11,ev,mul_nonneg qp.le (sub_nonneg.mpr (a1.trans hc'))]
  have v22 : R 2 2 ≤ V := by linarith only [z22,gd,sv]
  have z02 : U ≤ R 0 2 := by unfold U; linarith only [e02.2.1]
  have z10 : B ≤ R 1 0 := bM.trans e10.2.1
  have z21 : B ≤ R 2 1 := bN.trans e21.2.1
  have z20 : H ≤ R 2 0 := e20.2.1
  have z10' : U-q*(b-t) ≤ R 1 0 := by
    have hbc' := mul_le_of_le_one_right (ht.trans_le hb).le hc'
    unfold U
    linarith only [e10.2.1,mul_le_mul_of_nonneg_left (show 1+t-b ≤ M by linarith only [hbc',hM]) qp.le]
  have z21' : U-q*(d-t) ≤ R 2 1 := by
    have had' := mul_le_of_le_one_left (ht.trans_le hd).le ha'
    unfold U
    linarith only [e21.2.1,mul_le_mul_of_nonneg_left (show 1+t-d ≤ N by linarith only [had',hN]) qp.le]
  rcases pt_cone p x y u v R (fun _ _ => rfl) (e02.1 (by simpa using pq)) (e10.1 pm)
    (e20.1 pt) (e21.1 pn) (por.imp e01.1 e12.1) with m|m|m
  · obtain ⟨r,z,hr,hz',rel⟩ := m
    have nn : 0 ≤ S-q*(b-t) := by
      have j : 0 ≤ R 1 0 := by linarith only [z10,b0]
      have k : 0 ≤ R 2 0 := by linarith only [z20,t0]
      linarith only [rel 0,z00,mul_nonneg j hr,mul_nonneg k hz']
    have sn : 0 ≤ S := by linarith only [nn,gb]
    have loss := pt_loss q s t (a*c) (b*d) T a qp w0 sp st ac2 c1 prod hbd ht0 sn
    apply pt_outer D V U S (q*a-1) H L d0 v0 v1 u0 a3 t1 a2 loss sc1
    apply pt_left D V U S (q*a-1) H (q*(b-t)) r z d0 v0 v1 u0 u1 t0 t1
      (by linarith only [sv,v1]) gb hz' nn
    · linarith only [rel 0,z00,mul_le_mul_of_nonneg_right z10' hr,mul_le_mul_of_nonneg_right z20 hz']
    · linarith only [rel 1,e01.2.1,mul_le_mul_of_nonneg_right v11 hr,mul_le_mul_of_nonneg_right e21.2.2.2 hz']
    · linarith only [rel 2,z02,mul_le_mul_of_nonneg_right e12.2.2.2 hr,mul_le_mul_of_nonneg_right v22 hz']
  · obtain ⟨r,z,hr,hz',rel⟩ := m
    refine pt_center D V U E B a c r z q d0 v0 v1 u0 u1 b0 b1 qp rfl ev ha hc ha' hc' ac2 hz'
      ?_ ?_ ?_ sc2
    · linarith only [rel 1,z11,mul_le_mul_of_nonneg_right e01.2.1 hr,mul_le_mul_of_nonneg_right z21 hz']
    · linarith only [rel 0,z10,mul_le_mul_of_nonneg_right v00 hr,mul_le_mul_of_nonneg_right e20.2.2.2 hz']
    · linarith only [rel 2,e12.2.1,mul_le_mul_of_nonneg_right e02.2.2.2 hr,mul_le_mul_of_nonneg_right v22 hz']
  · obtain ⟨r,z,hr,hz',rel⟩ := m
    have sn : 0 ≤ S := by
      have j : 0 ≤ R 0 2 := by linarith only [z02,u0]
      have k := (l0.trans c2).trans e12.2.1
      linarith only [rel 2,z22,gd,mul_nonneg j hr,mul_nonneg k hz']
    have loss := pt_loss q s t (a*c) (b*d) T c qp w0 sp st ac2 a1 prod hbd ht0 sn
    have k11 : R 1 1 ≤ min V (q*c-1) := by
      refine le_min v11 ?_
      unfold U at u0
      linarith only [z11,ev,mul_le_mul_of_nonneg_left a1 qp.le,v1,u0]
    apply pt_outer D V U S (q*c-1) H L d0 v0 v1 u0 c3 t1 c2 loss sc1
    apply pt_right D V U S (q*c-1) H (q*(d-t)) r z d0 v0 v1 u0 u1 t0 t1 (l0.trans c2) c3 gd
    · linarith only [rel 2,z22,mul_le_mul_of_nonneg_right z02 hr,mul_le_mul_of_nonneg_right e12.2.1 hz']
    · linarith only [rel 0,z20,mul_le_mul_of_nonneg_right v00 hr,mul_le_mul_of_nonneg_right e10.2.2.2 hz']
    · linarith only [rel 1,z21',mul_le_mul_of_nonneg_right e01.2.2.2 hr,mul_le_mul_of_nonneg_right k11 hz']

end PivotCombine
end PivotPlane

namespace OMA.R_arxiv_2602_20390_R1_H4_R1

open OMA.S_arxiv_2602_20390

private theorem fifth_pivot_le_48 {A : Fin 5 → Stage} (h : CompletePivoting A)
    (hpos : ∀ k : Fin 5, 0 ≤ A k k k) : A 4 4 4 ≤ 24 / 5 := by
  by_contra! hbig
  obtain ⟨a, b, c, d, e, M, N, T, t, x, y, u, v,
    hp, hq, hq', hpq, ha, ha', hc, hc', ht, ht', hb, hd, hbc, had,
    hM, hN, hbd, hT, hT', he, hx, hy, hu, hv, hz⟩ :=
    PivotExtract.extract_plane_params h hpos hbig
  exact PivotPlane.th_plane (A 1 1 1) (A 2 2 2) a b c d e M N T t
    hp hq hq' hpq ha ha' hc hc' ht ht' hb hd hbc had hM hN hbd hT hT' he
    x y u v hx hy hu hv hz

/-- Non-super-doubling fifth pivot (at most twice the third pivot), covering the
Day-Peterson numerical candidate. -/
def H1 : Prop :=
  ∀ g ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial g = 0 →
    ∀ A : Fin 5 → Stage, CompletePivoting A →
      (∀ k : Fin 5, 0 ≤ A k k k) →
      g / 4 < A 1 1 1 → g / 2 < A 2 2 2 → A 2 2 2 ≤ 9 / 4 →
      g / 2 < A 3 3 3 → A 3 3 3 ≤ 4 →
      g < 3 * A 3 3 3 - (A 3 3 3) ^ 2 / A 2 2 2 →
      A 4 4 4 ≤ 2 * A 2 2 2 →
      A 4 4 4 ≤ g

/-- Super-doubling fifth pivot in the remaining band between twice the third pivot
and the proved global upper bound 24 / 5. -/
def H2 : Prop :=
  ∀ g ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial g = 0 →
    ∀ A : Fin 5 → Stage, CompletePivoting A →
      (∀ k : Fin 5, 0 ≤ A k k k) →
      g / 4 < A 1 1 1 → (4 / 9 : ℝ) * g < A 2 2 2 → A 2 2 2 ≤ 9 / 4 →
      g / 2 < A 3 3 3 → A 3 3 3 ≤ 4 →
      g < 3 * A 3 3 3 - (A 3 3 3) ^ 2 / A 2 2 2 →
      2 * A 2 2 2 < A 4 4 4 → A 4 4 4 ≤ 24 / 5 →
      A 4 4 4 ≤ g

theorem main : H1 → H2 → OMA.R_arxiv_2602_20390_R1.H4 := by
  intro h1 h2 g hg hpoly A hA hpos hp2_lo hp3_lo hquad
  by_cases hle : A 4 4 4 ≤ g
  · exact hle
  have hgt : g < A 4 4 4 := lt_of_not_ge hle
  obtain ⟨_, _, _, _, hp2_94, _, hp3_4, _, hp4_4p1⟩ := PivotExtract.basic_pivots hA hpos
  have hp1_lo : g / 4 < A 1 1 1 := by linarith
  by_cases hsub : A 4 4 4 ≤ 2 * A 2 2 2
  · have hp2_half : g / 2 < A 2 2 2 := by linarith
    exact h1 g hg hpoly A hA hpos hp1_lo hp2_half hp2_94 hp3_lo hp3_4 hquad hsub
  · have hsup : 2 * A 2 2 2 < A 4 4 4 := lt_of_not_ge hsub
    have hp4_48 : A 4 4 4 ≤ 24 / 5 := fifth_pivot_le_48 hA hpos
    exact h2 g hg hpoly A hA hpos hp1_lo hp2_lo hp2_94 hp3_lo hp3_4 hquad hsup hp4_48

end OMA.R_arxiv_2602_20390_R1_H4_R1
