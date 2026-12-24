import OMAStatements.S_mo_420694

open Set Real

-- The five indices are the numerical witness documented in PR #158080.
private theorem reduced (n m : ℤ) :
    sin (n : ℝ)^2 = sin |(n : ℝ) - m * π| ^ 2 := by
  conv_lhs => rw [← sub_add_cancel (n : ℝ) (m * π), sin_add_int_mul_pi]
  rw [mul_pow, ← sq_abs ((-1 : ℝ)^m), abs_zpow, abs_neg, abs_one, one_zpow, one_pow, one_mul]
  rcases le_total 0 ((n : ℝ) - m * π) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, sin_neg, neg_sq]

private theorem bounds (x a b l u w : ℝ) (ha : 0 ≤ a) (al : a ≤ x) (bu : x ≤ b)
    (b1 : b ≤ 1) (w0 : 0 ≤ w) (h0 : 0 ≤ a - b^3/6)
    (hl : l ≤ (a-b^3/6)^2*w) (hu : (b-a^3/6+b^5/100)^2*w ≤ u) :
    sin x ^ 2 * w ∈ Icc l u := by
  have x0 := ha.trans al
  have h := sin_ge_sub_cube x0
  have h' := (abs_le.mp (sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg x0]; exact bu.trans b1))).2
  rw [abs_of_nonneg x0] at h'
  have lo : a-b^3/6 ≤ sin x := by linarith [pow_le_pow_left₀ x0 bu 3]
  have hi : sin x ≤ b-a^3/6+b^5/100 := by
    linarith [pow_le_pow_left₀ ha al 3, pow_le_pow_left₀ x0 bu 5]
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 lo 2) w0),
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0.trans lo) hi 2) w0).trans hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_420694.main := by
  intro h
  let k : ℤ := 823116029
  let j : Fin 5 → ℕ := ![2,3,12,56,1]
  let n (i : Fin 5) : ℤ := k + 1 - j i
  let w (i : Fin 5) := sin (n i : ℝ)^2 * 2^(j i)
  let L : Fin 5 → ℝ := ![1, 1.251, 1.27, 1.8, 1.98]
  let U : Fin 5 → ℝ := ![1.25, 1.26, 1.3, 1.9, 2]
  have pl := pi_gt_d20
  have pu := pi_lt_d20
  have W (i : Fin 5) : w i ∈ Icc (L i) (U i) := by
    fin_cases i
    · change sin ((823116028 : ℤ) : ℝ)^2 * (2:ℝ)^2 ∈ Icc 1 1.25
      rw [reduced _ 262005969]
      apply bounds _ 0.592924894045 0.592924894048 <;>
        norm_num <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · change sin ((823116027 : ℤ) : ℝ)^2 * (2:ℝ)^3 ∈ Icc 1.251 1.26
      rw [reduced _ 262005969]
      apply bounds _ 0.407075105952 0.407075105955 <;>
        norm_num <;> rw [abs_of_nonpos (by linarith)] <;> linarith
    · change sin ((823116018 : ℤ) : ℝ)^2 * (2:ℝ)^12 ∈ Icc 1.27 1.3
      rw [reduced _ 262005966]
      apply bounds _ 0.0177028548143 0.0177028548171 <;>
        norm_num <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · change sin ((823115974 : ℤ) : ℝ)^2 * (2:ℝ)^56 ∈ Icc 1.8 1.9
      rw [reduced _ 262005952]
      apply bounds _ 0.0000000050715 0.0000000050742 <;>
        norm_num <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · change sin ((823116029 : ℤ) : ℝ)^2 * (2:ℝ)^1 ∈ Icc 1.98 2
      rw [reduced _ 262005970]
      have neg : (823116029 : ℝ) - 262005970 * π ≤ 0 := by linarith
      push_cast
      rw [abs_of_nonpos neg, ← cos_pi_div_two_sub]
      let y : ℝ := π/2 - -(823116029 - 262005970 * π)
      rw [pow_one]
      change cos y ^ 2 * 2 ∈ Icc 1.98 2
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have hy' : y ≤ 0.023 := by dsimp [y]; linarith
      have hc : (0.999 : ℝ) ≤ cos y := by
        nlinarith [one_sub_sq_div_two_le_cos (x := y), pow_le_pow_left₀ hy hy' 2]
      exact ⟨by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.999) hc 2],
        by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ cos y) (cos_le_one y) 2]⟩
  let q : ℝ := 2 ^ (k+1)
  have qp : 0 < q := by dsimp [q]; positivity
  have eq (i : Fin 5) : sin (n i : ℝ)^2 / (2 : ℝ)^(n i) = w i / q := by
    dsimp only [n, w, q]
    rw [zpow_sub₀ two_ne_zero, zpow_natCast]
    field_simp
  have m : MapsTo (fun i => w i / q) univ
      (range (fun n : ℤ => sin (n : ℝ)^2 / (2:ℝ)^n) ∩ Icc (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)) := by
    intro i _
    have li : 1 ≤ L i := by fin_cases i <;> norm_num [L]
    have ui : U i ≤ 2 := by fin_cases i <;> norm_num [U]
    have e : 2 / q = 1 / (2:ℝ)^k := by
      dsimp only [q]
      rw [zpow_add_one₀ two_ne_zero]
      ring
    exact ⟨⟨n i, eq i⟩, div_le_div_of_nonneg_right (li.trans (W i).1) qp.le,
      e ▸ div_le_div_of_nonneg_right ((W i).2.trans ui) qp.le⟩
  have s : StrictMono (fun i => w i / q) := Fin.strictMono_iff_lt_succ.mpr fun i => by
    have gap : U i.castSucc < L i.succ := by
      fin_cases i
      · change (1.25:ℝ) < 1.251; norm_num
      · change (1.26:ℝ) < 1.27; norm_num
      · change (1.3:ℝ) < 1.8; norm_num
      · change (1.9:ℝ) < 1.98; norm_num
    exact (div_lt_div_iff_of_pos_right qp).mpr (((W i.castSucc).2.trans_lt gap).trans_le (W i.succ).1)
  exact (not_lt_of_ge (by simpa using encard_le_encard_of_injOn m s.injective.injOn)) (h k)
