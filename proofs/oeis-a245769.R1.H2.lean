import OMAReductions.R_oeis_a245769_R1

/-!
Ratio and root-ratio monotonicity for A245769 (step H2)

The four-term Zeilberger recurrence comes from a rational telescoping certificate. For `n ≥ 8`,
`a(n+1)/a(n)` is enclosed between explicit cubic rational functions of `n`; the polynomial
inequalities behind the enclosure are checked after the shift `n = y + 8` and `√2 = 1 + t`, where
every coefficient is positive. This gives strict ratio monotonicity, the ratio limit and strict
log-concavity, which transfers to the root ratios through a curvature argument for `n ≥ 5`.
-/

namespace OMA.A245769H2
open Finset Filter Topology OMA.S_oeis_a245769

noncomputable def U (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n + k).choose k : ℝ)

lemma shiftN (n k : ℕ) :
    (n.choose k : ℝ) * (n + 1) = ((n + 1).choose k : ℝ) * (n + 1 - (k : ℝ)) := by
  rcases le_or_gt k (n + 1) with h | h
  · rw [← Nat.cast_add_one, ← Nat.cast_sub h]
    exact_mod_cast Nat.choose_mul_succ_eq n k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma shiftK (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (n.choose k : ℝ) * (n - (k : ℝ)) := by
  rcases le_or_gt k n with h | h
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq n k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

lemma row_shift (n k : ℕ) :
    U n k = U (n + 1) k * ((n : ℝ) + 1 - k) / (n + k + 1) := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n + 1 + k = n + k + 1 by omega]
  have h := shiftN (n + k) k
  push_cast at h
  linear_combination (n.choose k : ℝ) * h + (((n + k + 1).choose k : ℕ) : ℝ) * shiftN n k

lemma col_shift (n k : ℕ) :
    U n (k + 1) = U n k * ((n : ℝ) - k) * (n + k + 1) / (k + 1) ^ 2 := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n + (k + 1) = n + k + 1 by omega]
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.add_one_mul_choose_eq (n + k) k)
  push_cast at h
  linear_combination ((k : ℝ) + 1) * (((n + k + 1).choose (k + 1) : ℕ) : ℝ) * shiftK n k -
    (n.choose k : ℝ) * ((n : ℝ) - k) * h

noncomputable def R (n k : ℝ) : ℝ :=
  -4 * (n + 2) * k ^ 2 / ((k + n + 1) * (k + n + 2) * (k + n + 3))

noncomputable def T (n k : ℕ) : ℝ := U n k / (2 * (k : ℝ) - 1)
noncomputable def G (n k : ℕ) : ℝ := U (n + 3) k * R n k

lemma certificate (n k : ℕ) :
    ((n : ℝ) + 3) * T (n + 3) k - (7 * (n : ℝ) + 13) * T (n + 2) k +
      (7 * (n : ℝ) + 15) * T (n + 1) k - ((n : ℝ) + 1) * T n k =
      G n (k + 1) - G n k := by
  have hk : (2 * (k : ℝ) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    norm_cast
    omega
  unfold T G
  rw [row_shift n k, row_shift (n + 1) k, row_shift (n + 2) k, col_shift (n + 3) k]
  unfold R
  push_cast
  field_simp [hk]
  ring

noncomputable def seq (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), T n k

lemma seq_eq (n : ℕ) : seq n = ((a n : ℚ) : ℝ) := by
  simp [seq, T, U, a]

noncomputable def loNum (x : ℝ) : ℝ :=
  (192 + 128 * √2) * x ^ 3 - (288 + 192 * √2) * x ^ 2 + (192 + 102 * √2) * x - (900 + 255 * √2)

noncomputable def hiNum (x : ℝ) : ℝ := loNum x + 400
def den (x : ℝ) : ℝ := 64 * x ^ 3

theorem certs (x : ℝ) (hx : 8 ≤ x) :
    0 < loNum x - den x ∧
    0 < (7 * x + 13) * hiNum x * loNum (x + 1) * den (x + 2) -
      (7 * x + 15) * hiNum x * den (x + 1) * den (x + 2) +
      (x + 1) * den x * den (x + 1) * den (x + 2) -
      (x + 3) * hiNum x * loNum (x + 1) * loNum (x + 2) ∧
    0 < (x + 3) * loNum x * hiNum (x + 1) * hiNum (x + 2) -
      (7 * x + 13) * loNum x * hiNum (x + 1) * den (x + 2) +
      (7 * x + 15) * loNum x * den (x + 1) * den (x + 2) -
      (x + 1) * den x * den (x + 1) * den (x + 2) ∧
    0 < loNum (x + 1) * den x - hiNum x * den (x + 1) ∧
    0 < loNum (x + 1) ^ 2 * den x * den (x + 2) - hiNum x * hiNum (x + 2) * den (x + 1) ^ 2 ∧
    0 < loNum x ∧ 0 < hiNum x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 8 := ⟨x - 8, by linarith, by ring⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ √2 = 1 + t :=
    ⟨√2 - 1, by linarith [Real.one_lt_sqrt_two], by ring⟩
  unfold hiNum loNum den
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp only [↓h2, ↓h3, e] <;> ring_nf <;>
    positivity

noncomputable def lo (x : ℝ) : ℝ := loNum x / den x
noncomputable def hi (x : ℝ) : ℝ := hiNum x / den x

noncomputable def advance (x z0 z1 : ℝ) : ℝ :=
  ((7 * x + 13) - ((7 * x + 15) - (x + 1) / z0) / z1) / (x + 3)

theorem den_pos {x : ℝ} (h : 0 < x) : 0 < den x := by unfold den; positivity

theorem one_lt_lo {x : ℝ} (hx : 8 ≤ x) : 1 < lo x :=
  (one_lt_div (den_pos (by linarith))).2 (by linarith only [(certs x hx).1])

theorem lo_pos {x : ℝ} (hx : 8 ≤ x) : 0 < lo x :=
  zero_lt_one.trans (one_lt_lo hx)

theorem hi_pos {x : ℝ} (hx : 8 ≤ x) : 0 < hi x :=
  div_pos (certs x hx).2.2.2.2.2.2 (den_pos (by linarith))

theorem envelope_step {x z0 z1 : ℝ} (hx : 8 ≤ x) :
    lo x ≤ z0 ∧ z0 ≤ hi x → lo (x + 1) ≤ z1 ∧ z1 ≤ hi (x + 1) →
    lo (x + 2) ≤ advance x z0 z1 ∧ advance x z0 z1 ≤ hi (x + 2) := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  have y : 8 ≤ x + 1 := by linarith
  have := den_pos (show 0 < x by linarith)
  have := den_pos (show 0 < x + 1 by linarith)
  have := den_pos (show 0 < x + 2 by linarith)
  obtain ⟨-, n0, m0, -, -, _, _⟩ := certs x hx
  obtain ⟨-, -, -, -, -, _, _⟩ := certs (x + 1) y
  have := lo_pos hx
  have p := lo_pos y
  have q0 := (one_lt_lo hx).trans_le h1
  have := p.trans_le h3
  have q2 := q0.trans_le h2
  have P (u : ℝ) (hu : 1 ≤ u) : 0 ≤ 7 * x + 15 - (x + 1) / u := by
    linarith [div_le_self (show 0 ≤ x + 1 by linarith) hu]
  constructor
  · calc lo (x + 2) ≤ advance x (hi x) (lo (x + 1)) := by
          unfold lo hi advance
          field_simp
          nlinarith only [n0]
      _ ≤ advance x z0 z1 := by
          unfold advance
          gcongr
          exact P _ q2.le
  · calc advance x z0 z1 ≤ advance x (lo x) (hi (x + 1)) := by
          unfold advance
          gcongr
          exact P _ q0.le
      _ ≤ hi (x + 2) := by
          unfold hi lo advance
          field_simp
          nlinarith only [m0]

theorem envelope_rise {x : ℝ} (hx : 8 ≤ x) : hi x < lo (x + 1) :=
  (div_lt_div_iff₀ (den_pos (by linarith)) (den_pos (by linarith))).2
    (by linarith only [(certs x hx).2.2.2.1])

theorem envelope_concave {x : ℝ} (hx : 8 ≤ x) :
    hi x * hi (x + 2) < lo (x + 1) ^ 2 := by
  unfold hi lo
  rw [div_pow, div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos (den_pos (by linarith)) (den_pos (by linarith)))
      (pow_pos (den_pos (by linarith)) _)]
  nlinarith only [(certs x hx).2.2.2.2.1]

theorem apos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < ((a n : ℚ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Rat.cast_pos, a, sum_range_succ', sum_range_succ']
  norm_num
  apply sub_pos.1
  ring_nf
  positivity

theorem rpos {n : ℕ} (hn : 1 ≤ n) : 0 < ratio n :=
  div_pos (apos (by omega)) (apos hn)

theorem ratio_step {n : ℕ} (hn : 1 ≤ n) :
    ratio (n + 2) = advance n (ratio n) (ratio (n + 1)) := by
  have := apos hn
  have := apos (n := n + 1) (by omega)
  have := apos (n := n + 2) (by omega)
  unfold ratio advance
  field_simp
  simp only [← seq_eq]
  have hz {m k : ℕ} (h : m < k) : T m k = 0 := by simp [T, U, Nat.choose_eq_zero_of_lt h]
  have e (m j : ℕ) (h : m + 1 ≤ j) : ∑ k ∈ range j, T m k = seq m :=
    (sum_subset (range_mono h) fun k _ hk => hz (by simpa using hk)).symm
  have eq := (sum_congr rfl fun k _ => certificate n k).trans (sum_range_sub (G n) (n + 4))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, e n (n + 4) (by omega),
    e (n + 1) (n + 4) (by omega), e (n + 2) (n + 4) (by omega), e (n + 3) (n + 4) (by omega),
    show G n (n + 4) = 0 by simp [G, U], show G n 0 = 0 by simp [G, R]] at eq
  linear_combination eq

theorem V : a 3 = 25 ∧ a 4 = 87 ∧ a 5 = 329 ∧ a 6 = 1359 ∧ a 7 = 6001 ∧ a 8 = 27759 ∧
    a 9 = 132689 ∧ a 10 = 649815 := by
  decide +kernel

theorem envelope_pair {n : ℕ} (hn : 8 ≤ n) :
    (lo n ≤ ratio n ∧ ratio n ≤ hi n) ∧
      (lo (n + 1) ≤ ratio (n + 1) ∧ ratio (n + 1) ≤ hi (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [lo, hi, loNum, hiNum, den, ratio, V] <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  | succ n hn ih =>
    exact ⟨by simpa using ih.2, by simpa [ratio_step (show 1 ≤ n by omega), add_assoc,
      one_add_one_eq_two] using envelope_step (by exact_mod_cast hn) ih.1 ih.2⟩

theorem ratio_increases (n : ℕ) (hn : 3 ≤ n) : ratio n < ratio (n + 1) := by
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [ratio, V]
  · exact ((envelope_pair h).1.2.trans_lt (envelope_rise (by exact_mod_cast h))).trans_le
      (envelope_pair h).2.1

theorem ratio_log_concave (n : ℕ) (hn : 5 ≤ n) :
    ratio n * ratio (n + 2) < ratio (n + 1) ^ 2 := by
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [ratio, V]
  · have big : (8 : ℝ) ≤ n := by exact_mod_cast h
    have h2 := (envelope_pair (n := n + 2) (by omega)).1.2
    push_cast at h2
    exact ((mul_le_mul (envelope_pair h).1.2 h2 (rpos (by omega)).le (hi_pos big).le).trans_lt
      (envelope_concave big)).trans_le (pow_le_pow_left₀ (lo_pos (by linarith)).le (envelope_pair h).2.1 2)

theorem bound_limit (c : ℝ) :
    Tendsto (fun n : ℕ => (loNum n + c) / den n) atTop (𝓝 (3 + 2 * √2)) := by
  refine (((show Continuous fun t : ℝ => (192 + 128 * √2 - (288 + 192 * √2) * t +
    (192 + 102 * √2) * t ^ 2 + (c - 900 - 255 * √2) * t ^ 3) / 64 by fun_prop).tendsto' 0 _
    (by ring)).comp tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp, loNum, den]
  field_simp
  ring

theorem ratio_limit : Tendsto ratio atTop (𝓝 (3 + 2 * √2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa [lo] using bound_limit 0)
    (by simpa [hi, hiNum] using bound_limit 400)
    ((eventually_ge_atTop 8).mono fun _ hn => (envelope_pair hn).1.1)
    ((eventually_ge_atTop 8).mono fun _ hn => (envelope_pair hn).1.2)

theorem root_mono (n : ℕ) (hn : 5 ≤ n) : rootRatio (n + 1) < rootRatio n := by
  let b (n : ℕ) := Real.log ((a n : ℚ) : ℝ)
  let x (n : ℕ) := Real.log (ratio n)
  have hb {n} (hn : 1 ≤ n) : b (n + 1) = b n + x n := by
    simp only [b, x, ratio, Real.log_div (apos (n := n + 1) (by omega)).ne' (apos hn).ne']
    ring
  have root {n} (hn : 1 ≤ n) : rootRatio n = Real.exp (b (n + 1) / (n + 1) - b n / n) := by
    simp only [rootRatio, b, Real.rpow_def_of_pos (apos (n := n + 1) (by omega)),
      Real.rpow_def_of_pos (apos hn), Real.exp_sub, mul_one_div]
  have hc : 0 < 2 * (n * x n - b n) + n * ((n : ℝ) + 1) * (x n - x (n + 1)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h := Real.log_lt_log (by positivity)
        (show (329 : ℝ) ^ 21 * 6001 ^ 15 < 1359 ^ 35 by norm_num)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at h
      have h5 := hb (n := 5) (by omega)
      have h6 := hb (n := 6) (by omega)
      norm_num [b, V] at h h5 h6 ⊢
      linarith
    | succ j hj ih =>
      have r0 := rpos (show 1 ≤ j by omega)
      have r2 := rpos (show 1 ≤ j + 2 by omega)
      have h := Real.log_lt_log (mul_pos r0 r2) (ratio_log_concave j hj)
      rw [Real.log_mul r0.ne' r2.ne', Real.log_pow] at h
      have hpos : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 * x (j + 1) - x j - x (j + 2)) :=
        mul_pos (by positivity) (by push_cast at h; linarith)
      push_cast
      rw [hb (n := j) (by omega)]
      linarith only [hpos, ih]
  rw [root (show 1 ≤ n + 1 by omega), root (show 1 ≤ n by omega), Real.exp_lt_exp,
    hb (show 1 ≤ n + 1 by omega), hb (show 1 ≤ n by omega)]
  push_cast
  field_simp
  linarith only [hc]

end OMA.A245769H2

theorem OMA.solution : OMA.R_oeis_a245769_R1.H2 :=
  ⟨OMA.A245769H2.ratio_increases, OMA.A245769H2.ratio_limit, OMA.A245769H2.root_mono,
    (Filter.eventually_ge_atTop 1).mono fun _ => OMA.A245769H2.apos⟩
