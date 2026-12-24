import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2

-- Credit: @damred
-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- (Source line carried over from the longer proof this file replaces.)
open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma

-- A divisor of p*m either divides m or is p times a divisor of m.
private theorem sigma_step {p m : ℕ} (hp : p.Prime) :
    σ 1 (p * m) ≤ (p + 1) * σ 1 m := by
  let t := m.divisors.image (p * ·)
  have sub : (p * m).divisors ⊆ m.divisors ∪ t := by
    intro d hd
    obtain ⟨hd, hne⟩ := Nat.mem_divisors.mp hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hne
    by_cases h : p ∣ d
    · obtain ⟨e, rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm⟩, rfl⟩)
    · exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd, hm⟩)
  have he : ∑ d ∈ t, d = p * ∑ d ∈ m.divisors, d := by
    unfold t
    rw [sum_image, Finset.mul_sum]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [sigma_one_apply, sigma_one_apply]
  refine (sum_le_sum_of_subset sub).trans ?_
  have h := sum_union_inter (s₁ := m.divisors) (s₂ := t) (f := fun d => d)
  rw [he] at h
  rw [add_mul, one_mul]
  omega

-- When m is 13-rough and m < 13^(h+1), at most h prime factors
-- (with multiplicity) contribute, each by a factor at most 14/13.
private theorem rough (h m : ℕ) (pos : 0 < m) (size : m < 13 ^ (h+1))
    (large : ∀ p : ℕ, p.Prime → p ∣ m → 13 ≤ p) :
    σ 1 m * 13 ^ h ≤ m * 14 ^ h := by
  induction h generalizing m with
  | zero =>
    have : m = 1 := by
      by_contra hn
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
      have := (large p hp hd).trans (Nat.le_of_dvd pos hd)
      omega
    simp [this, sigma_one]
  | succ h ih =>
    by_cases h1 : m = 1
    · simp only [h1, sigma_one, one_mul]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have h13 := large p hp hd
    obtain ⟨r, rfl⟩ := hd
    have hr : r < 13 ^ (h+1) := by
      rw [pow_succ 13 (h+1), mul_comm _ 13] at size
      exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right r h13).trans_lt size)
    have ih' := ih r (Nat.pos_of_mul_pos_left pos) hr
      (fun q hq hqr => large q hq (dvd_mul_of_dvd_right hqr _))
    calc
      _ ≤ ((p+1) * 13) * (σ 1 r * 13 ^ h) := by
        rw [pow_succ]
        exact (Nat.mul_le_mul_right _ (sigma_step hp)).trans_eq (by ring)
      _ ≤ (p * 14) * (r * 14 ^ h) := Nat.mul_le_mul (by omega) ih'
      _ = _ := by ring

-- Geometric sum at a prime power, evaluated without constructing a finset.
private def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo p e + p ^ (e+1)

private theorem geo_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : σ 1 (p ^ e) = geo p e := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geo]
  | succ e ih => rw [sum_range_succ, ih, geo]

-- m is the part already factored and s its divisor sum. At a leaf,
-- either no residual factor fits, or h certifies a sufficient rough bound.
private def scan (L U C : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], m, s =>
    decide (m < L ∧ U ≤ m * 13) ||
      (List.range 6).any fun h =>
        decide (U ≤ m * 13 ^ (h+1) ∧ 100 * s * 14 ^ h ≤ C * m * 13 ^ h)
  | p :: ps, m, s =>
    (List.range 20).all fun e => decide (U ≤ m * p ^ e) ||
      scan L U C ps (m * p ^ e) (s * geo p e)

private theorem sound {L U C : ℕ} (hu : U ≤ 720720) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p) (m s r : ℕ) (mp : 0 < m) (rp : 0 < r)
    (lo : L ≤ m * r) (hi : m * r < U)
    (rem : ∀ p : ℕ, p.Prime → p ∣ r → p < 13 → p ∈ ps)
    (ok : scan L U C ps m s = true) :
    100 * (s * σ 1 r) ≤ C * (m * r) := by
  induction ps generalizing m s r with
  | nil =>
    have large (p : ℕ) (hp : p.Prime) (hd : p ∣ r) : 13 ≤ p :=
      le_of_not_gt fun h => List.not_mem_nil (rem p hp hd h)
    simp only [scan, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
    rcases ok with ⟨small, gap⟩ | ⟨h, _, sz, bound⟩
    · have h1 : r ≠ 1 := by intro he; simp [he] at lo; omega
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      exact False.elim (hi.not_ge (gap.trans (Nat.mul_le_mul_left m
        ((large p hp hd).trans (Nat.le_of_dvd rp hd)))))
    · have hr := Nat.lt_of_mul_lt_mul_left (hi.trans_le sz)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 13 ^ h by positivity)
      calc
        _ = 100 * s * (σ 1 r * 13 ^ h) := by ring
        _ ≤ 100 * s * (r * 14 ^ h) := Nat.mul_le_mul_left _ (rough h r rp hr large)
        _ = 100 * s * 14 ^ h * r := by ring
        _ ≤ C * m * 13 ^ h * r := Nat.mul_le_mul_right _ bound
        _ = _ := by ring
  | cons p ps ih =>
    have hp := pr p (List.mem_cons_self ..)
    obtain ⟨e, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd rp.ne' p hp.ne_one
    have tp : 0 < t := Nat.pos_of_mul_pos_left rp
    rw [← mul_assoc] at lo hi
    have lt : m * p ^ e < U := (Nat.le_mul_of_pos_right _ tp).trans_lt hi
    have e20 : e < 20 := by
      by_contra! h
      have := calc
        2 ^ 20 ≤ p ^ e := (Nat.pow_le_pow_left hp.two_le 20).trans (Nat.pow_le_pow_right hp.pos h)
        _ ≤ m * p ^ e := Nat.le_mul_of_pos_left _ mp
        _ < 720720 := lt.trans_le hu
      omega
    rw [scan, List.all_eq_true] at ok
    have go := ok e (List.mem_range.mpr e20)
    simp only [decide_eq_false lt.not_ge, Bool.false_or] at go
    have rem' (q : ℕ) (hq : q.Prime) (hd : q ∣ t) (hl : q < 13) : q ∈ ps := by
      rcases List.mem_cons.mp (rem q hq (dvd_mul_of_dvd_right hd _) hl) with eq | hm
      · exact False.elim (ht (eq ▸ hd))
      · exact hm
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd ht).symm,
      geo_eq hp, ← mul_assoc s, ← mul_assoc m]
    exact ih (fun q hq => pr q (List.mem_cons_of_mem _ hq)) _ _ t (Nat.mul_pos mp (pow_pos hp.pos _))
      tp lo hi rem' go

private theorem certified {L U C n : ℕ} (hu : U ≤ 720720)
    (ok : scan L U C [2,3,5,7,11] 1 1 = true)
    (pos : 0 < n) (lo : L ≤ n) (hi : n < U) :
    100 * σ 1 n ≤ C * n := by
  have pr : ∀ p ∈ [2,3,5,7,11], Nat.Prime p := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have rem (p : ℕ) (hp : p.Prime) (_ : p ∣ n) (hl : p < 13) :
      p ∈ [2,3,5,7,11] := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  simpa only [one_mul] using sound hu _ pr 1 1 n (by decide) pos
    (by simpa) (by simpa) rem ok

-- H_99 - log 100 is a lower bound for Euler's constant. Exponentiate
-- using (1 + x/256)^256 ≤ exp x, keeping the arithmetic rational.
private theorem gamma_lower : (1.77 : ℝ) < exp eulerMascheroniConstant := by
  have hh : (51773 : ℚ) / 10000 < harmonic 99 := by decide +kernel
  have hh' : (51773 : ℝ) / 10000 < harmonic 99 := by
    have t := (Rat.cast_lt (K := ℝ)).mpr hh
    push_cast at t
    exact t
  have he := eulerMascheroniSeq_lt_eulerMascheroniConstant 99
  unfold eulerMascheroniSeq at he
  rw [show ((99 : ℕ) : ℝ) + 1 = (2 * 5)^2 by norm_num,
    log_pow, log_mul (by norm_num) (by norm_num)] at he
  have hg : 0.572 < eulerMascheroniConstant := by
    norm_num at he
    linarith [log_two_lt_d9, log_five_lt_d9]
  have t := Real.add_one_le_exp (0.572 / 256)
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.572 / 256 + 1) t 256
  rw [← Real.exp_nat_mul, show ((256 : ℕ) : ℝ) * (0.572 / 256) = 0.572 by norm_num] at a
  exact lt_trans (lt_of_lt_of_le (by norm_num) a) (exp_lt_exp.mpr hg)

-- A lower estimate for log x obtained by applying log t ≤ t - 1 to t = y/x.
private theorem log_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y + 1 - y / x ≤ log x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  linarith

private theorem robin_band {L U C n : ℕ} (x y : ℝ)
    (hu : U ≤ 720720) (ok : scan L U C [2,3,5,7,11] 1 1 = true)
    (hL : 0 < L) (lo : L ≤ n) (hi : n < U)
    (hx : 0 < x) (hy : 0 < y) (hxL : x ≤ log L)
    (hC : (C : ℝ) < 177 * (log y + 1 - y / x)) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  have hn := hL.trans_le lo
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have s : 100 * (σ 1 n : ℝ) ≤ C * (n : ℝ) := by
    exact_mod_cast certified hu ok hn lo hi
  have lower : log y + 1 - y / x ≤ log (log n) := (log_lower hx hy).trans
    (log_le_log hx (hxL.trans (log_le_log (by exact_mod_cast hL) (by exact_mod_cast lo))))
  have h1 : (C : ℝ) < 177 * log (log n) := hC.trans_le
    (mul_le_mul_of_nonneg_left lower (by norm_num))
  have hl : 0 < log (log n) := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have h2 := mul_lt_mul_of_pos_right h1 hp
  have h3 := mul_lt_mul_of_pos_right gamma_lower (mul_pos hp hl)
  linarith only [s, h2, h3]

set_option maxHeartbeats 4000000 in
private theorem check7560 : scan 7560 10000 381 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check10000 : scan 10000 15000 390 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check15000 : scan 15000 25000 394 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check25000 : scan 25000 54000 406 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check54000 : scan 54000 108000 419 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check108000 : scan 108000 162000 426 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check162000 : scan 162000 324000 433 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem check324000 : scan 324000 720720 440 [2,3,5,7,11] 1 1 = true := by
  decide +kernel

-- Each band uses a rational upper bound C/100 for σ(n)/n and a lower
-- bound for log n from a nearby product of powers of 2, 3 and 5.
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2.H3 := by
  intro n lo hi
  by_cases h10000 : n < 10000
  · refine robin_band 8.92 9 (by decide) check7560 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^2 * 3 * 5^4)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (9 : ℝ) = 3^2 by norm_num, log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h15000 : n < 15000
  · refine robin_band 9.21 9 (by decide) check10000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^4 * 5^4)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (9 : ℝ) = 3^2 by norm_num, log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h25000 : n < 25000
  · refine robin_band 9.61 10 (by decide) check15000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^3 * 3 * 5^4)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h54000 : n < 54000
  · refine robin_band 10.12 10 (by decide) check25000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^3 * 5^5)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h108000 : n < 108000
  · refine robin_band 10.89 10 (by decide) check54000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^4 * 3^3 * 5^3)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h162000 : n < 162000
  · refine robin_band 11.58 12 (by decide) check108000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^5 * 3^3 * 5^3)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (12 : ℝ) = 2^2 * 3 by norm_num]
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  by_cases h324000 : n < 324000
  · refine robin_band 11.99 12 (by decide) check162000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^4 * 3^4 * 5^3)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (12 : ℝ) = 2^2 * 3 by norm_num]
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  · refine robin_band 12.68 12 (by decide) check324000 (by decide) (by omega) (by omega)
      (by norm_num) (by norm_num) ?_ ?_
    · refine le_trans (b := log (2^5 * 3^4 * 5^3)) ?_ (log_le_log (by norm_num) (by norm_num))
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
    · rw [show (12 : ℝ) = 2^2 * 3 by norm_num]
      repeat rw [log_mul (by norm_num) (by norm_num)]
      simp only [log_pow]
      push_cast
      linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
