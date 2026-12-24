import OMAReductions.R_oeis_a093811_R2
import Mathlib

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R1.H4.R2.H1.lean (via LTS Wiki)
--   Credit: @seionwon for the approximation of a divisor sum by one pair (first part, copied).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a093811.R1.H4.R2.lean (via LTS Wiki)
--   Credit: @IbnouT for the split of the envelope into approximation and pair bound (last step).
-- The pair bound 4/3 (second part) is the proof of oeis-a093811.R1.H4.R2.H2 by @Pampasgras.

namespace OMA.P_oeis_a093811_R1_H4_R2_H1

open Finset Filter OMA.S_oeis_a093811

private def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod

private noncomputable def fp (m : ℕ) : ℝ :=
  ((Nat.digits 10 m).map (fun d : ℕ => (9 - (d : ℝ)) / 9)).prod

private noncomputable def scoreFn (A b : ℕ) : ℝ :=
  ∑ q ∈ (A.gcd b).divisors,
    ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 * fp (b / q - 1)

/-! ### Part 1: Elementary bounds for digit products and nine-complement products -/

private lemma dp_zero : dp 0 = 1 := by
  simp [dp]

private lemma fp_zero : fp 0 = 1 := by
  simp [fp]

private lemma dp_pos_rec {m : ℕ} (hm : 0 < m) : dp m = (m % 10) * dp (m / 10) := by
  dsimp only [dp]
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hm, List.prod_cons]

private lemma dp_le_nine_mul_div (m : ℕ) : dp m ≤ 9 * dp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · rw [dp_pos_rec hm]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma dp_le_mul_pow (w m : ℕ) : dp m ≤ 9 ^ w * dp (m / 10 ^ w) := by
  induction w generalizing m with
  | zero => simp
  | succ w ih =>
    calc
      dp m ≤ 9 * dp (m / 10) := dp_le_nine_mul_div m
      _ ≤ 9 * (9 ^ w * dp ((m / 10) / 10 ^ w)) := Nat.mul_le_mul_left 9 (ih _)
      _ = 9 ^ (w + 1) * dp (m / 10 ^ (w + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ, pow_succ]; ring_nf

private lemma dp_le_pow_of_lt {L m : ℕ} (hm : m < 10 ^ L) : dp m ≤ 9 ^ L := by
  have h1 := dp_le_mul_pow L m
  rw [Nat.div_eq_of_lt hm, dp_zero, mul_one] at h1
  exact h1

private lemma mod_ten_pow_succ (m k : ℕ) :
    m % 10 ^ (k + 1) = m % 10 + 10 * ((m / 10) % 10 ^ k) := by
  have h1 : m = m % 10 + 10 * (m / 10) := (Nat.mod_add_div m 10).symm
  have h2 : m / 10 = (m / 10) % 10 ^ k + 10 ^ k * ((m / 10) / 10 ^ k) :=
    (Nat.mod_add_div (m / 10) (10 ^ k)).symm
  have hlt : m % 10 + 10 * ((m / 10) % 10 ^ k) < 10 ^ (k + 1) := by
    have hlt1 : m % 10 < 10 := Nat.mod_lt m (by decide)
    have hlt2 : (m / 10) % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
    rw [pow_succ']
    omega
  have heq : m = (m % 10 + 10 * ((m / 10) % 10 ^ k)) + 10 ^ (k + 1) * ((m / 10) / 10 ^ k) := by
    calc
      m = m % 10 + 10 * ((m / 10) % 10 ^ k + 10 ^ k * ((m / 10) / 10 ^ k)) := by
        conv_lhs => rw [h1, h2]
      _ = (m % 10 + 10 * ((m / 10) % 10 ^ k)) + 10 ^ (k + 1) * ((m / 10) / 10 ^ k) := by
        rw [pow_succ']; ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma dp_le_block_lt_nines_succ (k : ℕ) :
    ∀ m : ℕ, m % 10 ^ (k + 1) < 10 ^ (k + 1) - 1 →
      9 * dp m ≤ 8 * 9 ^ (k + 1) * dp (m / 10 ^ (k + 1)) := by
  induction k with
  | zero =>
    intro m hmod
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [dp_zero]
    · rw [dp_pos_rec hm]
      have hd : m % 10 ≤ 8 := by simp at hmod; omega
      have hmul : (m % 10) * dp (m / 10) ≤ 8 * dp (m / 10) := Nat.mul_le_mul_right _ hd
      have h9 := Nat.mul_le_mul_left 9 hmul
      calc
        9 * (m % 10 * dp (m / 10)) ≤ 9 * (8 * dp (m / 10)) := h9
        _ = 8 * 9 ^ 1 * dp (m / 10 ^ 1) := by simp [pow_one]; ring
  | succ k ih =>
    intro m hmod
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [dp_zero, Nat.zero_div, mul_one]
      have hpos : 1 ≤ 9 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have : 9 ^ (k + 2) = 9 * 9 ^ (k + 1) := by rw [pow_succ]; ring
      omega
    · rw [dp_pos_rec hm]
      by_cases h9d : m % 10 ≤ 8
      · have hsub := dp_le_mul_pow (k + 1) (m / 10)
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hsub
        have hstep : (m % 10) * dp (m / 10) ≤ 8 * (9 ^ (k + 1) * dp (m / 10 ^ (k + 2))) :=
          Nat.mul_le_mul h9d hsub
        have hmul := Nat.mul_le_mul_left 9 hstep
        calc
          9 * ((m % 10) * dp (m / 10)) ≤ 9 * (8 * (9 ^ (k + 1) * dp (m / 10 ^ (k + 2)))) := hmul
          _ = 8 * 9 ^ (k + 2) * dp (m / 10 ^ (k + 2)) := by rw [pow_succ]; ring
      · have hd9 : m % 10 = 9 := by have := Nat.mod_lt m (by decide : 0 < 10); omega
        have hmod' : (m / 10) % 10 ^ (k + 1) < 10 ^ (k + 1) - 1 := by
          rw [mod_ten_pow_succ, hd9] at hmod
          have hpow : 10 ^ (k + 2) = 10 * 10 ^ (k + 1) := by rw [pow_succ']
          have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        have hsub := ih (m / 10) hmod'
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hsub
        rw [hd9]
        calc
          9 * (9 * dp (m / 10)) = 9 * (9 * dp (m / 10)) := rfl
          _ ≤ 9 * (8 * 9 ^ (k + 1) * dp (m / 10 ^ (k + 2))) := Nat.mul_le_mul_left 9 hsub
          _ = 8 * 9 ^ (k + 2) * dp (m / 10 ^ (k + 2)) := by rw [pow_succ]; ring

private lemma dp_le_block_lt_nines {w : ℕ} (hw : 1 ≤ w) (m : ℕ)
    (hmod : m % 10 ^ w < 10 ^ w - 1) :
    9 * dp m ≤ 8 * 9 ^ w * dp (m / 10 ^ w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  exact dp_le_block_lt_nines_succ k m hmod

private lemma dp_blocks_bound {w : ℕ} (hw : 1 ≤ w) (t : ℕ) (m : ℕ)
    (hblocks : ∀ i < t, (m / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1) :
    9 ^ t * dp m ≤ 8 ^ t * 9 ^ (t * w) * dp (m / 10 ^ (t * w)) := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    have h0 : m % 10 ^ w < 10 ^ w - 1 := by
      have := hblocks 0 (Nat.succ_pos t)
      simpa using this
    have hfirst := dp_le_block_lt_nines hw m h0
    have hrest : ∀ i < t, ((m / 10 ^ w) / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w + i * w = (i + 1) * w by ring]
      exact hblocks (i + 1) (Nat.succ_lt_succ hi)
    have hih := ih (m / 10 ^ w) hrest
    rw [Nat.div_div_eq_div_mul, ← pow_add, show w + t * w = (t + 1) * w by ring] at hih
    calc
      9 ^ (t + 1) * dp m = 9 ^ t * (9 * dp m) := by rw [pow_succ]; ring
      _ ≤ 9 ^ t * (8 * 9 ^ w * dp (m / 10 ^ w)) := Nat.mul_le_mul_left _ hfirst
      _ = 8 * 9 ^ w * (9 ^ t * dp (m / 10 ^ w)) := by ring
      _ ≤ 8 * 9 ^ w * (8 ^ t * 9 ^ (t * w) * dp (m / 10 ^ ((t + 1) * w))) :=
        Nat.mul_le_mul_left _ hih
      _ = 8 ^ (t + 1) * 9 ^ ((t + 1) * w) * dp (m / 10 ^ ((t + 1) * w)) := by
        rw [pow_succ (8 : ℕ), show (t + 1) * w = w + t * w by ring, pow_add]; ring

private lemma dp_window_blocks_bound {d L r w t : ℕ} (hd : d < 10 ^ L) (hw : 1 ≤ w)
    (hfit : r + t * w ≤ L)
    (hblocks : ∀ i < t, (d / 10 ^ (r + i * w)) % 10 ^ w < 10 ^ w - 1) :
    ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ t * (9 : ℝ) ^ L := by
  have h1 : dp d ≤ 9 ^ r * dp (d / 10 ^ r) := dp_le_mul_pow r d
  have hblocks' : ∀ i < t, ((d / 10 ^ r) / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1 := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact hblocks i hi
  have h2 := dp_blocks_bound hw t (d / 10 ^ r) hblocks'
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
  have hlt : d / 10 ^ (r + t * w) < 10 ^ (L - (r + t * w)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ (r + t * w)), ← pow_add,
      Nat.sub_add_cancel hfit]
    exact hd
  have h3 : dp (d / 10 ^ (r + t * w)) ≤ 9 ^ (L - (r + t * w)) := dp_le_pow_of_lt hlt
  have hnat : 9 ^ t * dp d ≤ 8 ^ t * 9 ^ L := by
    calc
      9 ^ t * dp d ≤ 9 ^ t * (9 ^ r * dp (d / 10 ^ r)) := Nat.mul_le_mul_left _ h1
      _ = 9 ^ r * (9 ^ t * dp (d / 10 ^ r)) := by ring
      _ ≤ 9 ^ r * (8 ^ t * 9 ^ (t * w) * dp (d / 10 ^ (r + t * w))) := Nat.mul_le_mul_left _ h2
      _ ≤ 9 ^ r * (8 ^ t * 9 ^ (t * w) * 9 ^ (L - (r + t * w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 8 ^ t * (9 ^ r * 9 ^ (t * w) * 9 ^ (L - (r + t * w))) := by ring
      _ = 8 ^ t * 9 ^ L := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hfit]
  have hreal : (9 : ℝ) ^ t * (dp d : ℝ) ≤ (8 : ℝ) ^ t * (9 : ℝ) ^ L := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (9 : ℝ) ^ t := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

private lemma fp_nonneg (m : ℕ) : 0 ≤ fp m := by
  dsimp only [fp]
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdlt : d < 10 := Nat.digits_lt_base (by decide) hd
  have hdle : (d : ℝ) ≤ 9 := by exact_mod_cast (show d ≤ 9 by omega)
  linarith

private lemma scoreFn_nonneg (A b : ℕ) : 0 ≤ scoreFn A b := by
  dsimp only [scoreFn]
  apply Finset.sum_nonneg
  intro q _
  have hfp := fp_nonneg (b / q - 1)
  have hdiv : 0 ≤ ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 := by positivity
  exact mul_nonneg hdiv hfp

private lemma fp_step (c : ℕ) :
    fp c = ((9 - ((c % 10 : ℕ) : ℝ)) / 9) * fp (c / 10) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · norm_num [fp_zero]
  · dsimp only [fp]
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hc, List.map_cons, List.prod_cons]

private lemma dp_ten_mul_add_nine (a : ℕ) : dp (10 * a + 9) = 9 * dp a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · decide
  · dsimp only [dp]
    rw [Nat.add_comm, Nat.digits_add 10 (by decide) 9 a (by decide) (Or.inr ha.ne'), List.prod_cons]

private lemma dp_complement_pos (k : ℕ) :
    ∀ x c : ℕ, 0 < x → c < 10 ^ k →
      ((dp (x * 10 ^ k + (10 ^ k - 1 - c)) : ℕ) : ℝ) =
        ((dp x : ℕ) : ℝ) * (9 : ℝ) ^ k * fp c := by
  induction k with
  | zero =>
    intro x c _ hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [fp_zero]
  | succ k ih =>
    intro x c hx hc
    have hcq : c / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [pow_succ] using hc
    have hcr : c % 10 < 10 := Nat.mod_lt c (by decide)
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    let M : ℕ := x * 10 ^ k + (10 ^ k - 1 - c / 10)
    have hMpos : 0 < M := by
      have : 0 < x * 10 ^ k := Nat.mul_pos hx (by positivity)
      omega
    have hdecomp : x * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c) = 10 * M + (9 - c % 10) := by
      have hdivmod : c = 10 * (c / 10) + c % 10 := (Nat.div_add_mod c 10).symm
      dsimp only [M]
      rw [hpow, show x * (10 * 10 ^ k) = 10 * (x * 10 ^ k) by ring]
      omega
    have hdpM : dp (10 * M + (9 - c % 10)) = (9 - c % 10) * dp M := by
      dsimp only [dp]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) (9 - c % 10) M (by omega) (Or.inr hMpos.ne'),
        List.prod_cons]
    rw [hdecomp, hdpM, Nat.cast_mul, ih x (c / 10) hx hcq, fp_step c]
    have hcast : ((9 - c % 10 : ℕ) : ℝ) = 9 - ((c % 10 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : c % 10 ≤ 9)]
      norm_num
    rw [hcast, pow_succ]
    ring

private lemma dp_complement_exact {a c k : ℕ} (hc : c < 10 ^ k) :
    ((dp (a * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c)) : ℕ) : ℝ) =
      ((dp a : ℕ) : ℝ) * (9 : ℝ) ^ (k + 1) * fp c := by
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have hrew : a * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c) =
      (10 * a + 9) * 10 ^ k + (10 ^ k - 1 - c) := by
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
    rw [hpow, show (10 * a + 9) * 10 ^ k = a * (10 * 10 ^ k) + 9 * 10 ^ k by ring]
    omega
  rw [hrew, dp_complement_pos k (10 * a + 9) c (by omega) hc, dp_ten_mul_add_nine a, Nat.cast_mul]
  rw [pow_succ]
  push_cast
  ring

/-! ### Part 2: Large-cofactor tail bound (decade-band method) -/

private def dpMass (size : ℕ) : ℕ := ∑ v ∈ Finset.range size, dp v

private def cofBand (n decade : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => 10 ^ decade ≤ n / d ∧ n / d < 10 ^ (decade + 1)

private lemma dp_block_mass (head : ℕ) (hp : 0 < head) :
    (∑ digit ∈ Finset.range 10, dp (10 * head + digit)) = 45 * dp head := by
  calc
    (∑ digit ∈ Finset.range 10, dp (10 * head + digit))
        = ∑ digit ∈ Finset.range 10, digit * dp head := by
      apply Finset.sum_congr rfl
      intro digit hd
      dsimp only [dp]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) digit head (Finset.mem_range.mp hd)
        (Or.inr hp.ne'), List.prod_cons]
    _ = (∑ digit ∈ Finset.range 10, digit) * dp head := (Finset.sum_mul ..).symm
    _ = 45 * dp head := by norm_num [Finset.sum_range_succ]

private lemma dpMass_ten (size : ℕ) (hs : 0 < size) :
    dpMass (10 * size) = 45 * dpMass size + 1 := by
  induction size with
  | zero => omega
  | succ size ih =>
    cases size with
    | zero => decide
    | succ prev =>
      have hi := ih (Nat.succ_pos prev)
      dsimp only [dpMass] at hi ⊢
      rw [show 10 * (prev + 1 + 1) = 10 * (prev + 1) + 10 by ring, Finset.sum_range_add,
        dp_block_mass _ (Nat.succ_pos prev), hi, Finset.sum_range_succ (f := dp) (prev + 1)]
      ring

private lemma dpMass_power (width : ℕ) : 44 * dpMass (10 ^ width) + 1 = 45 ^ (width + 1) := by
  induction width with
  | zero => decide
  | succ width ih =>
    rw [pow_succ (10 : ℕ), Nat.mul_comm (10 ^ width) 10, dpMass_ten _ (by positivity),
      pow_succ (45 : ℕ)]
    omega

private lemma divisor_separation {n d1 d2 q1 q2 ceil step : ℕ}
    (h1 : d1 * q1 = n) (h2 : d2 * q2 = n) (hq1 : 0 < q1)
    (hlt : d1 < d2) (hc1 : q1 ≤ ceil) (hc2 : q2 ≤ ceil)
    (hstep : step * (ceil * ceil) ≤ n) : d1 + step ≤ d2 := by
  have hrev : q2 < q1 := by
    by_contra! hn
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hq1
    have hle := Nat.mul_le_mul_left d2 hn
    omega
  obtain ⟨gap, he⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [he] at h2 ⊢
  have hle := Nat.mul_le_mul_left d1 (show q2 + 1 ≤ q1 by omega)
  have hfg : d1 ≤ gap * q2 := by nlinarith only [hle, h1, h2]
  have hbound : n ≤ gap * (ceil * ceil) := calc
    n = d1 * q1 := h1.symm
    _ ≤ (gap * q2) * q1 := Nat.mul_le_mul_right _ hfg
    _ ≤ (gap * ceil) * ceil := Nat.mul_le_mul (Nat.mul_le_mul_left gap hc2) hc1
    _ = gap * (ceil * ceil) := by ring
  have hg : step ≤ gap := by
    by_contra! bad
    have hcp : 0 < ceil := by omega
    have := Nat.mul_lt_mul_of_pos_right bad (show 0 < ceil * ceil by positivity)
    omega
  omega

private lemma cofBand_prefix_mass {n decade tail width : ℕ}
    (hsize : n < 10 ^ (tail + width) * 10 ^ decade)
    (hsep : tail = 0 ∨ 10 ^ tail * (10 ^ (decade + 1) * 10 ^ (decade + 1)) ≤ n) :
    (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ tail * dpMass (10 ^ width) := by
  let pref := fun d : ℕ => d / 10 ^ tail
  have facts : ∀ {d}, d ∈ cofBand n decade →
      d * (n / d) = n ∧ 10 ^ decade ≤ n / d ∧ n / d < 10 ^ (decade + 1) := by
    intro d hd
    obtain ⟨hm, hl, hh⟩ := Finset.mem_filter.mp hd
    exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), hl, hh⟩
  have hrange : (cofBand n decade).image pref ⊆ Finset.range (10 ^ width) := by
    intro blk hb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨he, hlo, _⟩ := facts hd
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10 : ℕ) ^ tail)).mpr
    by_contra! hbad
    have hh := Nat.mul_le_mul hbad hlo
    rw [he] at hh
    rw [pow_add, Nat.mul_comm (10 ^ tail) (10 ^ width)] at hsize
    omega
  have strictly : ∀ {d1 d2}, d1 ∈ cofBand n decade → d2 ∈ cofBand n decade →
      d1 < d2 → pref d1 < pref d2 := by
    intro d1 d2 h1 h2 hlt
    rcases hsep with rfl | hspacing
    · simpa [pref] using hlt
    · obtain ⟨he1, hl1, hh1⟩ := facts h1
      obtain ⟨he2, _, hh2⟩ := facts h2
      have hpos : 0 < n / d1 := lt_of_lt_of_le (by positivity : 0 < (10 : ℕ) ^ decade) hl1
      have hg := divisor_separation he1 he2 hpos hlt hh1.le hh2.le hspacing
      have he := Nat.div_le_div_right (c := 10 ^ tail) hg
      rw [Nat.add_div_right _ (by positivity)] at he
      exact he
  have hinj : Set.InjOn pref (↑(cofBand n decade) : Set ℕ) := by
    intro d1 h1 d2 h2 he
    rcases lt_trichotomy d1 d2 with hlt | hsame | hgt
    · exact ((strictly h1 h2 hlt).ne he).elim
    · exact hsame
    · exact ((strictly h2 h1 hgt).ne he.symm).elim
  calc
    (∑ d ∈ cofBand n decade, dp d)
        ≤ ∑ d ∈ cofBand n decade, 9 ^ tail * dp (pref d) :=
      Finset.sum_le_sum fun d _ => dp_le_mul_pow tail d
    _ = 9 ^ tail * ∑ d ∈ cofBand n decade, dp (pref d) := (Finset.mul_sum ..).symm
    _ = 9 ^ tail * ∑ blk ∈ (cofBand n decade).image pref, dp blk := by rw [Finset.sum_image hinj]
    _ ≤ 9 ^ tail * dpMass (10 ^ width) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hrange)

private lemma cofBand_geometric {n width : ℕ} (hlo : 10 ^ (width - 1) ≤ n)
    (hhi : n < 10 ^ width) (decade : ℕ) :
    44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d) ≤ 5625 * 5 ^ decade * 9 ^ width := by
  have scale_mass : ∀ {tail w : ℕ},
      (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ tail * dpMass (10 ^ w) →
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ decade * 9 ^ tail * 45 ^ (w + 1) := by
    intro tail w hb
    have hm := dpMass_power w
    calc
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
          ≤ 44 * 9 ^ decade * (9 ^ tail * dpMass (10 ^ w)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ decade * 9 ^ tail * (44 * dpMass (10 ^ w)) := by ring
      _ ≤ 9 ^ decade * 9 ^ tail * 45 ^ (w + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hwide : 2 * decade + 3 ≤ width
  · obtain ⟨tail, ht⟩ := Nat.exists_eq_add_of_le hwide
    have size : n < 10 ^ (tail + (decade + 3)) * 10 ^ decade := by
      rw [← pow_add, show tail + (decade + 3) + decade = width by omega]; exact hhi
    have sep : 10 ^ tail * (10 ^ (decade + 1) * 10 ^ (decade + 1)) ≤ n := by
      rw [← pow_add, ← pow_add, show tail + (decade + 1 + (decade + 1)) = width - 1 by omega]
      exact hlo
    calc
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
          ≤ 9 ^ decade * 9 ^ tail * 45 ^ (decade + 3 + 1) :=
        scale_mass (cofBand_prefix_mass size (Or.inr sep))
      _ = 5625 * 5 ^ decade * 9 ^ width := by
        rw [show width = decade + decade + tail + 3 by omega, show (45 : ℕ) = 5 * 9 by decide]
        simp only [pow_add, mul_pow]; ring
  · by_cases hj : decade ≤ width
    · obtain ⟨extra, he⟩ := Nat.exists_eq_add_of_le hj
      have size : n < 10 ^ (0 + extra) * 10 ^ decade := by
        rw [← pow_add, show 0 + extra + decade = width by omega]; exact hhi
      have hpow : (5 : ℕ) ^ extra ≤ 5 ^ (decade + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
            ≤ 9 ^ decade * 9 ^ 0 * 45 ^ (extra + 1) :=
          scale_mass (cofBand_prefix_mass size (Or.inl rfl))
        _ = 45 * 5 ^ extra * 9 ^ width := by
          rw [he, show (45 : ℕ) = 5 * 9 by decide]; simp only [pow_add, mul_pow]; ring
        _ ≤ 45 * 5 ^ (decade + 3) * 9 ^ width := by gcongr
        _ = 5625 * 5 ^ decade * 9 ^ width := by rw [pow_add]; ring
    · have hemp : cofBand n decade = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hq := (Finset.mem_filter.mp hd).2.1
        have hbig : (10 : ℕ) ^ width ≤ 10 ^ decade := Nat.pow_le_pow_right (by decide) (by omega)
        have hsmall := Nat.div_le_self n d
        omega
      simp [hemp]

private lemma cofTail_bound {n width : ℕ} (hlo : 10 ^ (width - 1) ≤ n)
    (hhi : n < 10 ^ width) (cut : ℕ) :
    176 * 9 ^ cut * (∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d) ≤
      50625 * 5 ^ cut * 9 ^ width := by
  let tailW := fun k : ℕ => ∑ d ∈ n.divisors.filter (fun d => 10 ^ k ≤ n / d), dp d
  have tail_split : ∀ k, tailW k = (∑ d ∈ cofBand n k, dp d) + tailW (k + 1) := by
    intro k
    let rem := n.divisors.filter (fun d => 10 ^ k ≤ n / d)
    have hlt : rem.filter (fun d => n / d < 10 ^ (k + 1)) = cofBand n k := by
      ext d; simp [rem, cofBand, and_assoc]
    have hge : rem.filter (fun d => ¬ n / d < 10 ^ (k + 1)) =
        n.divisors.filter (fun d => 10 ^ (k + 1) ≤ n / d) := by
      have hg : (10 : ℕ) ^ k ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      ext d
      simp only [rem, Finset.mem_filter, not_lt]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, le_trans hg h.2⟩, h.2⟩
    dsimp only [tailW]
    change (∑ d ∈ rem, dp d) = _
    rw [← Finset.sum_filter_add_sum_filter_not rem (fun d => n / d < 10 ^ (k + 1)) dp, hlt, hge]
  have induct : ∀ depth start, width ≤ start + depth →
      176 * 9 ^ start * tailW start ≤ 50625 * 5 ^ start * 9 ^ width := by
    intro depth
    induction depth with
    | zero =>
      intro start hcov
      have hbig : (10 : ℕ) ^ width ≤ 10 ^ start := Nat.pow_le_pow_right (by decide) (by omega)
      have hemp : n.divisors.filter (fun d => 10 ^ start ≤ n / d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hlow := (Finset.mem_filter.mp hd).2
        have hup := Nat.div_le_self n d
        omega
      simp [tailW, hemp]
    | succ depth ih =>
      intro start hcov
      have hrest := ih (start + 1) (by omega)
      have hhead := cofBand_geometric hlo hhi start
      rw [pow_succ (9 : ℕ), pow_succ (5 : ℕ)] at hrest
      rw [tail_split start]
      nlinarith only [hhead, hrest]
  exact induct width cut (by omega)

private lemma nine_pow_logb_le_div {n : ℕ} (hn : 0 < n) :
    (9 : ℝ) ^ (Nat.log 10 n + 1) / (9 : ℝ) ^ Real.logb 10 n ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h10 : (10 : ℝ) ^ Nat.log 10 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 10 hn.ne'
  have hlog : (Nat.log 10 n : ℝ) ≤ Real.logb 10 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) h10
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at h
  have h9le : (9 : ℝ) ^ Nat.log 10 n ≤ (9 : ℝ) ^ Real.logb 10 (n : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9) hlog
  have hpos1 : (0 : ℝ) < (9 : ℝ) ^ Nat.log 10 n := by positivity
  have hpos2 : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ hpos2, pow_succ]
  nlinarith

private lemma normalized_tail_bound {n cut : ℕ} (hn : 0 < n) :
    ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) /
      (9 : ℝ) ^ Real.logb 10 n ≤ (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by
  let L := Nat.log 10 n + 1
  have hlo : 10 ^ (L - 1) ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  have hnat := cofTail_bound hlo hhi cut
  have hreal : (176 : ℝ) * (9 : ℝ) ^ cut *
      ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
      (50625 : ℝ) * (5 : ℝ) ^ cut * (9 : ℝ) ^ L := by
    exact_mod_cast hnat
  have hpos9c : (0 : ℝ) < 176 * (9 : ℝ) ^ cut := by positivity
  have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
      (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * (9 : ℝ) ^ L := by
    rw [div_pow]
    have : ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
        ((50625 : ℝ) * (5 : ℝ) ^ cut * (9 : ℝ) ^ L) / (176 * (9 : ℝ) ^ cut) := by
      rw [le_div_iff₀ hpos9c]; linarith
    convert this using 1
    ring
  have hratio := nine_pow_logb_le_div hn
  have hnn : 0 ≤ (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by positivity
  calc
    ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) /
        (9 : ℝ) ^ Real.logb 10 (n : ℝ)
        ≤ ((50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * (9 : ℝ) ^ L) /
            (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hposS.le
    _ = (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut *
          ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by ring
    _ ≤ (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * 9 :=
      mul_le_mul_of_nonneg_left hratio hnn
    _ = (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by ring

/-! ### Part 3: Carry-block lemmas and run-of-nines decomposition -/

private lemma nine_block_identity {d j k : ℕ}
    (hblock : (d / 10 ^ j) % 10 ^ k = 10 ^ k - 1) :
    d + (10 ^ j - d % 10 ^ j) = (d / 10 ^ (j + k) + 1) * 10 ^ (j + k) := by
  have h1 : d = (d / 10 ^ j) * 10 ^ j + d % 10 ^ j := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod d (10 ^ j)).symm
  have h2 : d / 10 ^ j = (d / 10 ^ j / 10 ^ k) * 10 ^ k + (d / 10 ^ j) % 10 ^ k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (d / 10 ^ j) (10 ^ k)).symm
  rw [Nat.div_div_eq_div_mul, ← pow_add, hblock] at h2
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hpow : 10 ^ (j + k) = 10 ^ k * 10 ^ j := by rw [pow_add, mul_comm]
  calc
    d + (10 ^ j - d % 10 ^ j)
        = (d / 10 ^ j) * 10 ^ j + d % 10 ^ j + (10 ^ j - d % 10 ^ j) := by rw [← h1]
    _ = (d / 10 ^ j + 1) * 10 ^ j := by rw [Nat.add_mul, one_mul]; omega
    _ = ((d / 10 ^ (j + k) + 1) * 10 ^ k) * 10 ^ j := by
      congr 1; rw [h2, Nat.add_mul, one_mul]; omega
    _ = (d / 10 ^ (j + k) + 1) * 10 ^ (j + k) := by rw [hpow]; ring

private lemma carry_block_nines {n q d H h j : ℕ} (hn : q * d = n)
    (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h) (_hH : 1 ≤ H)
    (hd : (d / 10 ^ j) % 10 ^ (H + h) = 10 ^ (H + h) - 1) :
    (n / 10 ^ (j + h)) % 10 ^ H = 10 ^ H - 1 := by
  have hid := nine_block_identity hd
  set u := d / 10 ^ (j + (H + h))
  set R := q * (10 ^ j - d % 10 ^ j)
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hR1 : 1 ≤ R := Nat.mul_pos hq1 (by omega)
  have hR2 : R < 10 ^ (j + h) := by
    have h1 : 10 ^ j - d % 10 ^ j ≤ 10 ^ j := by omega
    have h2 : R ≤ q * 10 ^ j := Nat.mul_le_mul_left q h1
    have h3 : q * 10 ^ j < 10 ^ h * 10 ^ j := Nat.mul_lt_mul_of_pos_right hq2 (by positivity)
    rw [pow_add, mul_comm (10 ^ j) (10 ^ h)]
    omega
  have hmul : n + R = q * (u + 1) * 10 ^ (j + (H + h)) := by
    have := congrArg (fun x => q * x) hid
    dsimp only [R, u]
    rw [Nat.mul_add, hn, ← mul_assoc] at this
    exact this
  set M := q * (u + 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hq1 (Nat.succ_pos u)
  have h10H : 1 ≤ 10 ^ H := Nat.one_le_pow _ _ (by decide)
  have hpow : 10 ^ (j + (H + h)) = 10 ^ H * 10 ^ (j + h) := by
    rw [← pow_add, show H + (j + h) = j + (H + h) by omega]
  have hdecomp : n = ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + (10 ^ (j + h) - R) := by
    have hMexp : M * 10 ^ (j + (H + h)) =
        ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + 10 ^ (j + h) := by
      rw [hpow]
      have h1 : (M - 1) * 10 ^ H + (10 ^ H - 1) + 1 = M * 10 ^ H := by
        have hM : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
        conv_rhs => rw [hM, Nat.add_mul, one_mul]
        omega
      calc
        M * (10 ^ H * 10 ^ (j + h)) = (M * 10 ^ H) * 10 ^ (j + h) := by ring
        _ = ((M - 1) * 10 ^ H + (10 ^ H - 1) + 1) * 10 ^ (j + h) := by rw [← h1]
        _ = ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + 10 ^ (j + h) := by ring
    omega
  have hdiv : n / 10 ^ (j + h) = (M - 1) * 10 ^ H + (10 ^ H - 1) := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_comm _ (10 ^ (j + h)), Nat.mul_add_div (by positivity : 0 < 10 ^ (j + h)),
      Nat.div_eq_of_lt (by omega : 10 ^ (j + h) - R < 10 ^ (j + h)), add_zero]
  rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 10 ^ H - 1 < 10 ^ H)]

private lemma non_dvd_block_lt_nines {n A b q d h r m' j : ℕ}
    (hn : q * d = n) (hAb : n + b = A * 10 ^ m')
    (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h) (hh : 1 ≤ h)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 10 ^ r) (hrj : r ≤ j) (hjm : j + h ≤ m')
    (hndvd : ¬ (q ∣ b)) :
    (d / 10 ^ j) % 10 ^ h < 10 ^ h - 1 := by
  by_contra hge
  have hlt10 : (d / 10 ^ j) % 10 ^ h < 10 ^ h := Nat.mod_lt _ (by positivity)
  have heq : (d / 10 ^ j) % 10 ^ h = 10 ^ h - 1 := by omega
  have hid := nine_block_identity heq
  set R := q * (10 ^ j - d % 10 ^ j)
  set K1 := q * (d / 10 ^ (j + h) + 1)
  set K2 := A * 10 ^ (m' - (j + h))
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hR1 : 1 ≤ R := Nat.mul_pos hq1 (by omega)
  have hR2 : R < 10 ^ (j + h) := by
    have h1 : 10 ^ j - d % 10 ^ j ≤ 10 ^ j := by omega
    have h2 : R ≤ q * 10 ^ j := Nat.mul_le_mul_left q h1
    have h3 : q * 10 ^ j < 10 ^ h * 10 ^ j := Nat.mul_lt_mul_of_pos_right hq2 (by positivity)
    rw [pow_add, mul_comm (10 ^ j) (10 ^ h)]
    omega
  have hb_lt : b < 10 ^ (j + h) := by
    have h1 : 10 ^ r ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) hrj
    have h2 : 10 ^ j < 10 ^ (j + h) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have heq1 : n + R = K1 * 10 ^ (j + h) := by
    have := congrArg (fun x => q * x) hid
    dsimp only [R, K1]
    rw [Nat.mul_add, hn, ← mul_assoc] at this
    exact this
  have heq2 : n + b = K2 * 10 ^ (j + h) := by
    dsimp only [K2]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
    exact hAb
  have hKeq : K1 = K2 := by
    rcases lt_trichotomy K1 K2 with hlt | he | hgt
    · have h1 : (K1 + 1) * 10 ^ (j + h) ≤ K2 * 10 ^ (j + h) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
      rw [Nat.add_mul, one_mul, ← heq1, ← heq2] at h1
      omega
    · exact he
    · have h1 : (K2 + 1) * 10 ^ (j + h) ≤ K1 * 10 ^ (j + h) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
      rw [Nat.add_mul, one_mul, ← heq1, ← heq2] at h1
      omega
  have hRb : R = b := by rw [hKeq] at heq1; omega
  exact hndvd ⟨10 ^ j - d % 10 ^ j, hRb.symm⟩

private lemma dvd_of_dvd_mul_ten_pow {q k h m' : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h)
    (hk : 0 < k) (hdvd : q ∣ (k * 10 ^ (4 * h)) * 10 ^ m') :
    q ∣ k * 10 ^ (4 * h) := by
  set A := k * 10 ^ (4 * h)
  have hA0 : A ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by omega
  have h10m : (10 ^ m' : ℕ) ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hq0 hA0]
  intro p
  have hle : q.factorization p ≤ (A * 10 ^ m').factorization p :=
    (Nat.factorization_le_iff_dvd hq0 (mul_ne_zero hA0 h10m)).mpr hdvd p
  rw [Nat.factorization_mul hA0 h10m, Finsupp.add_apply] at hle
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have h2q : 2 ^ q.factorization 2 ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q 2)
      have h10 : 10 ^ h ≤ 2 ^ (4 * h) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) h
      have hlt : 2 ^ q.factorization 2 < 2 ^ (4 * h) := lt_of_le_of_lt h2q (lt_of_lt_of_le hq2 h10)
      have hfq : q.factorization 2 < 4 * h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      have h2A : 2 ^ (4 * h) ∣ A := by
        dsimp only [A]
        have h210 : 2 ^ (4 * h) ∣ 10 ^ (4 * h) := pow_dvd_pow_of_dvd (by decide) _
        exact dvd_mul_of_dvd_right h210 k
      have h4h : 4 * h ≤ A.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hA0).mp h2A
      omega
    · by_cases hp5 : p = 5
      · subst hp5
        have h5q : 5 ^ q.factorization 5 ≤ q :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q 5)
        have h10 : 10 ^ h ≤ 5 ^ (4 * h) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by decide : 10 ≤ 5 ^ 4) h
        have hlt : 5 ^ q.factorization 5 < 5 ^ (4 * h) :=
          lt_of_le_of_lt h5q (lt_of_lt_of_le hq2 h10)
        have hfq : q.factorization 5 < 4 * h :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt
        have h5A : 5 ^ (4 * h) ∣ A := by
          dsimp only [A]
          have h510 : 5 ^ (4 * h) ∣ 10 ^ (4 * h) := pow_dvd_pow_of_dvd (by decide) _
          exact dvd_mul_of_dvd_right h510 k
        have h4h : 4 * h ≤ A.factorization 5 :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hA0).mp h5A
        omega
      · have hnd10 : ¬ (p ∣ 10) := by
          intro h10
          have h10eq : (10 : ℕ) = 2 * 5 := by decide
          rw [h10eq] at h10
          rcases hp.dvd_mul.mp h10 with h2 | h5
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
          · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5)
        have hz : (10 ^ m').factorization p = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hnd10, mul_zero]
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma card_small_cof_le (n h : ℕ) :
    (n.divisors.filter (fun d => n / d < 10 ^ h)).card ≤ 10 ^ h := by
  let S := n.divisors.filter (fun d => n / d < 10 ^ h)
  have hinj : Set.InjOn (fun d => n / d) (↑S : Set ℕ) := by
    intro d1 h1 d2 h2 heq
    dsimp only at heq
    have hm1 := (Finset.mem_filter.mp h1).1
    have hm2 := (Finset.mem_filter.mp h2).1
    have hmul1 : d1 * (n / d1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm1)
    have hmul2 : d2 * (n / d2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm2)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hm1).2
    have hqpos : 0 < n / d1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hm1))
        (Nat.pos_of_mem_divisors hm1)
    rw [heq] at hmul1 hqpos
    exact Nat.eq_of_mul_eq_mul_right hqpos (hmul1.trans hmul2.symm)
  have hsub : S.image (fun d => n / d) ⊆ Finset.range (10 ^ h) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
  calc
    S.card = (S.image (fun d => n / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (10 ^ h)).card := Finset.card_le_card hsub
    _ = 10 ^ h := Finset.card_range _

private lemma nine_rpow_logb_eq_rpow_logb {x : ℝ} (hx : 0 < x) :
    (9 : ℝ) ^ Real.logb 10 x = x ^ Real.logb 10 9 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), Real.rpow_def_of_pos hx,
    Real.logb, Real.logb]
  congr 1
  ring

private lemma scale_factor_bound {n A b m' dlen : ℕ} {ε : ℝ}
    (_hn : 0 < n) (hA : 0 < A) (he : 0 < ε)
    (hAb : n + b = A * 10 ^ m') (hbm : b * 10 ^ dlen ≤ 10 ^ m') (hdlen : 1 ≤ dlen)
    (hε : 1 ≤ (1 + ε) * (1 - 1 / (10 : ℝ) ^ dlen)) :
    (9 : ℝ) ^ m' / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤
      (1 + ε) / (A : ℝ) ^ Real.logb 10 9 := by
  set δ : ℝ := 1 - 1 / (10 : ℝ) ^ dlen
  have h10d : (10 : ℝ) ≤ (10 : ℝ) ^ dlen := by
    have : 10 ^ 1 ≤ 10 ^ dlen := Nat.pow_le_pow_right (by decide) hdlen
    exact_mod_cast this
  have hδpos : 0 < δ := by
    dsimp only [δ]
    have : 1 / (10 : ℝ) ^ dlen ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) h10d
    linarith
  have hδle : δ ≤ 1 := by
    dsimp only [δ]
    have : 0 ≤ 1 / (10 : ℝ) ^ dlen := by positivity
    linarith
  have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hbmR : (b : ℝ) * (10 : ℝ) ^ dlen ≤ (10 : ℝ) ^ m' := by exact_mod_cast hbm
  have hb_le : (b : ℝ) ≤ (A : ℝ) * (10 : ℝ) ^ m' / (10 : ℝ) ^ dlen := by
    have hpos : (0 : ℝ) < (10 : ℝ) ^ dlen := by positivity
    rw [le_div_iff₀ hpos]
    calc
      (b : ℝ) * (10 : ℝ) ^ dlen ≤ 1 * (10 : ℝ) ^ m' := by linarith
      _ ≤ (A : ℝ) * (10 : ℝ) ^ m' := by gcongr
  have hAbR : (n : ℝ) + (b : ℝ) = (A : ℝ) * (10 : ℝ) ^ m' := by exact_mod_cast hAb
  have hn_ge : (A : ℝ) * (10 : ℝ) ^ m' * δ ≤ (n : ℝ) := by
    dsimp only [δ]
    have : (A : ℝ) * (10 : ℝ) ^ m' * (1 - 1 / (10 : ℝ) ^ dlen) =
        (A : ℝ) * (10 : ℝ) ^ m' - (A : ℝ) * (10 : ℝ) ^ m' / (10 : ℝ) ^ dlen := by ring
    linarith
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have h10mpos : (0 : ℝ) < (10 : ℝ) ^ m' := by positivity
  have hlog_le : Real.logb 10 ((A : ℝ) * (10 : ℝ) ^ m' * δ) ≤ Real.logb 10 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_ge
  have hlog_split : Real.logb 10 ((A : ℝ) * (10 : ℝ) ^ m' * δ) =
      Real.logb 10 (A : ℝ) + (m' : ℝ) + Real.logb 10 δ := by
    rw [Real.logb_mul (by positivity) hδpos.ne',
      Real.logb_mul hApos.ne' h10mpos.ne',
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one]
  have h9ge : (9 : ℝ) ^ Real.logb 10 ((A : ℝ) * (10 : ℝ) ^ m' * δ) ≤
      (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9) hlog_le
  have h9split : (9 : ℝ) ^ Real.logb 10 ((A : ℝ) * (10 : ℝ) ^ m' * δ) =
      (A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ ^ Real.logb 10 9 := by
    rw [hlog_split, Real.rpow_add (by norm_num : (0 : ℝ) < 9),
      Real.rpow_add (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast,
      nine_rpow_logb_eq_rpow_logb hApos, nine_rpow_logb_eq_rpow_logb hδpos]
  have hα_le : Real.logb 10 9 ≤ 1 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hδpow : δ ≤ δ ^ Real.logb 10 9 := by
    calc
      δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ Real.logb 10 9 := Real.rpow_le_rpow_of_exponent_ge hδpos hδle hα_le
  have hdenom : (A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ ≤
      (9 : ℝ) ^ Real.logb 10 (n : ℝ) := by
    have hprod : (A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ ≤
        (A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ ^ Real.logb 10 9 := by
      gcongr
    linarith [h9split, h9ge]
  have hposN : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hposA : (0 : ℝ) < (A : ℝ) ^ Real.logb 10 9 := Real.rpow_pos_of_pos hApos _
  rw [div_le_div_iff₀ hposN hposA]
  have hmul : (9 : ℝ) ^ m' * (A : ℝ) ^ Real.logb 10 9 ≤
      (1 + ε) * ((A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ) := by
    have h1 := mul_le_mul_of_nonneg_left hε (show 0 ≤ (9 : ℝ) ^ m' * (A : ℝ) ^ Real.logb 10 9 by positivity)
    linarith
  have hmul2 : (1 + ε) * ((A : ℝ) ^ Real.logb 10 9 * (9 : ℝ) ^ m' * δ) ≤
      (1 + ε) * (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
    mul_le_mul_of_nonneg_left hdenom (by linarith)
  linarith

/-! ### Part 4: Assembly of Case 1 (no run of H nines) and Case 2 (run of H nines) -/

private lemma case_no_nines {n h H T : ℕ} {ε : ℝ}
    (hn : 0 < n) (hh : 1 ≤ h) (hH : 1 ≤ H) (he : 0 < ε)
    (htail : (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ h ≤ ε / 3)
    (hsmall : (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T ≤ ε / 3)
    (hL : T * (H + h) ≤ Nat.log 10 n + 1)
    (hno : ∀ j : ℕ, (n / 10 ^ j) % 10 ^ H ≠ 10 ^ H - 1) :
    ∃ A b : ℕ, 0 < A ∧ 0 < b ∧
      (digitProductSum n : ℝ) / (9 : ℝ) ^ Real.logb 10 n ≤ (1 + ε) * scoreFn A b + ε := by
  refine ⟨1, 1, by decide, by decide, ?_⟩
  let L := Nat.log 10 n + 1
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  let S_tail := n.divisors.filter (fun d => 10 ^ h ≤ n / d)
  let S_small := n.divisors.filter (fun d => n / d < 10 ^ h)
  have hsplit : digitProductSum n = (∑ d ∈ S_small, dp d) + (∑ d ∈ S_tail, dp d) := by
    dsimp only [digitProductSum, dp, S_small, S_tail]
    have hnot : n.divisors.filter (fun d => ¬ n / d < 10 ^ h) =
        n.divisors.filter (fun d => 10 ^ h ≤ n / d) := by
      ext d; simp [not_lt]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => n / d < 10 ^ h) dp).symm
  have hsmall_term : ∀ d ∈ S_small, ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
    intro d hd
    obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hd
    have hmul : (n / d) * d = n := by
      rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
    have hqpos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
    have hdlt : d < 10 ^ L := lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) hhi
    have hblocks : ∀ i < T, (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) < 10 ^ (H + h) - 1 := by
      intro i _
      by_contra hge
      have hlt10 : (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) < 10 ^ (H + h) :=
        Nat.mod_lt _ (by positivity)
      have heq : (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) = 10 ^ (H + h) - 1 := by omega
      exact hno (0 + i * (H + h) + h) (carry_block_nines hmul hqpos hqlt hH heq)
    exact dp_window_blocks_bound hdlt (by omega) (by simpa using hL) hblocks
  have hsmall_sum : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 := by
    have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsum1 : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) ≤
        (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
      rw [Nat.cast_sum]
      calc
        ∑ d ∈ S_small, ((dp d : ℕ) : ℝ) ≤ ∑ _d ∈ S_small, ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          Finset.sum_le_sum hsmall_term
        _ = (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S_small.card : ℝ) ≤ (10 ^ h : ℝ) := by
      exact_mod_cast card_small_cof_le n h
    have hsum2 : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) ≤
        (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      have : (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) ≤
          (10 ^ h : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hratio := nine_pow_logb_le_div hn
    calc
      ((∑ d ∈ S_small, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          ≤ ((10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
        div_le_div_of_nonneg_right hsum2 hposS.le
      _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by
        ring
      _ ≤ (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * 9 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T := by ring
      _ ≤ ε / 3 := hsmall
  have htail_sum : ((∑ d ∈ S_tail, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 :=
    le_trans (normalized_tail_bound hn) htail
  have hsc : 0 ≤ (1 + ε) * scoreFn 1 1 :=
    mul_nonneg (by linarith) (scoreFn_nonneg 1 1)
  rw [hsplit, Nat.cast_add, add_div]
  linarith

private lemma case_with_nines {n h H T r : ℕ} {ε : ℝ}
    (hn : 0 < n) (hh : 1 ≤ h) (he : 0 < ε)
    (htail : (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ h ≤ ε / 3)
    (hsmall : (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T ≤ ε / 3)
    (hH1 : 4 * h + 2 ≤ H)
    (hHT : T * h ≤ H - 4 * h)
    (hε : 1 ≤ (1 + ε) * (1 - 1 / (10 : ℝ) ^ (H - 4 * h)))
    (hrun : (n / 10 ^ r) % 10 ^ H = 10 ^ H - 1) :
    ∃ A b : ℕ, 0 < A ∧ 0 < b ∧
      (digitProductSum n : ℝ) / (9 : ℝ) ^ Real.logb 10 n ≤ (1 + ε) * scoreFn A b + ε := by
  let L := Nat.log 10 n + 1
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  let s := 4 * h
  let m := r + H
  let m' := r + (H - s)
  let k := n / 10 ^ m + 1
  let A := k * 10 ^ s
  let b := 10 ^ r - n % 10 ^ r
  have hApos : 0 < A := by positivity
  have hrem : n % 10 ^ r < 10 ^ r := Nat.mod_lt n (by positivity)
  have hbpos : 0 < b := by dsimp only [b]; omega
  have hble : b ≤ 10 ^ r := by dsimp only [b]; omega
  have hAb : n + b = A * 10 ^ m' := by
    have hid := nine_block_identity hrun
    have hm'eq : s + m' = m := by dsimp only [s, m, m']; omega
    calc
      n + b = k * 10 ^ m := hid
      _ = k * (10 ^ s * 10 ^ m') := by rw [← pow_add, hm'eq]
      _ = A * 10 ^ m' := by dsimp only [A]; ring
  have hmle : m ≤ L := by
    by_contra hgt
    have h10H : 10 ^ (H - 1) ≤ 10 ^ H - 1 := by
      have h1 : 10 ^ H = 10 * 10 ^ (H - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ H)]
      have h2 : 1 ≤ 10 ^ (H - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hdiv : 10 ^ H - 1 ≤ n / 10 ^ r := by
      have := Nat.mod_le (n / 10 ^ r) (10 ^ H)
      omega
    have hmul : (10 ^ H - 1) * 10 ^ r ≤ n := by
      calc
        (10 ^ H - 1) * 10 ^ r ≤ (n / 10 ^ r) * 10 ^ r := Nat.mul_le_mul_right _ hdiv
        _ ≤ n := Nat.div_mul_le_self n (10 ^ r)
    have hpow : 10 ^ L ≤ 10 ^ (r + (H - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 10 ^ (r + (H - 1)) ≤ n := by
      rw [pow_add, mul_comm]
      exact le_trans (Nat.mul_le_mul_right _ h10H) hmul
    omega
  refine ⟨A, b, hApos, hbpos, ?_⟩
  let S_tail := n.divisors.filter (fun d => 10 ^ h ≤ n / d)
  let S_small := n.divisors.filter (fun d => n / d < 10 ^ h)
  let S_good := S_small.filter (fun d => (n / d) ∣ b)
  let S_bad := S_small.filter (fun d => ¬ (n / d) ∣ b)
  have hsplit : digitProductSum n =
      (∑ d ∈ S_good, dp d) + (∑ d ∈ S_bad, dp d) + (∑ d ∈ S_tail, dp d) := by
    have h1 : digitProductSum n = (∑ d ∈ S_small, dp d) + (∑ d ∈ S_tail, dp d) := by
      dsimp only [digitProductSum, dp, S_small, S_tail]
      have hnot : n.divisors.filter (fun d => ¬ n / d < 10 ^ h) =
          n.divisors.filter (fun d => 10 ^ h ≤ n / d) := by
        ext d; simp [not_lt]
      rw [← hnot]
      exact (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => n / d < 10 ^ h) dp).symm
    have h2 : (∑ d ∈ S_small, dp d) = (∑ d ∈ S_good, dp d) + (∑ d ∈ S_bad, dp d) :=
      (Finset.sum_filter_add_sum_filter_not S_small (fun d => (n / d) ∣ b) dp).symm
    omega
  have htail_sum : ((∑ d ∈ S_tail, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 :=
    le_trans (normalized_tail_bound hn) htail
  have hbad_sum : ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 := by
    have hterm : ∀ d ∈ S_bad, ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      intro d hd
      obtain ⟨hsm, hndvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      have hmul : (n / d) * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ n / d :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hdlt : d < 10 ^ L :=
        lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) hhi
      have hblocks : ∀ i < T, (d / 10 ^ (r + i * h)) % 10 ^ h < 10 ^ h - 1 := by
        intro i hi
        have hjm : r + i * h + h ≤ m' := by
          have : (i + 1) * h ≤ T * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi)
          dsimp only [m', s]
          nlinarith
        exact non_dvd_block_lt_nines hmul hAb hqpos hqlt hh hbpos hble (by omega) hjm hndvd
      have hfit : r + T * h ≤ L := by dsimp only [m, s] at *; omega
      exact dp_window_blocks_bound hdlt hh hfit hblocks
    have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hcard : (S_bad.card : ℝ) ≤ (10 ^ h : ℝ) := by
      have hle1 : S_bad.card ≤ S_small.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hle2 : S_small.card ≤ 10 ^ h := card_small_cof_le n h
      exact_mod_cast le_trans hle1 hle2
    have hsum1 : ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) ≤
        (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      rw [Nat.cast_sum]
      calc
        ∑ d ∈ S_bad, ((dp d : ℕ) : ℝ) ≤ ∑ _d ∈ S_bad, ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          Finset.sum_le_sum hterm
        _ = (S_bad.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 ^ h : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by ring
    have hratio := nine_pow_logb_le_div hn
    calc
      ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          ≤ ((10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
        div_le_div_of_nonneg_right hsum1 hposS.le
      _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by
        ring
      _ ≤ (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * 9 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T := by ring
      _ ≤ ε / 3 := hsmall
  have hscale : (9 : ℝ) ^ m' / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤
      (1 + ε) / (A : ℝ) ^ Real.logb 10 9 := by
    have hbm : b * 10 ^ (H - s) ≤ 10 ^ m' := by
      dsimp only [m']
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hble
    exact scale_factor_bound hn hApos he hAb hbm (by dsimp only [s]; omega) hε
  have hgood_sum : ((∑ d ∈ S_good, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤
      (1 + ε) * scoreFn A b := by
    let term := fun q : ℕ =>
      ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 * fp (b / q - 1)
    have hterm_le : ∀ d ∈ S_good,
        ((dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ (1 + ε) * term (n / d) := by
      intro d hd
      obtain ⟨hsm, hqb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      set q := n / d
      have hmul : q * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ q :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hqAm : q ∣ A * 10 ^ m' := by
        rw [← hAb]
        exact dvd_add ⟨d, hmul.symm⟩ hqb
      have hqA : q ∣ A := dvd_of_dvd_mul_ten_pow hqpos hqlt (Nat.succ_pos _) hqAm
      have hAq1 : 1 ≤ A / q := Nat.div_pos (Nat.le_of_dvd hApos hqA) hqpos
      have hbq1 : 1 ≤ b / q := Nat.div_pos (Nat.le_of_dvd hbpos hqb) hqpos
      have hbq_le : b / q ≤ 10 ^ r := le_trans (Nat.div_le_self b q) hble
      have hd_eq : d + b / q = (A / q) * 10 ^ m' := by
        have h1 : q * (d + b / q) = q * ((A / q) * 10 ^ m') := by
          rw [Nat.mul_add, hmul, Nat.mul_div_cancel' hqb, hAb, ← mul_assoc,
            Nat.mul_div_cancel' hqA]
        exact Nat.eq_of_mul_eq_mul_left hqpos h1
      have hm'pos : 1 ≤ m' := by dsimp only [m', s]; omega
      have hclt : b / q - 1 < 10 ^ (m' - 1) := by
        have h1 : 10 ^ r ≤ 10 ^ (m' - 1) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [m', s]; omega)
        omega
      have hd_form : d = (A / q - 1) * 10 ^ m' + (10 ^ m' - 1 - (b / q - 1)) := by
        have h10m : 10 ^ r ≤ 10 ^ m' := Nat.pow_le_pow_right (by decide) (by dsimp only [m']; omega)
        have hAq_exp : (A / q) * 10 ^ m' = (A / q - 1) * 10 ^ m' + 10 ^ m' := by
          have : A / q = (A / q - 1) + 1 := (Nat.sub_add_cancel hAq1).symm
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        omega
      have hdp_exact : ((dp d : ℕ) : ℝ) =
          ((dp (A / q - 1) : ℕ) : ℝ) * (9 : ℝ) ^ m' * fp (b / q - 1) := by
        have := dp_complement_exact (a := A / q - 1) hclt
        rw [Nat.sub_add_cancel hm'pos] at this
        rw [← hd_form] at this
        exact this
      rw [hdp_exact]
      have hnn : 0 ≤ ((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
      calc
        (((dp (A / q - 1) : ℕ) : ℝ) * (9 : ℝ) ^ m' * fp (b / q - 1)) /
            (9 : ℝ) ^ Real.logb 10 (n : ℝ)
            = (((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1)) *
                ((9 : ℝ) ^ m' / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by ring
        _ ≤ (((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1)) *
              ((1 + ε) / (A : ℝ) ^ Real.logb 10 9) :=
          mul_le_mul_of_nonneg_left hscale hnn
        _ = (1 + ε) * term q := by dsimp only [term]; ring
    have hinj : Set.InjOn (fun d => n / d) (↑S_good : Set ℕ) := by
      intro d1 h1 d2 h2 heq
      dsimp only at heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      have hmul1 : d1 * (n / d1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm1)
      have hmul2 : d2 * (n / d2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm2)
      have hqpos : 0 < n / d1 :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm1)) (Nat.pos_of_mem_divisors hm1)
      rw [heq] at hmul1 hqpos
      exact Nat.eq_of_mul_eq_mul_right hqpos (hmul1.trans hmul2.symm)
    have hsub : S_good.image (fun d => n / d) ⊆ (A.gcd b).divisors := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      obtain ⟨hsm, hqb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      have hmul : (n / d) * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ n / d :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hqAm : (n / d) ∣ A * 10 ^ m' := by
        rw [← hAb]
        exact dvd_add ⟨d, hmul.symm⟩ hqb
      have hqA : (n / d) ∣ A := dvd_of_dvd_mul_ten_pow hqpos hqlt (Nat.succ_pos _) hqAm
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hqA hqb, (Nat.gcd_pos_of_pos_left b hApos).ne'⟩
    have hterm_nn : ∀ q ∈ (A.gcd b).divisors, 0 ≤ term q := by
      intro q _
      dsimp only [term]
      exact mul_nonneg (by positivity) (fp_nonneg _)
    calc
      ((∑ d ∈ S_good, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          = ∑ d ∈ S_good, ((dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ ∑ d ∈ S_good, (1 + ε) * term (n / d) := Finset.sum_le_sum hterm_le
      _ = (1 + ε) * ∑ d ∈ S_good, term (n / d) := (Finset.mul_sum ..).symm
      _ = (1 + ε) * ∑ q ∈ S_good.image (fun d => n / d), term q := by
        rw [Finset.sum_image hinj]
      _ ≤ (1 + ε) * ∑ q ∈ (A.gcd b).divisors, term q :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hterm_nn q hq) (by linarith)
      _ = (1 + ε) * scoreFn A b := rfl
  rw [hsplit, Nat.cast_add, Nat.cast_add, add_div, add_div]
  linarith

private lemma exists_pow_le_of_lt_one {r B c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (_hB : 0 < B) (hc : 0 < c) : ∃ k : ℕ, 1 ≤ k ∧ B * r ^ k ≤ c := by
  have htend : Filter.Tendsto (fun k : ℕ => B * r ^ k) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using h1.const_mul B
  have hev : ∀ᶠ k : ℕ in atTop, B * r ^ k < c := htend.eventually (gt_mem_nhds hc)
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max 1 k0, le_max_left _ _, (hk0 _ (le_max_right _ _)).le⟩

end OMA.P_oeis_a093811_R1_H4_R2_H1

namespace EnvelopeA093811
open Finset Filter OMA.S_oeis_a093811

/-- A large decimal divisor sum is close to the score of one pair `(A,b)`. -/
def Approximation : Prop :=
  let score := fun A b : ℕ =>
    ∑ q ∈ (A.gcd b).divisors,
      (((Nat.digits 10 (A/q-1)).prod : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 *
        ((Nat.digits 10 (b/q-1)).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ A b : ℕ, 0 < A ∧ 0 < b ∧
    (digitProductSum n : ℝ) / (9 : ℝ) ^ Real.logb 10 n ≤ (1+ε)*score A b + ε

/-- Every pair score is at most `4/3`. -/
def Bounded : Prop :=
  let score := fun A b : ℕ =>
    ∑ q ∈ (A.gcd b).divisors,
      (((Nat.digits 10 (A/q-1)).prod : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 *
        ((Nat.digits 10 (b/q-1)).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
  ∀ A b : ℕ, 0 < A → 0 < b → score A b ≤ 4/3

end EnvelopeA093811

theorem EnvelopeA093811.approximation : EnvelopeA093811.Approximation := by
  intro ε hε
  obtain ⟨h, hh, htail⟩ :=
    OMA.P_oeis_a093811_R1_H4_R2_H1.exists_pow_le_of_lt_one
      (r := 5 / 9) (B := 455625 / 176) (c := ε / 3)
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨T, _, hsmall⟩ :=
    OMA.P_oeis_a093811_R1_H4_R2_H1.exists_pow_le_of_lt_one
      (r := 8 / 9) (B := (10 ^ h : ℝ) * 9) (c := ε / 3)
      (by norm_num) (by norm_num) (by positivity) (by linarith)
  obtain ⟨K, _, hK⟩ :=
    OMA.P_oeis_a093811_R1_H4_R2_H1.exists_pow_le_of_lt_one
      (r := 1 / 10) (B := 1) (c := ε / (1 + ε))
      (by norm_num) (by norm_num) (by norm_num) (by positivity)
  let H := 4 * h + max (max 2 K) (T * h)
  have hH1 : 4 * h + 2 ≤ H := by
    dsimp only [H]
    have := le_trans (le_max_left 2 K) (le_max_left (max 2 K) (T * h))
    omega
  have hHK : K ≤ H - 4 * h := by
    dsimp only [H]
    have := le_trans (le_max_right 2 K) (le_max_left (max 2 K) (T * h))
    omega
  have hHT : T * h ≤ H - 4 * h := by
    dsimp only [H]
    have := le_max_right (max 2 K) (T * h)
    omega
  have hεK : 1 ≤ (1 + ε) * (1 - 1 / (10 : ℝ) ^ (H - 4 * h)) := by
    have hpow : (1 / 10 : ℝ) ^ (H - 4 * h) ≤ (1 / 10 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hHK
    rw [one_div_pow, one_div_pow] at hpow
    have hK' : 1 / (10 : ℝ) ^ K ≤ ε / (1 + ε) := by
      simpa [one_div_pow] using hK
    have hle : 1 / (10 : ℝ) ^ (H - 4 * h) ≤ ε / (1 + ε) := le_trans hpow hK'
    have hmul : (1 + ε) * (1 / (10 : ℝ) ^ (H - 4 * h)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 + ε by linarith)
      have hne : (1 + ε : ℝ) ≠ 0 := by linarith
      rw [mul_div_cancel₀ _ hne] at this
      exact this
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ (T * (H + h)), ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : T * (H + h) ≤ Nat.log 10 n := by
    have h1 := Nat.log_mono_right (b := 10) hn
    rwa [Nat.log_pow (by decide : 1 < 10)] at h1
  by_cases hrun : ∃ r : ℕ, (n / 10 ^ r) % 10 ^ H = 10 ^ H - 1
  · rcases hrun with ⟨r, hr⟩
    exact OMA.P_oeis_a093811_R1_H4_R2_H1.case_with_nines
      hn_pos hh hε htail hsmall hH1 hHT hεK hr
  · push Not at hrun
    exact OMA.P_oeis_a093811_R1_H4_R2_H1.case_no_nines
      hn_pos hh (by omega) hε htail hsmall (by omega) hrun

/-! The pair score `S(A,b) = ∑_{q ∣ gcd(A,b)} P(A/q-1) / A^α * f(b/q-1)`, `α = log₁₀ 9`, is at most `4/3`.

* `P(m) ≤ (m+1)^α`, so only `b` matters for small `b`; `b = 2` (equality at `A = 10^k`) is an induction on digits.
* If `10 ∣ b`, only cofactors containing the full power of 2 or of 5 survive: induction on `b`. Odd multiples of 5
  are similar.
* For `b > 1000` the cofactors `q < 200` (or `q < 1000`) are bounded by the leading digits of `A` and `b` and the last
  digit of `b/q`, checked on a grid by packed kernel arithmetic, with a small digit tree for the exceptional boxes.
* Large cofactors: distinct `q` give separated values of `A/q` and `b/q`, hence distinct decimal prefixes; weighted
  AM-GM over both digit products gives a geometric series with ratio `285/729` per decade. -/

namespace A093
open Finset

def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod
noncomputable def fp (m : ℕ) : ℝ := ((Nat.digits 10 m).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
noncomputable def al : ℝ := Real.logb 10 9

lemma dp_zero : dp 0 = 1 := by simp [dp]
lemma fp_zero : fp 0 = 1 := by simp [fp]

lemma dp_rec {m : ℕ} (hm : 0 < m) : dp m = (m % 10) * dp (m / 10) := by
  unfold dp
  rw [Nat.digits_def' (by norm_num) hm, List.prod_cons]

lemma fp_rec (m : ℕ) : fp m = (9 - ((m % 10 : ℕ) : ℝ)) / 9 * fp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h; simp [fp]
  · unfold fp
    rw [Nat.digits_def' (by norm_num) hm, List.map_cons, List.prod_cons]

lemma ten_rpow_al : (10:ℝ) ^ al = 9 := by
  unfold al; exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma al_ge : (125/131 : ℝ) ≤ al := by
  unfold al
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have h : ((10:ℝ) ^ (125/131 : ℝ)) ^ (131:ℕ) ≤ 9 ^ (131:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

lemma al_pos : 0 < al := lt_of_lt_of_le (by norm_num) al_ge
lemma al_le_one : al ≤ 1 := by
  unfold al
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num

/-- a rational lower bound for `x ^ al`, `x ≥ 1`. -/
lemma le_rpow_al {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) (h : r ^ 131 ≤ x ^ 125) : r ≤ x ^ al := by
  have h1 : r ≤ x ^ (125/131 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 131) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (x ^ (125/131 : ℝ)), ← Real.rpow_mul (by linarith)]
    norm_num
    exact_mod_cast h
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx al_ge)

lemma digit_le (d : ℕ) (hd : d ≤ 9) : (d:ℝ) ≤ ((d:ℝ)+1) ^ al := by
  rcases Nat.lt_or_ge d 9 with h | h
  · apply le_rpow_al (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    interval_cases d <;> norm_num
  · have : d = 9 := le_antisymm hd h
    subst this
    have := ten_rpow_al
    norm_num at this ⊢
    linarith

/-- `P(m) ≤ (m+1)^al` with equality at `m = 10^k - 1`. -/
lemma dp_le_rpow (m : ℕ) : (dp m : ℝ) ≤ ((m:ℝ)+1) ^ al := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h | hm
    · subst h; simp [dp_zero]
    · rw [dp_rec hm]
      have hlt : m / 10 < m := Nat.div_lt_self hm (by norm_num)
      have h1 := ih _ hlt
      have hd : m % 10 ≤ 9 := by omega
      have h2 := digit_le (m % 10) hd
      have hm10 : (m:ℝ) = 10 * ((m/10 : ℕ):ℝ) + ((m%10 : ℕ):ℝ) := by
        exact_mod_cast (Nat.div_add_mod m 10).symm
      have ha : (0:ℝ) ≤ ((m/10 : ℕ):ℝ) := Nat.cast_nonneg _
      have hd' : ((m%10 : ℕ):ℝ) ≤ 9 := by exact_mod_cast hd
      have hd0 : (0:ℝ) ≤ ((m%10 : ℕ):ℝ) := Nat.cast_nonneg _
      push_cast
      calc ((m%10 : ℕ):ℝ) * (dp (m/10) : ℝ)
          ≤ (((m%10 : ℕ):ℝ)+1) ^ al * (((m/10 : ℕ):ℝ)+1) ^ al := by gcongr
        _ = ((((m%10 : ℕ):ℝ)+1) * (((m/10 : ℕ):ℝ)+1)) ^ al := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ ((m:ℝ)+1) ^ al := by
            apply Real.rpow_le_rpow (by positivity) _ al_pos.le
            nlinarith


/-- `c`-separated values have distinct prefixes `V q / c`. -/
lemma sum_sep (Q : Finset ℕ) (V : ℕ → ℕ) (c L H : ℕ) (hc : 0 < c) (w W : ℕ → ℝ)
    (hW : ∀ p, 0 ≤ W p) (hw : ∀ q ∈ Q, w (V q) ≤ W (V q / c))
    (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → V q' + c ≤ V q)
    (hr : ∀ q ∈ Q, L * c ≤ V q ∧ V q < H * c) :
    ∑ q ∈ Q, w (V q) ≤ ∑ p ∈ Ico L H, W p := by
  classical
  have hlt : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → V q' / c < V q / c := by
    intro q hq q' hq' h
    have h1 := Nat.div_le_div_right (c := c) (hsep q hq q' hq' h)
    rw [Nat.add_div_right _ hc] at h1
    omega
  have hinj : Set.InjOn (fun q => V q / c) (Q : Set ℕ) := by
    intro q hq q' hq' h
    rcases lt_trichotomy q q' with h1 | h1 | h1
    · exact absurd h (hlt q hq q' hq' h1).ne'
    · exact h1
    · exact absurd h (hlt q' hq' q hq h1).ne
  calc ∑ q ∈ Q, w (V q) ≤ ∑ q ∈ Q, W (V q / c) := sum_le_sum hw
    _ = ∑ p ∈ Q.image (fun q => V q / c), W p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ Ico L H, W p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          rw [mem_Ico]
          exact ⟨(Nat.le_div_iff_mul_le hc).mpr (hr q hq).1, (Nat.div_lt_iff_lt_mul hc).mpr (hr q hq).2⟩
        · intro p _ _; exact hW p

/-- summation by the last base-`ν` digit. -/
lemma sum_Ico_mul (ν x y : ℕ) (hν : 0 < ν) (F : ℕ → ℝ) :
    ∑ p ∈ Ico (ν * x) (ν * y), F p = ∑ a ∈ Ico x y, ∑ s ∈ range ν, F (ν * a + s) := by
  rcases le_or_gt y x with h | h
  · rw [Ico_eq_empty_of_le h, Ico_eq_empty_of_le (Nat.mul_le_mul_left ν h)]; simp
  · induction y, h using Nat.le_induction with
    | base => 
      rw [show Ico x (x+1) = {x} by ext; simp, sum_singleton, Nat.mul_succ,
        sum_Ico_eq_sum_range]
      simp
    | succ y hy ih =>
      have hxy : x ≤ y := by omega
      rw [sum_Ico_succ_top hxy, ← ih, Nat.mul_succ,
        ← sum_Ico_consecutive F (Nat.mul_le_mul_left ν hxy) (Nat.le_add_right _ ν)]
      congr 1
      rw [sum_Ico_eq_sum_range]; simp

/-- a weight that multiplies over decimal digits, for prefixes `a ≥ 1`. -/
structure DigW (G : ℕ → ℝ) (φ : ℕ → ℝ) : Prop where
  nn : ∀ p, 0 ≤ G p
  step : ∀ a d, 1 ≤ a → d < 10 → G (10 * a + d) = G a * φ d

/-- weight of the cell `p` when one decimal digit is cut into `ν` classes. -/
noncomputable def cellW (G ψ : ℕ → ℝ) (ν p : ℕ) : ℝ := G (p / ν) * ψ (p % ν)

lemma sum_cellW (G ψ : ℕ → ℝ) (ν x y : ℕ) (hν : 0 < ν) :
    ∑ p ∈ Ico (ν * x) (ν * y), cellW G ψ ν p = (∑ s ∈ range ν, ψ s) * ∑ a ∈ Ico x y, G a := by
  rw [sum_Ico_mul ν x y hν, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  unfold cellW
  rw [Nat.mul_add_div hν, Nat.div_eq_of_lt hs', Nat.mul_add_mod, Nat.mod_eq_of_lt hs', add_zero,
    mul_comm]

lemma sum_level {G φ : ℕ → ℝ} (h : DigW G φ) (x y : ℕ) (hx : 1 ≤ x) (j : ℕ) :
    ∑ a ∈ Ico (10 ^ j * x) (10 ^ j * y), G a = (∑ d ∈ range 10, φ d) ^ j * ∑ a ∈ Ico x y, G a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, mul_assoc, sum_Ico_mul 10 _ _ (by norm_num), pow_succ', mul_assoc, ← ih,
      mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) (mem_Ico.mp ha).1
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [h.step a d ha1 (mem_range.mp hd), mul_comm]

/-- One block of cofactors at level `i+1`: `X q * q = B`, `V q` just below `X q`. -/
lemma block_bound {G φ ψ w : ℕ → ℝ} (h : DigW G φ) (hψ : ∀ s, 0 ≤ ψ s) {μ ν : ℕ} (hμν : ν * μ = 10)
    (hφψ : ∀ d < 10, φ d ≤ ψ (d / μ)) {κ : ℝ} (hκ : 0 ≤ κ) {e : ℕ}
    (hw : ∀ v, 10 ^ (e+1) ≤ v → w v ≤ κ ^ e * G (v / 10 ^ e))
    {n κ0 i K Q0 Q1 L H st B : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < B) (hB' : B ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (Q : Finset ℕ) (X V : ℕ → ℕ) (hX : ∀ q ∈ Q, X q * q = B)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q')
    (hV : ∀ q ∈ Q, V q < X q) (hVV : ∀ q ∈ Q, ∀ q' ∈ Q, V q + X q' = V q' + X q)
    (hlow : ∀ q ∈ Q, 10 ^ (i+1) * L * (μ * 10 ^ e) ≤ V q) :
    ∑ q ∈ Q, w (V q) ≤
      κ ^ e * ((∑ s ∈ range ν, ψ s) * ((∑ d ∈ range 10, φ d) ^ i * ∑ a ∈ Ico (μ*L) (μ*H), G a)) := by
  have hμ : 0 < μ := Nat.pos_of_ne_zero (by rintro rfl; simp at hμν)
  have hν : 0 < ν := Nat.pos_of_ne_zero (by rintro rfl; simp at hμν)
  have hc : 0 < μ * 10 ^ e := by positivity
  have hrange : ∀ z, 10 ^ (i+1) * z = ν * (10 ^ i * (μ * z)) := by
    intro z; rw [pow_succ]; calc 10 ^ i * 10 * z = 10 ^ i * (ν * μ) * z := by rw [hμν]
      _ = _ := by ring
  have key := sum_sep Q V (μ * 10 ^ e) (10 ^ (i+1) * L) (10 ^ (i+1) * H) hc w
    (fun p => κ ^ e * cellW G ψ ν p) (fun p => by
      have := h.nn (p/ν); have := hψ (p % ν); unfold cellW; positivity) ?_ ?_ ?_
  · rw [← mul_sum, hrange L, hrange H, sum_cellW G ψ ν _ _ hν, sum_level h _ _ (by nlinarith) i] at key
    exact key
  · intro q hq
    have hv := hlow q hq
    have hv1 : 10 ^ (e+1) ≤ V q := by
      refine le_trans ?_ hv
      have h10 : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by norm_num)
      calc 10 ^ (e+1) = 10 * 1 * 1 * (1 * 10 ^ e) := by ring
        _ ≤ 10 * 10 ^ i * L * (μ * 10 ^ e) := by gcongr; exact hμ
        _ = _ := by ring
    refine (hw _ hv1).trans ?_
    have hdm := Nat.div_add_mod (V q / 10 ^ e) 10
    have ha : 1 ≤ V q / 10 ^ e / 10 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact (Nat.one_le_div_iff (by positivity)).mpr hv1
    have hd : V q / 10 ^ e % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hG : G (V q / 10 ^ e) = G (V q / 10 ^ e / 10) * φ (V q / 10 ^ e % 10) := by
      conv_lhs => rw [← hdm]
      exact h.step _ _ ha hd
    have hp : V q / (μ * 10 ^ e) = V q / 10 ^ e / μ := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have hp1 : V q / (μ * 10 ^ e) / ν = V q / 10 ^ e / 10 := by
      rw [hp, Nat.div_div_eq_div_mul, mul_comm μ ν, hμν]
    have hp2 : V q / (μ * 10 ^ e) % ν = (V q / 10 ^ e % 10) / μ := by
      rw [hp, ← hμν, mul_comm ν μ, Nat.mod_mul_right_div_self]
    show κ ^ e * G (V q / 10 ^ e) ≤ κ ^ e * cellW G ψ ν (V q / (μ * 10 ^ e))
    unfold cellW
    rw [hp1, hp2, hG]
    have := h.nn (V q / 10 ^ e / 10)
    have := hφψ _ hd
    gcongr
  · intro q hq q' hq' hlt
    have h1 := hX q hq; have h2 := hX q' hq'
    have h3 := hst q hq q' hq' hlt
    have hVq := hVV q hq q' hq'
    by_contra hcon
    have hcon : V q < V q' + μ * 10 ^ e := not_le.mp hcon
    have hXX : X q < X q' + μ * 10 ^ e := by omega
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at h1; omega
      · exact h0
    have hq1 := (hQ q hq).2; have hq1' := (hQ q' hq').2
    have e1 : B * q' < B * q + q * q' * (μ * 10 ^ e) := by
      calc B * q' = X q * (q * q') := by rw [← h1]; ring
        _ < (X q' + μ * 10 ^ e) * (q * q') := by
            exact Nat.mul_lt_mul_of_pos_right hXX (Nat.mul_pos hq0 (by omega))
        _ = X q' * q' * q + q * q' * (μ * 10 ^ e) := by ring
        _ = _ := by rw [h2]
    have e2 : B * (q + st) ≤ B * q' := Nat.mul_le_mul_left _ h3
    have e3 : q * q' ≤ (Q1 * 10 ^ (i+1)) * (Q1 * 10 ^ (i+1)) := Nat.mul_le_mul hq1.le hq1'.le
    have e4 : q * q' * (μ * 10 ^ e) ≤ st * (n * 10 ^ K) := by
      calc q * q' * (μ * 10 ^ e) ≤ (Q1 * 10 ^ (i+1)) * (Q1 * 10 ^ (i+1)) * (μ * 10 ^ e) := by gcongr
        _ = μ * Q1 ^ 2 * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
        _ ≤ st * n * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
        _ = st * (n * 10 ^ K) := by rw [hK, pow_add, pow_add]; ring
    have e5 : st * (n * 10 ^ K) ≤ st * B := Nat.mul_le_mul_left _ hB.le
    nlinarith
  · intro q hq
    refine ⟨hlow q hq, (hV q hq).trans_le ?_⟩
    have h1 := hX q hq; have hq0 := (hQ q hq).1
    have hBpos : 0 < B := by omega
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at h1; omega
      · exact h0
    refine Nat.le_of_mul_le_mul_right (c := q) ?_ hqpos
    calc X q * q = B := h1
      _ ≤ (n+1) * 10 ^ K := hB'
      _ = (n+1) * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by rw [hK, pow_add, pow_add]; ring
      _ ≤ H * (Q0 * μ) * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
      _ = 10 ^ (i+1) * H * (μ * 10 ^ e) * (Q0 * 10 ^ (i+1)) := by ring
      _ ≤ 10 ^ (i+1) * H * (μ * 10 ^ e) * q := by gcongr


lemma fp_nonneg (m : ℕ) : 0 ≤ fp m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h | hm
    · subst h; simp [fp_zero]
    · rw [fp_rec]
      have hd : ((m % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : m % 10 ≤ 9)
      exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) (ih _ (Nat.div_lt_self hm (by norm_num)))

lemma fp_le_div (m : ℕ) : fp m ≤ fp (m / 10) := by
  rw [fp_rec m]
  have h0 : (0:ℝ) ≤ ((m % 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  have := fp_nonneg (m/10)
  nlinarith

lemma fp_le_div_pow (m e : ℕ) : fp m ≤ fp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact ih.trans (fp_le_div _)

lemma dp_le_div (m : ℕ) : dp m ≤ 9 * dp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h; simp [dp_zero]
  · rw [dp_rec hm]; exact Nat.mul_le_mul_right _ (by omega)

lemma dp_le_div_pow (m e : ℕ) : dp m ≤ 9 ^ e * dp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ 10, ← Nat.div_div_eq_div_mul, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (dp_le_div _))

lemma fp_mul_pow (m e : ℕ) : fp (m * 10 ^ e) = fp m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [fp_rec, pow_succ, ← mul_assoc, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), ih]
    norm_num

noncomputable def Gu (p : ℕ) : ℝ := (dp p : ℝ) ^ 2
noncomputable def Gg (p : ℕ) : ℝ := fp p ^ 2
noncomputable def phu (d : ℕ) : ℝ := (d : ℝ) ^ 2
noncomputable def phg (d : ℕ) : ℝ := ((9 - (d:ℝ)) / 9) ^ 2
/-- best digit in class `s`, classes of `μ` digits. -/
noncomputable def psu (μ s : ℕ) : ℝ := ((μ * s + (μ - 1) : ℕ) : ℝ) ^ 2
noncomputable def psg (μ s : ℕ) : ℝ := ((9 - ((μ * s : ℕ) : ℝ)) / 9) ^ 2

lemma digW_u : DigW Gu phu where
  nn p := by unfold Gu; positivity
  step a d ha hd := by
    unfold Gu phu
    rw [dp_rec (by omega : 0 < 10 * a + d), Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hd, add_zero]
    push_cast; ring

lemma digW_g : DigW Gg phg where
  nn p := by unfold Gg; positivity
  step a d _ hd := by
    unfold Gg phg
    rw [fp_rec (10 * a + d), Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hd, add_zero]
    ring

lemma phu_le_psu {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∀ d < 10, phu d ≤ psu μ (d / μ) := by
  intro d hd
  unfold phu psu
  have : d ≤ μ * (d / μ) + (μ - 1) := by rcases h with rfl | rfl | rfl <;> omega
  have : (d:ℝ) ≤ ((μ * (d / μ) + (μ - 1) : ℕ) : ℝ) := by exact_mod_cast this
  gcongr

lemma phg_le_psg {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∀ d < 10, phg d ≤ psg μ (d / μ) := by
  intro d hd
  unfold phg psg
  have h1 : ((μ * (d / μ) : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d μ
  have h2 : (d:ℝ) ≤ 9 := by exact_mod_cast (by omega : d ≤ 9)
  have : (0:ℝ) ≤ (9 - (d:ℝ)) / 9 := div_nonneg (by linarith) (by norm_num)
  gcongr

lemma wu_le (e v : ℕ) (_ : 10 ^ (e+1) ≤ v) : Gu v ≤ 81 ^ e * Gu (v / 10 ^ e) := by
  unfold Gu
  have h : (dp v : ℝ) ≤ 9 ^ e * dp (v / 10 ^ e) := by exact_mod_cast dp_le_div_pow v e
  calc (dp v : ℝ) ^ 2 ≤ (9 ^ e * dp (v / 10 ^ e)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul]; norm_num

lemma wg_le (e v : ℕ) (_ : 10 ^ (e+1) ≤ v) : Gg v ≤ 1 ^ e * Gg (v / 10 ^ e) := by
  unfold Gg
  have := fp_le_div_pow v e
  have := fp_nonneg v
  rw [one_pow, one_mul]; gcongr

lemma sum_phu : ∑ d ∈ range 10, phu d = 285 := by simp [sum_range_succ, phu]; norm_num
lemma sum_phg : ∑ d ∈ range 10, phg d = 285/81 := by simp [sum_range_succ, phg]; norm_num


/-- block sum of `P(A/q-1)^2` at level `i+1`. -/
lemma blockA {μ ν : ℕ} (hμ : μ = 1 ∨ μ = 2 ∨ μ = 5) (hμν : ν * μ = 10)
    {n κ0 i K e Q0 Q1 L H st A : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < A) (hB' : A ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (hL' : L * (Q1 * μ) ≤ n * 10 ^ κ0)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ A)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤
      81 ^ e * ((∑ s ∈ range ν, psu μ s) * (285 ^ i * ∑ a ∈ Ico (μ*L) (μ*H), Gu a)) := by
  have hA : 0 < A := by omega
  have hx : ∀ q ∈ Q, 1 ≤ A / q := fun q hq =>
    Nat.div_pos (Nat.le_of_dvd hA (hd q hq)) (Nat.pos_of_dvd_of_pos (hd q hq) hA)
  have := block_bound digW_u (fun s => by unfold psu; positivity) hμν (phu_le_psu hμ)
    (κ := 81) (by norm_num) (e := e) (wu_le e) hK hn hB hB' hsp hH hL Q (fun q => A/q) (fun q => A/q-1)
    (fun q hq => Nat.div_mul_cancel (hd q hq)) hQ hst
    (fun q hq => by have := hx q hq; show A/q-1 < A/q; omega)
    (fun q hq q' hq' => by
      have := hx q hq; have := hx q' hq'; show A/q-1 + A/q' = A/q'-1 + A/q; omega)
    (fun q hq => by
      show _ ≤ A/q-1
      by_contra hcon
      have h1 : A / q ≤ 10 ^ (i+1) * L * (μ * 10 ^ e) := by omega
      have h2 : A ≤ n * 10 ^ K := by
        calc A = A/q*q := (Nat.div_mul_cancel (hd q hq)).symm
          _ ≤ 10 ^ (i+1) * L * (μ * 10 ^ e) * (Q1 * 10 ^ (i+1)) := Nat.mul_le_mul h1 (hQ q hq).2.le
          _ = L * (Q1 * μ) * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
          _ ≤ n * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
          _ = n * 10 ^ K := by rw [hK, pow_add, pow_add]; ring
      omega)
  rw [sum_phu] at this
  exact this

/-- block sum of `f(b/q-1)^2` at level `i+1`, for cofactors with `b/q ≥ 100`. -/
lemma blockB {μ ν : ℕ} (hμ : μ = 1 ∨ μ = 2 ∨ μ = 5) (hμν : ν * μ = 10)
    {n κ0 i K e Q0 Q1 L H st b R : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < 10 ^ R * b) (hB' : 10 ^ R * b ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (hL' : 100 * (L * (Q1 * μ)) ≤ 99 * (n * 10 ^ κ0))
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (h100 : ∀ q ∈ Q, 100 ≤ b / q)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 ≤
      (∑ s ∈ range ν, psg μ s) * ((285/81) ^ i * ∑ a ∈ Ico (μ*L) (μ*H), Gg a) := by
  have hR : 0 < 10 ^ R := by positivity
  have hXX : ∀ q ∈ Q, 10 ^ R * (b/q) * q = 10 ^ R * b := fun q hq => by
    rw [mul_assoc, Nat.div_mul_cancel (hd q hq)]
  have hVX : ∀ q ∈ Q, (b/q-1) * 10 ^ R + 10 ^ R = 10 ^ R * (b/q) := fun q hq => by
    have := h100 q hq
    obtain ⟨x, hx⟩ : ∃ x, b/q = x+1 := ⟨b/q-1, by omega⟩
    rw [hx, Nat.add_sub_cancel]; ring
  have := block_bound digW_g (fun s => by unfold psg; positivity) hμν (phg_le_psg hμ)
    (κ := 1) (by norm_num) (e := e) (wg_le e) hK hn hB hB' hsp hH hL Q
    (fun q => 10 ^ R * (b/q)) (fun q => (b/q-1) * 10 ^ R) hXX hQ hst
    (fun q hq => by have := hVX q hq; show (b/q-1) * 10 ^ R < 10 ^ R * (b/q); omega)
    (fun q hq q' hq' => by
      have := hVX q hq; have := hVX q' hq'
      show (b/q-1) * 10 ^ R + 10 ^ R * (b/q') = (b/q'-1) * 10 ^ R + 10 ^ R * (b/q); omega)
    (fun q hq => by
      show _ ≤ (b/q-1) * 10 ^ R
      by_contra hcon
      have h1 := hVX q hq
      have h2 : 100 * 10 ^ R ≤ 10 ^ R * (b/q) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (h100 q hq)
      have h3 : 99 * (10 ^ R * (b/q)) < 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) := by omega
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · have := h100 q hq; rw [h0, Nat.div_zero] at this; omega
        · exact h0
      have h4 : 99 * (10 ^ R * b) < 99 * (n * 10 ^ K) := by
        calc 99 * (10 ^ R * b) = 99 * (10 ^ R * (b/q)) * q := by rw [← hXX q hq]; ring
          _ < 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) * q := Nat.mul_lt_mul_of_pos_right h3 hq0
          _ ≤ 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) * (Q1 * 10 ^ (i+1)) :=
              Nat.mul_le_mul_left _ (hQ q hq).2.le
          _ = 100 * (L * (Q1 * μ)) * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
          _ ≤ 99 * (n * 10 ^ κ0) * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
          _ = 99 * (n * 10 ^ K) := by rw [hK, pow_add, pow_add]; ring
      omega)
  rw [sum_phg, one_pow, one_mul] at this
  simpa only [Gg, fp_mul_pow] using this


/-- weighted AM-GM for one block. -/
lemma amgm_sum (Q : Finset ℕ) (f g : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ q ∈ Q, f q * g q ≤ (t * ∑ q ∈ Q, f q ^ 2 + (∑ q ∈ Q, g q ^ 2) / t) / 2 := by
  rw [mul_sum, sum_div, ← sum_add_distrib, sum_div]
  refine sum_le_sum fun q _ => ?_
  have h : 0 ≤ (t * f q - g q) ^ 2 / t := by positivity
  have e : (t * f q - g q) ^ 2 / t = t * f q ^ 2 + g q ^ 2 / t - 2 * (f q * g q) := by
    field_simp; ring
  linarith

lemma dp_nines (m R : ℕ) : dp ((m+1) * 10 ^ R - 1) = 9 ^ R * dp m := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hp : 0 < (m+1) * 10 ^ R := by positivity
    have e : (m+1) * 10 ^ (R+1) - 1 = 10 * ((m+1) * 10 ^ R - 1) + 9 := by
      rw [pow_succ, ← mul_assoc]; omega
    rw [e, dp_rec (by omega), Nat.mul_add_mod, Nat.mul_add_div (by norm_num), pow_succ]
    norm_num
    rw [ih]; ring

/-- scaling `A` by `10^R` multiplies every term by `9^R`. -/
lemma dp_scale {A q : ℕ} (hA : 0 < A) (h : q ∣ A) (R : ℕ) :
    dp (A * 10 ^ R / q - 1) = 9 ^ R * dp (A / q - 1) := by
  have hq : 0 < q := Nat.pos_of_dvd_of_pos h hA
  have hx : 0 < A / q := Nat.div_pos (Nat.le_of_dvd hA h) hq
  rw [Nat.mul_comm A, Nat.mul_div_assoc _ h, Nat.mul_comm]
  have := dp_nines (A/q-1) R
  rwa [Nat.sub_add_cancel hx] at this

lemma rpow_scale (A R : ℕ) : ((A * 10 ^ R : ℕ) : ℝ) ^ al = (A:ℝ) ^ al * 9 ^ R := by
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 10 R, ← Real.rpow_mul (by norm_num),
    mul_comm (R:ℝ), Real.rpow_mul (by norm_num), ten_rpow_al, Real.rpow_natCast]

/-! ### digit sums as natural number functions -/

def sq10 (d : ℕ) : ℕ := d * (d - 1) * (2 * d - 1) / 6
def dpn : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, p => if p = 0 then 1 else (p % 10) * dpn f (p / 10)
def fpn : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, p => (9 - p % 10) * fpn f (p / 10)
def Cu : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, H => if H = 0 then 0 else 285 * Cu f (H / 10) + 1 + dpn f (H / 10) ^ 2 * sq10 (H % 10)
def Cg : ℕ → ℕ → ℕ
  | 0, H => H
  | f+1, H => 285 * Cg f (H / 10) + fpn f (H / 10) ^ 2 * (285 - sq10 (10 - H % 10))

lemma dpn_eq : ∀ f p, p < 10 ^ f → dpn f p = dp p
  | 0, p, h => by
      have : p = 0 := by simpa using h
      subst this; simp [dpn, dp_zero]
  | f+1, p, h => by
      unfold dpn
      split_ifs with h0
      · rw [h0, dp_zero]
      · rw [dp_rec (Nat.pos_of_ne_zero h0), dpn_eq f (p/10) (by rw [pow_succ] at h; omega)]

lemma fpn_eq : ∀ f p, p < 10 ^ f → (fpn f p : ℝ) = 9 ^ f * fp p
  | 0, p, h => by
      have : p = 0 := by simpa using h
      subst this; simp [fpn, fp_zero]
  | f+1, p, h => by
      unfold fpn
      have h9 : p % 10 ≤ 9 := by omega
      rw [fp_rec p, Nat.cast_mul, Nat.cast_sub h9, fpn_eq f (p/10) (by rw [pow_succ] at h; omega), pow_succ]
      push_cast; ring

lemma sum_Gu_digit (a d : ℕ) (ha : 1 ≤ a) (hd : d ≤ 10) :
    ∑ r ∈ range d, Gu (10 * a + r) = Gu a * (sq10 d : ℝ) := by
  have : ∀ r ∈ range d, Gu (10 * a + r) = Gu a * (r:ℝ) ^ 2 := fun r hr =>
    digW_u.step a r ha (by have := mem_range.mp hr; omega)
  rw [sum_congr rfl this, ← mul_sum]
  congr 1
  interval_cases d <;> simp [sum_range_succ, sq10] <;> norm_num

lemma sum_Gg_digit (a d : ℕ) (hd : d ≤ 10) :
    ∑ r ∈ range d, Gg (10 * a + r) = Gg a * (((285 - sq10 (10 - d) : ℕ) : ℝ) / 81) := by
  have : ∀ r ∈ range d, Gg (10 * a + r) = Gg a * phg r := fun r hr => by
    have hr' : r < 10 := by have := mem_range.mp hr; omega
    unfold Gg phg
    rw [fp_rec (10 * a + r), Nat.mul_add_mod, Nat.mod_eq_of_lt hr',
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hr', add_zero]
    ring
  rw [sum_congr rfl this, ← mul_sum]
  congr 1
  interval_cases d <;> simp [sum_range_succ, sq10, phg] <;> norm_num

lemma sum_range_split (F : ℕ → ℝ) (H : ℕ) :
    ∑ p ∈ range H, F p = ∑ a ∈ range (H/10), ∑ r ∈ range 10, F (10 * a + r)
      + ∑ r ∈ range (H % 10), F (10 * (H/10) + r) := by
  have h1 := sum_Ico_mul 10 0 (H/10) (by norm_num) F
  rw [mul_zero, ← range_eq_Ico, ← range_eq_Ico] at h1
  rw [← h1]
  conv_lhs => rw [← Nat.div_add_mod H 10]
  rw [sum_range_add]

lemma Cu_eq : ∀ f H, H < 10 ^ f → (Cu f H : ℝ) = ∑ p ∈ range H, Gu p
  | 0, H, h => by
      have : H = 0 := by simpa using h
      subst this; simp [Cu]
  | f+1, H, h => by
      unfold Cu
      split_ifs with h0
      · subst h0; simp
      · have hlt : H/10 < 10 ^ f := by rw [pow_succ] at h; omega
        rw [sum_range_split, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Cu_eq f _ hlt, Nat.cast_mul,
          Nat.cast_pow, dpn_eq f _ hlt]
        have g0 : Gu 0 = 1 := by simp [Gu, dp_zero]
        have gd : ∀ r, 1 ≤ r → r < 10 → Gu r = (r:ℝ)^2 := fun r h1 h2 => by
          unfold Gu
          rw [dp_rec (by omega), Nat.mod_eq_of_lt h2, Nat.div_eq_of_lt h2, dp_zero, mul_one]
        have hz : ∀ d, 1 ≤ d → d ≤ 10 → ∑ r ∈ range d, Gu (10 * 0 + r) = 1 + (sq10 d : ℝ) := by
          intro d h1 h2
          obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d-1, by omega⟩
          rw [sum_range_succ', show Gu (10*0+0) = 1 by simpa using g0]
          have : ∀ r ∈ range c, Gu (10 * 0 + (r+1)) = ((r:ℝ)+1)^2 := fun r hr => by
            have := mem_range.mp hr
            rw [mul_zero, zero_add, gd (r+1) (by omega) (by omega)]; push_cast; ring
          rw [sum_congr rfl this, add_comm]
          congr 1
          have : c ≤ 9 := by omega
          interval_cases c <;> simp [sum_range_succ, sq10] <;> norm_num
        rcases Nat.eq_zero_or_pos (H/10) with ha | ha
        · rw [ha]
          have hm : 1 ≤ H % 10 := by omega
          rw [hz _ hm (by omega)]
          simp [dp_zero]
        · rw [sum_Gu_digit _ _ ha (by omega)]
          obtain ⟨a, haa⟩ : ∃ a, H/10 = a+1 := ⟨H/10-1, by omega⟩
          rw [haa, sum_range_succ' (fun p => Gu p), sum_range_succ' (fun a => ∑ r ∈ range 10, Gu (10 * a + r)),
            hz 10 (by norm_num) le_rfl, g0]
          have : ∀ i ∈ range a, ∑ r ∈ range 10, Gu (10*(i+1)+r) = 285 * Gu (i+1) := fun i _ => by
            rw [sum_Gu_digit _ _ (by omega) le_rfl, mul_comm]; norm_num [sq10]
          rw [sum_congr rfl this, ← mul_sum]
          have : (sq10 10 : ℝ) = 285 := by norm_num [sq10]
          rw [this]; unfold Gu; push_cast; ring

lemma Cg_eq : ∀ f H, H < 10 ^ f → (Cg f H : ℝ) = 81 ^ f * ∑ p ∈ range H, Gg p
  | 0, H, h => by
      have : H = 0 := by simpa using h
      subst this; simp [Cg]
  | f+1, H, h => by
      unfold Cg
      have hlt : H/10 < 10 ^ f := by rw [pow_succ] at h; omega
      rw [sum_range_split, Nat.cast_add, Nat.cast_mul, Cg_eq f _ hlt, Nat.cast_mul,
          Nat.cast_pow, fpn_eq f _ hlt, sum_Gg_digit _ _ (by omega)]
      have : ∀ i ∈ range (H/10), ∑ r ∈ range 10, Gg (10*i+r) = 285/81 * Gg i := fun i _ => by
        rw [sum_Gg_digit _ _ le_rfl, mul_comm]; norm_num [sq10]
      rw [sum_congr rfl this, ← mul_sum, pow_succ (81:ℝ)]
      have e : (9:ℝ)^f * 9^f = 81^f := by rw [← mul_pow]; norm_num
      unfold Gg
      push_cast
      linear_combination ((285 - sq10 (10 - H % 10) : ℕ) : ℝ) * (fp (H/10))^2 * e

lemma Cu_Ico {f x y : ℕ} (hx : x < 10^f) (hy : y < 10^f) :
    ∑ p ∈ Ico x y, Gu p ≤ ((Cu f y - Cu f x : ℕ) : ℝ) := by
  rcases le_total x y with h | h
  · rw [sum_Ico_eq_sub _ h, ← Cu_eq f y hy, ← Cu_eq f x hx]
    have : (Cu f y : ℝ) ≤ ((Cu f y - Cu f x : ℕ):ℝ) + Cu f x := by exact_mod_cast (by omega : Cu f y ≤ Cu f y - Cu f x + Cu f x)
    linarith
  · rw [Ico_eq_empty_of_le h]; simp

lemma Cg_Ico {f x y : ℕ} (hx : x < 10^f) (hy : y < 10^f) :
    81 ^ f * ∑ p ∈ Ico x y, Gg p ≤ ((Cg f y - Cg f x : ℕ) : ℝ) := by
  rcases le_total x y with h | h
  · rw [sum_Ico_eq_sub _ h, mul_sub, ← Cg_eq f y hy, ← Cg_eq f x hx]
    have : (Cg f y : ℝ) ≤ ((Cg f y - Cg f x : ℕ):ℝ) + Cg f x := by exact_mod_cast (by omega : Cg f y ≤ Cg f y - Cg f x + Cg f x)
    linarith
  · rw [Ico_eq_empty_of_le h]; simp

/-! ### the finite table -/

structure Blk where
  q0 : ℕ
  q1 : ℕ
  tn : ℕ
  tp : ℕ

def kapA (s Q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f+1, k => if Q ≤ s * 10 ^ k then k else kapA s Q f (k+1)
def muA (s Q k : ℕ) : ℕ := if 5 * Q ≤ s * 10 ^ k then 5 else if 2 * Q ≤ s * 10 ^ k then 2 else 1
def psi (μ : ℕ) : ℕ := if μ = 5 then 97 else if μ = 2 then 165 else 285

def okK (st n L : ℕ) (B : Blk) (k μ H : ℕ) : Bool :=
  decide (μ * B.q1 ^ 2 ≤ st * n * 10 ^ k) && decide (1 ≤ L) && decide (μ * H < 10 ^ 6)
    && decide (μ * L < 10 ^ 6) && decide (k ≤ 6) && decide (0 < B.q0 * μ)
def hiK (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := (n+1) * 10 ^ k / (B.q0 * μ) + 1
def loU (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := n * 10 ^ k / (B.q1 * μ)
def loG (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := 99 * n * 10 ^ k / (100 * (B.q1 * μ))
def kk (st n : ℕ) (B : Blk) : ℕ := kapA (st * n) (B.q1 ^ 2) 7 0
def mm (st n : ℕ) (B : Blk) : ℕ := muA (st * n) (B.q1 ^ 2) (kk st n B)

def uok (st n : ℕ) (B : Blk) : Bool :=
  okK st n (loU n B (kk st n B) (mm st n B)) B (kk st n B) (mm st n B) (hiK n B (kk st n B) (mm st n B))
def gok (st n : ℕ) (B : Blk) : Bool :=
  okK st n (loG n B (kk st n B) (mm st n B)) B (kk st n B) (mm st n B) (hiK n B (kk st n B) (mm st n B))
def uval (st n : ℕ) (B : Blk) : ℕ :=
  psi (mm st n B) * (Cu 6 (mm st n B * hiK n B (kk st n B) (mm st n B))
    - Cu 6 (mm st n B * loU n B (kk st n B) (mm st n B))) * 81 ^ (6 - kk st n B)
def gval (st n : ℕ) (B : Blk) : ℕ :=
  psi (mm st n B) * (Cg 6 (mm st n B * hiK n B (kk st n B) (mm st n B))
    - Cg 6 (mm st n B * loG n B (kk st n B) (mm st n B)))

lemma muA_cases (s Q k : ℕ) : muA s Q k = 1 ∨ muA s Q k = 2 ∨ muA s Q k = 5 := by
  unfold muA; split_ifs <;> simp

lemma psi_u {μ ν : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) (hν : ν * μ = 10) :
    ∑ s ∈ range ν, psu μ s = psi μ := by
  rcases h with rfl | rfl | rfl
  · obtain rfl : ν = 10 := by omega
    simp [sum_range_succ, psu, psi]; norm_num
  · obtain rfl : ν = 5 := by omega
    simp [sum_range_succ, psu, psi]; norm_num
  · obtain rfl : ν = 2 := by omega
    simp [sum_range_succ, psu, psi]; norm_num

lemma psi_g {μ ν : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) (hν : ν * μ = 10) :
    ∑ s ∈ range ν, psg μ s = (psi μ : ℝ) / 81 := by
  rcases h with rfl | rfl | rfl
  · obtain rfl : ν = 10 := by omega
    simp [sum_range_succ, psg, psi]; norm_num
  · obtain rfl : ν = 5 := by omega
    simp [sum_range_succ, psg, psi]; norm_num
  · obtain rfl : ν = 2 := by omega
    simp [sum_range_succ, psg, psi]; norm_num

lemma nu_ex {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∃ ν, ν * μ = 10 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨10, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨2, rfl⟩

lemma le_hiK (n : ℕ) (B : Blk) (k μ : ℕ) (h : 0 < B.q0 * μ) :
    (n+1) * 10 ^ k ≤ hiK n B k μ * (B.q0 * μ) := by
  unfold hiK
  exact (Nat.lt_div_mul_add h).le.trans (le_of_eq (by ring))

lemma ublock {st n K i e A : ℕ} {B : Blk} (hok : uok st n B = true) (hn : 0 < n)
    (hK : K = 6 + 2 * (i+1) + e) (hB : n * 10 ^ K < A) (hB' : A ≤ (n+1) * 10 ^ K)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ A)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤ 81 ^ e * 285 ^ i * (uval st n B : ℝ) := by
  unfold uok okK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hμ : mm st n B = 1 ∨ mm st n B = 2 ∨ mm st n B = 5 := muA_cases _ _ _
  obtain ⟨ν, hν⟩ := nu_ex hμ
  unfold uval
  set k := kk st n B
  set μ := mm st n B
  have hL' : loU n B k μ * (B.q1 * μ) ≤ n * 10 ^ k := Nat.div_mul_le_self _ _
  have key := blockA hμ hν (K := K) (e := e + (6 - k)) (κ0 := k) (i := i) (by omega) hn hB hB' h1
    (le_hiK n B k μ h6) h2 hL' Q hd hQ hst
  refine key.trans ?_
  rw [psi_u hμ hν, pow_add]
  have hc := Cu_Ico (f := 6) h4 h3
  push_cast
  calc (81:ℝ) ^ e * 81 ^ (6-k) * ((psi μ : ℝ) * (285 ^ i * ∑ a ∈ Ico (μ * loU n B k μ) (μ * hiK n B k μ), Gu a))
      ≤ 81 ^ e * 81 ^ (6-k) * ((psi μ : ℝ) * (285 ^ i * ((Cu 6 (μ * hiK n B k μ) - Cu 6 (μ * loU n B k μ) : ℕ) : ℝ))) := by
        gcongr
    _ = _ := by ring

lemma gblock {st n K i e b R : ℕ} {B : Blk} (hok : gok st n B = true) (hn : 0 < n)
    (hK : K = 6 + 2 * (i+1) + e) (hB : n * 10 ^ K < 10 ^ R * b) (hB' : 10 ^ R * b ≤ (n+1) * 10 ^ K)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (h100 : ∀ q ∈ Q, 100 ≤ b / q)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 ≤ (285/81) ^ i * ((gval st n B : ℝ) / 81 ^ 7) := by
  unfold gok okK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hμ : mm st n B = 1 ∨ mm st n B = 2 ∨ mm st n B = 5 := muA_cases _ _ _
  obtain ⟨ν, hν⟩ := nu_ex hμ
  unfold gval
  set k := kk st n B
  set μ := mm st n B
  have hL' : 100 * (loG n B k μ * (B.q1 * μ)) ≤ 99 * (n * 10 ^ k) := by
    have := Nat.div_mul_le_self (99 * n * 10 ^ k) (100 * (B.q1 * μ))
    unfold loG
    calc _ = 99 * n * 10 ^ k / (100 * (B.q1 * μ)) * (100 * (B.q1 * μ)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have key := blockB hμ hν (K := K) (e := e + (6 - k)) (κ0 := k) (i := i) (by omega) hn hB hB' h1
    (le_hiK n B k μ h6) h2 hL' Q hd h100 hQ hst
  refine key.trans ?_
  rw [psi_g hμ hν]
  have hc := Cg_Ico (f := 6) h4 h3
  set S := ∑ a ∈ Ico (μ * loG n B k μ) (μ * hiK n B k μ), Gg a
  have hS : S ≤ ((Cg 6 (μ * hiK n B k μ) - Cg 6 (μ * loG n B k μ) : ℕ) : ℝ) / 81 ^ 6 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  calc (psi μ : ℝ) / 81 * ((285/81) ^ i * S)
      ≤ (psi μ : ℝ) / 81 * ((285/81) ^ i * (((Cg 6 (μ * hiK n B k μ) - Cg 6 (μ * loG n B k μ) : ℕ) : ℝ) / 81 ^ 6)) := by
        gcongr
    _ = _ := by ring

/-! ### covering all cofactors `≥ 10 N` by blocks -/

def chainOK : ℕ → List Blk → ℕ → Bool
  | a, [], c => decide (a = c)
  | a, B :: t, c => decide (B.q0 = a) && chainOK B.q1 t c

def nob : Blk := ⟨0, 0, 0, 0⟩

lemma chain_cover {T q : ℕ} : ∀ (l : List Blk) (a c : ℕ), chainOK a l c = true → a * T ≤ q → q < c * T →
    ∃ j < l.length, (l.getD j nob).q0 * T ≤ q ∧ q < (l.getD j nob).q1 * T
  | [], a, c, h, h1, h2 => by
      have : a = c := by simpa [chainOK] using h
      subst this; omega
  | B :: t, a, c, h, h1, h2 => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      rcases Nat.lt_or_ge q (B.q1 * T) with h3 | h3
      · exact ⟨0, by simp, by simpa using h1, by simpa using h3⟩
      · obtain ⟨j, hj, h4⟩ := chain_cover t _ c h h3 h2
        exact ⟨j+1, by simpa using hj, by simpa using h4⟩

lemma decade_cover {N q : ℕ} : ∀ I, N * 10 ≤ q → q < N * 10 * 10 ^ I →
    ∃ i < I, N * 10 ^ (i+1) ≤ q ∧ q < N * 10 * 10 ^ (i+1)
  | 0, h1, h2 => by simp at h2; omega
  | I+1, h1, h2 => by
      rcases Nat.lt_or_ge q (N * 10 * 10 ^ I) with h | h
      · obtain ⟨i, hi, h3⟩ := decade_cover I h1 h
        exact ⟨i, by omega, h3⟩
      · exact ⟨I, by omega, by rw [pow_succ', ← mul_assoc]; exact h, h2⟩

lemma sum_getD (F : Blk → ℝ) : ∀ l : List Blk, ∑ j ∈ range l.length, F (l.getD j nob) = (l.map F).sum
  | [] => by simp
  | B :: t => by
      rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD F t, add_comm]
      simp

lemma cell_exists (M : ℕ) (h : 30 ≤ M) : ∃ n K, 30 ≤ n ∧ n < 300 ∧ n * 10 ^ K ≤ M ∧ M < (n+1) * 10 ^ K := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.lt_or_ge M 300 with h1 | h1
    · exact ⟨M, 0, h, h1, by simp, by simp⟩
    · obtain ⟨n, K, h2, h3, h4, h5⟩ := ih (M/10) (by omega) (by omega)
      refine ⟨n, K+1, h2, h3, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc]; omega
      · rw [pow_succ, ← mul_assoc]; omega

lemma al_le_up : al ≤ 167/175 := by
  unfold al
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  apply le_of_pow_le_pow_left₀ (n := 175) (by norm_num) (by positivity)
  rw [← Real.rpow_natCast ((10:ℝ) ^ (167/175 : ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

lemma rpow_al_le {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) (h : x ^ 167 ≤ r ^ 175) : x ^ al ≤ r := by
  refine (Real.rpow_le_rpow_of_exponent_le hx al_le_up).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 175) (by norm_num) hr
  rw [← Real.rpow_natCast (x ^ (167/175 : ℝ)), ← Real.rpow_mul (by linarith)]
  norm_num
  exact_mod_cast h

/-- `sum_{x=1}^{M} (6M+125x) (9^2 f(x-1))^2` -/
def zsum (M : ℕ) : ℕ := ∑ x ∈ range M, (6 * M + 125 * (x+1)) * fpn 2 x ^ 2

lemma rpow_frac {x M : ℕ} (hx : 1 ≤ x) (hM : x ≤ M) :
    ((x:ℝ)/M) ^ al ≤ (6 * M + 125 * x) / (131 * M) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxM : (x:ℝ) ≤ M := by exact_mod_cast hM
  have h := rpow_one_add_le_one_add_mul_self (s := (x:ℝ)/M - 1) (p := al)
    (by have : 0 ≤ (x:ℝ)/M := by positivity
        linarith) al_pos.le al_le_one
  rw [add_sub_cancel] at h
  refine h.trans ?_
  have h1 : (x:ℝ)/M ≤ 1 := (div_le_one hM0).mpr hxM
  have h2 := al_ge
  have e : (6 * (M:ℝ) + 125 * x) / (131 * M) = 1 + 125/131 * ((x:ℝ)/M - 1) := by field_simp; ring
  rw [e]
  nlinarith

/-- cofactors with `b/q < 100`. -/
lemma small_part {b N : ℕ} {z r0 : ℝ} (hb : 0 < b) (hN : 0 < N) (hr0 : 0 < r0) (hr : r0 ≤ (N:ℝ) ^ al)
    (hz : ∀ M < 100, (zsum M : ℝ) ≤ z * (131 * M * 81 ^ 2))
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (hlt : ∀ q ∈ Q, b / q < 100) (hge : ∀ q ∈ Q, N ≤ q) (hz0 : 0 ≤ z) :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al ≤ z / r0 := by
  classical
  rcases Q.eq_empty_or_nonempty with h | hne
  · subst h; simp; positivity
  obtain ⟨p, hp, hpm⟩ := exists_max_image Q (fun q => b/q) hne
  set M := b/p with hM
  have hq0 : ∀ q ∈ Q, 0 < q := fun q hq => Nat.pos_of_dvd_of_pos (hd q hq) hb
  have hx1 : ∀ q ∈ Q, 1 ≤ b/q := fun q hq => Nat.div_pos (Nat.le_of_dvd hb (hd q hq)) (hq0 q hq)
  have hM1 : 1 ≤ M := hx1 p hp
  have hbM : N * M ≤ b := by
    calc N * M ≤ p * (b/p) := Nat.mul_le_mul_right _ (hge p hp)
      _ = b := Nat.mul_div_cancel' (hd p hp)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM1
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al ≤
      (1 / r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * fp (b/q-1) ^ 2) := by
    intro q hq
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0 q hq
    have hxr : (0:ℝ) < ((b/q : ℕ):ℝ) := by exact_mod_cast hx1 q hq
    have h1 : (N:ℝ) * M ≤ ((b/q:ℕ):ℝ) * q := by
      have : b/q*q = b := Nat.div_mul_cancel (hd q hq)
      exact_mod_cast hbM.trans this.ge
    have h2 : (N:ℝ) ^ al ≤ (((b/q:ℕ):ℝ)/M) ^ al * (q:ℝ) ^ al := by
      rw [← Real.mul_rpow (by positivity) hqr.le]
      apply Real.rpow_le_rpow hNr.le _ al_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hMr]; exact h1
    have h3 := rpow_frac (hx1 q hq) (hpm q hq)
    have hqa : (0:ℝ) < (q:ℝ)^al := Real.rpow_pos_of_pos hqr _
    have h4 : r0 ≤ (6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * (q:ℝ) ^ al :=
      hr.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hqa.le))
    have hf := sq_nonneg (fp (b/q-1))
    rw [div_le_iff₀ hqa]
    calc fp (b/q-1) ^ 2 = (1/r0) * (r0 * fp (b/q-1) ^ 2) := by field_simp
      _ ≤ (1/r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * (q:ℝ) ^ al * fp (b/q-1) ^ 2) := by gcongr
      _ = _ := by ring
  have hinj : Set.InjOn (fun q => b/q-1) (Q : Set ℕ) := by
    intro q hq q' hq' h
    have a1 := hx1 q hq; have a2 := hx1 q' hq'
    have h' : b/q = b/q' := by have : b/q-1 = b/q'-1 := h; omega
    have e1 := Nat.div_mul_cancel (hd q hq); have e2 := Nat.div_mul_cancel (hd q' hq')
    rw [h', ← e2] at e1
    rw [Nat.div_mul_cancel (hd q' hq')] at e1
    have : b/q'*q = b/q'*q' := by rw [e2, ← h', Nat.div_mul_cancel (hd q hq)]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  calc ∑ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al
      ≤ ∑ q ∈ Q, (1 / r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * fp (b/q-1) ^ 2) := sum_le_sum hterm
    _ = (1/r0) * ∑ q ∈ Q, (6 * M + 125 * (((b/q-1 : ℕ):ℝ)+1)) / (131 * M) * fp (b/q-1) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun q hq => ?_
        have : ((b/q-1 : ℕ):ℝ) + 1 = ((b/q:ℕ):ℝ) := by
          have := hx1 q hq; exact_mod_cast Nat.sub_add_cancel this
        rw [this]
    _ = (1/r0) * ∑ x ∈ Q.image (fun q => b/q-1), (6 * M + 125 * ((x:ℝ)+1)) / (131 * M) * fp x ^ 2 := by
        rw [sum_image hinj]
    _ ≤ (1/r0) * ∑ x ∈ range M, (6 * M + 125 * ((x:ℝ)+1)) / (131 * M) * fp x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
          have := hpm q hq; have := hx1 q hq
          rw [mem_range]; show b/q-1 < M; omega
        · intro x _ _; positivity
    _ = (1/r0) * ((zsum M : ℝ) / (131 * M * 81^2)) := by
        congr 1
        unfold zsum
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun x hx => ?_
        have hx2 : x < 10 ^ 2 := by have := mem_range.mp hx; have := hlt p hp; omega
        rw [fpn_eq 2 x hx2]
        field_simp
        norm_num
    _ ≤ (1/r0) * z := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        exact hz M (hlt p hp)
    _ = z / r0 := by ring

lemma amgm2 (Q : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (hg : ∀ q, 0 ≤ g q) {t t' : ℝ} (ht : 0 < t)
    (ht' : 1 ≤ t * t') :
    ∑ q ∈ Q, f q * g q ≤ (t * ∑ q ∈ Q, f q ^ 2 + t' * ∑ q ∈ Q, g q ^ 2) / 2 := by
  have h := amgm_sum Q f g ht
  have h1 : (∑ q ∈ Q, g q ^ 2) / t ≤ t' * ∑ q ∈ Q, g q ^ 2 := by
    rw [div_le_iff₀ ht]
    have : 0 ≤ ∑ q ∈ Q, g q ^ 2 := sum_nonneg fun q _ => sq_nonneg _
    nlinarith
  linarith

noncomputable def ucoef (st n rn : ℕ) (B : Blk) : ℝ :=
  ((B.tn * uval st n B : ℕ) : ℝ) * 10 ^ 8 / (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2)
noncomputable def gcoef (st m : ℕ) (B : Blk) : ℝ :=
  ((B.tp * gval st m B : ℕ) : ℝ) / (10 ^ 6 * 9 * 81 ^ 7)
noncomputable def smallF (b q : ℕ) : ℝ := if b / q < 100 then fp (b/q-1) ^ 2 / (q:ℝ) ^ al else 0

def rnOK (n rn : ℕ) : Bool := decide (rn ^ 131 ≤ n ^ 125 * 10000 ^ 131)
def cOK (cN : ℕ) (B : Blk) : Bool := decide (B.q1 ^ 167 * B.tp ^ 175 ≤ (1000 * cN) ^ 175)

lemma rnOK_rpow {n rn : ℕ} (hn : 0 < n) (hrn : rnOK n rn = true) : (rn:ℝ) / 10 ^ 4 ≤ (n:ℝ) ^ al := by
  have h := of_decide_eq_true hrn
  apply le_rpow_al (by positivity) (by exact_mod_cast hn)
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h2 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at h2
  have e : ((10000:ℕ):ℝ) = 10 ^ 4 := by norm_num
  rwa [e] at h2

lemma cOK_rpow {cN : ℕ} {B : Blk} (h3 : 0 < B.q1) (htp : 0 < B.tp) (h : cOK cN B = true) :
    (B.q1:ℝ) ^ al ≤ 1000 * cN / B.tp := by
  have h := of_decide_eq_true h
  have htp' : (0:ℝ) < B.tp := by exact_mod_cast htp
  apply rpow_al_le (by positivity) (by exact_mod_cast h3)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h2 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at h2
  have e : ((1000:ℕ):ℝ) = 1000 := by norm_num
  rwa [e] at h2

lemma cell_rpow {n K A rn : ℕ} (hn : 0 < n) (hB : n * 10 ^ K < A) (hrn : rnOK n rn = true) :
    (rn:ℝ) / 10 ^ 4 * 9 ^ K ≤ (A:ℝ) ^ al := by
  have h1 := rnOK_rpow hn hrn
  have h2 : ((n * 10 ^ K : ℕ) : ℝ) ^ al ≤ (A:ℝ) ^ al :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hB.le) al_pos.le
  rw [rpow_scale] at h2
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

/-- one block, all three contributions. -/
lemma one_block {st n m rn cN K K' R I i A b : ℕ} {B : Blk} (hn : 0 < n) (hm : 0 < m) (hrn0 : 0 < rn)
    (hrn : rnOK n rn = true)
    (hB1 : 10 ^ 9 ≤ B.tn * B.tp) (hB2 : cOK cN B = true) (hB3 : 0 < B.q1)
    (hu : uok st n B = true) (hg : gok st m B = true) (hi : i < I)
    (hK : 6 + 2 * I ≤ K) (hK' : 6 + 2 * I ≤ K')
    (hA : n * 10 ^ K < A) (hA' : A ≤ (n+1) * 10 ^ K)
    (hb : m * 10 ^ K' < 10 ^ R * b) (hb' : 10 ^ R * b ≤ (m+1) * 10 ^ K')
    (Q : Finset ℕ) (hdA : ∀ q ∈ Q, q ∣ A) (hdb : ∀ q ∈ Q, q ∣ b)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * ((285/729) ^ i * ucoef st n rn B + (285/729) ^ i * gcoef st m B
        + cN / 1000 * ∑ q ∈ Q, smallF b q) := by
  classical
  obtain ⟨e, he⟩ : ∃ e, K = 6 + 2 * (i+1) + e := ⟨K - (6 + 2*(i+1)), by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', K' = 6 + 2 * (i+1) + e' := ⟨K' - (6 + 2*(i+1)), by omega⟩
  have hA0 : 0 < A := by omega
  have ha : 0 < (A:ℝ) ^ al := Real.rpow_pos_of_pos (by exact_mod_cast hA0) _
  have hw := cell_rpow hn hA hrn
  set a := (A:ℝ) ^ al with hadef
  have htn : 0 < B.tn := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hB1; norm_num at hB1)
  have htp : 0 < B.tp := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hB1; norm_num at hB1)
  have htn' : (0:ℝ) < B.tn := by exact_mod_cast htn
  have htp' : (0:ℝ) < B.tp := by exact_mod_cast htp
  have hrn' : (0:ℝ) < rn := by exact_mod_cast hrn0
  set t : ℝ := B.tn / 10 ^ 3 * 9 ^ (i+1) / a with ht
  set t' : ℝ := B.tp / 10 ^ 6 * a / 9 ^ (i+1) with ht'
  have htpos : 0 < t := by positivity
  have htt : 1 ≤ t * t' := by
    have e1 : t * t' = ((B.tn * B.tp : ℕ):ℝ) / 10 ^ 9 := by
      rw [ht, ht']; push_cast; field_simp; try norm_num
    rw [e1, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hB1
  have key := amgm2 Q (fun q => (dp (A/q-1) : ℝ)) (fun q => fp (b/q-1)) (fun q => by positivity)
    (fun q => fp_nonneg _) htpos htt
  have hU := ublock hu hn he hA hA' Q hdA hQ hst
  have hG := gblock hg hm he' hb hb' (Q.filter (fun q => ¬ b/q < 100)) (fun q hq => hdb q (mem_filter.mp hq).1)
    (fun q hq => not_lt.mp (mem_filter.mp hq).2) (fun q hq => hQ q (mem_filter.mp hq).1)
    (fun q hq q' hq' h => hst q (mem_filter.mp hq).1 q' (mem_filter.mp hq').1 h)
  have p729 : (729:ℝ) ^ (i+1) * 9 ^ (i+1) = 81 ^ (2*(i+1)) := by
    rw [← mul_pow, pow_mul]; norm_num
  have p729' : (729:ℝ) ^ i = 81 ^ i * 9 ^ i := by rw [← mul_pow]; norm_num
  -- the `A` part
  have h1 : t * ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤ a * ((285/729) ^ i * ucoef st n rn B) := by
    have hw0 : 0 < (rn:ℝ) / 10 ^ 4 * 9 ^ K := by positivity
    have hinv : 1 / a ≤ a / ((rn:ℝ) / 10 ^ 4 * 9 ^ K) ^ 2 := by
      rw [div_le_div_iff₀ ha (by positivity)]; nlinarith
    calc t * ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2
        ≤ t * (81 ^ e * 285 ^ i * (uval st n B : ℝ)) := by gcongr
      _ = (B.tn / 10 ^ 3 * 9 ^ (i+1) * (81 ^ e * 285 ^ i * (uval st n B : ℝ))) * (1 / a) := by rw [ht]; ring
      _ ≤ (B.tn / 10 ^ 3 * 9 ^ (i+1) * (81 ^ e * 285 ^ i * (uval st n B : ℝ))) *
            (a / ((rn:ℝ) / 10 ^ 4 * 9 ^ K) ^ 2) := by gcongr
      _ = a * ((285/729) ^ i * ucoef st n rn B) := by
        have hK2 : ((9:ℝ) ^ K) ^ 2 = 81 ^ 6 * (729 ^ (i+1) * 9 ^ (i+1)) * 81 ^ e := by
          rw [p729, ← pow_mul, mul_comm K 2, pow_mul, he, pow_add, pow_add]; norm_num
        unfold ucoef
        rw [mul_pow, hK2, div_pow (285:ℝ) 729 i, pow_succ (729:ℝ) i]
        push_cast
        field_simp
  -- the `b` part
  have hsplit : ∑ q ∈ Q, fp (b/q-1) ^ 2 =
      ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 + ∑ q ∈ Q.filter (fun q => ¬ b/q < 100), fp (b/q-1) ^ 2 :=
    (sum_filter_add_sum_filter_not Q _ _).symm
  have h2 : t' * ∑ q ∈ Q.filter (fun q => ¬ b/q < 100), fp (b/q-1) ^ 2 ≤ a * ((285/729) ^ i * gcoef st m B) := by
    have : 0 < t' := by positivity
    calc _ ≤ t' * ((285/81) ^ i * ((gval st m B : ℝ) / 81 ^ 7)) := by gcongr
      _ = a * ((285/729) ^ i * gcoef st m B) := by
        unfold gcoef
        rw [ht', div_pow (285:ℝ) 81 i, div_pow (285:ℝ) 729 i, p729', pow_succ (9:ℝ) i]
        push_cast
        field_simp
  have h3 : t' * ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 ≤ a * (cN / 1000 * ∑ q ∈ Q, smallF b q) := by
    have e1 : ∑ q ∈ Q, smallF b q = ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 / (q:ℝ) ^ al := by
      unfold smallF; rw [sum_filter]
    rw [e1, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hqQ := (mem_filter.mp hq).1
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, mul_zero] at hb; omega
      · exact h
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos (hdb q hqQ) hb0
    have hqr : (0:ℝ) < (q:ℝ) ^ al := Real.rpow_pos_of_pos (by exact_mod_cast hq0) _
    have hq1 := cOK_rpow hB3 htp hB2
    have hqa : (q:ℝ) ^ al ≤ 1000 * cN / B.tp * 9 ^ (i+1) := by
      have : (q:ℝ) ^ al ≤ ((B.q1 * 10 ^ (i+1) : ℕ) : ℝ) ^ al :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hQ q hqQ).2.le) al_pos.le
      rw [rpow_scale] at this
      exact this.trans (by gcongr)
    have hf := sq_nonneg (fp (b/q-1))
    have hcoef : t' ≤ a * (cN / 1000) / (q:ℝ) ^ al := by
      rw [le_div_iff₀ hqr]
      calc t' * (q:ℝ) ^ al ≤ t' * (1000 * cN / B.tp * 9 ^ (i+1)) := by gcongr
        _ = a * (cN / 1000) := by rw [ht']; field_simp; norm_num
    calc t' * fp (b/q-1) ^ 2 ≤ a * (cN / 1000) / (q:ℝ) ^ al * fp (b/q-1) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hsplit, mul_add] at key
  calc _ ≤ _ := key
    _ ≤ (a * ((285/729) ^ i * ucoef st n rn B) + (a * (cN / 1000 * ∑ q ∈ Q, smallF b q)
          + a * ((285/729) ^ i * gcoef st m B))) / 2 := by gcongr
    _ = _ := by ring

lemma geom_le (I : ℕ) : ∑ i ∈ range I, ((285:ℝ)/729) ^ i ≤ 729/444 := by
  have h : ∀ J : ℕ, ∑ i ∈ range J, ((285:ℝ)/729) ^ i = (729/444) * (1 - (285/729) ^ J) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0:ℝ) ≤ (285/729) ^ I := by positivity
  linarith

theorem core {st N I n m rn cN uN gN K K' R A b : ℕ} {z r0 : ℝ} {Bs : List Blk} (hN : 0 < N)
    (hch : chainOK N Bs (N*10) = true) (hn : 0 < n) (hm : 0 < m) (hrn0 : 0 < rn)
    (hrn : rnOK n rn = true)
    (hBs : ∀ B ∈ Bs, 10 ^ 9 ≤ B.tn * B.tp ∧ cOK cN B = true ∧ 0 < B.q1)
    (hu : ∀ B ∈ Bs, uok st n B = true) (hg : ∀ B ∈ Bs, gok st m B = true)
    (hU : (Bs.map (ucoef st n rn)).sum ≤ uN / 10 ^ 6) (hG : (Bs.map (gcoef st m)).sum ≤ gN / 10 ^ 6)
    (hr0 : 0 < r0) (hr : r0 ≤ ((N*10:ℕ):ℝ) ^ al) (hz0 : 0 ≤ z)
    (hz : ∀ M < 100, (zsum M : ℝ) ≤ z * (131 * M * 81 ^ 2))
    (hK : 6 + 2 * I ≤ K) (hK' : 6 + 2 * I ≤ K')
    (hA : n * 10 ^ K < A) (hA' : A ≤ (n+1) * 10 ^ K)
    (hb : m * 10 ^ K' < 10 ^ R * b) (hb' : 10 ^ R * b ≤ (m+1) * 10 ^ K')
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, N * 10 ≤ q) (hlt : ∀ q ∈ D, q < N * 10 * 10 ^ I)
    (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + st ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * (729/444 * (uN / 10 ^ 6 + gN / 10 ^ 6) + cN / 1000 * (z / r0)) := by
  classical
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  have hex : ∀ q ∈ D, ∃ p : ℕ × ℕ, p ∈ range I ×ˢ range Bs.length ∧
      (Bs.getD p.2 nob).q0 * 10 ^ (p.1+1) ≤ q ∧ q < (Bs.getD p.2 nob).q1 * 10 ^ (p.1+1) := by
    intro q hq
    obtain ⟨i, hi, h1, h2⟩ := decade_cover I (hge q hq) (hlt q hq)
    obtain ⟨j, hj, h3⟩ := chain_cover Bs N (N*10) hch h1 h2
    exact ⟨(i, j), by simp [hi, hj], h3⟩
  choose! idx hidx using hex
  have hmem : ∀ j < Bs.length, Bs.getD j nob ∈ Bs := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hstep : ∀ p ∈ range I ×ˢ range Bs.length,
      ∑ q ∈ D.filter (fun q => idx q = p), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * ((285/729) ^ p.1 * ucoef st n rn (Bs.getD p.2 nob)
        + (285/729) ^ p.1 * gcoef st m (Bs.getD p.2 nob)
        + cN / 1000 * ∑ q ∈ D.filter (fun q => idx q = p), smallF b q) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hB := hmem p.2 (mem_range.mp hp2)
    obtain ⟨c1, c2, c3⟩ := hBs _ hB
    refine one_block hn hm hrn0 hrn c1 c2 c3 (hu _ hB) (hg _ hB) (mem_range.mp hp1) hK hK' hA hA' hb hb' _
      (fun q hq => hdA q (mem_filter.mp hq).1) (fun q hq => hdb q (mem_filter.mp hq).1) (fun q hq => ?_)
      (fun q hq q' hq' h => hst q (mem_filter.mp hq).1 q' (mem_filter.mp hq').1 h)
    obtain ⟨hqD, hqp⟩ := mem_filter.mp hq
    have := (hidx q hqD).2
    rwa [hqp] at this
  have hsmall : ∑ q ∈ D, smallF b q ≤ z / r0 := by
    have e1 : ∑ q ∈ D, smallF b q = ∑ q ∈ D.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 / (q:ℝ) ^ al := by
      unfold smallF; rw [sum_filter]
    rw [e1]
    exact small_part hb0 (by omega) hr0 hr hz _ (fun q hq => hdb q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2) (fun q hq => hge q (mem_filter.mp hq).1) hz0
  have hrho : (0:ℝ) ≤ ∑ i ∈ range I, ((285:ℝ)/729) ^ i := sum_nonneg fun _ _ => by positivity
  have hgeo := geom_le I
  have hsu : ∑ p ∈ range I ×ˢ range Bs.length, ((285:ℝ)/729) ^ p.1 * ucoef st n rn (Bs.getD p.2 nob)
      ≤ 729/444 * (uN / 10 ^ 6) := by
    rw [← sum_getD] at hU
    rw [sum_product]
    refine (sum_mul_sum (range I) (range Bs.length) (fun i => ((285:ℝ)/729) ^ i)
      (fun j => ucoef st n rn (Bs.getD j nob))).symm.le.trans ?_
    exact mul_le_mul hgeo hU (sum_nonneg fun _ _ => by unfold ucoef; positivity) (by norm_num)
  have hsg : ∑ p ∈ range I ×ˢ range Bs.length, ((285:ℝ)/729) ^ p.1 * gcoef st m (Bs.getD p.2 nob)
      ≤ 729/444 * (gN / 10 ^ 6) := by
    rw [← sum_getD] at hG
    rw [sum_product]
    refine (sum_mul_sum (range I) (range Bs.length) (fun i => ((285:ℝ)/729) ^ i)
      (fun j => gcoef st m (Bs.getD j nob))).symm.le.trans ?_
    exact mul_le_mul hgeo hG (sum_nonneg fun _ _ => by unfold gcoef; positivity) (by norm_num)
  have hmaps : ∀ q ∈ D, idx q ∈ range I ×ˢ range Bs.length := fun q hq => (hidx q hq).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_fiberwise_of_maps_to hmaps]
  have hc : (0:ℝ) ≤ cN / 1000 := by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := mul_le_mul_of_nonneg_left hsmall hc
  linarith

/-- all table checks for one parameter set. `rs` lists lower bounds for `10^4 n^al`, `n = 30..299`. -/
def tabU (st : ℕ) (Bs : List Blk) (uN : ℕ) (n rn : ℕ) : Bool :=
  Bs.all (uok st n) && rnOK n rn && decide (0 < rn) &&
    decide ((Bs.map (fun B => B.tn * uval st n B)).sum * 10 ^ 14 ≤ uN * (10 ^ 3 * 729 * 81 ^ 6 * rn ^ 2))
def tabG (st : ℕ) (Bs : List Blk) (gN : ℕ) (m : ℕ) : Bool :=
  Bs.all (gok st m) && decide ((Bs.map (fun B => B.tp * gval st m B)).sum ≤ gN * (9 * 81 ^ 7))
def tabB (N cN : ℕ) (Bs : List Blk) : Bool :=
  chainOK N Bs (N*10) && Bs.all (fun B => decide (10 ^ 9 ≤ B.tn * B.tp) && cOK cN B && decide (0 < B.q1))
def allU (st : ℕ) (Bs : List Blk) (uN : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, r :: t => tabU st Bs uN n r && allU st Bs uN (n+1) t

lemma allU_get {st uN : ℕ} {Bs : List Blk} : ∀ (l : List ℕ) (a n : ℕ), allU st Bs uN a l = true →
    a ≤ n → n < a + l.length → ∃ rn, tabU st Bs uN n rn = true
  | [], a, n, _, h1, h2 => by simp at h2; omega
  | r :: t, a, n, h, h1, h2 => by
      simp only [allU, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact ⟨r, h.1⟩
      · exact allU_get t (a+1) n h.2 h3 (by simp at h2; omega)

lemma sum_map_mul (Bs : List Blk) (F : Blk → ℕ) (c : ℝ) :
    (Bs.map (fun B => ((F B : ℕ) : ℝ) * c)).sum = (((Bs.map F).sum : ℕ) : ℝ) * c := by
  induction Bs with
  | nil => simp
  | cons B t ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

lemma tabU_sum {st uN n rn : ℕ} {Bs : List Blk} (h : tabU st Bs uN n rn = true) :
    (∀ B ∈ Bs, uok st n B = true) ∧ rnOK n rn = true ∧ 0 < rn ∧ (Bs.map (ucoef st n rn)).sum ≤ uN / 10 ^ 6 := by
  simp only [tabU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have hr : (0:ℝ) < rn := by exact_mod_cast h3
  have e : ucoef st n rn = fun B => ((B.tn * uval st n B : ℕ) : ℝ) * (10 ^ 8 / (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2)) := by
    funext B; unfold ucoef; ring
  rw [e, sum_map_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (((Bs.map (fun B => B.tn * uval st n B)).sum : ℕ) : ℝ) * 10 ^ 14
      ≤ uN * (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2) := by exact_mod_cast h4
  calc _ = (((Bs.map (fun B => B.tn * uval st n B)).sum : ℕ) : ℝ) * 10 ^ 14 := by ring
    _ ≤ _ := h5

lemma tabG_sum {st gN m : ℕ} {Bs : List Blk} (h : tabG st Bs gN m = true) :
    (∀ B ∈ Bs, gok st m B = true) ∧ (Bs.map (gcoef st m)).sum ≤ gN / 10 ^ 6 := by
  simp only [tabG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  have e : gcoef st m = fun B => ((B.tp * gval st m B : ℕ) : ℝ) * (1 / (10 ^ 6 * 9 * 81 ^ 7)) := by
    funext B; unfold gcoef; ring
  have h5 : (((Bs.map (fun B => B.tp * gval st m B)).sum : ℕ) : ℝ) ≤ gN * (9 * 81 ^ 7) := by exact_mod_cast h.2
  rw [e, sum_map_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def zOK : Bool := (List.range 100).all (fun M => decide (1000 * zsum M ≤ 4477 * (131 * M * 81 ^ 2)))
lemma zOK_true : zOK = true := by decide +kernel

lemma big_cell {X T : ℕ} (hX : 0 < X) :
    ∃ n K, 30 ≤ n ∧ n < 300 ∧ T ≤ K ∧ n * 10 ^ K < X * 10 ^ (T+3) ∧ X * 10 ^ (T+3) ≤ (n+1) * 10 ^ K := by
  have hp : 10 ^ (T+3) ≤ X * 10 ^ (T+3) := Nat.le_mul_of_pos_left _ hX
  have h10 : 10 ^ (T+3) = 1000 * 10 ^ T := by rw [pow_add]; ring
  have hT : 1 ≤ 10 ^ T := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨n, K, h1, h2, h3, h4⟩ := cell_exists (X * 10 ^ (T+3) - 1) (by omega)
  refine ⟨n, K, h1, h2, ?_, by omega, by omega⟩
  by_contra hcon
  have h5 : 10 ^ K ≤ 10 ^ T := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : (n+1) * 10 ^ K ≤ 300 * 10 ^ T := Nat.mul_le_mul (by omega) h5
  omega

/-- The tail bound, for any parameter set whose table checks. -/
theorem tail_gen {st N uN gN cN r0 : ℕ} {Bs : List Blk} {rs : List ℕ} (hN : 0 < N)
    (hTB : tabB N cN Bs = true) (hTU : allU st Bs uN 30 rs = true) (hlen : rs.length = 270)
    (hTG : (List.range' 30 270).all (tabG st Bs gN) = true) (hr0 : 0 < r0) (hr : rnOK (N*10) r0 = true)
    {A b : ℕ} (hA : 0 < A) (hb : 0 < b) (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, N * 10 ≤ q) (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + st ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * (729/444 * (uN / 10 ^ 6 + gN / 10 ^ 6) + cN / 1000 * (4477/1000 / (r0 / 10 ^ 4))) := by
  obtain ⟨n, K, n1, n2, hK, hA1, hA2⟩ := big_cell (T := 6 + 2 * A) hA
  obtain ⟨m, K', m1, m2, hK', hb1, hb2⟩ := big_cell (T := 6 + 2 * A) hb
  set R := 6 + 2 * A + 3
  obtain ⟨rn, hrn⟩ := allU_get rs 30 n hTU n1 (by omega)
  obtain ⟨u1, u2, u3, u4⟩ := tabU_sum hrn
  have hgm : tabG st Bs gN m = true := by
    rw [List.all_eq_true] at hTG
    exact hTG m (by rw [List.mem_range'_1]; omega)
  obtain ⟨g1, g2⟩ := tabG_sum hgm
  simp only [tabB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hTB
  have hz : ∀ M < 100, (zsum M : ℝ) ≤ 4477/1000 * (131 * M * 81 ^ 2) := by
    intro M hM
    have h := zOK_true
    simp only [zOK, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
    have h2 : (1000:ℝ) * zsum M ≤ 4477 * (131 * M * 81 ^ 2) := by exact_mod_cast h M hM
    linarith
  have hlt : ∀ q ∈ D, q < N * 10 * 10 ^ A := fun q hq => by
    have h1 := Nat.le_of_dvd hA (hdA q hq)
    have h2 : A < 10 ^ A := Nat.lt_pow_self (by norm_num)
    calc q < 10 ^ A := by omega
      _ ≤ N * 10 * 10 ^ A := Nat.le_mul_of_pos_left _ (by omega)
  have key := core (I := A) (A := A * 10 ^ R) (b := b) (R := R) (r0 := (r0:ℝ)/10^4) (z := 4477/1000) hN hTB.1
    (by omega) (by omega) u3 u2 (fun B hB => ⟨(hTB.2 B hB).1.1, (hTB.2 B hB).1.2, (hTB.2 B hB).2⟩) u1 g1 u4 g2
    (by positivity) (rnOK_rpow (by omega) hr) (by norm_num) hz hK hK' hA1 hA2
    (by rw [mul_comm (10 ^ R) b]; exact hb1) (by rw [mul_comm (10 ^ R) b]; exact hb2) D (fun q hq => (hdA q hq).mul_right _) hdb hge hlt hst
  have h9 : (0:ℝ) < 9 ^ R := by positivity
  have e1 : ∑ q ∈ D, (dp (A * 10 ^ R / q - 1) : ℝ) * fp (b/q-1) = 9 ^ R * ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [dp_scale hA (hdA q hq)]; push_cast; ring
  rw [e1, rpow_scale] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) h9
  ring

/-- Tail bound that depends on the cells of `A` and `b`. -/
theorem tail_cell {st N uN gN cN r0 rn n m K K' : ℕ} {Bs : List Blk} (hN : 0 < N)
    (hTB : tabB N cN Bs = true) (hn : 0 < n) (hm : 0 < m) (hrn : tabU st Bs uN n rn = true)
    (hgm : tabG st Bs gN m = true) (hr0 : 0 < r0) (hr : rnOK (N*10) r0 = true)
    {A b : ℕ} (hA : 0 < A) (hA1 : n * 10 ^ K < A) (hA2 : A ≤ (n+1) * 10 ^ K)
    (hb1 : m * 10 ^ K' < b) (hb2 : b ≤ (m+1) * 10 ^ K')
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, N * 10 ≤ q) (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + st ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * (729/444 * (uN / 10 ^ 6 + gN / 10 ^ 6) + cN / 1000 * (4477/1000 / (r0 / 10 ^ 4))) := by
  set R := 6 + 2 * A
  obtain ⟨u1, u2, u3, u4⟩ := tabU_sum hrn
  obtain ⟨g1, g2⟩ := tabG_sum hgm
  simp only [tabB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hTB
  have hz : ∀ M < 100, (zsum M : ℝ) ≤ 4477/1000 * (131 * M * 81 ^ 2) := by
    intro M hM
    have h := zOK_true
    simp only [zOK, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
    have h2 : (1000:ℝ) * zsum M ≤ 4477 * (131 * M * 81 ^ 2) := by exact_mod_cast h M hM
    linarith
  have hlt : ∀ q ∈ D, q < N * 10 * 10 ^ A := fun q hq => by
    have h1 := Nat.le_of_dvd hA (hdA q hq)
    have h2 : A < 10 ^ A := Nat.lt_pow_self (by norm_num)
    calc q < 10 ^ A := by omega
      _ ≤ N * 10 * 10 ^ A := Nat.le_mul_of_pos_left _ (by omega)
  have hp : 0 < 10 ^ R := by positivity
  have s1 : ∀ x y k : ℕ, x * 10 ^ k < y → x * 10 ^ (k + R) < y * 10 ^ R := fun x y k h => by
    rw [show 10 ^ (k+R) = 10 ^ k * 10 ^ R from pow_add _ _ _, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h hp
  have s2 : ∀ x y k : ℕ, y ≤ x * 10 ^ k → y * 10 ^ R ≤ x * 10 ^ (k + R) := fun x y k h => by
    rw [show 10 ^ (k+R) = 10 ^ k * 10 ^ R from pow_add _ _ _, ← mul_assoc]; exact Nat.mul_le_mul_right _ h
  have key := core (I := A) (A := A * 10 ^ R) (b := b) (R := R) (K := K + R) (K' := K' + R) (r0 := (r0:ℝ)/10^4)
    (z := 4477/1000) hN hTB.1 hn hm u3 u2
    (fun B hB => ⟨(hTB.2 B hB).1.1, (hTB.2 B hB).1.2, (hTB.2 B hB).2⟩) u1 g1 u4 g2
    (by positivity) (rnOK_rpow (by omega) hr) (by norm_num) hz (by omega) (by omega) (s1 _ _ _ hA1) (s2 _ _ _ hA2)
    (by rw [mul_comm (10 ^ R) b]; exact s1 _ _ _ hb1) (by rw [mul_comm (10 ^ R) b]; exact s2 _ _ _ hb2)
    D (fun q hq => (hdA q hq).mul_right _) hdb hge hlt hst
  have h9 : (0:ℝ) < 9 ^ R := by positivity
  have e1 : ∑ q ∈ D, (dp (A * 10 ^ R / q - 1) : ℝ) * fp (b/q-1) = 9 ^ R * ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [dp_scale hA (hdA q hq)]; push_cast; ring
  rw [e1, rpow_scale] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) h9
  ring

/-! ### head terms -/

/-- sup of the digit product over `[lo, hi]`. -/
def SP : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f+1, lo, hi => if hi < lo then 0 else if hi < 10 then max 1 hi
      else max (dpn (f+1) hi) (9 * SP f (lo / 10) (hi / 10 - 1))
/-- `9^D` times the sup of `f` over `[lo, hi]`. -/
def SF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | D+1, lo, hi => if hi < lo then 0 else max (fpn (D+1) lo) (9 * SF D (lo / 10 + 1) (hi / 10))
def ccA (q G r : ℕ) : ℕ → ℕ
  | 0 => 0
  | f+1 => if (9 - f) * q % G = r then f+1 else ccA q G r f
def cc0 (M β q : ℕ) : ℕ := ccA q (Nat.gcd M (10*q)) (β % Nat.gcd M (10*q)) 9

lemma fpn_le : ∀ f p, fpn f p ≤ 9 ^ f
  | 0, p => by simp [fpn]
  | f+1, p => by
      unfold fpn; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul (fpn_le f _) (by omega)
lemma SF_le : ∀ f lo hi, SF f lo hi ≤ 9 ^ f
  | 0, _, _ => by simp [SF]
  | f+1, lo, hi => by
      unfold SF
      have h2 := SF_le f (lo/10+1) (hi/10)
      have h3 := fpn_le (f+1) lo
      rw [pow_succ] at h3 ⊢
      split_ifs <;> omega
lemma ccA_le (q G r : ℕ) : ∀ f, ccA q G r f ≤ f
  | 0 => by simp [ccA]
  | f+1 => by unfold ccA; have := ccA_le q G r f; split_ifs <;> omega

lemma dp_small {v : ℕ} (h : v < 10) : dp v ≤ max 1 v := by
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · subst h0; simp [dp_zero]
  · rw [dp_rec h0, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, dp_zero, mul_one]; exact le_max_right _ _

lemma SP_sound : ∀ f lo hi v, hi < 10 ^ f → lo ≤ v → v ≤ hi → dp v ≤ SP f lo hi
  | 0, lo, hi, v, h, h1, h2 => by
      have : v = 0 := by simp at h; omega
      subst this; simp [SP, dp_zero]
  | f+1, lo, hi, v, h, h1, h2 => by
      unfold SP
      rw [if_neg (by omega)]
      split_ifs with h3
      · exact (dp_small (by omega)).trans (by omega)
      · have hv := Nat.lt_or_ge (v/10) (hi/10)
        rcases hv with hv | hv
        · have ih := SP_sound f (lo/10) (hi/10-1) (v/10) (by rw [pow_succ] at h; omega)
            (Nat.div_le_div_right h1) (by omega)
          exact ((dp_le_div v).trans (Nat.mul_le_mul_left 9 ih)).trans (le_max_right _ _)
        · have e : v/10 = hi/10 := le_antisymm (Nat.div_le_div_right h2) hv
          rw [dpn_eq _ _ h, dp_rec (by omega : 0 < hi), dp_rec (by omega : 0 < v), e]
          exact (Nat.mul_le_mul_right _ (by omega)).trans (le_max_left _ _)

lemma SF_sound : ∀ D lo hi v, hi < 10 ^ D → lo ≤ v → v ≤ hi → 9 ^ D * fp v ≤ (SF D lo hi : ℝ)
  | 0, lo, hi, v, h, h1, h2 => by
      have : v = 0 := by simp at h; omega
      subst this; simp [SF, fp_zero]
  | D+1, lo, hi, v, h, h1, h2 => by
      unfold SF
      rw [if_neg (by omega), Nat.cast_max]
      have hv := Nat.lt_or_ge (lo/10) (v/10)
      rcases hv with hv | hv
      · have ih := SF_sound D (lo/10+1) (hi/10) (v/10) (by rw [pow_succ] at h; omega) hv (Nat.div_le_div_right h2)
        refine le_trans ?_ (le_max_right _ _)
        have := fp_le_div v
        push_cast
        calc (9:ℝ) ^ (D+1) * fp v ≤ 9 ^ (D+1) * fp (v/10) := by gcongr
          _ = 9 * (9 ^ D * fp (v/10)) := by ring
          _ ≤ _ := by gcongr
      · have e : v/10 = lo/10 := le_antisymm hv (Nat.div_le_div_right h1)
        refine le_trans ?_ (le_max_left _ _)
        rw [fpn_eq _ _ (by omega)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [fp_rec v, fp_rec lo, e]
        have h5 : ((lo % 10 : ℕ):ℝ) ≤ ((v % 10 : ℕ):ℝ) := by exact_mod_cast (by omega : lo % 10 ≤ v % 10)
        have := fp_nonneg (lo/10)
        gcongr

lemma ccA_sound (q G r : ℕ) : ∀ f t, 1 ≤ t → t ≤ 9 → t * q % G = r → 10 - t ≤ f → f ≤ 9 → 10 - t ≤ ccA q G r f
  | 0, t, h1, h2, _, h4, _ => by omega
  | f+1, t, h1, h2, h3, h4, h5 => by
      unfold ccA
      split_ifs with h
      · exact h4
      · refine ccA_sound q G r f t h1 h2 h3 ?_ (by omega)
        rcases Nat.lt_or_ge (10-t) (f+1) with h6 | h6
        · omega
        · exfalso; apply h
          have : 9 - f = t := by omega
          rw [this]; exact h3

/-- last digit of `b/q - 1`. -/
lemma last_digit0 {M β b q : ℕ} (hb : 0 < b) (hM : b % M = β % M) (hq : q ∣ b) :
    (9:ℝ) - (((b/q-1) % 10 : ℕ) : ℝ) ≤ (cc0 M β q : ℝ) := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hb
  have hx : 0 < b/q := Nat.div_pos (Nat.le_of_dvd hb hq) hq0
  rcases Nat.eq_zero_or_pos (b/q % 10) with h0 | h0
  · have : (b/q-1) % 10 = 9 := by omega
    rw [this]; norm_num
  · have h1 : (b/q-1) % 10 = b/q%10 - 1 := by omega
    set t := b/q % 10
    have ht : t ≤ 9 := by omega
    set G := Nat.gcd M (10*q)
    have hmod : t * q % G = β % G := by
      have a1 : b % G = β % G := by
        have hGM : G ∣ M := Nat.gcd_dvd_left M (10*q)
        have h := congrArg (· % G) hM
        change b % M % G = β % M % G at h
        rwa [Nat.mod_mod_of_dvd _ hGM, Nat.mod_mod_of_dvd _ hGM] at h
      rw [← a1]
      have a2 : b = 10 * q * (b/q/10) + t * q := by
        conv_lhs => rw [← Nat.div_mul_cancel hq, ← Nat.div_add_mod (b/q) 10]
        ring
      conv_rhs => rw [a2]
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_right M (10*q)
      rw [show 10 * q * (b/q/10) = G * (c * (b/q/10)) by rw [hc]; ring, Nat.mul_add_mod]
    have := ccA_sound q G (β % G) 9 t h0 ht hmod (by omega) le_rfl
    have h2 : 9 - (b/q-1) % 10 ≤ cc0 M β q := by
      rw [h1]; show 9 - (t - 1) ≤ ccA q G (β % G) 9; omega
    have h3 : (9:ℝ) - (((b/q-1) % 10 : ℕ) : ℝ) = ((9 - (b/q-1) % 10 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [h3]; exact_mod_cast h2

lemma pred_div {b q : ℕ} (hb : 0 < b) (hq : q ∣ b) : b/q - 1 = (b-1)/q := by
  obtain ⟨x, rfl⟩ := hq
  have hq0 : 0 < q := Nat.pos_of_mul_pos_right hb |> fun _ => Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  rw [Nat.mul_div_cancel_left _ hq0]
  symm
  rw [Nat.div_eq_iff hq0]
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  have : q * (y+1) = y * q + q := by ring
  constructor <;> simp <;> omega

/-- prefix cells pass to quotients. -/
lemma prefix_div {X n q k e : ℕ} (hq : 0 < q) (h1 : n * 10 ^ (k+e) ≤ X) (h2 : X < (n+1) * 10 ^ (k+e)) :
    n * 10 ^ e / q ≤ X / q / 10 ^ k ∧ X / q / 10 ^ k ≤ ((n+1) * 10 ^ e - 1) / q := by
  have hp : 0 < 10 ^ k := by positivity
  rw [Nat.div_div_eq_div_mul, mul_comm q, ← Nat.div_div_eq_div_mul]
  have a1 : n * 10 ^ e ≤ X / 10 ^ k := by
    rw [Nat.le_div_iff_mul_le hp]; calc _ = n * 10 ^ (k+e) := by rw [pow_add]; ring
      _ ≤ X := h1
  have a2 : X / 10 ^ k < (n+1) * 10 ^ e := by
    rw [Nat.div_lt_iff_lt_mul hp]; calc X < _ := h2
      _ = _ := by rw [pow_add]; ring
  exact ⟨Nat.div_le_div_right a1, Nat.div_le_div_right (by omega)⟩

def PA0 (n q : ℕ) : ℕ := SP 12 (n * 1000 / q) ((n * 1000 + 999) / q)
def FB0 (m q : ℕ) : ℕ := SF 3 (m * 100 / q / 10) ((m * 100 + 99) / q / 10)

lemma termA0 {n K A q : ℕ} (hn : n < 10 ^ 8) (hA : 0 < A) (hA1 : n * 10 ^ (K+3) < A) (hA2 : A ≤ (n+1) * 10 ^ (K+3))
    (hq : q ∣ A) : (dp (A/q-1) : ℝ) ≤ 9 ^ K * PA0 n q := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hA
  rw [pred_div hA hq]
  obtain ⟨h1, h2⟩ := prefix_div (X := A-1) (n := n) (k := K) (e := 3) hq0 (by omega) (by omega)
  have h3 := SP_sound 12 _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) h1 h2
  have e : (n+1) * 10 ^ 3 - 1 = n * 1000 + 999 := by omega
  rw [e, show (10:ℕ)^3 = 1000 by norm_num] at h3
  have h4 := (dp_le_div_pow ((A-1)/q) K).trans (Nat.mul_le_mul_left _ h3)
  unfold PA0
  exact_mod_cast h4

lemma termB0 {m s b q M β : ℕ} (hm : m < 100) (hb : 0 < b) (hb1 : m * 10 ^ (s+2) < b) (hb2 : b ≤ (m+1) * 10 ^ (s+2))
    (hM : b % M = β % M) (hq : q ∣ b) : fp (b/q-1) ≤ (cc0 M β q * FB0 m q : ℕ) / 9 ^ 4 := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hb
  have hl := last_digit0 hb hM hq
  rw [fp_rec]
  obtain ⟨h1, h2⟩ := prefix_div (X := b-1) (n := m) (k := s) (e := 2) hq0 (by omega) (by omega)
  rw [← pred_div hb hq] at h1 h2
  have h3 := SF_sound 3 (m * 100 / q / 10) ((m * 100 + 99) / q / 10) ((b/q-1)/10^s/10)
    (by have : (m * 100 + 99) / q ≤ m * 100 + 99 := Nat.div_le_self _ _
        omega)
    (Nat.div_le_div_right (by simpa using h1))
    (Nat.div_le_div_right (by have e : (m+1) * 10 ^ 2 - 1 = m * 100 + 99 := by omega
                              rw [e] at h2; exact h2))
  have h4 : fp ((b/q-1)/10) ≤ fp ((b/q-1)/10^s/10) := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]; exact fp_le_div_pow _ _
  have h5 : fp ((b/q-1)/10) ≤ (FB0 m q : ℝ) / 9 ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; unfold FB0; linarith
  have h6 := fp_nonneg ((b/q-1)/10)
  have h7 : (0:ℝ) ≤ (cc0 M β q : ℝ) := Nat.cast_nonneg _
  calc (9 - (((b/q-1) % 10 : ℕ):ℝ)) / 9 * fp ((b/q-1)/10) ≤ (cc0 M β q : ℝ) / 9 * ((FB0 m q : ℝ) / 9 ^ 3) := by
        gcongr
    _ = _ := by push_cast; ring

/-! ### fast versions for the kernel: digit products of three-digit groups from packed tables -/

def tblL : ℕ := 0xb66888dde6655443cca214400a22407e1b05a12036090120008ddf86e57a4ecfc2f47e0fc00799b05e944438d82886c0d800655684ed0e384b421c5a0b400511203f0d82d0901b048090003ccd82f4a221c6c1443606c00288901f86c168480d82404800144480fc360b42406c12024000000000000000000000000000a22407e1b05a120360901200090200701805010030080100007e1c062150460e02a0700e0006c180541203c0c0240600c0005a140460f0320a01e0500a00048100380c0280801804008000360c02a0901e0601203006000240801c060140400c02004000120400e0300a020060100200000000000000000000000000008ddf86e57a4ecfc2f47e0fc007e1c062150460e02a0700e0006e58855d263d4c424c620c4005e950498fc348a81f8540a8004ed183d4d22bc8c1a44608c003f0e0310a82307015038070002f4a824c7e1a4540fc2a054001f87018854118380a81c038000fc380c42a08c1c0540e01c000000000000000000000000000799b05e944438d82886c0d8006c180541203c0c0240600c0005e950498fc348a81f8540a800511203f0d82d0901b04809000438f0348b4258781683c07800360c02a0901e0601203006000288901f86c168480d824048001b060150480f03009018030000d8300a824078180480c018000000000000000000000000000655684ed0e384b421c5a0b4005a140460f0320a01e0500a0004ed183d4d22bc8c1a44608c00438f0348b4258781683c07800384c82bc961f46412c32064002d0a023078190500f0280500021c781a45a12c3c0b41e03c00168501183c0c82807814028000b42808c1e0641403c0a014000000000000000000000000000511203f0d82d0901b0480900048100380c02808018040080003f0e0310a8230701503807000360c02a0901e06012030060002d0a023078190500f02805000240801c060140400c020040001b060150480f0300901803000120400e0300a0200601002000090200701805010030080100000000000000000000000000003ccd82f4a221c6c1443606c00360c02a0901e06012030060002f4a824c7e1a4540fc2a05400288901f86c168480d8240480021c781a45a12c3c0b41e03c001b060150480f0300901803000144480fc360b42406c12024000d8300a824078180480c0180006c180541203c0c0240600c000000000000000000000000000288901f86c168480d82404800240801c060140400c020040001f87018854118380a81c038001b060150480f0300901803000168501183c0c8280781402800120400e0300a02006010020000d8300a824078180480c018000902007018050100300801000048100380c0280801804008000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c02004000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c02004000240801c060140400c0200401
def tblF : ℕ := 0xb66888dde6655443cca214400a22407e1b05a12036090120008ddf86e57a4ecfc2f47e0fc00799b05e944438d82886c0d800655684ed0e384b421c5a0b400511203f0d82d0901b048090003ccd82f4a221c6c1443606c00288901f86c168480d82404800144480fc360b42406c12024000000000000000000000000000a22407e1b05a120360901200090200701805010030080100007e1c062150460e02a0700e0006c180541203c0c0240600c0005a140460f0320a01e0500a00048100380c0280801804008000360c02a0901e0601203006000240801c060140400c02004000120400e0300a020060100200000000000000000000000000008ddf86e57a4ecfc2f47e0fc007e1c062150460e02a0700e0006e58855d263d4c424c620c4005e950498fc348a81f8540a8004ed183d4d22bc8c1a44608c003f0e0310a82307015038070002f4a824c7e1a4540fc2a054001f87018854118380a81c038000fc380c42a08c1c0540e01c000000000000000000000000000799b05e944438d82886c0d8006c180541203c0c0240600c0005e950498fc348a81f8540a800511203f0d82d0901b04809000438f0348b4258781683c07800360c02a0901e0601203006000288901f86c168480d824048001b060150480f03009018030000d8300a824078180480c018000000000000000000000000000655684ed0e384b421c5a0b4005a140460f0320a01e0500a0004ed183d4d22bc8c1a44608c00438f0348b4258781683c07800384c82bc961f46412c32064002d0a023078190500f0280500021c781a45a12c3c0b41e03c00168501183c0c82807814028000b42808c1e0641403c0a014000000000000000000000000000511203f0d82d0901b0480900048100380c02808018040080003f0e0310a8230701503807000360c02a0901e06012030060002d0a023078190500f02805000240801c060140400c020040001b060150480f0300901803000120400e0300a0200601002000090200701805010030080100000000000000000000000000003ccd82f4a221c6c1443606c00360c02a0901e06012030060002f4a824c7e1a4540fc2a05400288901f86c168480d8240480021c781a45a12c3c0b41e03c001b060150480f0300901803000144480fc360b42406c12024000d8300a824078180480c0180006c180541203c0c0240600c000000000000000000000000000288901f86c168480d82404800240801c060140400c020040001f87018854118380a81c038001b060150480f0300901803000168501183c0c8280781402800120400e0300a02006010020000d8300a824078180480c018000902007018050100300801000048100380c0280801804008000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tblG : ℕ := 0x10080301005018070200900002010060200a0300e0401200003018090300f048150601b000040200c040140601c08024000050280f05019078230a02d00006030120601e0902a0c0360000703815070230a8310e03f0000804018080280c03810048000090481b0902d0d83f12051000000000000000000000000000002010060200a0300e04012000040200c040140601c0802400006030120601e0902a0c0360000804018080280c038100480000a0501e0a0320f0461405a0000c060240c03c120541806c0000e0702a0e046150621c07e000100803010050180702009000012090361205a1b07e240a2000000000000000000000000000003018090300f048150601b00006030120601e0902a0c036000090481b0902d0d83f120510000c060240c03c120541806c0000f0782d0f04b168691e08700012090361205a1b07e240a2000150a83f150691f8932a0bd000180c04818078240a8300d80001b0d8511b087288bd360f30000000000000000000000000000040200c040140601c080240000804018080280c038100480000c060240c03c120541806c0001008030100501807020090000140a03c140641e08c280b4000180c04818078240a8300d80001c0e0541c08c2a0c4380fc0002010060200a0300e040120000241206c240b4360fc481440000000000000000000000000000050280f05019078230a02d0000a0501e0a0320f0461405a0000f0782d0f04b168691e087000140a03c140641e08c280b4000190c84b1907d258af320e10001e0f05a1e0962d0d23c10e0002311869230af348f54613b0002814078280c83c118501680002d168872d0e14393b5a195000000000000000000000000000006030120601e0902a0c0360000c060240c03c120541806c00012090361205a1b07e240a2000180c04818078240a8300d80001e0f05a1e0962d0d23c10e000241206c240b4360fc481440002a1507e2a0d23f1265417a0003018090300f048150601b0000361b0a23610e5117a6c1e600000000000000000000000000000703815070230a8310e03f0000e0702a0e046150621c07e000150a83f150691f8932a0bd0001c0e0541c08c2a0c4380fc0002311869230af348f54613b0002a1507e2a0d23f1265417a0003118893310f549957621b9000381c0a83811854188701f80003f1f8bd3f13b5e9b97e23700000000000000000000000000000804018080280c038100480001008030100501807020090000180c04818078240a8300d80002010060200a0300e0401200002814078280c83c118501680003018090300f048150601b0000381c0a83811854188701f800040200c040140601c08024000048240d8481686c1f8902880000000000000000000000000000090481b0902d0d83f1205100012090361205a1b07e240a20001b0d8511b087288bd360f3000241206c240b4360fc481440002d168872d0e14393b5a195000361b0a23610e5117a6c1e60003f1f8bd3f13b5e9b97e23700048240d8481686c1f89028800051288f35119579a37a22d9
def look (T v : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 10 v)) 1024
def mx (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
def dpF (v : ℕ) : ℕ :=
  cond (Nat.ble 1000 v)
    (cond (Nat.ble 1000000 v)
      (cond (Nat.ble 1000000000 v) (dpn 12 v)
        (Nat.mul (look tblL (Nat.div (Nat.div v 1000) 1000))
          (Nat.mul (look tblF (Nat.mod (Nat.div v 1000) 1000)) (look tblF (Nat.mod v 1000)))))
      (Nat.mul (look tblL (Nat.div v 1000)) (look tblF (Nat.mod v 1000))))
    (look tblL v)
def SPk (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
    (fun _ ih lo hi => cond (Nat.ble lo hi)
      (cond (Nat.ble hi 9) (mx 1 hi) (mx (dpF hi) (Nat.mul 9 (ih (Nat.div lo 10) (Nat.pred (Nat.div hi 10))))))
      0) f
def PA (n q : ℕ) : ℕ := SPk 12 (Nat.div (Nat.mul n 1000) q) (Nat.div (Nat.add (Nat.mul n 1000) 999) q)
def FBa (lo hi l1 h1 : ℕ) : ℕ :=
  mx (look tblG lo) (cond (Nat.ble l1 h1) (mx (look tblG l1) (Nat.mul 81 (SF 1 (l1 / 10 + 1) (h1 / 10)))) 0)
def FB (m q : ℕ) : ℕ :=
  FBa (Nat.div (Nat.div (Nat.mul m 100) q) 10) (Nat.div (Nat.div (Nat.add (Nat.mul m 100) 99) q) 10)
    (Nat.succ (Nat.div (Nat.div (Nat.div (Nat.mul m 100) q) 10) 10))
    (Nat.div (Nat.div (Nat.div (Nat.add (Nat.mul m 100) 99) q) 10) 10)
def ccK (q G r : ℕ) (f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun f ih => cond (Nat.beq (Nat.mod (Nat.mul (Nat.sub 9 f) q) G) r) (Nat.succ f) ih) f
def cc (M β q : ℕ) : ℕ := ccK q (Nat.gcd M (Nat.mul 10 q)) (Nat.mod β (Nat.gcd M (Nat.mul 10 q))) 9

lemma mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; simp only [Nat.add_eq, Nat.sub_eq]; omega

lemma tbl_ok : (List.range 1000).all (fun v => decide (look tblL v = dpn 3 v) &&
    decide (look tblF v = v % 10 * (v / 10 % 10) * (v / 100 % 10)) && decide (look tblG v = fpn 3 v)) = true := by
  decide +kernel
lemma tbl_get {v : ℕ} (h : v < 1000) : look tblL v = dp v ∧
    look tblF v = v % 10 * (v / 10 % 10) * (v / 100 % 10) ∧ look tblG v = fpn 3 v := by
  have h1 := tbl_ok
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1.trans (dpn_eq 3 v (by omega)), h2.1.2, h2.2⟩

lemma dp_thousand {v : ℕ} (h : 1000 ≤ v) : dp v = dp (v / 1000) * look tblF (v % 1000) := by
  rw [(tbl_get (Nat.mod_lt v (by norm_num))).2.1, dp_rec (by omega : 0 < v), dp_rec (by omega : 0 < v/10),
    dp_rec (by omega : 0 < v/10/10)]
  have e1 : v / 10 / 10 / 10 = v / 1000 := by omega
  have e2 : v % 1000 % 10 = v % 10 := by omega
  have e3 : v % 1000 / 10 % 10 = v / 10 % 10 := by omega
  have e4 : v % 1000 / 100 % 10 = v / 10 / 10 % 10 := by omega
  rw [e1, e2, e3, e4]; ring

lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma dpF_eq {v : ℕ} (h : v < 10 ^ 12) : dpF v = dp v := by
  unfold dpF
  simp only [ndiv, nmod, Nat.mul_eq]
  rcases Nat.lt_or_ge v 1000 with h1 | h1
  · have : Nat.ble 1000 v = false := by rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
    rw [this]; exact (tbl_get h1).1
  · have b1 : Nat.ble 1000 v = true := Nat.ble_eq_true_of_le h1
    rw [b1]
    rcases Nat.lt_or_ge v 1000000 with h2 | h2
    · have : Nat.ble 1000000 v = false := by rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
      rw [this, dp_thousand h1]; show look tblL (v/1000) * _ = _
      rw [(tbl_get (by omega)).1]
    · have b2 : Nat.ble 1000000 v = true := Nat.ble_eq_true_of_le h2
      rw [b2]
      rcases Nat.lt_or_ge v 1000000000 with h3 | h3
      · have : Nat.ble 1000000000 v = false := by rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
        rw [this, dp_thousand h1, dp_thousand (by omega : 1000 ≤ v/1000)]
        show look tblL (v/1000/1000) * _ = _
        rw [(tbl_get (by omega : v/1000/1000 < 1000)).1]; ring
      · have b3 : Nat.ble 1000000000 v = true := Nat.ble_eq_true_of_le h3
        rw [b3]; exact dpn_eq 12 v h

lemma SPk_eq : ∀ f lo hi, f ≤ 12 → hi < 10 ^ f → SPk f lo hi = SP f lo hi
  | 0, _, _, _, _ => rfl
  | f+1, lo, hi, hf, h => by
      show cond (Nat.ble lo hi) (cond (Nat.ble hi 9) (mx 1 hi)
        (mx (dpF hi) (Nat.mul 9 (SPk f (Nat.div lo 10) (Nat.pred (Nat.div hi 10)))))) 0 = _
      unfold SP
      simp only [ndiv, Nat.mul_eq, Nat.pred_eq_sub_one, mx_eq]
      rcases Nat.lt_or_ge hi lo with h1 | h1
      · have : Nat.ble lo hi = false := by rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
        rw [this, if_pos h1]; rfl
      · rw [Nat.ble_eq_true_of_le h1, if_neg (by omega)]
        rcases Nat.lt_or_ge hi 10 with h2 | h2
        · rw [Nat.ble_eq_true_of_le (by omega : hi ≤ 9), if_pos h2]; rfl
        · have : Nat.ble hi 9 = false := by rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
          have hb : hi < 10 ^ 12 := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hf)
          rw [this, if_neg (by omega), SPk_eq f _ _ (by omega) (by rw [pow_succ] at h; omega), dpF_eq hb, dpn_eq _ _ h]
          rfl

lemma PA_eq {n : ℕ} (q : ℕ) (hn : n < 10 ^ 8) : PA n q = PA0 n q := by
  show SPk 12 (n * 1000 / q) ((n * 1000 + 999) / q) = _
  exact SPk_eq 12 _ _ le_rfl (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

lemma FB_eq {m : ℕ} (q : ℕ) (hm : m < 100) : FB m q = FB0 m q := by
  have hi1 : (m * 100 + 99) / q / 10 < 1000 := by
    have : (m * 100 + 99) / q ≤ m * 100 + 99 := Nat.div_le_self _ _
    omega
  have hlo : m * 100 / q / 10 ≤ (m * 100 + 99) / q / 10 :=
    Nat.div_le_div_right (Nat.div_le_div_right (by omega))
  show FBa (m * 100 / q / 10) ((m * 100 + 99) / q / 10) (m * 100 / q / 10 / 10 + 1) ((m * 100 + 99) / q / 10 / 10)
    = SF 3 (m * 100 / q / 10) ((m * 100 + 99) / q / 10)
  generalize m * 100 / q / 10 = lo at *
  generalize (m * 100 + 99) / q / 10 = hi at *
  have e3 : SF 3 lo hi = max (fpn 3 lo) (9 * SF 2 (lo/10+1) (hi/10)) := by rw [SF, if_neg (by omega)]
  have e9 : ∀ v < 100, fpn 3 v = 9 * fpn 2 v := by decide +kernel
  rw [e3]
  unfold FBa
  rw [mx_eq, (tbl_get (by omega : lo < 1000)).2.2]
  congr 1
  rcases Nat.lt_or_ge (hi/10) (lo/10+1) with h1 | h1
  · have hb : Nat.ble (lo/10+1) (hi/10) = false := by
      rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
    have e2 : SF 2 (lo/10+1) (hi/10) = 0 := by rw [SF, if_pos h1]
    rw [hb, e2]; rfl
  · have e2 : SF 2 (lo/10+1) (hi/10) = max (fpn 2 (lo/10+1)) (9 * SF 1 ((lo/10+1)/10+1) (hi/10/10)) := by
      rw [SF, if_neg (by omega)]
    rw [Nat.ble_eq_true_of_le h1, e2]
    show mx _ _ = _
    rw [mx_eq, (tbl_get (by omega : lo/10+1 < 1000)).2.2, e9 _ (by omega), Nat.mul_eq]
    omega

lemma ccK_eq (q G r : ℕ) : ∀ f, ccK q G r f = ccA q G r f
  | 0 => rfl
  | f+1 => by
      show cond (Nat.beq ((9 - f) * q % G) r) (f+1) (ccK q G r f) = _
      rw [ccA, ccK_eq q G r f]
      by_cases h : (9 - f) * q % G = r
      · rw [if_pos h, h, Nat.beq_refl]; rfl
      · have : Nat.beq ((9 - f) * q % G) r = false := by
          rw [Bool.eq_false_iff]; intro hc; exact h (Nat.eq_of_beq_eq_true hc)
        rw [if_neg h, this]; rfl

lemma cc_eq (M β q : ℕ) : cc M β q = cc0 M β q := ccK_eq _ _ _ 9

lemma termA {n K A q : ℕ} (hn : n < 10 ^ 8) (hA : 0 < A) (hA1 : n * 10 ^ (K+3) < A) (hA2 : A ≤ (n+1) * 10 ^ (K+3))
    (hq : q ∣ A) : (dp (A/q-1) : ℝ) ≤ 9 ^ K * PA n q := by
  rw [PA_eq q hn]; exact termA0 hn hA hA1 hA2 hq
lemma termB {m s b q M β : ℕ} (hm : m < 100) (hb : 0 < b) (hb1 : m * 10 ^ (s+2) < b) (hb2 : b ≤ (m+1) * 10 ^ (s+2))
    (hM : b % M = β % M) (hq : q ∣ b) : fp (b/q-1) ≤ (cc M β q * FB m q : ℕ) / 9 ^ 4 := by
  rw [FB_eq q hm, cc_eq]; exact termB0 hm hb hb1 hb2 hM hq

lemma dpn_le' : ∀ f g p, p < 10 ^ g → dpn f p ≤ 9 ^ g
  | 0, g, p, _ => by simp [dpn]; exact Nat.one_le_pow _ _ (by norm_num)
  | f+1, g, p, h => by
      unfold dpn
      split_ifs with h0
      · exact Nat.one_le_pow _ _ (by norm_num)
      · rcases g with _ | g
        · simp at h; omega
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul (dpn_le' f g _ (by rw [pow_succ] at h; omega)) (by omega)
lemma SP_le' : ∀ f g lo hi, hi < 10 ^ g → SP f lo hi ≤ 9 ^ g
  | 0, g, _, _, _ => by simp [SP]; exact Nat.one_le_pow _ _ (by norm_num)
  | f+1, g, lo, hi, h => by
      unfold SP
      have h1 : 1 ≤ 9 ^ g := Nat.one_le_pow _ _ (by norm_num)
      have h3 := dpn_le' (f+1) g hi h
      split_ifs with a b
      · omega
      · rcases g with _ | g
        · simp at h ⊢; omega
        · have : 9 ≤ 9 ^ (g+1) := by rw [pow_succ]; have := Nat.one_le_pow g 9 (by norm_num); omega
          omega
      · rcases g with _ | g
        · simp at h; omega
        · have h2 := SP_le' f g (lo/10) (hi/10-1) (by rw [pow_succ] at h; omega)
          have : 9 * SP f (lo/10) (hi/10-1) ≤ 9 ^ (g+1) := by rw [pow_succ]; omega
          omega
lemma PA_le {n : ℕ} (q : ℕ) (hn : n < 1000) : PA n q ≤ 9 ^ 6 := by
  rw [PA_eq q (by omega)]
  exact SP_le' 12 6 _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
lemma FB_le {m : ℕ} (q : ℕ) (hm : m < 100) : FB m q ≤ 9 ^ 3 := by
  rw [FB_eq q hm]; exact SF_le 3 _ _
lemma cc_le (M β q : ℕ) : cc M β q ≤ 9 := by rw [cc_eq]; exact ccA_le _ _ _ 9

/-! ### packed sums -/

def pk (L : ℕ) (f : ℕ → ℕ) (J : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j ih => Nat.add ih (Nat.mul (f j) (Nat.pow 2 (Nat.mul L j)))) J

lemma pk_eq (L : ℕ) (f : ℕ → ℕ) (J : ℕ) : pk L f J = ∑ j ∈ range J, f j * 2 ^ (L * j) := by
  induction J with
  | zero => simp [pk]
  | succ J ih => rw [sum_range_succ, ← ih]; rfl

lemma packed_bits {L : ℕ} (f : ℕ → ℕ) : ∀ J, (∀ j < J, f j < 2 ^ L) →
    (∑ j ∈ range J, f j * 2 ^ (L * j) < 2 ^ (L * J)) ∧
    ∀ j < J, ∀ i < L, (∑ j ∈ range J, f j * 2 ^ (L * j)).testBit (L * j + i) = (f j).testBit i
  | 0, _ => ⟨by simp, fun j h => absurd h (by omega)⟩
  | J+1, hf => by
      obtain ⟨h1, h2⟩ := packed_bits f J (fun j hj => hf j (by omega))
      have hJ := hf J (by omega)
      rw [sum_range_succ, add_comm, mul_comm (f J)]
      refine ⟨?_, fun j hj i hi => ?_⟩
      · have h3 : 2 ^ (L * (J+1)) = 2 ^ (L * J) * 2 ^ L := by rw [← pow_add]; ring_nf
        have h4 : 2 ^ (L * J) * (f J + 1) ≤ 2 ^ (L * J) * 2 ^ L := Nat.mul_le_mul_left _ hJ
        rw [h3]; nlinarith
      · rw [Nat.testBit_two_pow_mul_add _ h1]
        rcases Nat.lt_or_ge j J with h5 | h5
        · have : L * j + i < L * J := by nlinarith
          rw [if_pos this]; exact h2 j h5 i hi
        · obtain rfl : j = J := by omega
          rw [if_neg (by omega)]
          congr 1; omega

/-- sum over cofactors with nonzero last-digit weight. -/
def addq (M β : ℕ) (F : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun q ih => cond (Nat.beq (cc M β q) 0) ih (Nat.add ih (Nat.mul (cc M β q) (F q)))) N

lemma addq_eq (M β : ℕ) (F : ℕ → ℕ) (N : ℕ) : addq M β F N = ∑ q ∈ range N, cc M β q * F q := by
  induction N with
  | zero => simp [addq]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    show cond (Nat.beq (cc M β N) 0) (addq M β F N) (addq M β F N + cc M β N * F N) = _
    rcases Nat.eq_zero_or_pos (cc M β N) with h | h
    · rw [h, zero_mul, add_zero]; rfl
    · have : Nat.beq (cc M β N) 0 = false := by
        rw [Bool.eq_false_iff]; intro hc; have := Nat.eq_of_beq_eq_true hc; omega
      rw [this]; rfl

def excE (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: t => 2 ^ ((w+1) * p + w) ||| excE w t

lemma excE_bit (w : ℕ) : ∀ (l : List ℕ) (p : ℕ), (excE w l).testBit ((w+1) * p + w) = true → p ∈ l
  | [], p, h => by simp [excE] at h
  | a :: t, p, h => by
      rw [excE, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.testBit_two_pow] at h
        have h1 : (w+1) * a + w = (w+1) * p + w := by simpa using h
        have : a = p := Nat.eq_of_mul_eq_mul_left (by omega : 0 < w+1) (by omega)
        rw [this]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (excE_bit w t p h)

/-- the generic packed check on an `X × Y` box grid, fields of `w+1` bits. -/
def packOK (w X Y N M β : ℕ) (U G : ℕ → ℕ → ℕ) (a b g : ℕ → ℕ) (l : List ℕ) : Bool :=
  decide ((addq M β (fun q => pk (w+1) (U q) X * pk ((w+1)*X) (G q) Y) N
    + (pk (w+1) a X * pk ((w+1)*X) (fun _ => 1) Y + pk (w+1) b X * pk ((w+1)*X) g Y))
    &&& (pk (w+1) (fun _ => 2 ^ w) X * pk ((w+1)*X) (fun _ => 1) Y) = excE w l)

lemma pk_mul (L X Y : ℕ) (f g : ℕ → ℕ) : pk L f X * pk (L*X) g Y =
    ∑ y ∈ range Y, (∑ x ∈ range X, f x * g y * 2 ^ (L * x)) * 2 ^ (L * X * y) := by
  rw [pk_eq, pk_eq, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun x _ => by ring

lemma packOK_sound {w X Y N M β : ℕ} {U G : ℕ → ℕ → ℕ} {a b g : ℕ → ℕ} {l : List ℕ}
    (h : packOK w X Y N M β U G a b g l = true)
    (hb : ∀ x < X, ∀ y < Y, ∑ q ∈ range N, cc M β q * (U q x * G q y) + (a x * 1 + b x * g y) < 2 ^ (w+1))
    {x y : ℕ} (hx : x < X) (hy : y < Y) (hl : x + X * y ∉ l) :
    ∑ q ∈ range N, cc M β q * (U q x * G q y) + (a x * 1 + b x * g y) < 2 ^ w := by
  have h0 := of_decide_eq_true h
  set H : ℕ → ℕ → ℕ := fun y x => ∑ q ∈ range N, cc M β q * (U q x * G q y) + (a x * 1 + b x * g y) with hH
  have e1 : addq M β (fun q => pk (w+1) (U q) X * pk ((w+1)*X) (G q) Y) N
      + (pk (w+1) a X * pk ((w+1)*X) (fun _ => 1) Y + pk (w+1) b X * pk ((w+1)*X) g Y)
      = ∑ y ∈ range Y, (∑ x ∈ range X, H y x * 2 ^ ((w+1) * x)) * 2 ^ ((w+1) * X * y) := by
    rw [addq_eq]
    simp only [pk_mul, mul_sum]
    rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [hH, add_mul, sum_mul, sum_add_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun q _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have hin : ∀ y < Y, ∀ x < X, H y x < 2 ^ (w+1) := fun y hy x hx => hb x hx y hy
  have hc1 : ∀ x < X, (fun _ => 2 ^ w * 1 : ℕ → ℕ) x < 2 ^ (w+1) := fun _ _ => by
    show 2 ^ w * 1 < 2 ^ (w+1)
    rw [mul_one]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have b1 := packed_bits (L := (w+1)*X) (fun y => ∑ x ∈ range X, H y x * 2 ^ ((w+1) * x)) Y
    (fun y hy => (packed_bits (L := w+1) (H y) X (hin y hy)).1)
  have m1 := packed_bits (L := (w+1)*X) (fun _ => ∑ x ∈ range X, (2 ^ w * 1) * 2 ^ ((w+1) * x)) Y
    (fun y hy => (packed_bits (L := w+1) (fun _ => 2 ^ w * 1) X hc1).1)
  have hpos : (w+1) * x + w < (w+1) * X := by
    have : (w+1) * (x+1) ≤ (w+1) * X := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_succ] at this; omega
  have t1 := b1.2 y hy ((w+1) * x + w) hpos
  have t2 := m1.2 y hy ((w+1) * x + w) hpos
  rw [(packed_bits (L := w+1) (H y) X (hin y hy)).2 x hx w (by omega)] at t1
  rw [(packed_bits (L := w+1) (fun _ => 2 ^ w * 1) X hc1).2 x hx w (by omega)] at t2
  have hbit : (H y x).testBit w = false := by
    by_contra hc
    have hc : (H y x).testBit w = true := by simpa using hc
    apply hl
    apply excE_bit w
    rw [← h0, Nat.testBit_and, e1, pk_mul]
    have hpe : (w+1) * (x + X * y) + w = (w+1) * X * y + ((w+1) * x + w) := by ring
    rw [hpe, t1, hc, t2, mul_one, Nat.testBit_two_pow_self]; rfl
  by_contra hcon
  have hge : 2 ^ w ≤ H y x := not_lt.mp hcon
  have hlt := hin y hy x hx
  have h1 : H y x / 2 ^ w = 1 := by
    rw [pow_succ] at hlt
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have : (H y x).testBit w = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, h1]; rfl
  rw [this] at hbit; exact Bool.noConfusion hbit

/-- case tree in the leading digits of `A`: leaves use cofactors below 200 or below 1000. -/
inductive Tr where
  | l2 (r : ℕ)
  | l1 (r : ℕ)
  | sp (a b c d e f g h i j : Tr)

def bsB : List Blk := [⟨20, 24, 15185, 65855⟩, ⟨24, 29, 18130, 55158⟩, ⟨29, 36, 22000, 45455⟩, ⟨36, 43, 26548, 37668⟩, ⟨43, 52, 31640, 31606⟩, ⟨52, 63, 37964, 26341⟩, ⟨63, 77, 45785, 21842⟩, ⟨77, 93, 55134, 18138⟩, ⟨93, 112, 65927, 15169⟩, ⟨112, 136, 79034, 12653⟩, ⟨136, 165, 95082, 10518⟩, ⟨165, 200, 114291, 8750⟩]
def rs0 : List ℕ := [256724, 264883, 273030, 281166, 289290, 297404, 305507, 313599, 321682, 329755, 337818,
  345872, 353917, 361953, 369981, 378000, 386012, 394015, 402010, 409998, 417979, 425952, 433918, 441877,
  449829, 457774, 465712, 473645, 481570, 489490, 497403, 505311, 513212, 521108, 528998, 536882, 544761,
  552634, 560502, 568364, 576221, 584074, 591921, 599763, 607600, 615432, 623260, 631083, 638901, 646714,
  654523, 662328, 670128, 677924, 685716, 693503, 701286, 709065, 716840, 724611, 732377, 740140, 747899,
  755654, 763406, 771153, 778897, 786637, 794373, 802106, 809835, 817561, 825283, 833002, 840717, 848429,
  856137, 863843, 871545, 879243, 886939, 894631, 902320, 910006, 917688, 925368, 933045, 940718, 948389,
  956056, 963721, 971383, 979042, 986698, 994351, 1002001, 1009648, 1017293, 1024935, 1032574, 1040211, 1047844,
  1055476, 1063104, 1070730, 1078353, 1085974, 1093592, 1101207, 1108821, 1116431, 1124039, 1131645, 1139248,
  1146848, 1154447, 1162042, 1169636, 1177227, 1184816, 1192402, 1199986, 1207568, 1215148, 1222725, 1230300,
  1237873, 1245443, 1253012, 1260578, 1268142, 1275703, 1283263, 1290821, 1298376, 1305929, 1313480, 1321029,
  1328576, 1336121, 1343664, 1351205, 1358744, 1366281, 1373816, 1381349, 1388880, 1396409, 1403936, 1411461,
  1418984, 1426505, 1434024, 1441542, 1449057, 1456571, 1464083, 1471593, 1479101, 1486607, 1494112, 1501614,
  1509115, 1516614, 1524112, 1531607, 1539101, 1546593, 1554083, 1561572, 1569059, 1576544, 1584027, 1591509,
  1598989, 1606467, 1613944, 1621419, 1628892, 1636364, 1643834, 1651303, 1658769, 1666235, 1673698, 1681160,
  1688621, 1696079, 1703537, 1710992, 1718447, 1725899, 1733350, 1740800, 1748248, 1755694, 1763139, 1770582,
  1778024, 1785465, 1792904, 1800341, 1807777, 1815212, 1822645, 1830076, 1837507, 1844935, 1852363, 1859788,
  1867213, 1874636, 1882057, 1889478, 1896896, 1904314, 1911730, 1919144, 1926558, 1933970, 1941380, 1948789,
  1956197, 1963604, 1971009, 1978413, 1985815, 1993216, 2000616, 2008014, 2015412, 2022808, 2030202, 2037596,
  2044988, 2052378, 2059768, 2067156, 2074543, 2081929, 2089313, 2096696, 2104078, 2111459, 2118838, 2126216,
  2133593, 2140969, 2148343, 2155717, 2163089, 2170460, 2177829, 2185198, 2192565, 2199931, 2207296, 2214660,
  2222023, 2229384, 2236744, 2244103, 2251461, 2258818, 2266174, 2273528, 2280881, 2288233, 2295585, 2302934]
def uL : List ℕ := [278057, 260999, 259312, 269243, 270427, 287963, 286026, 255831, 248932, 237588, 244974,
  247494, 260841, 246009, 233882, 240133, 236917, 214489, 219001, 227445, 232712, 235747, 232319, 241021,
  241524, 236634, 236849, 225594, 224021, 225738, 220278, 228161, 226263, 209914, 213564, 213462, 214227,
  216581, 215620, 211626, 207695, 218703, 208286, 223326, 215087, 233138, 235047, 241263, 236393, 235960,
  223663, 223153, 221196, 216974, 209840, 217065, 219860, 211200, 220335, 222732, 217572, 235575, 233765,
  229885, 218175, 231984, 215771, 234233, 230702, 221891, 221821, 213119, 219369, 219308, 216685, 222043,
  228343, 234328, 228004, 228985, 238292, 245307, 245723, 251720, 249885, 275159, 237659, 247679, 247014,
  242435, 229215, 226863, 229245, 230727, 230925, 223544, 221764, 233699, 237035, 236012, 229365, 248121,
  240536, 247245, 252571, 268100, 265851, 240582, 242275, 261530, 243261, 249056, 265658, 261738, 247234,
  236672, 234419, 237800, 241465, 239404, 237576, 245543, 246681, 252207, 249819, 269617, 270287, 265381,
  266866, 264618, 266125, 270251, 272852, 286400, 274345, 298029, 288026, 296993, 286348, 255321, 254154,
  274679, 268941, 260192, 254562, 276195, 271373, 264950, 268886, 267181, 257042, 257047, 264786, 259187,
  258033, 254537, 253399, 278809, 268905, 265388, 263845, 283450, 263039, 258182, 264115, 286705, 286872,
  299101, 281599, 274684, 286232, 292089, 285832, 266717, 269990, 279037, 285633, 274490, 281165, 274252,
  273987, 286496, 294431, 284371, 286744, 276215, 251808, 254997, 253380, 252688, 261038, 257150, 254527,
  261550, 256730, 262459, 272945, 264066, 261380, 275628, 288171, 282204, 268534, 268757, 264070, 280935,
  274634, 276397, 277771, 277077, 259506, 266140, 263834, 266621, 276214, 266811, 268106, 271728, 281256,
  283851, 275800, 276693, 276193, 274739, 269303, 282981, 275195, 280222, 286114, 283371, 241132, 226460,
  226061, 224997, 224272, 224029, 226622, 227566, 225507, 228469, 224346, 219466, 222756, 224482, 221391,
  226499, 222714, 230700, 237135, 233416, 239746, 232460, 231732, 238271, 258213, 248234, 246464, 247401,
  245142, 243386, 228513, 230360, 233272, 230004, 231548, 231880, 239548, 220112, 227218, 230257]
def gL : List ℕ := [236943, 229906, 223945, 202249, 194447, 192529, 193689, 194948, 188275, 198068, 192601,
  210389, 220958, 237404, 250387, 234976, 246327, 246453, 234215, 233787, 235126, 240107, 243394, 234654,
  231645, 248898, 247157, 230982, 214136, 227706, 226311, 228971, 223930, 243120, 248896, 239152, 228694,
  259313, 258848, 255937, 246780, 257567, 274975, 265734, 249641, 214795, 209018, 228879, 240263, 241967,
  245306, 239243, 249724, 255686, 265870, 231615, 221661, 219380, 221028, 231754, 230422, 242413, 237230,
  243009, 249349, 244775, 252626, 257134, 251072, 256868, 229183, 233443, 230687, 236593, 237056, 243813,
  253268, 250332, 236354, 240071, 239544, 230054, 243515, 231923, 228145, 233795, 230386, 219973, 221406,
  226837]
def cB : ℕ := 1390
def r0B : ℕ := 1569059
def e0B : ℕ := 19831
def rsx : ℕ → List ℕ
  | 1 => [809835, 817561, 825283, 833002, 840717, 848429, 856137, 863843, 871545, 879243, 886939, 894631,
  902320, 910006, 917688, 925368, 933045, 940718, 948389, 956056, 963721, 971383, 979042, 986698, 994351,
  1002001, 1009648, 1017293, 1024935, 1032574, 1040211, 1047844, 1055476, 1063104, 1070730, 1078353, 1085974,
  1093592, 1101207, 1108821, 1116431, 1124039, 1131645, 1139248, 1146848, 1154447, 1162042, 1169636, 1177227,
  1184816, 1192402, 1199986, 1207568, 1215148, 1222725, 1230300, 1237873, 1245443, 1253012, 1260578, 1268142,
  1275703, 1283263, 1290821, 1298376, 1305929, 1313480, 1321029, 1328576, 1336121, 1343664, 1351205, 1358744,
  1366281, 1373816, 1381349, 1388880, 1396409, 1403936, 1411461, 1418984, 1426505, 1434024, 1441542, 1449057,
  1456571, 1464083, 1471593, 1479101, 1486607, 1494112, 1501614, 1509115, 1516614, 1524112, 1531607, 1539101,
  1546593, 1554083, 1561572]
  | 2 => [1569059, 1576544, 1584027, 1591509, 1598989, 1606467, 1613944, 1621419, 1628892, 1636364, 1643834,
  1651303, 1658769, 1666235, 1673698, 1681160, 1688621, 1696079, 1703537, 1710992, 1718447, 1725899, 1733350,
  1740800, 1748248, 1755694, 1763139, 1770582, 1778024, 1785465, 1792904, 1800341, 1807777, 1815212, 1822645,
  1830076, 1837507, 1844935, 1852363, 1859788, 1867213, 1874636, 1882057, 1889478, 1896896, 1904314, 1911730,
  1919144, 1926558, 1933970, 1941380, 1948789, 1956197, 1963604, 1971009, 1978413, 1985815, 1993216, 2000616,
  2008014, 2015412, 2022808, 2030202, 2037596, 2044988, 2052378, 2059768, 2067156, 2074543, 2081929, 2089313,
  2096696, 2104078, 2111459, 2118838, 2126216, 2133593, 2140969, 2148343, 2155717, 2163089, 2170460, 2177829,
  2185198, 2192565, 2199931, 2207296, 2214660, 2222023, 2229384, 2236744, 2244103, 2251461, 2258818, 2266174,
  2273528, 2280881, 2288233, 2295585, 2302934]
  | 3 => [2310283, 2317631, 2324977, 2332323, 2339667, 2347010, 2354353, 2361694, 2369034, 2376372, 2383710,
  2391047, 2398382, 2405717, 2413050, 2420383, 2427714, 2435044, 2442373, 2449701, 2457029, 2464355, 2471680,
  2479003, 2486326, 2493648, 2500969, 2508289, 2515608, 2522925, 2530242, 2537558, 2544872, 2552186, 2559499,
  2566811, 2574121, 2581431, 2588740, 2596047, 2603354, 2610660, 2617965, 2625268, 2632571, 2639873, 2647174,
  2654474, 2661773, 2669071, 2676368, 2683664, 2690959, 2698253, 2705546, 2712838, 2720130, 2727420, 2734710,
  2741998, 2749286, 2756572, 2763858, 2771143, 2778427, 2785710, 2792992, 2800273, 2807553, 2814833, 2822111,
  2829389, 2836665, 2843941, 2851216, 2858490, 2865763, 2873035, 2880306, 2887577, 2894846, 2902115, 2909383,
  2916650, 2923916, 2931181, 2938445, 2945709, 2952971, 2960233, 2967494, 2974754, 2982013, 2989271, 2996529,
  3003785, 3011041, 3018296, 3025550, 3032804]
  | 4 => [3040056, 3047308, 3054559, 3061809, 3069058, 3076306, 3083554, 3090800, 3098046, 3105291, 3112535,
  3119779, 3127021, 3134263, 3141504, 3148745, 3155984, 3163223, 3170460, 3177697, 3184934, 3192169, 3199404,
  3206638, 3213871, 3221103, 3228335, 3235565, 3242795, 3250025, 3257253, 3264481, 3271708, 3278934, 3286159,
  3293384, 3300608, 3307831, 3315053, 3322275, 3329496, 3336716, 3343935, 3351154, 3358371, 3365588, 3372805,
  3380020, 3387235, 3394449, 3401663, 3408876, 3416087, 3423299, 3430509, 3437719, 3444928, 3452136, 3459344,
  3466551, 3473757, 3480962, 3488167, 3495371, 3502574, 3509777, 3516978, 3524180, 3531380, 3538580, 3545779,
  3552977, 3560175, 3567372, 3574568, 3581763, 3588958, 3596152, 3603346, 3610539, 3617731, 3624922, 3632113,
  3639303, 3646492, 3653681, 3660869, 3668056, 3675243, 3682429, 3689614, 3696799, 3703983, 3711166, 3718348,
  3725530, 3732712, 3739892, 3747072, 3754252]
  | 5 => [3761430, 3768608, 3775785, 3782962, 3790138, 3797313, 3804488, 3811662, 3818836, 3826008, 3833181,
  3840352, 3847523, 3854693, 3861863, 3869031, 3876200, 3883367, 3890534, 3897701, 3904866, 3912032, 3919196,
  3926360, 3933523, 3940686, 3947848, 3955009, 3962170, 3969330, 3976489, 3983648, 3990806, 3997964, 4005121,
  4012277, 4019433, 4026588, 4033743, 4040897, 4048050, 4055203, 4062355, 4069507, 4076658, 4083808, 4090958,
  4098107, 4105255, 4112403, 4119551, 4126697, 4133843, 4140989, 4148134, 4155278, 4162422, 4169565, 4176708,
  4183850, 4190991, 4198132, 4205272, 4212412, 4219551, 4226690, 4233828, 4240965, 4248102, 4255238, 4262374,
  4269509, 4276643, 4283777, 4290911, 4298043, 4305176, 4312307, 4319438, 4326569, 4333699, 4340828, 4347957,
  4355085, 4362213, 4369340, 4376467, 4383593, 4390718, 4397843, 4404968, 4412091, 4419215, 4426337, 4433459,
  4440581, 4447702, 4454823, 4461943, 4469062]
  | 6 => [4476181, 4483299, 4490417, 4497534, 4504651, 4511767, 4518883, 4525998, 4533112, 4540227, 4547340,
  4554453, 4561565, 4568677, 4575789, 4582899, 4590010, 4597120, 4604229, 4611337, 4618446, 4625553, 4632660,
  4639767, 4646873, 4653979, 4661084, 4668188, 4675292, 4682396, 4689499, 4696601, 4703703, 4710805, 4717906,
  4725006, 4732106, 4739205, 4746304, 4753402, 4760500, 4767598, 4774695, 4781791, 4788887, 4795982, 4803077,
  4810171, 4817265, 4824358, 4831451, 4838543, 4845635, 4852727, 4859817, 4866908, 4873997, 4881087, 4888176,
  4895264, 4902352, 4909439, 4916526, 4923612, 4930698, 4937784, 4944869, 4951953, 4959037, 4966120, 4973203,
  4980286, 4987368, 4994449, 5001530, 5008611, 5015691, 5022771, 5029850, 5036928, 5044006, 5051084, 5058161,
  5065238, 5072314, 5079390, 5086465, 5093540, 5100615, 5107689, 5114762, 5121835, 5128907, 5135979, 5143051,
  5150122, 5157193, 5164263, 5171332, 5178402]
  | 7 => [5185470, 5192539, 5199607, 5206674, 5213741, 5220807, 5227873, 5234939, 5242004, 5249069, 5256133,
  5263196, 5270260, 5277322, 5284385, 5291447, 5298508, 5305569, 5312630, 5319690, 5326749, 5333809, 5340867,
  5347926, 5354983, 5362041, 5369098, 5376154, 5383210, 5390266, 5397321, 5404376, 5411430, 5418484, 5425537,
  5432590, 5439643, 5446695, 5453747, 5460798, 5467849, 5474899, 5481949, 5488998, 5496047, 5503096, 5510144,
  5517192, 5524239, 5531286, 5538333, 5545379, 5552424, 5559469, 5566514, 5573558, 5580602, 5587646, 5594689,
  5601731, 5608773, 5615815, 5622856, 5629897, 5636938, 5643978, 5651017, 5658057, 5665095, 5672134, 5679172,
  5686209, 5693246, 5700283, 5707319, 5714355, 5721391, 5728426, 5735460, 5742495, 5749528, 5756562, 5763595,
  5770627, 5777659, 5784691, 5791722, 5798753, 5805784, 5812814, 5819844, 5826873, 5833902, 5840930, 5847958,
  5854986, 5862013, 5869040, 5876066, 5883092]
  | 8 => [5890118, 5897143, 5904168, 5911192, 5918217, 5925240, 5932263, 5939286, 5946309, 5953331, 5960352,
  5967374, 5974394, 5981415, 5988435, 5995454, 6002474, 6009493, 6016511, 6023529, 6030547, 6037564, 6044581,
  6051598, 6058614, 6065629, 6072645, 6079660, 6086674, 6093688, 6100702, 6107716, 6114729, 6121741, 6128753,
  6135765, 6142777, 6149788, 6156799, 6163809, 6170819, 6177828, 6184838, 6191846, 6198855, 6205863, 6212870,
  6219878, 6226885, 6233891, 6240897, 6247903, 6254908, 6261913, 6268918, 6275922, 6282926, 6289930, 6296933,
  6303936, 6310938, 6317940, 6324942, 6331943, 6338944, 6345944, 6352944, 6359944, 6366944, 6373943, 6380941,
  6387940, 6394938, 6401935, 6408932, 6415929, 6422926, 6429922, 6436917, 6443913, 6450908, 6457902, 6464897,
  6471891, 6478884, 6485877, 6492870, 6499863, 6506855, 6513847, 6520838, 6527829, 6534820, 6541810, 6548800,
  6555790, 6562779, 6569768, 6576756, 6583744]
  | 9 => [6590732, 6597720, 6604707, 6611693, 6618680, 6625666, 6632652, 6639637, 6646622, 6653606, 6660591,
  6667575, 6674558, 6681541, 6688524, 6695507, 6702489, 6709471, 6716452, 6723433, 6730414, 6737395, 6744375,
  6751354, 6758334, 6765313, 6772291, 6779270, 6786248, 6793225, 6800203, 6807180, 6814156, 6821133, 6828109,
  6835084, 6842060, 6849034, 6856009, 6862983, 6869957, 6876931, 6883904, 6890877, 6897849, 6904822, 6911793,
  6918765, 6925736, 6932707, 6939677, 6946648, 6953617, 6960587, 6967556, 6974525, 6981494, 6988462, 6995430,
  7002397, 7009364, 7016331, 7023298, 7030264, 7037230, 7044195, 7051160, 7058125, 7065090, 7072054, 7079018,
  7085981, 7092944, 7099907, 7106870, 7113832, 7120794, 7127756, 7134717, 7141678, 7148638, 7155599, 7162559,
  7169518, 7176477, 7183436, 7190395, 7197353, 7204311, 7211269, 7218226, 7225183, 7232140, 7239097, 7246053,
  7253008, 7259964, 7266919, 7273874, 7280828]
  | _ => []

def ce0 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2
  40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2
  52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (10,
  899, .l1 6583744), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846)
  (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce1 : List (ℕ × ℕ × Tr) := []
def ce2 : List (ℕ × ℕ × Tr) := []
def ce3 : List (ℕ × ℕ × Tr) := []
def ce4 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174) (.l2
  12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (20, 179, .sp (.l2
  12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174) (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2
  12749254) (.l2 12756024) (.l2 12762794)), (20, 199, .sp (.l2 14052725) (.l2 14059463) (.l2 14066201) (.l2
  14072939) (.l2 14079677) (.l2 14086414) (.l2 14093152) (.l2 14099889) (.l2 14106626) (.l2 14113363)), (10,
  499, .sp (.l2 33784842) (.l2 33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2
  33823603) (.l2 33830063) (.l2 33836523) (.l2 33842983)), (10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2
  40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l1
  40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2
  40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2
  40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351)
  (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (22, 599, .sp (.l2 40217484) (.l2 40223891)
  (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2
  40275142)), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2 46600894) (.l2
  46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2 46645423) (.l2
  46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907) (.l2 419903631) (.l2 419909356)
  (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (20, 699, .sp (.l2 46600894) (.l2 46607255)
  (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2 46645423) (.l2 46651784) (.l2
  46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2 51696204) (.l2 51702534) (.l2
  51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (20, 779, .sp (.l2 51677215) (.l2
  51683544) (.l2 51689874) (.l2 51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2
  51727853) (.sp (.l2 465560438) (.l2 465566135) (.l2 465571831) (.l2 465577527) (.l2 465583223) (.l2 465588919)
  (.l2 465594615) (.l2 465600311) (.l2 465606007) (.l2 465611703))), (10, 789, .sp (.l2 52310024) (.l2 52316351)
  (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2 52347981) (.l2 52354307) (.l2 52360633) (.l2
  52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2 52828654) (.l2 52834977) (.l2 52841301) (.l2
  52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2 52872916)), (20, 797, .sp (.l2 52816008) (.l2
  52822331) (.l2 52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2
  52866593) (.l2 52872916)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2
  52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651)
  (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2
  476991477) (.l1 476997167))), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2
  52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651)
  (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2
  476991477) (.l1 476997167))), (22, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2
  52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (10, 899, .sp (.l2
  59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2
  59291714) (.l2 59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137)
  (.l2 533712796) (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (20, 899, .sp (.l2
  59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2
  59291714) (.l2 59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137)
  (.l2 533712796) (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l2 533735431))), (10, 979, .sp (.l2
  64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2
  64312434) (.l2 64318698) (.l2 64324962)), (20, 979, .sp (.l2 64268587) (.l2 64274851) (.l2 64281115) (.l2
  64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2 64312434) (.l2 64318698) (.l1 64324962)), (10,
  989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2 64913628) (.l2 64919889) (.l2 64926150) (.l2
  64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (20, 997, .sp (.l2 65395643) (.l2 65401901) (.l2
  65408160) (.l2 65414419) (.l2 65420678) (.l2 65426936) (.l2 65433195) (.l2 65439454) (.l2 65445712) (.l2
  65451971)), (10, 998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2
  65489522) (.l2 65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2
  65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2
  65570878) (.l1 65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2
  65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.sp (.l2 590134390) (.l2 590140021)
  (.l2 590145653) (.l2 590151285) (.l2 590156916) (.l2 590162548) (.l2 590168179) (.l2 590173811) (.l2
  590179443) (.sp (.l2 5311127112) (.l2 5311132180) (.l2 5311137248) (.l2 5311142316) (.l2 5311147384) (.l2
  5311152452) (.l2 5311157520) (.l2 5311162588) (.l2 5311167656) (.sp (.l2 47795707929) (.l2 47795712490) (.l2
  47795717050) (.l2 47795721611) (.l2 47795726172) (.l2 47795730732) (.l2 47795735293) (.l2 47795739854) (.l2
  47795744414) (.l1 47795748975))))), (22, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588)
  (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (40, 999, .sp (.l2
  65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2
  65564620) (.l2 65570878) (.l2 65577136))]
def ce5 : List (ℕ × ℕ × Tr) := []
def ce6 : List (ℕ × ℕ × Tr) := []
def ce7 : List (ℕ × ℕ × Tr) := []
def ce8 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2
  40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2
  52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20,
  799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2
  52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030)
  (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 999,
  .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362)
  (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2
  65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce9 : List (ℕ × ℕ × Tr) := [(10, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2
  20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (12, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2 27305523) (.l2
  27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2 27351209)), (10,
  599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2
  40255923) (.l2 40262329) (.l2 40268735) (.l1 40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2
  40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l1
  40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057)
  (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l2
  362491411))), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2 46600894) (.l2
  46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2 46645423) (.l2
  46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2 51696204) (.l2
  51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10, 799, .sp (.l2
  52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2
  52986724) (.l2 52993047) (.l1 52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2
  52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20,
  799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2
  52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2
  59197385) (.l2 59203674) (.l2 59209963) (.l2 59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2
  59241406)), (10, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l1 59304290)), (12, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (20, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2
  59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (30, 899, .sp (.l2
  59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2
  59291714) (.l2 59298002) (.l2 59304290)), (10, 979, .sp (.l2 64268587) (.l2 64274851) (.l2 64281115) (.l2
  64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2 64312434) (.l2 64318698) (.l2 64324962)), (10,
  989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2 64913628) (.l2 64919889) (.l2 64926150) (.l2
  64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l1
  65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce10 : List (ℕ × ℕ × Tr) := []
def ce11 : List (ℕ × ℕ × Tr) := []
def ce12 : List (ℕ × ℕ × Tr) := []
def ce13 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2
  476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098)
  (.l2 476985788) (.l2 476991477) (.l2 476997167))), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112)
  (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962)
  (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2
  476985788) (.l2 476991477) (.l2 476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2
  65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20,
  999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2
  65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce14 : List (ℕ × ℕ × Tr) := []
def ce15 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174)
  (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (10, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2 27305523) (.l2
  27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2 27351209)), (10,
  499, .sp (.l2 33784842) (.l2 33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2
  33823603) (.l2 33830063) (.l2 33836523) (.l2 33842983)), (10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2
  40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l1
  40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057)
  (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l2
  362491411))), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2
  40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (30, 599, .sp (.l2 40217484) (.l2
  40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2
  40268735) (.l2 40275142)), (10, 699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2
  46626339) (.l2 46632701) (.l2 46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2
  51677215) (.l2 51683544) (.l2 51689874) (.l2 51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2
  51721523) (.l2 51727853) (.l2 51734183)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2
  52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2
  476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788)
  (.l2 476991477) (.l2 476997167))), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435)
  (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (10, 889, .sp (.l2
  58618679) (.l2 58624971) (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2
  58662721) (.l2 58669012) (.l2 58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2
  59203674) (.l2 59209963) (.l2 59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10,
  899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2
  59285426) (.l2 59291714) (.l2 59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478)
  (.l2 533707137) (.l2 533712796) (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (11, 899,
  .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426)
  (.l2 59291714) (.l2 59298002) (.l2 59304290)), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2
  59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (20,
  899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2
  59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2 59253983) (.l2
  59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (10, 979, .sp (.l2 64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2
  64299906) (.l2 64306170) (.l2 64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2 64894845) (.l2
  64901106) (.l2 64907367) (.l2 64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2
  64944933) (.l2 64951194)), (10, 998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2
  65483263) (.l2 65489522) (.l2 65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2
  65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2
  65564620) (.l2 65570878) (.sp (.l2 590134390) (.l2 590140021) (.l2 590145653) (.l2 590151285) (.l2 590156916)
  (.l2 590162548) (.l2 590168179) (.l2 590173811) (.l2 590179443) (.l2 590185074))), (20, 999, .sp (.l2
  65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2
  65564620) (.l2 65570878) (.l2 65577136))]
def ce16 : List (ℕ × ℕ × Tr) := []
def ce17 : List (ℕ × ℕ × Tr) := []
def ce18 : List (ℕ × ℕ × Tr) := [(10, 179, .l2 1411461), (10, 299, .sp (.l2 20724312) (.l2 20730926) (.l2
  20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2
  20783832)), (12, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2
  20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (10, 389, .sp (.l2 26639399) (.l2
  26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2 26672070) (.l2 26678605) (.l2 26685139) (.l2
  26691673) (.l2 26698206)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2 27305523) (.l2 27312050) (.l2
  27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2 27351209)), (10, 499, .sp (.l2
  33784842) (.l2 33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2
  33830063) (.l2 33836523) (.l2 33842983)), (10, 598, .sp (.l2 40153416) (.l2 40159823) (.l2 40166230) (.l2
  40172637) (.l2 40179044) (.l2 40185451) (.l2 40191858) (.l2 40198264) (.l2 40204671) (.l2 40211078)), (10,
  599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2
  40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822)
  (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (12, 599,
  .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923)
  (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2
  362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l2 362491411))), (20, 599, .sp
  (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907)
  (.l2 419903631) (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699,
  .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062)
  (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2
  51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10,
  789, .sp (.l2 52310024) (.l2 52316351) (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2
  52347981) (.l2 52354307) (.l2 52360633) (.l2 52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2
  52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2
  52872916)), (10, 798, .sp (.l2 52879239) (.l2 52885562) (.l2 52891885) (.l2 52898208) (.l2 52904531) (.l2
  52910854) (.l2 52917176) (.l2 52923499) (.l2 52929822) (.l2 52936144)), (10, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l1 476997167))), (11, 799, .sp (.l2 52942467) (.l2 52948790)
  (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 889, .sp (.l2 58618679) (.l2 58624971)
  (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2 58669012) (.l2
  58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2 59209963) (.l2
  59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796)
  (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (12, 899, .sp (.l2 59247695) (.l2 59253983)
  (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (20, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (10, 979, .sp (.l2 64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2
  64293642) (.l2 64299906) (.l2 64306170) (.l2 64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2
  64894845) (.l2 64901106) (.l2 64907367) (.l2 64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2
  64938672) (.l2 64944933) (.l2 64951194)), (10, 998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2
  65477005) (.l2 65483263) (.l2 65489522) (.l2 65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10,
  999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2
  65558362) (.l2 65564620) (.l2 65570878) (.l1 65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2
  65577136))]
def ce19 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2
  46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10,
  799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2
  52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2
  476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098)
  (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330)
  (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)),
  (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2
  65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce20 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174)
  (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (10, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (12, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2
  20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (10,
  389, .sp (.l2 26639399) (.l2 26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2 26672070) (.l2
  26678605) (.l2 26685139) (.l2 26691673) (.l2 26698206)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2
  27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2
  27351209)), (10, 479, .sp (.l2 32491557) (.l2 32498029) (.l2 32504502) (.l2 32510974) (.l2 32517446) (.l2
  32523919) (.l2 32530391) (.l2 32536863) (.l2 32543335) (.l2 32549807)), (10, 499, .sp (.l2 33784842) (.l2
  33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2
  33836523) (.l2 33842983)), (10, 598, .sp (.l2 40153416) (.l2 40159823) (.l2 40166230) (.l2 40172637) (.l2
  40179044) (.l2 40185451) (.l2 40191858) (.l2 40198264) (.l2 40204671) (.l2 40211078)), (10, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587)
  (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (11, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907) (.l2 419903631)
  (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2
  51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10,
  789, .sp (.l2 52310024) (.l2 52316351) (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2
  52347981) (.l2 52354307) (.l2 52360633) (.l2 52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2
  52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2
  52872916)), (10, 798, .sp (.l2 52879239) (.l2 52885562) (.l2 52891885) (.l2 52898208) (.l2 52904531) (.l2
  52910854) (.l2 52917176) (.l2 52923499) (.l2 52929822) (.l2 52936144)), (10, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l1 476997167))), (11, 799, .sp (.l2 52942467) (.l2 52948790)
  (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 889, .sp (.l2 58618679) (.l2 58624971)
  (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2 58669012) (.l2
  58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2 59209963) (.l2
  59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796)
  (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (11, 899, .sp (.l2 59247695) (.l2 59253983)
  (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (20, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2
  59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (10, 979, .sp (.l2
  64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2
  64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2
  64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10,
  998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2 65489522) (.l2
  65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l1
  65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce21 : List (ℕ × ℕ × Tr) := []
def ce22 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341)
  (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2
  476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20, 999, .sp (.l2 65520813) (.l2
  65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2
  65570878) (.l2 65577136))]
def ce23 : List (ℕ × ℕ × Tr) := []
def ce24 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341)
  (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2
  476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20, 999, .sp (.l2 65520813) (.l2
  65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2
  65570878) (.l2 65577136))]
def ce25 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174)
  (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (10, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (12, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2
  20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (10,
  389, .sp (.l2 26639399) (.l2 26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2 26672070) (.l2
  26678605) (.l2 26685139) (.l2 26691673) (.l2 26698206)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2
  27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2
  27351209)), (10, 479, .sp (.l2 32491557) (.l2 32498029) (.l2 32504502) (.l2 32510974) (.l2 32517446) (.l2
  32523919) (.l2 32530391) (.l2 32536863) (.l2 32543335) (.l2 32549807)), (10, 499, .sp (.l2 33784842) (.l2
  33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2
  33836523) (.l2 33842983)), (10, 598, .sp (.l2 40153416) (.l2 40159823) (.l2 40166230) (.l2 40172637) (.l2
  40179044) (.l2 40185451) (.l2 40191858) (.l2 40198264) (.l2 40204671) (.l2 40211078)), (10, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587)
  (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (11, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907) (.l2 419903631)
  (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2
  51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10,
  789, .sp (.l2 52310024) (.l2 52316351) (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2
  52347981) (.l2 52354307) (.l2 52360633) (.l2 52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2
  52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2
  52872916)), (10, 798, .sp (.l2 52879239) (.l2 52885562) (.l2 52891885) (.l2 52898208) (.l2 52904531) (.l2
  52910854) (.l2 52917176) (.l2 52923499) (.l2 52929822) (.l2 52936144)), (10, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l1 476997167))), (11, 799, .sp (.l2 52942467) (.l2 52948790)
  (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 889, .sp (.l2 58618679) (.l2 58624971)
  (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2 58669012) (.l2
  58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2 59209963) (.l2
  59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796)
  (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (11, 899, .sp (.l2 59247695) (.l2 59253983)
  (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (20, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2
  59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (10, 979, .sp (.l2
  64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2
  64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2
  64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10,
  998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2 65489522) (.l2
  65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l1
  65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce26 : List (ℕ × ℕ × Tr) := []
def ce27 : List (ℕ × ℕ × Tr) := []
def ce28 : List (ℕ × ℕ × Tr) := []
def ce29 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341)
  (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2
  476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20, 999, .sp (.l2 65520813) (.l2
  65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2
  65570878) (.l2 65577136))]
def ce30 : List (ℕ × ℕ × Tr) := []
def ce31 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174)
  (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (10, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (12, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2
  20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (10,
  389, .sp (.l2 26639399) (.l2 26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2 26672070) (.l2
  26678605) (.l2 26685139) (.l2 26691673) (.l2 26698206)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2
  27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2
  27351209)), (10, 479, .sp (.l2 32491557) (.l2 32498029) (.l2 32504502) (.l2 32510974) (.l2 32517446) (.l2
  32523919) (.l2 32530391) (.l2 32536863) (.l2 32543335) (.l2 32549807)), (10, 499, .sp (.l2 33784842) (.l2
  33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2
  33836523) (.l2 33842983)), (10, 598, .sp (.l2 40153416) (.l2 40159823) (.l2 40166230) (.l2 40172637) (.l2
  40179044) (.l2 40185451) (.l2 40191858) (.l2 40198264) (.l2 40204671) (.l2 40211078)), (10, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587)
  (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (11, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907) (.l2 419903631)
  (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2
  51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10,
  789, .sp (.l2 52310024) (.l2 52316351) (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2
  52347981) (.l2 52354307) (.l2 52360633) (.l2 52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2
  52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2
  52872916)), (10, 798, .sp (.l2 52879239) (.l2 52885562) (.l2 52891885) (.l2 52898208) (.l2 52904531) (.l2
  52910854) (.l2 52917176) (.l2 52923499) (.l2 52929822) (.l2 52936144)), (10, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l1 476997167))), (11, 799, .sp (.l2 52942467) (.l2 52948790)
  (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 889, .sp (.l2 58618679) (.l2 58624971)
  (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2 58669012) (.l2
  58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2 59209963) (.l2
  59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796)
  (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (11, 899, .sp (.l2 59247695) (.l2 59253983)
  (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (20, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2
  59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (10, 979, .sp (.l2
  64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2
  64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2
  64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10,
  998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2 65489522) (.l2
  65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l1
  65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce32 : List (ℕ × ℕ × Tr) := []
def ce33 : List (ℕ × ℕ × Tr) := [(10, 179, .sp (.l2 12701862) (.l2 12708633) (.l2 12715403) (.l2 12722174)
  (.l2 12728944) (.l2 12735715) (.l2 12742485) (.l2 12749254) (.l2 12756024) (.l2 12762794)), (10, 299, .sp (.l2
  20724312) (.l2 20730926) (.l2 20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2
  20770606) (.l2 20777219) (.l2 20783832)), (12, 299, .sp (.l2 20724312) (.l2 20730926) (.l2 20737540) (.l2
  20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l2 20783832)), (10,
  389, .sp (.l2 26639399) (.l2 26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2 26672070) (.l2
  26678605) (.l2 26685139) (.l2 26691673) (.l2 26698206)), (10, 399, .sp (.l2 27292469) (.l2 27298996) (.l2
  27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2
  27351209)), (10, 479, .sp (.l2 32491557) (.l2 32498029) (.l2 32504502) (.l2 32510974) (.l2 32517446) (.l2
  32523919) (.l2 32530391) (.l2 32536863) (.l2 32543335) (.l2 32549807)), (10, 499, .sp (.l2 33784842) (.l2
  33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2
  33836523) (.l2 33842983)), (10, 598, .sp (.l2 40153416) (.l2 40159823) (.l2 40166230) (.l2 40172637) (.l2
  40179044) (.l2 40185451) (.l2 40191858) (.l2 40198264) (.l2 40204671) (.l2 40211078)), (10, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2 362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587)
  (.l2 362468351) (.l2 362474116) (.l2 362479881) (.l2 362485646) (.l1 362491411))), (11, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.sp (.l2 362439527) (.l2
  362445292) (.l2 362451057) (.l2 362456822) (.l2 362462587) (.l2 362468351) (.l2 362474116) (.l2 362479881)
  (.l2 362485646) (.l2 362491411))), (30, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907) (.l2 419903631)
  (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699, .sp (.l2
  46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062) (.l2
  46645423) (.l2 46651784) (.l2 46658145)), (10, 779, .sp (.l2 51677215) (.l2 51683544) (.l2 51689874) (.l2
  51696204) (.l2 51702534) (.l2 51708864) (.l2 51715194) (.l2 51721523) (.l2 51727853) (.l2 51734183)), (10,
  789, .sp (.l2 52310024) (.l2 52316351) (.l2 52322677) (.l2 52329003) (.l2 52335329) (.l2 52341655) (.l2
  52347981) (.l2 52354307) (.l2 52360633) (.l2 52366959)), (10, 797, .sp (.l2 52816008) (.l2 52822331) (.l2
  52828654) (.l2 52834977) (.l2 52841301) (.l2 52847624) (.l2 52853947) (.l2 52860270) (.l2 52866593) (.l2
  52872916)), (10, 798, .sp (.l2 52879239) (.l2 52885562) (.l2 52891885) (.l2 52898208) (.l2 52904531) (.l2
  52910854) (.l2 52917176) (.l2 52923499) (.l2 52929822) (.l2 52936144)), (10, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l1 476997167))), (11, 799, .sp (.l2 52942467) (.l2 52948790)
  (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (12, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2 52999369)), (20, 799, .sp (.l2 52942467) (.l2
  52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2
  52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341) (.l2 476963030) (.l2 476968719) (.l2 476974409)
  (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2 476997167))), (10, 889, .sp (.l2 58618679) (.l2 58624971)
  (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2 58669012) (.l2
  58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2 59209963) (.l2
  59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.sp (.l2 533684502) (.l2 533690161) (.l2 533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796)
  (.l2 533718455) (.l2 533724114) (.l2 533729773) (.l1 533735431))), (11, 899, .sp (.l2 59247695) (.l2 59253983)
  (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2
  59304290)), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2
  59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (20, 899, .sp (.l2 59247695) (.l2
  59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2
  59298002) (.l2 59304290)), (30, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2
  59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (10, 979, .sp (.l2
  64268587) (.l2 64274851) (.l2 64281115) (.l2 64287379) (.l2 64293642) (.l2 64299906) (.l2 64306170) (.l2
  64312434) (.l2 64318698) (.l2 64324962)), (10, 989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2
  64913628) (.l2 64919889) (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10,
  998, .sp (.l2 65458229) (.l2 65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2 65489522) (.l2
  65495780) (.l2 65502038) (.l2 65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2
  65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l1
  65577136)), (20, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]
def ce34 : List (ℕ × ℕ × Tr) := []
def ce35 : List (ℕ × ℕ × Tr) := [(10, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704)
  (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (12, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (20, 599, .sp (.l2 40217484) (.l2 40223891) (.l2 40230297) (.l2
  40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2 40262329) (.l2 40268735) (.l2 40275142)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .sp (.l2 52942467) (.l2 52948790) (.l2
  52955112) (.l2 52961435) (.l2 52967757) (.l2 52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.l2
  52999369)), (20, 799, .sp (.l2 52942467) (.l2 52948790) (.l2 52955112) (.l2 52961435) (.l2 52967757) (.l2
  52974080) (.l2 52980402) (.l2 52986724) (.l2 52993047) (.sp (.l2 476945962) (.l2 476951651) (.l2 476957341)
  (.l2 476963030) (.l2 476968719) (.l2 476974409) (.l2 476980098) (.l2 476985788) (.l2 476991477) (.l2
  476997167))), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2
  65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136)), (20, 999, .sp (.l2 65520813) (.l2
  65527071) (.l2 65533330) (.l2 65539588) (.l2 65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2
  65570878) (.l2 65577136))]
def ce36 : List (ℕ × ℕ × Tr) := [(10, 199, .sp (.l2 14052725) (.l2 14059463) (.l2 14066201) (.l2 14072939)
  (.l2 14079677) (.l2 14086414) (.l2 14093152) (.l2 14099889) (.l2 14106626) (.l2 14113363)), (10, 269, .sp (.l2
  18735461) (.l2 18742107) (.l2 18748752) (.l2 18755398) (.l2 18762043) (.l2 18768689) (.l2 18775334) (.l2
  18781979) (.l2 18788624) (.l2 18795269)), (10, 289, .sp (.l2 20062425) (.l2 20069049) (.l2 20075673) (.l2
  20082297) (.l2 20088920) (.l2 20095544) (.l2 20102168) (.l2 20108791) (.l2 20115414) (.l2 20122037)), (10,
  298, .sp (.l2 20658170) (.l2 20664785) (.l2 20671399) (.l2 20678014) (.l2 20684628) (.l2 20691242) (.l2
  20697857) (.l2 20704471) (.l2 20711085) (.l2 20717699)), (10, 299, .sp (.l2 20724312) (.l2 20730926) (.l2
  20737540) (.l2 20744153) (.l2 20750767) (.l2 20757380) (.l2 20763993) (.l2 20770606) (.l2 20777219) (.l1
  20783832)), (10, 389, .sp (.l2 26639399) (.l2 26645933) (.l2 26652468) (.l2 26659002) (.l2 26665536) (.l2
  26672070) (.l2 26678605) (.l2 26685139) (.l2 26691673) (.sp (.l2 240259499) (.l2 240265379) (.l2 240271259)
  (.l2 240277138) (.l2 240283018) (.l2 240288898) (.l2 240294778) (.l2 240300658) (.l2 240306537) (.l2
  240312417))), (10, 398, .sp (.l2 27227196) (.l2 27233724) (.l2 27240252) (.l2 27246779) (.l2 27253306) (.l2
  27259834) (.l2 27266361) (.l2 27272888) (.l2 27279415) (.l2 27285942)), (10, 399, .sp (.l2 27292469) (.l2
  27298996) (.l2 27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2
  27344682) (.sp (.l2 246135923) (.l2 246141796) (.l2 246147669) (.l2 246153542) (.l2 246159415) (.l2 246165288)
  (.l2 246171161) (.l2 246177034) (.l2 246182907) (.l2 246188780))), (11, 399, .sp (.l2 27292469) (.l2 27298996)
  (.l2 27305523) (.l2 27312050) (.l2 27318576) (.l2 27325103) (.l2 27331630) (.l2 27338156) (.l2 27344682) (.l2
  27351209)), (10, 488, .sp (.l2 33073835) (.l2 33080302) (.l2 33086769) (.l2 33093236) (.l2 33099703) (.l2
  33106169) (.l2 33112636) (.l2 33119103) (.l2 33125569) (.l2 33132036)), (10, 489, .sp (.l2 33138502) (.l2
  33144969) (.l2 33151435) (.l2 33157901) (.l2 33164367) (.l2 33170833) (.l2 33177299) (.l2 33183765) (.l2
  33190231) (.sp (.l2 298739987) (.l2 298745806) (.l2 298751624) (.l2 298757443) (.l2 298763262) (.l2 298769080)
  (.l2 298774899) (.l2 298780717) (.l2 298786536) (.l2 298792355))), (11, 489, .sp (.l2 33138502) (.l2 33144969)
  (.l2 33151435) (.l2 33157901) (.l2 33164367) (.l2 33170833) (.l2 33177299) (.l2 33183765) (.l2 33190231) (.l2
  33196697)), (10, 498, .sp (.l2 33720235) (.l2 33726696) (.l2 33733157) (.l2 33739617) (.l2 33746078) (.l2
  33752539) (.l2 33759000) (.l2 33765460) (.l2 33771921) (.l2 33778381)), (10, 499, .sp (.l2 33784842) (.l2
  33791302) (.l2 33797762) (.l2 33804223) (.l2 33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2
  33836523) (.l1 33842983)), (11, 499, .sp (.l2 33784842) (.l2 33791302) (.l2 33797762) (.l2 33804223) (.l2
  33810683) (.l2 33817143) (.l2 33823603) (.l2 33830063) (.l2 33836523) (.l2 33842983)), (10, 599, .sp (.l2
  40217484) (.l2 40223891) (.l2 40230297) (.l2 40236704) (.l2 40243110) (.l2 40249517) (.l2 40255923) (.l2
  40262329) (.l2 40268735) (.l2 40275142)), (10, 689, .sp (.l2 45964540) (.l2 45970905) (.l2 45977271) (.l2
  45983637) (.l2 45990002) (.l2 45996368) (.l2 46002733) (.l2 46009098) (.l2 46015464) (.l2 46021829)), (10,
  699, .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2
  46639062) (.l2 46645423) (.l2 46651784) (.sp (.l2 419880734) (.l2 419886458) (.l2 419892183) (.l2 419897907)
  (.l2 419903631) (.l2 419909356) (.l2 419915080) (.l2 419920804) (.l2 419926529) (.l2 419932253))), (11, 699,
  .sp (.l2 46600894) (.l2 46607255) (.l2 46613617) (.l2 46619978) (.l2 46626339) (.l2 46632701) (.l2 46639062)
  (.l2 46645423) (.l2 46651784) (.l2 46658145)), (10, 799, .l1 5883092), (10, 889, .sp (.l2 58618679) (.l2
  58624971) (.l2 58631263) (.l2 58637554) (.l2 58643846) (.l2 58650138) (.l2 58656429) (.l2 58662721) (.l2
  58669012) (.l2 58675304)), (10, 898, .sp (.l2 59184808) (.l2 59191097) (.l2 59197385) (.l2 59203674) (.l2
  59209963) (.l2 59216252) (.l2 59222540) (.l2 59228829) (.l2 59235118) (.l2 59241406)), (10, 899, .sp (.l2
  59247695) (.l2 59253983) (.l2 59260272) (.l2 59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2
  59291714) (.sp (.l2 533627913) (.l2 533633572) (.l2 533639231) (.l2 533644890) (.l2 533650549) (.l2 533656207)
  (.l2 533661866) (.l2 533667525) (.l2 533673184) (.l2 533678843)) (.sp (.l2 533684502) (.l2 533690161) (.l2
  533695819) (.l2 533701478) (.l2 533707137) (.l2 533712796) (.l2 533718455) (.l2 533724114) (.l2 533729773)
  (.l1 533735431))), (11, 899, .l1 6583744), (12, 899, .sp (.l2 59247695) (.l2 59253983) (.l2 59260272) (.l2
  59266560) (.l2 59272849) (.l2 59279137) (.l2 59285426) (.l2 59291714) (.l2 59298002) (.l2 59304290)), (30,
  899, .l1 6583744), (10, 989, .sp (.l2 64894845) (.l2 64901106) (.l2 64907367) (.l2 64913628) (.l2 64919889)
  (.l2 64926150) (.l2 64932411) (.l2 64938672) (.l2 64944933) (.l2 64951194)), (10, 998, .sp (.l2 65458229) (.l2
  65464488) (.l2 65470746) (.l2 65477005) (.l2 65483263) (.l2 65489522) (.l2 65495780) (.l2 65502038) (.l2
  65508297) (.l2 65514555)), (10, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2
  65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.sp (.l2 590134390) (.l2 590140021)
  (.l2 590145653) (.l2 590151285) (.l2 590156916) (.l2 590162548) (.l2 590168179) (.l2 590173811) (.l2
  590179443) (.l2 590185074))), (11, 999, .sp (.l2 65520813) (.l2 65527071) (.l2 65533330) (.l2 65539588) (.l2
  65545846) (.l2 65552104) (.l2 65558362) (.l2 65564620) (.l2 65570878) (.l2 65577136))]

/-- residue classes `b % M = β`, limit in units of `10^-6`, exceptional boxes `(y, x, tree)`. -/
def certs : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × Tr)) := [(10, 1, 1333333, ce0), (10, 3, 1333333, ce1), (10, 7,
  1333333, ce2), (10, 9, 1333333, ce3), (20, 2, 1333333, ce4), (20, 6, 1333333, ce5), (20, 14, 1333333, ce6),
  (20, 18, 1333333, ce7), (40, 4, 1333333, ce8), (40, 12, 1333333, ce9), (40, 28, 1333333, ce10), (40, 36,
  1333333, ce11), (80, 8, 1333333, ce12), (80, 24, 1333333, ce13), (80, 56, 1333333, ce14), (80, 72, 1333333,
  ce15), (160, 16, 1333333, ce16), (160, 48, 1333333, ce17), (160, 112, 1333333, ce18), (160, 144, 1333333,
  ce19), (320, 32, 1333333, ce20), (320, 96, 1333333, ce21), (320, 224, 1333333, ce22), (320, 288, 1333333,
  ce23), (640, 64, 1333333, ce24), (640, 192, 1333333, ce25), (640, 448, 1333333, ce26), (640, 576, 1333333,
  ce27), (1280, 128, 1333333, ce28), (1280, 384, 1333333, ce29), (1280, 896, 1333333, ce30), (1280, 1152,
  1333333, ce31), (1280, 256, 1333333, ce32), (1280, 512, 1333333, ce33), (1280, 768, 1333333, ce34), (1280,
  1024, 1333333, ce35), (10, 5, 1045977, ce36)]

def rx (x : ℕ) : ℕ := (rsx (x / 100)).getD (x % 100) 0
def tu (n : ℕ) : ℕ := 729 * uL.getD (n - 30) 0 / 888 + 1 + e0B
def tg (y : ℕ) : ℕ := 729 * gL.getD (y - 10) 0 / 888 + 1
def nc (x : ℕ) : ℕ := if x < 300 then x else x / 10
def Ax (lim x : ℕ) : ℕ := 4782969 * rx x * (lim - tu (nc x)) / 10 ^ 10
def bx (x : ℕ) : ℕ := 4782969 * rx x / 10 ^ 10 + 1

def excl (k : ℕ) (l : List (ℕ × ℕ × Tr)) : List ℕ :=
  (l.filter (fun e => decide (e.2.1 / 100 = k))).map (fun e => e.2.1 % 100 + 100 * (e.1 - 10))

def gridK (k M β lim : ℕ) (l : List ℕ) : Bool :=
  packOK 43 100 90 200 M β (fun q i => PA (100*k+i) q) (fun q j => FB (10+j) q)
    (fun i => 2 ^ 43 - 1 - Ax lim (100*k+i)) (fun i => bx (100*k+i)) (fun j => tg (10+j)) l

def gridAll (k : ℕ) : Bool := certs.all (fun c => gridK k c.1 c.2.1 c.2.2.1 (excl k c.2.2.2))

def leafOK (M β y n r N num den : ℕ) : Bool :=
  decide (n < 10 ^ 8) && decide (0 < r) && rnOK n r &&
    decide (addq M β (fun q => PA n q * FB y q) N * 10 ^ 4 * den ≤ num * (4782969 * r))
def trOK (M β y T T1 : ℕ) : Tr → ℕ → Bool
  | .l2 r, n => leafOK M β y n r 200 T (10 ^ 6)
  | .l1 r, n => leafOK M β y n r 1000 T1 (10 ^ 6)
  | .sp a b c d e f g h i j, n => trOK M β y T T1 a (10*n) && trOK M β y T T1 b (10*n+1) && trOK M β y T T1 c (10*n+2)
      && trOK M β y T T1 d (10*n+3) && trOK M β y T T1 e (10*n+4) && trOK M β y T T1 f (10*n+5) && trOK M β y T T1 g (10*n+6)
      && trOK M β y T T1 h (10*n+7) && trOK M β y T T1 i (10*n+8) && trOK M β y T T1 j (10*n+9)
def dep : Tr → ℕ
  | .l2 _ => 0
  | .l1 _ => 0
  | .sp a b c d e f g h i j => dep a + dep b + dep c + dep d + dep e + dep f + dep g + dep h + dep i + dep j + 1
def boxOK (M β lim : ℕ) (e : ℕ × ℕ × Tr) : Bool :=
  decide (10 ≤ e.1) && decide (dep e.2.2 ≤ 50)
    && trOK M β e.1 (lim - tu (nc e.2.1) - tg e.1) (lim - 235000) e.2.2 e.2.1
def nocl : ℕ × ℕ × ℕ × List (ℕ × ℕ × Tr) := (1, 0, 0, [])
def treeAll (a n : ℕ) : Bool :=
  (List.range' a n).all (fun i => (certs.getD i nocl).2.2.2.all (boxOK (certs.getD i nocl).1 (certs.getD i nocl).2.1
    (certs.getD i nocl).2.2.1))

def sideX : Bool := (List.range' 100 900).all (fun x => rnOK x (rx x) && decide (0 < rx x) && decide (Ax 1333333 x < 2 ^ 43)
  && decide (bx x ≤ 2 ^ 20))
def sideY : Bool := (List.range' 10 90).all (fun y => decide (tg y ≤ 250000))
def sideU : Bool := (List.range' 30 270).all (fun n => decide (tu n ≤ 500000))
def sideC : Bool := certs.all (fun c => decide (1000000 ≤ c.2.2.1) && decide (c.2.2.1 ≤ 1333333))
def tabUB : ℕ → List ℕ → List ℕ → Bool
  | n, r :: rs, u :: us => tabU 1 bsB u n r && tabUB (n+1) rs us
  | _, _, _ => true
def tabGB : Bool := (List.range' 30 270).all (fun m => tabG 1 bsB (gL.getD ((if m < 100 then m else m / 10) - 10) 0) m)

def bsA : List Blk := [⟨100, 121, 69289, 14433⟩, ⟨121, 147, 83272, 12009⟩, ⟨147, 178, 100111, 9989⟩, ⟨178, 215, 120023, 8332⟩, ⟨215, 261, 144069, 6942⟩, ⟨261, 316, 173128, 5777⟩, ⟨316, 383, 207891, 4811⟩, ⟨383, 464, 249710, 4005⟩, ⟨464, 562, 299843, 3336⟩, ⟨562, 681, 360078, 2778⟩, ⟨681, 825, 432455, 2313⟩, ⟨825, 1000, 519457, 1926⟩]
theorem tabBA : tabB 100 1406 bsA = true := by decide +kernel
set_option maxHeartbeats 0 in
def tabUA_k : PLift (allU 1 bsA 142831 30 rs0 = true) := ⟨by decide +kernel⟩
theorem tabUA : allU 1 bsA 142831 30 rs0 = true := tabUA_k.down
set_option maxHeartbeats 0 in
def tabGA_k : PLift ((List.range' 30 270).all (tabG 1 bsA 137589) = true) := ⟨by decide +kernel⟩
theorem tabGA : (List.range' 30 270).all (tabG 1 bsA 137589) = true := tabGA_k.down
/-- cofactors `q ≥ 1000` contribute at most `47/200 A^al`. -/
theorem tailA {A b : ℕ} (hA : 0 < A) (hb : 0 < b) (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, 1000 ≤ q) (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + 1 ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ 47/200 * (A:ℝ) ^ al := by
  have h := tail_gen (by norm_num) tabBA tabUA (by decide +kernel) tabGA (r0 := 7287782) (by norm_num)
    (by decide +kernel) hA hb D hdA hdb hge hst
  refine h.trans ?_
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  rw [div_mul_eq_mul_div, mul_comm (47/200:ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) ha

set_option maxHeartbeats 0 in
def sX_k : PLift (sideX = true) := ⟨by decide +kernel⟩
theorem sX : sideX = true := sX_k.down
theorem sY : sideY = true := by decide +kernel
theorem sU : sideU = true := by decide +kernel
theorem sC : sideC = true := by decide +kernel
theorem tbBl : tabB 20 cB bsB = true := by decide +kernel
set_option maxHeartbeats 0 in
def tUl_k : PLift (tabUB 30 rs0 uL = true) := ⟨by decide +kernel⟩
theorem tUl : tabUB 30 rs0 uL = true := tUl_k.down
set_option maxHeartbeats 0 in
def tGl_k : PLift (tabGB = true) := ⟨by decide +kernel⟩
theorem tGl : tabGB = true := tGl_k.down

lemma tabUB_get : ∀ (rs us : List ℕ) (a n : ℕ), tabUB a rs us = true → a ≤ n → n < a + rs.length →
    rs.length = us.length → ∃ r, tabU 1 bsB (us.getD (n-a) 0) n r = true
  | [], us, a, n, _, h1, h2, _ => by simp at h2; omega
  | r :: rs, [], a, n, _, _, _, h => by simp at h
  | r :: rs, u :: us, a, n, h, h1, h2, h3 => by
      simp only [tabUB, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with h4 | h4
      · subst h4; exact ⟨r, by simpa using h.1⟩
      · obtain ⟨r', hr'⟩ := tabUB_get rs us (a+1) n h.2 h4 (by simp at h2; omega) (by simpa using h3)
        refine ⟨r', ?_⟩
        have : n - a = (n - (a+1)) + 1 := by omega
        rw [this, List.getD_cons_succ]; exact hr'

/-- cofactors `≥ 200`, with the cells of `A` and `b`. -/
lemma tail200 {n m K K' A b : ℕ} (n1 : 30 ≤ n) (n2 : n < 300) (m1 : 30 ≤ m) (m2 : m < 300) (hA : 0 < A)
    (hA1 : n * 10 ^ K < A) (hA2 : A ≤ (n+1) * 10 ^ K) (hb1 : m * 10 ^ K' < b) (hb2 : b ≤ (m+1) * 10 ^ K')
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) (hge : ∀ q ∈ D, 200 ≤ q) :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al * (((tu n + tg (if m < 100 then m else m / 10) : ℕ) : ℝ) / 10 ^ 6) := by
  have hlen : rs0.length = 270 := by decide +kernel
  obtain ⟨r, hr⟩ := tabUB_get rs0 uL 30 n tUl n1 (by omega) (by decide +kernel)
  have hg : tabG 1 bsB (gL.getD ((if m < 100 then m else m / 10) - 10) 0) m = true := by
    have h := tGl
    unfold tabGB at h
    rw [List.all_eq_true] at h
    exact h m (by rw [List.mem_range'_1]; omega)
  have key := tail_cell (N := 20) (r0 := r0B) (by norm_num) tbBl (by omega) (by omega) hr hg
    (by decide +kernel) (by decide +kernel) hA hA1 hA2 hb1 hb2 D hdA hdb hge (fun q _ q' _ h => h)
  refine key.trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold tu tg
  set u := uL.getD (n-30) 0
  set g := gL.getD ((if m < 100 then m else m / 10) - 10) 0
  have a1 : 729 * u < 888 * (729 * u / 888 + 1) := by omega
  have a2 : 729 * g < 888 * (729 * g / 888 + 1) := by omega
  have b1 : (729:ℝ) * u ≤ 888 * ((729 * u / 888 : ℕ) + 1) := by exact_mod_cast a1.le
  have b2 : (729:ℝ) * g ≤ 888 * ((729 * g / 888 : ℕ) + 1) := by exact_mod_cast a2.le
  have c : (cB:ℝ) / 1000 * (4477/1000 / ((r0B:ℝ) / 10 ^ 4)) / 2 ≤ (e0B:ℝ) / 10 ^ 6 := by
    norm_num [cB, r0B, e0B]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  push_cast at b1 b2 ⊢
  linarith

lemma head_sum {n K A r m s b M β N : ℕ} (hn0 : 0 < n) (hn : n < 10 ^ 8) (hr : rnOK n r = true) (hr0 : 0 < r)
    (hA : 0 < A) (hA1 : n * 10 ^ (K+3) < A) (hA2 : A ≤ (n+1) * 10 ^ (K+3))
    (hm : m < 100) (hb : 0 < b) (hb1 : m * 10 ^ (s+2) < b) (hb2 : b ≤ (m+1) * 10 ^ (s+2)) (hM : b % M = β % M)
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) (hlt : ∀ q ∈ D, q < N) :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al * (((addq M β (fun q => PA n q * FB m q) N : ℕ) : ℝ) * 10 ^ 4 / (4782969 * r)) := by
  have hw := cell_rpow hn0 hA1 hr
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  have h1 : ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      ∑ q ∈ range N, 9 ^ K / 9 ^ 4 * ((cc M β q * (PA n q * FB m q) : ℕ) : ℝ) := by
    refine le_trans (sum_le_sum fun q hq => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun q hq => mem_range.mpr (hlt q hq)) fun q _ _ => by positivity)
    have t1 := termA hn hA hA1 hA2 (hdA q hq)
    have t2 := termB hm hb hb1 hb2 hM (hdb q hq)
    calc (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (9 ^ K * PA n q) * ((cc M β q * FB m q : ℕ) / 9 ^ 4) :=
          mul_le_mul t1 t2 (fp_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  rw [← mul_sum, ← Nat.cast_sum, ← addq_eq M β (fun q => PA n q * FB m q)] at h1
  set S : ℝ := ((addq M β (fun q => PA n q * FB m q) N : ℕ) : ℝ)
  have hS : 0 ≤ S := Nat.cast_nonneg _
  refine h1.trans ?_
  calc 9 ^ K / 9 ^ 4 * S = ((r:ℝ) / 10 ^ 4 * 9 ^ (K+3)) * (S * 10 ^ 4 / (4782969 * r)) := by
        rw [pow_add]; field_simp; norm_num; ring
    _ ≤ _ := by gcongr

lemma bd_split {A b N : ℕ} {D : Finset ℕ} {h t lim : ℝ}
    (h1 : ∑ q ∈ D.filter (fun q => q < N), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * h)
    (h2 : ∑ q ∈ D.filter (fun q => ¬ q < N), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * t)
    (h3 : h + t ≤ lim) : ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * lim := by
  rw [← sum_filter_add_sum_filter_not D (fun q => q < N)]
  have : 0 ≤ (A:ℝ) ^ al := by positivity
  nlinarith

lemma leaf_head {n K A r m s b M β N num den : ℕ} (h : leafOK M β m n r N num den = true) (hn0 : 0 < n)
    (hden : 0 < den) (hA : 0 < A) (hA1 : n * 10 ^ (K+3) < A) (hA2 : A ≤ (n+1) * 10 ^ (K+3))
    (hm : m < 100) (hb : 0 < b) (hb1 : m * 10 ^ (s+2) < b) (hb2 : b ≤ (m+1) * 10 ^ (s+2)) (hM : b % M = β % M)
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) :
    ∑ q ∈ D.filter (fun q => q < N), (dp (A/q-1) : ℝ) * fp (b/q-1)
      ≤ (A:ℝ) ^ al * ((num:ℝ) / den) := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine (head_sum hn0 h1 h3 h2 hA hA1 hA2 hm hb hb1 hb2 hM _ (fun q hq => hdA q (mem_filter.mp hq).1)
    (fun q hq => hdb q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr' : (0:ℝ) < r := by exact_mod_cast h2
  have hd' : (0:ℝ) < den := by exact_mod_cast hden
  rw [div_le_div_iff₀ (by positivity) hd']
  exact_mod_cast h4

lemma tr_sound {A b m s M β T T1 : ℕ} {lim : ℝ} (hA : 0 < A) (hm : m < 100) (hb : 0 < b) (hb1 : m * 10 ^ (s+2) < b)
    (hb2 : b ≤ (m+1) * 10 ^ (s+2)) (hM : b % M = β % M)
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) (hT1 : (T1:ℝ) / 10 ^ 6 + 47/200 ≤ lim)
    (ht : ∑ q ∈ D.filter (fun q => ¬ q < 200), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * (lim - (T:ℝ) / 10 ^ 6)) :
    ∀ (t : Tr) (n K : ℕ), 0 < n → trOK M β m T T1 t n = true → dep t ≤ K →
      n * 10 ^ (K+3) < A → A ≤ (n+1) * 10 ^ (K+3) →
      ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * lim := by
  intro t
  induction t with
  | l2 r =>
    intro n K hn0 h _ h1 h2
    refine bd_split (leaf_head h hn0 (by norm_num) hA h1 h2 hm hb hb1 hb2 hM D hdA hdb) ht ?_
    push_cast; linarith
  | l1 r =>
    intro n K hn0 h _ h1 h2
    have h3 := tailA hA hb (D.filter (fun q => ¬ q < 1000)) (fun q hq => hdA q (mem_filter.mp hq).1)
      (fun q hq => hdb q (mem_filter.mp hq).1) (fun q hq => not_lt.mp (mem_filter.mp hq).2) (fun q _ q' _ h => h)
    rw [mul_comm] at h3
    refine bd_split (leaf_head h hn0 (by norm_num) hA h1 h2 hm hb hb1 hb2 hM D hdA hdb) h3 ?_
    push_cast; linarith
  | sp a b' c d e f g h i j ia ib ic id ie if' ig ih ii ij =>
    intro n K hn0 hk hdep h1 h2
    simp only [trOK, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ka, kb⟩, kc⟩, kd⟩, ke⟩, kf⟩, kg⟩, kh⟩, ki⟩, kj⟩ := hk
    simp only [dep] at hdep
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K-1, by omega⟩
    have hp : 0 < 10 ^ (K+3) := by positivity
    have e10 : 10 ^ (K+1+3) = 10 * 10 ^ (K+3) := by rw [show K+1+3 = (K+3)+1 by ring, pow_succ]; ring
    rw [e10] at h1 h2
    set v := (A-1) / 10 ^ (K+3) with hv
    have v1 : v * 10 ^ (K+3) ≤ A - 1 := Nat.div_mul_le_self _ _
    have v2 : A - 1 < (v+1) * 10 ^ (K+3) := by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hp
    have w1 : 10 * n ≤ v := by
      rw [hv, Nat.le_div_iff_mul_le hp]
      calc 10 * n * 10 ^ (K+3) = n * (10 * 10 ^ (K+3)) := by ring
        _ ≤ A - 1 := by omega
    have w2 : v < 10 * n + 10 := by
      rw [hv, Nat.div_lt_iff_lt_mul hp]
      calc A - 1 < (n+1) * (10 * 10 ^ (K+3)) := by omega
        _ = _ := by ring
    have c1 : v * 10 ^ (K+3) < A := by omega
    have c2 : A ≤ (v+1) * 10 ^ (K+3) := by omega
    have hcase : v = 10*n ∨ v = 10*n+1 ∨ v = 10*n+2 ∨ v = 10*n+3 ∨ v = 10*n+4 ∨ v = 10*n+5 ∨ v = 10*n+6
      ∨ v = 10*n+7 ∨ v = 10*n+8 ∨ v = 10*n+9 := by omega
    clear_value v
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ia _ K (by omega) ka (by omega) c1 c2
    · exact ib _ K (by omega) kb (by omega) c1 c2
    · exact ic _ K (by omega) kc (by omega) c1 c2
    · exact id _ K (by omega) kd (by omega) c1 c2
    · exact ie _ K (by omega) ke (by omega) c1 c2
    · exact if' _ K (by omega) kf (by omega) c1 c2
    · exact ig _ K (by omega) kg (by omega) c1 c2
    · exact ih _ K (by omega) kh (by omega) c1 c2
    · exact ii _ K (by omega) ki (by omega) c1 c2
    · exact ij _ K (by omega) kj (by omega) c1 c2

lemma side_x {x : ℕ} (h1 : 100 ≤ x) (h2 : x < 1000) :
    rnOK x (rx x) = true ∧ 0 < rx x ∧ Ax 1333333 x < 2 ^ 43 ∧ bx x ≤ 2 ^ 20 := by
  have h := sX
  unfold sideX at h
  rw [List.all_eq_true] at h
  have h3 := h x (by rw [List.mem_range'_1]; omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
lemma side_y {y : ℕ} (h1 : 10 ≤ y) (h2 : y < 100) : tg y ≤ 250000 := by
  have h := sY
  unfold sideY at h
  rw [List.all_eq_true] at h
  simpa using h y (by rw [List.mem_range'_1]; omega)

/-- a box that passes the packed check satisfies the integer inequality. -/
lemma grid_ineq {k M β lim i j : ℕ} {l : List ℕ} (hlim : lim ≤ 1333333) (hk1 : 1 ≤ k) (hk2 : k ≤ 9) (h : gridK k M β lim l = true)
    (hi : i < 100) (hj : j < 90) (hl : i + 100 * j ∉ l) :
    addq M β (fun q => PA (100*k+i) q * FB (10+j) q) 200 + bx (100*k+i) * tg (10+j) ≤ Ax lim (100*k+i) := by
  have hsum : ∀ x < 100, ∀ y < 90, ∑ q ∈ range 200, cc M β q * (PA (100*k+x) q * FB (10+y) q) ≤ 200 * (9 * (9^6 * 9^3)) := by
    intro x hx y hy
    calc _ ≤ ∑ q ∈ range 200, 9 * (9^6 * 9^3) := sum_le_sum fun q _ =>
            Nat.mul_le_mul (cc_le _ _ _) (Nat.mul_le_mul (PA_le q (by omega)) (FB_le q (by omega)))
      _ = _ := by simp
  have hbt : ∀ x < 100, ∀ y < 90, bx (100*k+x) * tg (10+y) ≤ 2 ^ 20 * 250000 := fun x hx y hy =>
    Nat.mul_le_mul (side_x (by omega) (by omega)).2.2.2 (side_y (by omega) (by omega))
  have key := packOK_sound h (fun x hx y hy => by
    have a1 := hsum x hx y hy
    have a2 := hbt x hx y hy
    show _ + ((2 ^ 43 - 1 - Ax lim (100*k+x)) * 1 + bx (100*k+x) * tg (10+y)) < _
    omega) hi hj hl
  have a3 : Ax lim (100*k+i) < 2 ^ 43 := by
    refine lt_of_le_of_lt ?_ (side_x (x := 100*k+i) (by omega) (by omega)).2.2.1
    unfold Ax
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  rw [addq_eq]
  have key' : ∑ q ∈ range 200, cc M β q * (PA (100*k+i) q * FB (10+j) q)
    + ((2 ^ 43 - 1 - Ax lim (100*k+i)) * 1 + bx (100*k+i) * tg (10+j)) < 2 ^ 43 := key
  omega

set_option maxHeartbeats 0 in
def g1 : PLift (gridAll 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g2 : PLift (gridAll 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g3 : PLift (gridAll 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g4 : PLift (gridAll 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g5 : PLift (gridAll 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g6 : PLift (gridAll 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g7 : PLift (gridAll 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g8 : PLift (gridAll 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def g9 : PLift (gridAll 9 = true) := ⟨by decide +kernel⟩

lemma gridAll_ok {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 9) : gridAll k = true := by
  interval_cases k
  exacts [g1.down, g2.down, g3.down, g4.down, g5.down, g6.down, g7.down, g8.down, g9.down]

set_option maxHeartbeats 0 in
def w1 : PLift (treeAll 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w2 : PLift (treeAll 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w3 : PLift (treeAll 5 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w4 : PLift (treeAll 9 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w5 : PLift (treeAll 10 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w6 : PLift (treeAll 15 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w7 : PLift (treeAll 16 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w8 : PLift (treeAll 18 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w9 : PLift (treeAll 19 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w10 : PLift (treeAll 20 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w11 : PLift (treeAll 21 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w12 : PLift (treeAll 25 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w13 : PLift (treeAll 26 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w14 : PLift (treeAll 31 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w15 : PLift (treeAll 32 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w16 : PLift (treeAll 34 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def w17 : PLift (treeAll 36 1 = true) := ⟨by decide +kernel⟩

lemma tree_piece {a n i : ℕ} (h : treeAll a n = true) (h1 : a ≤ i) (h2 : i < a + n) :
    (certs.getD i nocl).2.2.2.all (boxOK (certs.getD i nocl).1 (certs.getD i nocl).2.1 (certs.getD i nocl).2.2.1) = true := by
  unfold treeAll at h
  rw [List.all_eq_true] at h
  exact h i (by rw [List.mem_range'_1]; omega)

lemma tree_ok {i : ℕ} (hi : i < 37) :
    (certs.getD i nocl).2.2.2.all (boxOK (certs.getD i nocl).1 (certs.getD i nocl).2.1 (certs.getD i nocl).2.2.1) = true := by
  rcases Nat.lt_or_ge i 4 with h | h
  · exact tree_piece w1.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 5 with h | h
  · exact tree_piece w2.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 9 with h | h
  · exact tree_piece w3.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 10 with h | h
  · exact tree_piece w4.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 15 with h | h
  · exact tree_piece w5.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 16 with h | h
  · exact tree_piece w6.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 18 with h | h
  · exact tree_piece w7.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 19 with h | h
  · exact tree_piece w8.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 20 with h | h
  · exact tree_piece w9.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 21 with h | h
  · exact tree_piece w10.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 25 with h | h
  · exact tree_piece w11.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 26 with h | h
  · exact tree_piece w12.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 31 with h | h
  · exact tree_piece w13.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 32 with h | h
  · exact tree_piece w14.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 34 with h | h
  · exact tree_piece w15.down (by omega) (by omega)
  rcases Nat.lt_or_ge i 36 with h | h
  · exact tree_piece w16.down (by omega) (by omega)
  exact tree_piece w17.down (by omega) (by omega)

lemma final_arith {S r bb tt aa lim uu : ℝ} (hr : 0 < r) (c1 : bb * 10 ^ 10 ≥ 4782969 * r)
    (c2 : aa * 10 ^ 10 ≤ 4782969 * r * (lim - uu)) (c3 : S + bb * tt ≤ aa) (c4 : 0 ≤ tt) :
    S * 10 ^ 4 / (4782969 * r) + (uu + tt) / 10 ^ 6 ≤ lim / 10 ^ 6 := by
  have h1 : 4782969 * r * tt ≤ bb * 10 ^ 10 * tt := mul_le_mul_of_nonneg_right c1 c4
  have c5 : S * 10 ^ 10 ≤ 4782969 * r * (lim - uu - tt) := by nlinarith
  have c6 : S * 10 ^ 4 / (4782969 * r) ≤ (lim - uu - tt) / 10 ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc _ ≤ (lim - uu - tt) / 10 ^ 6 + (uu + tt) / 10 ^ 6 := by linarith
    _ = _ := by ring

lemma tu_le {n : ℕ} (h1 : 30 ≤ n) (h2 : n < 300) : tu n ≤ 500000 := by
  have h := sU
  unfold sideU at h
  rw [List.all_eq_true] at h
  simpa using h n (by rw [List.mem_range'_1]; omega)

lemma cell_gen (a : ℕ) (ha : 1 ≤ a) (M : ℕ) (h : a ≤ M) :
    ∃ n K, a ≤ n ∧ n < 10 * a ∧ n * 10 ^ K ≤ M ∧ M < (n+1) * 10 ^ K := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.lt_or_ge M (10 * a) with h1 | h1
    · exact ⟨M, 0, h, h1, by simp, by simp⟩
    · obtain ⟨n, K, h2, h3, h4, h5⟩ := ih (M/10) (by omega) (by omega)
      refine ⟨n, K+1, h2, h3, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc]; omega
      · rw [pow_succ, ← mul_assoc]; omega

lemma box_big {A b i x K : ℕ} (hi : i < 37) (x1 : 100 ≤ x) (x2 : x < 1000) (hK : 50 ≤ K)
    (hA1 : x * 10 ^ (K+3) < A) (hA2 : A ≤ (x+1) * 10 ^ (K+3)) (hb : 1001 ≤ b)
    (hM : b % (certs.getD i nocl).1 = (certs.getD i nocl).2.1 % (certs.getD i nocl).1)
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * (((certs.getD i nocl).2.2.1 : ℝ) / 10 ^ 6) := by
  have hlen : certs.length = 37 := by decide +kernel
  have hmem : certs.getD i nocl ∈ certs := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have htree := tree_ok hi
  have hside := sC
  unfold sideC at hside
  rw [List.all_eq_true] at hside
  have hl := hside _ hmem
  have hgrid := gridAll_ok (k := x/100) (by omega) (by omega)
  unfold gridAll at hgrid
  rw [List.all_eq_true] at hgrid
  have hg := hgrid _ hmem
  generalize certs.getD i nocl = c at *
  obtain ⟨M, β, lim, l⟩ := c
  simp only at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hl1, hl2⟩ := hl
  have hA : 0 < A := by omega
  -- cell of `b`
  obtain ⟨y, s, y1, y2, y3, y4⟩ := cell_gen 10 (by norm_num) (b-1) (by omega)
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 2 := by
    rcases s with _ | _ | s
    · simp at y4; omega
    · simp at y4; omega
    · exact ⟨s, rfl⟩
  have hb1 : y * 10 ^ (s+2) < b := by omega
  have hb2 : b ≤ (y+1) * 10 ^ (s+2) := by omega
  -- tail
  have hn : 30 ≤ nc x ∧ nc x < 300 := by unfold nc; split_ifs <;> omega
  have hnA : ∃ K', nc x * 10 ^ K' < A ∧ A ≤ (nc x + 1) * 10 ^ K' := by
    unfold nc
    split_ifs with h
    · exact ⟨K+3, hA1, hA2⟩
    · refine ⟨K+3+1, ?_, ?_⟩
      · refine lt_of_le_of_lt ?_ hA1
        rw [show 10 ^ (K+3+1) = 10 * 10 ^ (K+3) from pow_succ' _ _, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      · refine hA2.trans ?_
        rw [show 10 ^ (K+3+1) = 10 * 10 ^ (K+3) from pow_succ' _ _, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
  have hmB : ∃ m K', 30 ≤ m ∧ m < 300 ∧ m * 10 ^ K' < b ∧ b ≤ (m+1) * 10 ^ K' ∧ (if m < 100 then m else m / 10) = y := by
    rcases Nat.lt_or_ge y 30 with h | h
    · have hp : 0 < 10 ^ (s+1) := by positivity
      have e : 10 ^ (s+2) = 10 * 10 ^ (s+1) := by rw [pow_succ 10 (s+1)]; ring
      rw [e] at y3 y4
      set m := (b-1) / 10 ^ (s+1) with hm
      have v1 : m * 10 ^ (s+1) ≤ b - 1 := Nat.div_mul_le_self _ _
      have v2 : b - 1 < (m+1) * 10 ^ (s+1) := by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hp
      have w1 : 10 * y ≤ m := by
        rw [hm, Nat.le_div_iff_mul_le hp]; calc _ = y * (10 * 10 ^ (s+1)) := by ring
          _ ≤ _ := y3
      have w2 : m < 10 * y + 10 := by
        rw [hm, Nat.div_lt_iff_lt_mul hp]; calc b - 1 < _ := y4
          _ = _ := by ring
      refine ⟨m, s+1, by omega, by omega, by omega, by omega, ?_⟩
      rw [if_neg (by omega)]; omega
    · exact ⟨y, s+2, h, by omega, hb1, hb2, by rw [if_pos (by omega)]⟩
  obtain ⟨K1, a1, a2⟩ := hnA
  obtain ⟨m, K2, m1, m2, m3, m4, m5⟩ := hmB
  have htail := tail200 hn.1 hn.2 m1 m2 hA a1 a2 m3 m4 (D.filter (fun q => ¬ q < 200))
    (fun q hq => hdA q (mem_filter.mp hq).1) (fun q hq => hdb q (mem_filter.mp hq).1)
    (fun q hq => not_lt.mp (mem_filter.mp hq).2)
  rw [m5] at htail
  have t1 := tu_le hn.1 hn.2
  have t2 := side_y y1 (by omega)
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  by_cases hex : x % 100 + 100 * (y - 10) ∈ excl (x/100) l
  · -- exceptional box
    unfold excl at hex
    obtain ⟨e, he, hee⟩ := List.mem_map.mp hex
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    have he2 := of_decide_eq_true he2
    rw [List.all_eq_true] at htree
    have hbox := htree e he1
    obtain ⟨ey, ex, t⟩ := e
    simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at hbox hee he2
    obtain ⟨⟨b1, b2⟩, b3⟩ := hbox
    have hy : ey = y := by omega
    have hx : ex = x := by omega
    subst hy hx
    refine tr_sound hA (by omega) (by omega) hb1 hb2 hM D hdA hdb (T1 := lim - 235000) ?_ ?_ t ex K (by omega) b3
      (by omega) hA1 hA2
    · rw [Nat.cast_sub (by omega)]; push_cast; linarith
    · refine htail.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) ha)
      have : lim - tu (nc ex) - tg ey = lim - (tu (nc ex) + tg ey) := by omega
      rw [this, Nat.cast_sub (by omega : tu (nc ex) + tg ey ≤ lim)]; ring
  · -- grid box
    have key := grid_ineq hl2 (by omega) (by omega) hg (i := x % 100) (j := y - 10) (by omega) (by omega) hex
    have ex1 : 100 * (x/100) + x % 100 = x := Nat.div_add_mod x 100
    have ey1 : 10 + (y - 10) = y := by omega
    rw [ex1, ey1] at key
    obtain ⟨r1, r2, _, _⟩ := side_x x1 x2
    have hh := head_sum (N := 200) (by omega) (by omega) r1 r2 hA hA1 hA2 (by omega) (by omega) hb1 hb2 hM
      (D.filter (fun q => q < 200)) (fun q hq => hdA q (mem_filter.mp hq).1) (fun q hq => hdb q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2)
    refine bd_split hh htail ?_
    set S := addq M β (fun q => PA x q * FB y q) 200
    have hr : (0:ℝ) < rx x := by exact_mod_cast r2
    have c1 : (bx x : ℝ) * 10 ^ 10 ≥ 4782969 * rx x := by
      have : 4782969 * rx x < (4782969 * rx x / 10 ^ 10 + 1) * 10 ^ 10 := by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by norm_num)
      unfold bx; exact_mod_cast this.le
    have c2 : (Ax lim x : ℝ) * 10 ^ 10 ≤ 4782969 * rx x * (lim - tu (nc x)) := by
      have h1 : Ax lim x * 10 ^ 10 ≤ 4782969 * rx x * (lim - tu (nc x)) := Nat.div_mul_le_self _ _
      have h2 := (Nat.cast_le (α := ℝ)).mpr h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
      norm_num at h2 ⊢; exact h2
    have c3 : (S:ℝ) + bx x * tg y ≤ Ax lim x := by exact_mod_cast key
    have c4 : (0:ℝ) ≤ tg y := Nat.cast_nonneg _
    rw [Nat.cast_add]
    exact final_arith hr c1 c2 c3 c4

theorem box_main {A b i : ℕ} (hi : i < 37) (hA : 0 < A) (hb : 1001 ≤ b)
    (hM : b % (certs.getD i nocl).1 = (certs.getD i nocl).2.1 % (certs.getD i nocl).1)
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b) :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * (((certs.getD i nocl).2.2.1 : ℝ) / 10 ^ 6) := by
  have hbig : 10 ^ 60 ≤ A * 10 ^ 60 := Nat.le_mul_of_pos_left _ hA
  obtain ⟨x, K, x1, x2, x3, x4⟩ := cell_gen 100 (by norm_num) (A * 10 ^ 60 - 1) (by
    have : 101 ≤ 10 ^ 60 := by norm_num
    omega)
  have hK : 53 ≤ K := by
    by_contra hcon
    have h5 : 10 ^ K ≤ 10 ^ 52 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : (x+1) * 10 ^ K ≤ 1000 * 10 ^ 52 := Nat.mul_le_mul (by omega) h5
    have : 1000 * 10 ^ 52 < 10 ^ 60 := by norm_num
    omega
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 3 := ⟨K-3, by omega⟩
  have key := box_big hi x1 (by omega) (by omega) (by omega : x * 10 ^ (K+3) < A * 10 ^ 60) (by omega) hb hM D
    (fun q hq => (hdA q hq).mul_right _) hdb
  have h9 : (0:ℝ) < 9 ^ 60 := by positivity
  have e1 : ∑ q ∈ D, (dp (A * 10 ^ 60 / q - 1) : ℝ) * fp (b/q-1) = 9 ^ 60 * ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [dp_scale hA (hdA q hq)]; push_cast; ring
  rw [e1, rpow_scale] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) h9
  ring

def Gd (A b : ℕ) : Prop :=
  ∑ q ∈ (A.gcd b).divisors, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * (4/3)

lemma memA {A b q : ℕ} (h : q ∈ (A.gcd b).divisors) : q ∣ A := (Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_left _ _)
lemma memB {A b q : ℕ} (h : q ∈ (A.gcd b).divisors) : q ∣ b := (Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_right _ _)

/-! ### small `b` -/

def rs1 : List ℕ := [10000, 19375, 28527, 37539, 46446, 55272, 64031, 72732, 81383, 89990, 98558, 107091, 115590, 124060, 132502, 140918, 149311, 157680, 166029, 174357, 182666, 190957, 199231, 207489, 215730, 223957, 232169, 240367, 248552, 256724, 264883, 273030, 281166, 289290, 297404, 305507, 313599, 321682, 329755, 337818, 345872, 353917, 361953, 369981, 378000, 386012, 394015, 402010, 409998, 417979, 425952, 433918, 441877, 449829, 457774, 465712, 473645, 481570, 489490, 497403, 505311, 513212, 521108, 528998, 536882, 544761, 552634, 560502, 568364, 576221, 584074, 591921, 599763, 607600, 615432, 623260, 631083, 638901, 646714, 654523, 662328, 670128, 677924, 685716, 693503, 701286, 709065, 716840, 724611, 732377, 740140, 747899, 755654, 763406, 771153, 778897, 786637, 794373, 802106]
def rq (q : ℕ) : ℕ := if q < 100 then rs1.getD (q-1) 0 else rx q
def wq (q : ℕ) : ℕ := 10 ^ 10 / rq q + 1
/-- `sum_{q | b, q ≤ N} w q * 729 f(b/q-1)` -/
def smK (b : ℕ) (w : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun q ih => cond (Nat.beq (Nat.mod b (Nat.succ q)) 0)
    (Nat.add ih (Nat.mul (w (Nat.succ q)) (look tblG (Nat.pred (Nat.div b (Nat.succ q)))))) ih) N
def rqOK : Bool := (List.range' 1 999).all (fun q => rnOK q (rq q) && decide (0 < rq q))
def isEx (b : ℕ) : Bool := b % 10 == 0 || b == 2 || b == 4 || b == 6 || b == 12 || b == 24 || b == 42
def smOK : Bool := (List.range' 1 999).all (fun b => cond (isEx b) true (decide (smK b wq b * 3 ≤ 4 * 10 ^ 6 * 729)))
def exOK : Bool := [4, 6, 12, 24, 42].all (fun b => (List.range' 10 90).all (fun n =>
  decide (smK b (PA n) b * 10 ^ 4 * 3 ≤ 4 * (729 * 729 * rq n))))

set_option maxHeartbeats 0 in
def rqOK_true_k : PLift (rqOK = true) := ⟨by decide +kernel⟩
theorem rqOK_true : rqOK = true := rqOK_true_k.down
set_option maxHeartbeats 0 in
def smOK_true_k : PLift (smOK = true) := ⟨by decide +kernel⟩
theorem smOK_true : smOK = true := smOK_true_k.down
set_option maxHeartbeats 0 in
def exOK_true_k : PLift (exOK = true) := ⟨by decide +kernel⟩
theorem exOK_true : exOK = true := exOK_true_k.down

lemma smK_eq (b : ℕ) (w : ℕ → ℕ) (N : ℕ) : smK b w N =
    ∑ q ∈ range N, if b % (q+1) = 0 then w (q+1) * look tblG (b/(q+1) - 1) else 0 := by
  induction N with
  | zero => simp [smK]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    show cond (Nat.beq (b % (N+1)) 0) (smK b w N + w (N+1) * look tblG (b/(N+1) - 1)) (smK b w N) = _
    split_ifs with h
    · rw [h]; rfl
    · have : Nat.beq (b % (N+1)) 0 = false := by
        rw [Bool.eq_false_iff]; intro hc; exact h (Nat.eq_of_beq_eq_true hc)
      rw [this]; rfl

lemma rq_ok {q : ℕ} (h1 : 1 ≤ q) (h2 : q < 1000) : rnOK q (rq q) = true ∧ 0 < rq q := by
  have h := rqOK_true
  unfold rqOK at h
  rw [List.all_eq_true] at h
  simpa using h q (by rw [List.mem_range'_1]; omega)

/-- divisor sums against `smK`. -/
lemma sm_sum {b : ℕ} (hb : 0 < b) (hb2 : b < 1000) (w : ℕ → ℕ) {a c : ℝ} (hc : 0 ≤ c)
    (D : Finset ℕ) (hdb : ∀ q ∈ D, q ∣ b) (F : ℕ → ℝ) (hF : ∀ q ∈ D, F q ≤ c * w q) (hF0 : ∀ q, 0 ≤ F q)
    (h : c * (smK b w b : ℝ) ≤ a * 729) : ∑ q ∈ D, F q * fp (b/q-1) ≤ a := by
  have hq1 : ∀ q ∈ D, 1 ≤ q ∧ q ≤ b := fun q hq => ⟨Nat.pos_of_dvd_of_pos (hdb q hq) hb, Nat.le_of_dvd hb (hdb q hq)⟩
  have h1 : ∑ q ∈ D, F q * fp (b/q-1) ≤ ∑ q ∈ D, c / 729 * ((w q * look tblG (b/q-1) : ℕ):ℝ) := by
    refine sum_le_sum fun q hq => ?_
    have hlt : b/q - 1 < 1000 := by have := Nat.div_le_self b q; omega
    rw [(tbl_get hlt).2.2, Nat.cast_mul, fpn_eq 3 _ (by omega)]
    calc F q * fp (b/q-1) ≤ c * w q * fp (b/q-1) := mul_le_mul_of_nonneg_right (hF q hq) (fp_nonneg _)
      _ = _ := by ring
  have h2 : ∑ q ∈ D, c / 729 * ((w q * look tblG (b/q-1) : ℕ):ℝ) ≤ c / 729 * (smK b w b : ℝ) := by
    rw [← mul_sum, smK_eq, ← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    norm_cast
    have e : ∑ q ∈ range b, (if b % (q+1) = 0 then w (q+1) * look tblG (b/(q+1) - 1) else 0)
        = ∑ q ∈ Ico 1 (b+1), (if b % q = 0 then w q * look tblG (b/q - 1) else 0) := by
      rw [sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel]
      exact sum_congr rfl fun q _ => by rw [add_comm 1 q]
    rw [e]
    calc ∑ q ∈ D, w q * look tblG (b/q-1) = ∑ q ∈ D, (if b % q = 0 then w q * look tblG (b/q - 1) else 0) :=
          sum_congr rfl fun q hq => by rw [if_pos (Nat.mod_eq_zero_of_dvd (hdb q hq))]
      _ ≤ _ := sum_le_sum_of_subset (fun q hq => by rw [mem_Ico]; have := hq1 q hq; omega)
  refine h1.trans (h2.trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; exact h

lemma dp_quot_le {A q : ℕ} (hA : 0 < A) (hq : q ∣ A) : (dp (A/q-1) : ℝ) * (q:ℝ) ^ al ≤ (A:ℝ) ^ al := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hA
  have hx : 0 < A/q := Nat.div_pos (Nat.le_of_dvd hA hq) hq0
  have h := dp_le_rpow (A/q-1)
  have e : ((A/q-1 : ℕ):ℝ) + 1 = ((A/q:ℕ):ℝ) := by exact_mod_cast Nat.sub_add_cancel hx
  rw [e] at h
  calc _ ≤ ((A/q:ℕ):ℝ) ^ al * (q:ℝ) ^ al := by gcongr
    _ = (A:ℝ) ^ al := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; exact_mod_cast Nat.div_mul_cancel hq

lemma good_small {A b : ℕ} (hA : 0 < A) (hb : 0 < b) (hb2 : b < 1000) (hex : isEx b = false) : Gd A b := by
  have h := smOK_true
  unfold smOK at h
  rw [List.all_eq_true] at h
  have h1 := h b (by rw [List.mem_range'_1]; omega)
  rw [hex] at h1
  have h2 : smK b wq b * 3 ≤ 4 * 10 ^ 6 * 729 := of_decide_eq_true h1
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  refine sm_sum hb hb2 wq (c := (A:ℝ) ^ al / 10 ^ 6) (by positivity) _ (fun q hq => memB hq)
    (fun q => (dp (A/q-1) : ℝ)) (fun q hq => ?_) (fun q => by positivity) ?_
  · have hq0 : 0 < q := Nat.pos_of_dvd_of_pos (memB hq) hb
    have hq1 : q < 1000 := lt_of_le_of_lt (Nat.le_of_dvd hb (memB hq)) hb2
    obtain ⟨r1, r2⟩ := rq_ok hq0 hq1
    have h3 := rnOK_rpow hq0 r1
    have h4 := dp_quot_le hA (memA hq)
    have hr : (0:ℝ) < rq q := by exact_mod_cast r2
    have h5 : (10:ℝ) ^ 10 ≤ wq q * rq q := by
      have : 10 ^ 10 < (10 ^ 10 / rq q + 1) * rq q := by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add r2
      unfold wq; exact_mod_cast this.le
    have h6 : (dp (A/q-1) : ℝ) * (rq q / 10 ^ 4) ≤ (A:ℝ) ^ al :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
    have h7 : (dp (A/q-1) : ℝ) * 10 ^ 10 ≤ (dp (A/q-1) : ℝ) * (wq q * rq q) := by gcongr
    have h8 : (dp (A/q-1) : ℝ) * (wq q * rq q) ≤ (A:ℝ) ^ al * wq q * 10 ^ 4 := by
      have : (0:ℝ) ≤ wq q := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right h6 this
      calc _ = (dp (A/q-1) : ℝ) * (rq q / 10 ^ 4) * wq q * 10 ^ 4 := by ring
        _ ≤ _ := by gcongr
    have h9 := h7.trans h8
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have h3 : (smK b wq b : ℝ) * 3 ≤ 4 * 10 ^ 6 * 729 := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

lemma descale {A b R : ℕ} {c : ℝ} (hA : 0 < A) (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A)
    (key : ∑ q ∈ D, (dp (A * 10 ^ R / q - 1) : ℝ) * fp (b/q-1) ≤ ((A * 10 ^ R : ℕ):ℝ) ^ al * c) :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * c := by
  have h9 : (0:ℝ) < 9 ^ R := by positivity
  have e1 : ∑ q ∈ D, (dp (A * 10 ^ R / q - 1) : ℝ) * fp (b/q-1) = 9 ^ R * ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [dp_scale hA (hdA q hq)]; push_cast; ring
  rw [e1, rpow_scale] at key
  exact le_of_mul_le_mul_left (key.trans (le_of_eq (by ring))) h9

lemma good_ex {A b : ℕ} (hA : 0 < A) (hex : b ∈ [4, 6, 12, 24, 42]) : Gd A b := by
  have hb : 0 < b ∧ b < 1000 := by simp at hex; omega
  unfold Gd
  refine descale (R := 10) hA _ (fun q hq => memA hq) ?_
  have hbig : 10 ^ 10 ≤ A * 10 ^ 10 := Nat.le_mul_of_pos_left _ hA
  obtain ⟨n, K, n1, n2, n3, n4⟩ := cell_gen 10 (by norm_num) (A * 10 ^ 10 - 1) (by omega)
  have hK : 3 ≤ K := by
    by_contra hcon
    have h5 : 10 ^ K ≤ 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : (n+1) * 10 ^ K ≤ 100 * 10 ^ 2 := Nat.mul_le_mul (by omega) h5
    omega
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 3 := ⟨K-3, by omega⟩
  have hA' : 0 < A * 10 ^ 10 := by omega
  have hA1 : n * 10 ^ (K+3) < A * 10 ^ 10 := by omega
  have hA2 : A * 10 ^ 10 ≤ (n+1) * 10 ^ (K+3) := by omega
  have h := exOK_true
  unfold exOK at h
  rw [List.all_eq_true] at h
  have h1 := h b hex
  rw [List.all_eq_true] at h1
  have h2 : smK b (PA n) b * 10 ^ 4 * 3 ≤ 4 * (729 * 729 * rq n) :=
    of_decide_eq_true (h1 n (by rw [List.mem_range'_1]; omega))
  obtain ⟨r1, r2⟩ := rq_ok (q := n) (by omega) (by omega)
  have hw := cell_rpow (by omega) hA1 r1
  refine sm_sum hb.1 hb.2 (PA n) (c := 9 ^ K) (by positivity) _ (fun q hq => memB hq)
    (fun q => (dp (A * 10 ^ 10/q-1) : ℝ))
    (fun q hq => termA (by omega) hA' hA1 hA2 ((memA hq).mul_right _)) (fun q => by positivity) ?_
  have h3 : (smK b (PA n) b : ℝ) * 10 ^ 4 * 3 ≤ 4 * (729 * 729 * rq n) := by exact_mod_cast h2
  have h9 : (0:ℝ) < 9 ^ K := by positivity
  calc (9:ℝ) ^ K * (smK b (PA n) b : ℝ) ≤ 9 ^ K * (4 * (729 * 729 * rq n) / 3 / 10 ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ h9.le
        rw [div_div, le_div_iff₀ (by norm_num)]; linarith
    _ = ((rq n:ℝ) / 10 ^ 4 * 9 ^ (K+3)) * (4/3) * 729 := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

/-! ### `b = 2`, where equality occurs -/

lemma low {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hk : 1 ≤ k) (h : r ^ 131 ≤ (k:ℝ) ^ 125) : r ≤ (k:ℝ) ^ al :=
  le_rpow_al hr (by exact_mod_cast hk) h

lemma two_key (c : ℕ) (hc : 1 ≤ c) : 8 * (dp (2*c-1) : ℝ) + 9 * dp (c-1) ≤ 12 * ((2*c : ℕ):ℝ) ^ al := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    obtain ⟨a, d, hd, rfl⟩ : ∃ a d, d < 10 ∧ c = 10 * a + d + 1 := ⟨(c-1)/10, (c-1)%10, by omega, by omega⟩
    have e1 : 10 * a + d + 1 - 1 = 10 * a + d := by omega
    have e2 : 2 * (10 * a + d + 1) - 1 = 20 * a + 2 * d + 1 := by omega
    rw [e1, e2]
    -- scaling bound: `k * y ≤ 2c` gives `r * y^al ≤ (2c)^al`
    have sc : ∀ (k y : ℕ) (r : ℝ), 0 ≤ r → 1 ≤ k → r ^ 131 ≤ (k:ℝ) ^ 125 → k * y ≤ 2 * (10 * a + d + 1) →
        r * (y:ℝ) ^ al ≤ ((2 * (10 * a + d + 1) : ℕ):ℝ) ^ al := by
      intro k y r h0 h1 h2 h3
      calc r * (y:ℝ) ^ al ≤ (k:ℝ) ^ al * (y:ℝ) ^ al := by have := low h0 h1 h2; gcongr
        _ = ((k * y : ℕ):ℝ) ^ al := by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3) al_pos.le
    have ten : ∀ y : ℕ, 10 * y ≤ 2 * (10 * a + d + 1) → 9 * (y:ℝ) ^ al ≤ ((2 * (10 * a + d + 1) : ℕ):ℝ) ^ al := by
      intro y h3
      calc 9 * (y:ℝ) ^ al = ((10 * y : ℕ):ℝ) ^ al := by
            rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; norm_num [ten_rpow_al]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3) al_pos.le
    generalize ((2 * (10 * a + d + 1) : ℕ):ℝ) ^ al = Z at sc ten ⊢
    rcases Nat.lt_or_ge d 5 with h5 | h5
    · -- no carry: digits `2d+1` and prefix `2a`
      have p1 : dp (20 * a + 2 * d + 1) = (2 * d + 1) * dp (2 * a) := by
        rw [dp_rec (by omega)]; congr 2 <;> omega
      have y1 : (dp (2 * a) : ℝ) ≤ ((2 * a + 1 : ℕ):ℝ) ^ al := by
        have := dp_le_rpow (2*a); push_cast at this ⊢; exact this
      have y2 : (dp (10 * a + d) : ℝ) ≤ (if d = 0 then 1 else (d:ℝ)) * ((2 * a + 1 : ℕ):ℝ) ^ al := by
        have hY : (1:ℝ) ≤ ((2 * a + 1 : ℕ):ℝ) ^ al :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2*a+1)) al_pos.le
        rcases Nat.eq_zero_or_pos (10 * a + d) with h0 | h0
        · have : d = 0 := by omega
          rw [h0, if_pos this, dp_zero]; simpa using hY
        · have h1 : (dp a : ℝ) ≤ ((2 * a + 1 : ℕ):ℝ) ^ al :=
            (dp_le_rpow a).trans (Real.rpow_le_rpow (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]) al_pos.le)
          rw [dp_rec h0, show (10 * a + d) % 10 = d by omega, show (10 * a + d) / 10 = a by omega]
          push_cast at h1 hY ⊢
          split_ifs with hd0
          · subst hd0; simp; linarith
          · have : (0:ℝ) ≤ d := Nat.cast_nonneg _
            gcongr
      have hY0 : 0 ≤ ((2 * a + 1 : ℕ):ℝ) ^ al := by positivity
      have s0 := sc 2 (2*a+1) (193/100) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s1 : 1 ≤ d → _ := fun h => sc 4 (2*a+1) (37/10) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s2 : 2 ≤ d → _ := fun h => sc 6 (2*a+1) (11/2) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s3 : 3 ≤ d → _ := fun h => sc 8 (2*a+1) (36/5) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s4 : 4 ≤ d → _ := fun h => ten (2*a+1) (by omega)
      rw [p1]
      generalize ((2 * a + 1 : ℕ):ℝ) ^ al = Y at *
      push_cast
      clear sc ten ih e1 e2 p1
      interval_cases d
      · norm_num at y2 ⊢; linarith
      · have := s1 (by norm_num)
        norm_num at y2 ⊢; linarith
      · have := s2 (by norm_num)
        norm_num at y2 ⊢; linarith
      · have := s3 (by norm_num)
        norm_num at y2 ⊢; linarith
      · have := s4 (by norm_num)
        norm_num at y2 ⊢; linarith
    · -- carry: digit `2d-9` and prefix `2(a+1)-1`
      have p1 : dp (20 * a + 2 * d + 1) = (2 * d - 9) * dp (2 * (a+1) - 1) := by
        rw [dp_rec (by omega)]; congr 2 <;> omega
      have p2 : dp (10 * a + d) = d * dp (a + 1 - 1) := by
        rw [dp_rec (by omega)]; congr 2 <;> omega
      have y1 : (dp (2 * (a+1) - 1) : ℝ) ≤ ((2 * (a+1) : ℕ):ℝ) ^ al := by
        have h := dp_le_rpow (2*(a+1)-1)
        have e : ((2*(a+1)-1 : ℕ):ℝ) + 1 = ((2 * (a+1) : ℕ):ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2*(a+1))
        rwa [e] at h
      have y2 : 193/100 * (dp (a+1-1) : ℝ) ≤ ((2 * (a+1) : ℕ):ℝ) ^ al := by
        have h := dp_le_rpow a
        have h2 := low (r := 193/100) (k := 2) (by norm_num) (by norm_num) (by norm_num)
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.add_sub_cancel]
        push_cast at h2 ⊢
        gcongr
      have hY0 : 0 ≤ ((2 * (a+1) : ℕ):ℝ) ^ al := by positivity
      have s5 := sc 6 (2*(a+1)) (11/2) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s6 : 6 ≤ d → _ := fun h => sc 7 (2*(a+1)) (63/10) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s7 : 7 ≤ d → _ := fun h => sc 8 (2*(a+1)) (36/5) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s8 : 8 ≤ d → _ := fun h => sc 9 (2*(a+1)) (81/10) (by norm_num) (by norm_num) (by norm_num) (by omega)
      have s9 : 9 ≤ d → _ := fun h => ten (2*(a+1)) (by omega)
      have h9 : 9 ≤ d → _ := fun h => ih (a+1) (by omega) (by omega)
      rw [p1, p2]
      generalize ((2 * (a+1) : ℕ):ℝ) ^ al = Y at *
      generalize dp (2 * (a+1) - 1) = u at *
      generalize dp (a + 1 - 1) = v at *
      push_cast
      clear sc ten ih e1 e2 p1 p2
      interval_cases d
      · norm_num; linarith
      · have := s6 (by norm_num)
        norm_num; linarith
      · have := s7 (by norm_num)
        norm_num; linarith
      · have := s8 (by norm_num)
        norm_num; linarith
      · have := s9 (by norm_num)
        have := h9 (by norm_num)
        norm_num; linarith

lemma good_two {A : ℕ} (hA : 0 < A) : Gd A 2 := by
  have f1 : fp 1 = 8/9 := by rw [fp_rec]; norm_num [fp_zero]
  have hA1 : (dp (A-1) : ℝ) ≤ (A:ℝ) ^ al := by
    have h := dp_le_rpow (A-1)
    have e : ((A-1 : ℕ):ℝ) + 1 = (A:ℝ) := by exact_mod_cast Nat.sub_add_cancel hA
    rwa [e] at h
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  unfold Gd
  rcases Nat.even_or_odd' A with ⟨c, h | h⟩
  · have hg : A.gcd 2 = 2 := Nat.gcd_eq_right ⟨c, h⟩
    have hd : Nat.divisors 2 = {1, 2} := by decide
    rw [hg, hd, sum_insert (by norm_num), sum_singleton]
    have hc := two_key c (by omega)
    rw [← h] at hc
    have e : A / 2 = c := by omega
    rw [e, Nat.div_one]
    norm_num [f1, fp_zero]
    linarith
  · have hg : A.gcd 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, h]; simp [Nat.add_mod]
    rw [hg, Nat.divisors_one, sum_singleton, Nat.div_one]
    norm_num [f1]
    linarith

/-! ### multiples of a prime power, and the induction on `b` -/

lemma multiples {A b p : ℕ} (hA : 0 < A) (hb : 0 < b) (hp : 0 < p) (hpb : p ∣ b) {r : ℝ} (hr : 0 < r)
    (hrp : r ≤ (p:ℝ) ^ al) (hG : p ∣ A → Gd (A/p) (b/p)) :
    ∑ q ∈ (A.gcd b).divisors.filter (fun q => p ∣ q), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ (A:ℝ) ^ al * (4/3 / r) := by
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  by_cases hpA : p ∣ A
  · have h := hG hpA
    unfold Gd at h
    have hinj : Set.InjOn (fun q => q / p) (((A.gcd b).divisors.filter (fun q => p ∣ q) : Finset ℕ) : Set ℕ) := by
      intro q hq q' hq' he
      have h1 := (mem_filter.mp hq).2; have h2 := (mem_filter.mp hq').2
      have he : q / p = q' / p := he
      rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, he]
    have h1 : ∑ q ∈ (A.gcd b).divisors.filter (fun q => p ∣ q), (dp (A/q-1) : ℝ) * fp (b/q-1)
        = ∑ q ∈ ((A.gcd b).divisors.filter (fun q => p ∣ q)).image (fun q => q / p),
          (dp (A/p/q-1) : ℝ) * fp (b/p/q-1) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun q hq => ?_
      have hpq := (mem_filter.mp hq).2
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hpq]
    rw [h1]
    have h2 : ((A.gcd b).divisors.filter (fun q => p ∣ q)).image (fun q => q / p) ⊆ ((A/p).gcd (b/p)).divisors := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      rw [Nat.mem_divisors]
      refine ⟨Nat.dvd_gcd (Nat.div_dvd_div hq2 (memA hq1)) (Nat.div_dvd_div hq2 (memB hq1)), ?_⟩
      exact (Nat.gcd_pos_of_pos_right _ (Nat.div_pos (Nat.le_of_dvd hb hpb) hp)).ne'
    refine (sum_le_sum_of_subset_of_nonneg h2 fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)).trans (h.trans ?_)
    have e : (A:ℝ) ^ al = ((A/p : ℕ):ℝ) ^ al * (p:ℝ) ^ al := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; exact_mod_cast (Nat.div_mul_cancel hpA).symm
    have hx : 0 ≤ ((A/p : ℕ):ℝ) ^ al := by positivity
    rw [e]
    calc ((A/p : ℕ):ℝ) ^ al * (4/3) = ((A/p : ℕ):ℝ) ^ al * r * (4/3 / r) := by field_simp
      _ ≤ _ := by gcongr
  · have : (A.gcd b).divisors.filter (fun q => p ∣ q) = ∅ := by
      rw [filter_eq_empty_iff]; intro q hq hpq; exact hpA (hpq.trans (memA hq))
    rw [this, sum_empty]; positivity

set_option maxHeartbeats 0 in
def cls_ok_k : PLift ((List.range 2560).all (fun ρ => ρ % 5 == 0 || certs.any (fun c =>
    2560 % c.1 == 0 && ρ % c.1 == c.2.1 % c.1 && c.2.2.1 == 1333333)) = true) := ⟨by decide +kernel⟩
lemma cls_ok : (List.range 2560).all (fun ρ => ρ % 5 == 0 || certs.any (fun c =>
    2560 % c.1 == 0 && ρ % c.1 == c.2.1 % c.1 && c.2.2.1 == 1333333)) = true := cls_ok_k.down

lemma good_coprime {A b : ℕ} (hA : 0 < A) (hb : 1001 ≤ b) (h5 : ¬ 5 ∣ b) : Gd A b := by
  have h := cls_ok
  rw [List.all_eq_true] at h
  have h1 := h (b % 2560) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · have : b % 2560 % 5 = 0 := by simpa using h1
    omega
  · obtain ⟨c, hc, hc2⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc2
    obtain ⟨i, hi, hic⟩ := List.getElem_of_mem hc
    have hlen : certs.length = 37 := by decide +kernel
    have hget : certs.getD i nocl = c := by rw [List.getD_eq_getElem _ _ hi, hic]
    have hM : b % c.1 = c.2.1 % c.1 := by rw [← c2, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero c1)]
    have key := box_main (i := i) (by omega) hA hb (by rw [hget]; exact hM) _ (fun q hq => memA hq) (fun q hq => memB hq)
    rw [hget, c3] at key
    unfold Gd
    refine key.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

lemma pow_dvd_cof {p k b q : ℕ} (hp : p.Prime) (hk : p ^ k ∣ b) (hq : q ∣ b) (h : ¬ p ∣ b / q) : p ^ k ∣ q := by
  have h1 : p ^ k ∣ (b/q) * q := by rw [Nat.div_mul_cancel hq]; exact hk
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)) h1

theorem good_all (b : ℕ) : ∀ A, 0 < A → 0 < b → Gd A b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro A hA hb
    have ha : 0 ≤ (A:ℝ) ^ al := by positivity
    have part : ∀ p k : ℕ, p.Prime → p ^ (k+1) ∣ b → ∀ r : ℝ, 0 < r → r ≤ (p:ℝ) ^ al →
        ∑ q ∈ (A.gcd b).divisors.filter (fun q => p ^ (k+1) ∣ q), (dp (A/q-1) : ℝ) * fp (b/q-1)
          ≤ (A:ℝ) ^ al * (4/3 / r) := by
      intro p k hp hpk r hr hrp
      have hP : 0 < p ^ (k+1) := Nat.pow_pos hp.pos
      refine multiples hA hb hP hpk hr (hrp.trans ?_) fun hpA => ?_
      · apply Real.rpow_le_rpow (by positivity) _ al_pos.le
        exact_mod_cast Nat.le_self_pow (by omega) p
      · have h1 : 1 < p ^ (k+1) := Nat.one_lt_pow (by omega) hp.one_lt
        exact ih _ (Nat.div_lt_self hb h1) _ (Nat.div_pos (Nat.le_of_dvd hA hpA) hP)
          (Nat.div_pos (Nat.le_of_dvd hb hpk) hP)
    have r5 := low (r := 464/100) (k := 5) (by norm_num) (by norm_num) (by norm_num)
    have r2 := low (r := 193/100) (k := 2) (by norm_num) (by norm_num) (by norm_num)
    by_cases h5 : 5 ∣ b
    · obtain ⟨k5, c5, hc5, e5⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' 5 (by norm_num)
      obtain ⟨k5, rfl⟩ : ∃ k, k5 = k + 1 := by
        rcases k5 with _ | k
        · exfalso; apply hc5; rw [e5] at h5; simpa using h5
        · exact ⟨k, rfl⟩
      have d5 : 5 ^ (k5+1) ∣ b := ⟨c5, e5⟩
      have s5 := part 5 k5 (by norm_num) d5 _ (by norm_num) r5
      by_cases h2 : 2 ∣ b
      · obtain ⟨k2, c2, hc2, e2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' 2 (by norm_num)
        obtain ⟨k2, rfl⟩ : ∃ k, k2 = k + 1 := by
          rcases k2 with _ | k
          · exfalso; apply hc2; rw [e2] at h2; simpa using h2
          · exact ⟨k, rfl⟩
        have s2 := part 2 k2 (by norm_num) ⟨c2, e2⟩ _ (by norm_num) r2
        unfold Gd
        have hsplit : ∑ q ∈ (A.gcd b).divisors, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
            ∑ q ∈ (A.gcd b).divisors.filter (fun q => 2 ^ (k2+1) ∣ q), (dp (A/q-1) : ℝ) * fp (b/q-1) +
            ∑ q ∈ (A.gcd b).divisors.filter (fun q => 5 ^ (k5+1) ∣ q), (dp (A/q-1) : ℝ) * fp (b/q-1) := by
          rw [sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_le_sum fun q hq => ?_
          have hnn : 0 ≤ (dp (A/q-1) : ℝ) * fp (b/q-1) := mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
          by_cases g2 : 2 ∣ b/q
          · by_cases g5 : 5 ∣ b/q
            · have hx : 0 < b/q := Nat.div_pos (Nat.le_of_dvd hb (memB hq)) (Nat.pos_of_dvd_of_pos (memB hq) hb)
              have : fp (b/q-1) = 0 := by
                rw [fp_rec, show (b/q-1) % 10 = 9 by omega]; norm_num
              rw [this, mul_zero]; split_ifs <;> simp
            · rw [if_pos (pow_dvd_cof (by norm_num) d5 (memB hq) g5)]; split_ifs <;> linarith
          · rw [if_pos (pow_dvd_cof (by norm_num) ⟨c2, e2⟩ (memB hq) g2)]; split_ifs <;> linarith
        refine hsplit.trans ((add_le_add s2 s5).trans ?_)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by norm_num) ha
      · rcases Nat.lt_or_ge b 1000 with hs | hs
        · refine good_small hA hb hs ?_
          simp only [isEx, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        · have hb' : 1001 ≤ b := by omega
          have hM : b % 10 = 5 := by omega
          have hl : (certs.getD 36 nocl).1 = 10 ∧ (certs.getD 36 nocl).2.1 = 5 ∧ (certs.getD 36 nocl).2.2.1 = 1045977 := by
            decide +kernel
          have key := box_main (i := 36) (by norm_num) hA hb' (by rw [hl.1, hl.2.1, hM])
            ((A.gcd b).divisors.filter (fun q => ¬ 5 ^ (k5+1) ∣ q)) (fun q hq => memA (mem_filter.mp hq).1)
            (fun q hq => memB (mem_filter.mp hq).1)
          rw [hl.2.2] at key
          unfold Gd
          rw [← sum_filter_add_sum_filter_not _ (fun q => 5 ^ (k5+1) ∣ q)]
          refine (add_le_add s5 key).trans ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by norm_num) ha
    · rcases Nat.lt_or_ge b 1000 with hs | hs
      · by_cases hex : isEx b = true
        · by_cases h2 : b = 2
          · subst h2; exact good_two hA
          · refine good_ex hA ?_
            simp only [isEx, Bool.or_eq_true, beq_iff_eq] at hex
            simp only [List.mem_cons, List.mem_nil_iff, or_false]
            omega
        · exact good_small hA hb hs (by simpa using hex)
      · exact good_coprime hA (by omega) h5

end A093

theorem EnvelopeA093811.bounded : EnvelopeA093811.Bounded := by
  unfold EnvelopeA093811.Bounded
  intro score A b hA hb
  have h := A093.good_all b A hA hb
  have ha : 0 < (A:ℝ) ^ A093.al := Real.rpow_pos_of_pos (by exact_mod_cast hA) _
  show ∑ q ∈ (A.gcd b).divisors, (A093.dp (A/q-1) : ℝ) / (A:ℝ) ^ A093.al * A093.fp (b/q-1) ≤ 4/3
  have e : ∑ q ∈ (A.gcd b).divisors, (A093.dp (A/q-1) : ℝ) / (A:ℝ) ^ A093.al * A093.fp (b/q-1)
      = (∑ q ∈ (A.gcd b).divisors, (A093.dp (A/q-1) : ℝ) * A093.fp (b/q-1)) / (A:ℝ) ^ A093.al := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, div_le_iff₀ ha, mul_comm]
  exact h

theorem OMA.solution : OMA.R_oeis_a093811_R2.H4 := by
  intro ε he
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [EnvelopeA093811.approximation (ε/3) hδ] with n hn
  intro _
  obtain ⟨A,b,ap,bp,hs⟩ := hn
  have scaled := mul_le_mul_of_nonneg_left (EnvelopeA093811.bounded A b ap bp)
    (show 0 ≤ 1+ε/3 by linarith)
  linarith only [hs,scaled,he]
