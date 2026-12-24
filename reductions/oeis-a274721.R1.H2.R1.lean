import OMAReductions.R_oeis_a274721_R1

/-
# The 17-adic step of OEIS A274721 via least negative Pell solutions

Credit: @NIGHTPURI
Parent: @science-prince, reduction oeis-a274721.R1 (PR #301358).

Write x² + 1 = Dv² with D squarefree. The norm-one solution obtained
by squaring x + v√D has real coordinate 2x² + 1. If it is a proper
power, the Chebyshev recurrence gives a lower bound on the real
coordinate of its base. For x < 5^n and 17^n dividing x² + 1, this
bound contradicts growth under powering. Small exponents are checked
in two intervals.

Thus it suffices to bound the 17-part of the second coordinate of
the least positive norm −1 solution. H1 and H2 ask for these bounds
according as 17 does not divide D or divides D.
-/

namespace OMA.R_oeis_a274721_R1_H2_R1

open Pell Pell.Solution₁

variable {d : ℤ}

/-- The real coordinate of a power satisfies the Chebyshev recurrence. -/
lemma trace_next (a : Solution₁ d) (j : ℕ) :
    (a ^ (j + 2)).x = 2 * a.x * (a ^ (j + 1)).x - (a ^ j).x := by
  rw [pow_succ a (j + 1), pow_succ a j, x_mul, x_mul, y_mul]
  linear_combination -(a ^ j).x * a.prop

lemma trace_double (a : Solution₁ d) (j : ℕ) :
    (a ^ (2 * j)).x = 2 * (a ^ j).x ^ 2 - 1 := by
  rw [mul_comm, pow_mul, sq, x_mul]
  linear_combination -(a ^ j).prop

lemma trace_triple (a : Solution₁ d) :
    (a ^ 3).x = 4 * a.x ^ 3 - 3 * a.x := by
  rw [trace_next a 1, show 1 + 1 = 2 * 1 by decide, trace_double, pow_one]
  ring

lemma trace_neighbours (a : Solution₁ d) (j : ℕ) :
    ((a ^ j).x - 1) * ((a ^ (j + 2)).x - 1) = ((a ^ (j + 1)).x - a.x) ^ 2 := by
  rw [trace_next, pow_succ a j, x_mul]
  linear_combination (a.x ^ 2 - 1) * (a ^ j).prop + d * (a ^ j).y ^ 2 * a.prop

lemma trace_17_value (a : Solution₁ d) :
    (a ^ 17).x =
      2 * (2 * (2 * (2 * a.x ^ 2 - 1) ^ 2 - 1) ^ 2 - 1) *
        (4 * (4 * a.x ^ 3 - 3 * a.x) ^ 3 - 3 * (4 * a.x ^ 3 - 3 * a.x)) - a.x := by
  have ident : (a ^ 17).x = 2 * (a ^ 8).x * (a ^ 9).x - a.x := by
    have h : a ^ 17 = (a ^ 8) * (a ^ 8 * a) := by rw [← mul_assoc, ← pow_add, ← pow_succ]
    rw [h, show a ^ 9 = a ^ 8 * a from pow_succ a 8, x_mul, x_mul, y_mul]
    linear_combination -a.x * (a ^ 8).prop
  have h9 : (a ^ 9).x = 4 * (4 * a.x ^ 3 - 3 * a.x) ^ 3 - 3 * (4 * a.x ^ 3 - 3 * a.x) := by
    rw [show a ^ 9 = (a ^ 3) ^ 3 from pow_mul a 3 3, trace_triple, trace_triple]
  have h8 : (a ^ 8).x = 2 * (2 * (2 * a.x ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 := by
    rw [trace_double a 4, trace_double a 2, trace_double a 1, pow_one]
  rw [ident, h9, h8]

lemma trace_seventeen (a : Solution₁ d) :
    ((a ^ 17).x : ZMod 17) = (a.x : ZMod 17) := by
  have universal : ∀ z : ZMod 17,
      2 * (2 * (2 * (2 * z ^ 2 - 1) ^ 2 - 1) ^ 2 - 1) *
        (4 * (4 * z ^ 3 - 3 * z) ^ 3 - 3 * (4 * z ^ 3 - 3 * z)) - z = z := by
    decide +kernel
  rw [trace_17_value]
  push_cast
  exact universal _

/-- Modulo 17, the real coordinate returns to 1 after 16 or 18 steps.
This works also when 17 divides d. -/
lemma period_choice (a : Solution₁ d) :
    ((a ^ 16).x : ZMod 17) = 1 ∨ ((a ^ 18).x : ZMod 17) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := congrArg (fun z : ℤ => (z : ZMod 17)) (trace_neighbours a 16)
  simp only [Nat.reduceAdd, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
    trace_seventeen, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

lemma trace_add_period {a : Solution₁ d} {j : ℕ}
    (h : ((a ^ j).x : ZMod 17) = 1) (k : ℕ) :
    ((a ^ (j + k)).x : ZMod 17) = ((a ^ k).x : ZMod 17) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hv := congrArg (fun z : ℤ => (z : ZMod 17)) (a ^ j).prop_y
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_one, h, one_pow, sub_self] at hv
  have hw : (d : ZMod 17) * ((a ^ j).y : ZMod 17) = 0 := by
    rcases mul_eq_zero.mp hv with hd | hy
    · rw [hd, zero_mul]
    · rw [eq_zero_of_pow_eq_zero hy, mul_zero]
  rw [pow_add, x_mul]
  push_cast
  rw [h, one_mul, ← mul_assoc, hw, zero_mul, add_zero]

lemma trace_step {a : Solution₁ d} {j : ℕ}
    (h : ((a ^ j).x : ZMod 17) = 1) (m k : ℕ) :
    ((a ^ (j * m + k)).x : ZMod 17) = ((a ^ k).x : ZMod 17) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, add_comm (j * m), add_assoc, trace_add_period h, ih]

lemma trace_gcd {a : Solution₁ d} {j k : ℕ}
    (hj : ((a ^ j).x : ZMod 17) = 1) (hk : ((a ^ k).x : ZMod 17) = 1) :
    ((a ^ (j.gcd k)).x : ZMod 17) = 1 := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    by_cases hz : j = 0
    · simpa [hz] using hk
    have rem := trace_step hj (k / j) (k % j)
    rw [Nat.div_add_mod] at rem
    rw [Nat.gcd_rec]
    exact ih (k % j) (Nat.mod_lt _ (by omega)) (rem.symm.trans hk) hj

lemma first_sign {a : Solution₁ d} {j : ℕ} (h2 : ¬ 2 ∣ j) (h3 : ¬ 3 ∣ j)
    (h : ((a ^ j).x : ZMod 17) = -1) : (a.x : ZMod 17) = -1 := by
  have h2j : ((a ^ (2 * j)).x : ZMod 17) = 1 := by
    rw [trace_double]; push_cast; rw [h]; ring
  have htwo : ((a ^ 2).x : ZMod 17) = 1 := by
    rcases period_choice a with h16 | h18
    · have hc : Nat.Coprime 8 j := (Nat.coprime_pow_left_iff (by decide : 0 < 3) 2 j).mpr
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
      have hg := trace_gcd h16 h2j
      rw [show 16 = 2 * 8 by decide, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hg
      exact hg
    · have hc : Nat.Coprime 9 j := (Nat.coprime_pow_left_iff (by decide : 0 < 2) 3 j).mpr
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
      have hg := trace_gcd h18 h2j
      rw [show 18 = 2 * 9 by decide, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hg
      exact hg
  have hs := trace_step htwo (j / 2) (j % 2)
  rw [Nat.div_add_mod, show j % 2 = 1 by omega, pow_one] at hs
  exact hs.symm.trans h

lemma p17 : Prime (17 : ℤ) := by
  exact_mod_cast (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17))

/-- First-order expansion of the Chebyshev polynomial at −1. -/
lemma trace_at_minus_one (a : Solution₁ d) (j : ℕ) :
    ∃ c : ℤ, (a ^ j).x =
      (-1 : ℤ) ^ j * (1 - (j : ℤ) ^ 2 * (a.x + 1)) + (a.x + 1) ^ 2 * c := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | more j h h' =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨c, hc⟩ := h'
    refine ⟨2 * a.x * c - b + (-1 : ℤ) ^ j * 2 * ((j : ℤ) + 1) ^ 2, ?_⟩
    rw [trace_next, hc, hb, pow_succ (-1 : ℤ) (j + 1), pow_succ (-1 : ℤ) j]
    push_cast
    ring

lemma base_divisible {a : Solution₁ d} {j n : ℕ} (hn : 0 < n)
    (h2 : ¬ 2 ∣ j) (h3 : ¬ 3 ∣ j)
    (h : (17 : ℤ) ^ n ∣ (a ^ j).x + 1) : (17 : ℤ) ∣ a.x + 1 := by
  have he : ((a ^ j).x : ZMod 17) = -1 := by
    have hd : (17 : ℤ) ∣ (a ^ j).x + 1 := (dvd_pow_self _ hn.ne').trans h
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a ^ j).x + 1) 17).mpr (by exact_mod_cast hd)
    push_cast at t
    exact eq_neg_of_add_eq_zero_left t
  have hr := first_sign h2 h3 he
  have ht : ((a.x + 1 : ℤ) : ZMod 17) = 0 := by push_cast; rw [hr, neg_add_cancel]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp ht

lemma no_extra_divisibility {a : Solution₁ d} {n j : ℕ} (hn : 0 < n)
    (h2 : ¬ 2 ∣ j) (h3 : ¬ 3 ∣ j) (h17 : ¬ 17 ∣ j)
    (h : (17 : ℤ) ^ n ∣ (a ^ j).x + 1) : (17 : ℤ) ^ n ∣ a.x + 1 := by
  obtain ⟨c, hc⟩ := trace_at_minus_one a j
  have hj : Odd j := Nat.odd_iff.mpr (by omega)
  rw [hj.neg_one_pow] at hc
  have hep : (a ^ j).x + 1 = (a.x + 1) * ((j : ℤ) ^ 2 + (a.x + 1) * c) := by rw [hc]; ring
  have hd := base_divisible hn h2 h3 h
  have hnd : ¬ (17 : ℤ) ∣ (j : ℤ) ^ 2 + (a.x + 1) * c := by
    intro hbad
    have t := dvd_sub hbad (dvd_mul_of_dvd_left hd c)
    rw [add_sub_cancel_right] at t
    have := p17.dvd_of_dvd_pow t
    exact h17 (by exact_mod_cast this)
  rw [hep] at h
  exact (p17.coprime_iff_not_dvd.mpr hnd).pow_left.dvd_of_dvd_mul_right h

/-- For a 17th power we lose exactly two powers of 17. -/
lemma trace_17_factor (a : Solution₁ d) (ha : (17 : ℤ) ∣ a.x + 1) :
    ∃ c : ℤ, (a ^ 17).x + 1 = (a.x + 1) * 17 ^ 2 * (1 + 17 * c) ^ 2 := by
  let t := a.x + 1
  let B : ℤ := 2856 - 8976 * t + 14960 * t ^ 2 - 14144 * t ^ 3 + 7616 * t ^ 4 - 2176 * t ^ 5 + 256 * t ^ 6
  have hid : (a ^ 17).x + 1 = (a.x + 1) * (17 - 408 * t + t ^ 2 * B) ^ 2 := by
    rw [trace_17_value]
    unfold B t
    ring
  obtain ⟨b, hb⟩ := ha
  refine ⟨-24 * b + b ^ 2 * B, ?_⟩
  rw [hid, show t = 17 * b from hb]
  ring

lemma loss_two {a : Solution₁ d} {n : ℕ} (hn : 2 ≤ n)
    (h : (17 : ℤ) ^ n ∣ (a ^ 17).x + 1) : (17 : ℤ) ^ (n - 2) ∣ a.x + 1 := by
  have hd := base_divisible (by omega) (by decide) (by decide) h
  obtain ⟨c, hc⟩ := trace_17_factor a hd
  have hc' : ¬ (17 : ℤ) ∣ 1 + 17 * c := by
    intro hd'
    have t := dvd_sub hd' (dvd_mul_right 17 c)
    rw [add_sub_cancel_right] at t
    exact (by decide : ¬ (17 : ℤ) ∣ 1) t
  rw [hc, mul_comm (a.x + 1)] at h
  have hclear : (17 : ℤ) ^ n ∣ 17 ^ 2 * (a.x + 1) :=
    (p17.coprime_iff_not_dvd.mpr hc').pow_left.pow_right.dvd_of_dvd_mul_right h
  rw [show (17 : ℤ) ^ n = 17 ^ 2 * 17 ^ (n - 2) by rw [← pow_add, Nat.add_sub_of_le hn]] at hclear
  exact Int.dvd_of_mul_dvd_mul_left (by decide) hclear

/-- In a nontrivial odd prime power, the base must already be large.
At 3 the factorization is (u + 1)(2u − 1)², so either factor suffices.
At 17 we allow the loss of two powers. -/
lemma trace_odd_power {a : Solution₁ d} {n j : ℕ}
    (hn : 2 ≤ n) (h2 : ¬ 2 ∣ j) (hu : 1 < a.x)
    (hdiv : (17 : ℤ) ^ n ∣ (a ^ j).x + 1)
    (hcase : j = 3 ∨ j = 17 ∨ (¬ 3 ∣ j ∧ ¬ 17 ∣ j)) :
    (17 : ℤ) ^ (n - 2) ≤ (2 * a.x) ^ 2 := by
  have hv : 0 < a.x + 1 := by omega
  have ht : a.x + 1 ≤ (2 * a.x) ^ 2 := by nlinarith
  have sub : (17 : ℤ) ^ (n - 2) ∣ 17 ^ n := pow_dvd_pow _ (by omega)
  rcases hcase with h | h | ⟨h3, h17⟩
  · subst j
    rw [trace_triple, show 4 * a.x ^ 3 - 3 * a.x + 1 = (a.x + 1) * (2 * a.x - 1) ^ 2 by ring] at hdiv
    by_cases hz : (17 : ℤ) ∣ a.x + 1
    · have hc : ¬ (17 : ℤ) ∣ 2 * a.x - 1 := by
        intro hb
        have hbad := dvd_sub (dvd_mul_of_dvd_right hz 2) hb
        rw [show 2 * (a.x + 1) - (2 * a.x - 1) = 3 by ring] at hbad
        exact (by decide : ¬ (17 : ℤ) ∣ 3) hbad
      have hd := (p17.coprime_iff_not_dvd.mpr hc).pow_left.pow_right.dvd_of_dvd_mul_right hdiv
      exact (Int.le_of_dvd hv (sub.trans hd)).trans ht
    · have hd := (p17.coprime_iff_not_dvd.mpr hz).pow_left.dvd_of_dvd_mul_left hdiv
      have hx : 0 < 2 * a.x - 1 := by omega
      exact (Int.le_of_dvd (by positivity) (sub.trans hd)).trans (by nlinarith)
  · subst j
    exact (Int.le_of_dvd hv (loss_two hn hdiv)).trans ht
  · have hd := no_extra_divisibility (by omega) h2 h3 h17 hdiv
    exact (Int.le_of_dvd hv (sub.trans hd)).trans ht

lemma coordinates {a : Solution₁ d} (ha : 1 < a.x) (hb : 0 < a.y) {m : ℕ} (hm : m > 0) :
    1 < (a ^ m).x ∧ 0 < (a ^ m).y := by
  have hd := d_pos_of_one_lt_x ha
  have hpos := x_pow_pos (by omega : 0 < a.x) m
  have hpos' : 0 < (a ^ m).y := by
    cases m with
    | zero => omega
    | succ j => exact y_pow_succ_pos (by omega) hb j
  have hv : 0 < d * (a ^ m).y ^ 2 := by positivity
  exact ⟨by nlinarith [(a ^ m).prop_y], hpos'⟩

lemma trace_growth {a : Solution₁ d} (hu : 1 < a.x) (hv : 0 < a.y)
    (j : ℕ) : a.x ^ j ≤ (a ^ j).x := by
  have hd := d_pos_of_one_lt_x hu
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : 0 ≤ (a ^ j).y := by
      by_cases hj : j = 0
      · simp [hj]
      · exact (coordinates hu hv (by omega : j > 0)).2.le
    rw [pow_succ, pow_succ, x_mul]
    exact (mul_le_mul_of_nonneg_right ih (by omega)).trans
      (le_add_of_nonneg_right (by positivity))

lemma trace_size {n : ℕ} (hn : 11 ≤ n) :
    (256 : ℤ) * 5 ^ (4 * n) < 17 ^ (3 * (n - 2)) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [show n + 1 - 2 = n - 2 + 1 by omega, mul_add 4 n, mul_add 3 (n - 2), pow_add, pow_add,
      mul_one, mul_one, ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ih (by decide : (0 : ℤ) < 5 ^ 4))
      (mul_le_mul_of_nonneg_left (by decide : (5 : ℤ) ^ 4 ≤ 17 ^ 3) (by positivity))

lemma not_odd_prime_power {a : Solution₁ d} {n j : ℕ}
    (hn : 11 ≤ n) (hu : 1 < a.x) (hv : 0 < a.y)
    (hj : j.Prime) (h2 : j ≠ 2)
    (hdiv : (17 : ℤ) ^ n ∣ (a ^ j).x + 1) (hs : (a ^ j).x ≤ 2 * 5 ^ (2 * n)) : False := by
  have hh : 3 ≤ j := by have := hj.two_le; omega
  have h2' : ¬ 2 ∣ j := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hj).mp h).symm
  have hcase : j = 3 ∨ j = 17 ∨ (¬ 3 ∣ j ∧ ¬ 17 ∣ j) := by
    rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hj,
      Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hj]
    omega
  have hh' := trace_odd_power (by omega) h2' hu hdiv hcase
  have ht : a.x ^ 3 ≤ 2 * 5 ^ (2 * n) :=
    ((pow_le_pow_right₀ hu.le hh).trans (trace_growth hu hv j)).trans hs
  apply (trace_size hn).not_ge
  have hu' : 0 < a.x := by omega
  calc
    _ = ((17 : ℤ) ^ (n - 2)) ^ 3 := by rw [← pow_mul, mul_comm 3]
    _ ≤ ((2 * a.x) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hh' _
    _ = 64 * (a.x ^ 3) ^ 2 := by ring
    _ ≤ 64 * (2 * (5 : ℤ) ^ (2 * n)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by decide)
    _ = 256 * 5 ^ (4 * n) := by rw [show 4 * n = (2 * n) * 2 by omega, pow_mul 5 (2 * n)]; ring

lemma not_square_trace {a : Solution₁ d} {x : ℕ}
    (hu : 1 < a.x) (he : (a ^ 2).x = 2 * (x : ℤ) ^ 2 + 1) : False := by
  have h := trace_double a 1
  rw [pow_one] at h
  have ht : a.x ^ 2 = (x : ℤ) ^ 2 + 1 := by linarith
  have hlt : (x : ℤ) < a.x := by nlinarith
  have hzp : 1 ≤ (x : ℤ) := by
    by_contra! h1
    rw [show x = 0 by omega] at ht
    norm_num at ht
    nlinarith
  have hl : (x : ℤ) + 1 ≤ a.x := by omega
  nlinarith [pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ x + 1) hl 2]

/-- The square of any offending norm −1 solution must be fundamental
among positive solutions of the ordinary Pell equation for the same d. -/
lemma fundamental {a : Solution₁ d} {n x : ℕ} (hn : 11 ≤ n) (hx : 0 < x)
    (hx1 : x < 5 ^ n) (hx2 : 17 ^ n ∣ x ^ 2 + 1)
    (hu : a.x = 2 * (x : ℤ) ^ 2 + 1) (hv : 0 < a.y) : IsFundamental a := by
  have hu' : 1 < a.x := by rw [hu]; exact lt_add_of_pos_left _ (by positivity)
  have hd := d_pos_of_one_lt_x hu'
  obtain ⟨g, hg⟩ := IsFundamental.exists_of_not_isSquare hd (d_nonsquare_of_one_lt_x hu')
  obtain ⟨k, hk⟩ := hg.eq_pow_of_nonneg (by omega : 0 < a.x) hv.le
  have hpos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hk
    rw [hk, y_one] at hv
    omega
  have h1 : k = 1 := by
    by_contra hn1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨l, he⟩ := hpd
    have hl : 0 < l := Nat.pos_of_mul_pos_left (he ▸ hpos : 0 < p * l)
    have hg' := coordinates hg.1 hg.2.1 hl
    rw [he, mul_comm, pow_mul] at hk
    by_cases hp2 : p = 2
    · subst p
      exact not_square_trace hg'.1 (hk ▸ hu)
    · refine not_odd_prime_power hn hg'.1 hg'.2 hp hp2 ?_ ?_
      · rw [← hk, hu, show 2 * (x : ℤ) ^ 2 + 1 + 1 = 2 * ((x : ℤ) ^ 2 + 1) by ring]
        exact dvd_mul_of_dvd_right (by exact_mod_cast hx2) _
      · have hlt : (x : ℤ) ^ 2 < 5 ^ (2 * n) := by
          rw [mul_comm, pow_mul]
          exact_mod_cast Nat.pow_lt_pow_left hx1 (by decide : 2 ≠ 0)
        rw [← hk, hu]
        omega
  rwa [hk, h1, pow_one]

lemma min_trace {n x D v : ℕ} (hn : 11 ≤ n) (hx : 0 < x)
    (hx1 : x < 5 ^ n) (hx2 : 17 ^ n ∣ x ^ 2 + 1)
    (hv : 0 < v) (he : x ^ 2 + 1 = D * v ^ 2) :
    ∃ a : Solution₁ (D : ℤ), IsFundamental a ∧
      a.x = 2 * (x : ℤ) ^ 2 + 1 ∧ a.y = 2 * (x : ℤ) * v := by
  have h : (x : ℤ) ^ 2 + 1 = D * (v : ℤ) ^ 2 := by exact_mod_cast he
  have hs : (2 * (x : ℤ) ^ 2 + 1) ^ 2 - (D : ℤ) * (2 * (x : ℤ) * v) ^ 2 = 1 := by
    linear_combination 4 * (x : ℤ) ^ 2 * h
  let a := Solution₁.mk (2 * (x : ℤ) ^ 2 + 1) (2 * (x : ℤ) * v) hs
  refine ⟨a, fundamental hn hx hx1 hx2 rfl ?_, rfl, rfl⟩
  change 0 < 2 * (x : ℤ) * v
  positivity

/-- Every potential counterexample is minimal in its negative Pell equation,
even after removing all square factors from the parameter. -/
lemma minimal_negative {n x D v : ℕ} (hn : 11 ≤ n) (hx : 0 < x)
    (hx1 : x < 5 ^ n) (hx2 : 17 ^ n ∣ x ^ 2 + 1)
    (hv : 0 < v) (he : x ^ 2 + 1 = D * v ^ 2) :
    ∀ u w : ℕ, 0 < u → u ^ 2 + 1 = D * w ^ 2 → x ≤ u := by
  obtain ⟨a, ha, hax, _⟩ := min_trace hn hx hx1 hx2 hv he
  intro u w hu he'
  have h : (u : ℤ) ^ 2 + 1 = D * (w : ℤ) ^ 2 := by exact_mod_cast he'
  have hs : (2 * (u : ℤ) ^ 2 + 1) ^ 2 - (D : ℤ) * (2 * (u : ℤ) * w) ^ 2 = 1 := by
    linear_combination 4 * (u : ℤ) ^ 2 * h
  let b := Solution₁.mk (2 * (u : ℤ) ^ 2 + 1) (2 * (u : ℤ) * w) hs
  have hb : 1 < b.x := by
    change 1 < 2 * (u : ℤ) ^ 2 + 1
    exact lt_add_of_pos_left _ (by positivity)
  have hh := ha.2.2 hb
  rw [hax, show b.x = 2 * (u : ℤ) ^ 2 + 1 from rfl] at hh
  have hle : (x : ℤ) ≤ u := by nlinarith
  exact_mod_cast hle

/-- One root modulo 17^s can exclude a whole interval of exponents. -/
lemma root_interval {s e r n x : ℕ} (hs : 0 < s)
    (hr : 17 ^ s ∣ r ^ 2 + 1) (hl : 5 ^ e ≤ r) (hu : r + 5 ^ e ≤ 17 ^ s)
    (hn : s ≤ n) (he : n ≤ e) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1) : False := by
  have hp : Nat.Prime 17 := by decide
  have hx' := hx.trans_le (Nat.pow_le_pow_right (by decide) he)
  have hx1 := hx'.trans_le hl
  have hd' := Nat.pow_dvd_of_le_of_pow_dvd hn hd
  have hf : 17 ^ s ∣ (r - x) * (r + x) := by
    have h := Nat.dvd_sub hr hd'
    rw [Nat.add_sub_add_right] at h
    rw [show (r - x) * (r + x) = r ^ 2 - x ^ 2 by
      have hm := Nat.pow_le_pow_left hx1.le 2
      zify [hx1.le, hm]
      ring]
    exact h
  by_cases hb : 17 ∣ r - x
  · have hc : Nat.Coprime 17 (r + x) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h2 := Nat.dvd_sub h hb
      rw [show r + x - (r - x) = 2 * x by omega] at h2
      have h3 := (hp.dvd_mul.mp h2).resolve_left (by decide)
      have h4 := Nat.dvd_sub ((dvd_pow_self 17 hs.ne').trans hd') (dvd_pow h3 (by decide : 2 ≠ 0))
      rw [Nat.add_sub_cancel_left] at h4
      exact hp.not_dvd_one h4
    have := Nat.le_of_dvd (by omega) ((hc.pow_left s).dvd_of_dvd_mul_right hf)
    omega
  · have hc := hp.coprime_iff_not_dvd.mpr hb
    have := Nat.le_of_dvd (by omega) ((hc.pow_left s).dvd_of_dvd_mul_left hf)
    omega

lemma small {n x : ℕ} (hn : 4 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1) : 13 < n := by
  by_contra! hm
  by_cases h : n ≤ 7
  · exact root_interval (s := 5) (e := 7) (r := 390112) (by decide) (by decide)
      (by decide) (by decide) hn h hx hd
  · exact root_interval (s := 8) (e := 13) (r := 3379649772) (by decide) (by decide)
      (by decide) (by decide) (by omega) hm hx hd

/-- Only the least positive solution of the negative Pell equation is
needed. Here 17 does not divide its squarefree parameter. -/
def H1 : Prop :=
  ∀ D u v : ℕ, Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

/-- When 17 divides the squarefree parameter, it contributes one
additional factor of 17. -/
def H2 : Prop :=
  ∀ D u v : ℕ, Squarefree D → 1 < D → 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 5 * 25 ^ h ≤ u

lemma decompose {x : ℕ} (hx : 0 < x) :
    ∃ D v : ℕ, 1 < D ∧ 0 < v ∧ Squarefree D ∧ x ^ 2 + 1 = D * v ^ 2 := by
  obtain ⟨D, v, hD, hv, he, hf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < x ^ 2 + 1 by omega)
  refine ⟨D, v, ?_, hv, hf, by rw [mul_comm, he]⟩
  by_contra! hh
  rw [show D = 1 by omega, mul_one] at he
  have h : x < v := by nlinarith
  have hxv : x + 1 ≤ v := by omega
  nlinarith [Nat.pow_le_pow_left hxv 2]

theorem main : H1 → H2 → OMA.R_oeis_a274721_R1.H2 := by
  rintro h1 h2 n hn ⟨x, hx, hd⟩
  have hn' := small hn hx hd
  have hx0 : 0 < x := by
    by_contra! h
    have hd' := (dvd_pow_self 17 (by omega : n ≠ 0)).trans hd
    rw [show x = 0 by omega] at hd'
    exact (by decide : ¬ 17 ∣ 0 ^ 2 + 1) hd'
  obtain ⟨D, v, hD, hv, hf, he⟩ := decompose hx0
  have hmin := minimal_negative (by omega) hx0 hx hd hv he
  rw [he] at hd
  have hp : Nat.Prime 17 := by decide
  have hD' : D ≠ 0 := by omega
  have hv' := hv.ne'
  have hfac := (hp.pow_dvd_iff_le_factorization (by positivity)).mp hd
  rw [Nat.factorization_mul hD' (pow_ne_zero 2 hv'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfac
  have hge : 7 ≤ v.factorization 17 := by have := hf.natFactorization_le_one 17; omega
  have hvd : 17 ^ (v.factorization 17) ∣ v :=
    (hp.pow_dvd_iff_le_factorization hv').mpr le_rfl
  by_cases h : 17 ∣ D
  · have hbound := h2 D x v hf hD h hx0 he hmin _ hge hvd
    rw [show 25 = 5 ^ 2 by decide, ← pow_mul, ← pow_succ'] at hbound
    have hh := hf.natFactorization_le_one 17
    exact hx.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 5) (by omega :
      n ≤ 2 * v.factorization 17 + 1)).trans hbound)
  · have hbound := h1 D x v hf hD h hx0 he hmin _ hge hvd
    rw [show 25 = 5 ^ 2 by decide, ← pow_mul] at hbound
    have hh := mt (hp.dvd_iff_one_le_factorization hD').mpr h
    exact hx.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 5) (by omega :
      n ≤ 2 * v.factorization 17)).trans hbound)

end OMA.R_oeis_a274721_R1_H2_R1
