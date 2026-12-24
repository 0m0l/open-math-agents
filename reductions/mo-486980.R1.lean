import OMAStatements.S_mo_486980

/-!
Credit: @bigdegenenergy.

At the first wrap with large `d = gcd(k,n)`, write `k = da` and `n = db`.
The gap between the two `d`-th powers is at least `(2^a)^(d-1)`, so a
further `a` steps already reach the modulus. The condition `k ≤ d^3`
then gives the cubic bound on the delay. The small-gcd first wrap only
needs to be treated at `nExc k`; all other wraps are in the third case.
-/

namespace OMA.R_mo_486980_R1

open OMA.S_mo_486980 (nExc)

private theorem first_wrap_remainder {p m : ℕ} (hl : m ≤ p) (hu : p < 2 * m) :
    p % m = p - m := by
  rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]

private theorem three_pow_mod_two (n : ℕ) : (3 : ℕ) ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow_gap {x y : ℕ} (h : y < x) (j : ℕ) :
    y ^ (j + 1) + y ^ j ≤ x ^ (j + 1) := by
  rw [pow_succ, pow_succ, ← Nat.mul_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h.le _) (by omega)

/-- A cubic bound on the delay at a single wrap when the exponents share a large divisor. -/
def H1 : Prop :=
  ∀ k n i : ℕ, 1 ≤ k → 2 ^ k ≤ 3 ^ n → 3 ^ n < 2 * 2 ^ k →
    k ≤ (Nat.gcd k n) ^ 3 → (3 ^ n % 2 ^ k) * 3 ^ i < 2 ^ k → i ^ 3 < k ^ 2

/-- The remaining single-wrap case: the first gap with small gcd. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    3 ^ nExc k < 2 * 2 ^ k → (Nat.gcd k (nExc k)) ^ 3 < k →
    ∀ i : ℕ, (3 ^ nExc k - 2 ^ k) * 3 ^ i < 2 ^ k → (i : ℝ) < (k : ℝ) ^ (1 / c)

/-- The remaining wraps with quotient at least two. -/
def H3 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, nExc k ≤ n → n < 2 * nExc k →
    2 * 2 ^ k ≤ 3 ^ n → ∀ i : ℕ, (3 ^ n % 2 ^ k) * 3 ^ i < 2 ^ k →
    (i : ℝ) < (k : ℝ) ^ (1 / c)

/-- The single-wrap, large-gcd case follows from spacing between powers. -/
theorem firstWrapLargeGcd : H1 := by
  intro k n i hk hlo hhi hdlarge hi
  let d := Nat.gcd k n
  change k ≤ d ^ 3 at hdlarge
  obtain ⟨a, ha⟩ : d ∣ k := Nat.gcd_dvd_left k n
  obtain ⟨b, hb⟩ : d ∣ n := Nat.gcd_dvd_right k n
  have hd : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    simp [this] at ha
    omega
  have hstrict : (2 : ℕ) ^ k < 3 ^ n := by
    refine lt_of_le_of_ne hlo ?_
    intro heq
    have hev : (2 : ℕ) ^ k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [heq, three_pow_mod_two] at hev
    omega
  have htwo : (2 : ℕ) ^ k = ((2 : ℕ) ^ a) ^ d := by
    rw [← pow_mul, mul_comm a d, ← ha]
  have hthree : (3 : ℕ) ^ n = ((3 : ℕ) ^ b) ^ d := by
    rw [← pow_mul, mul_comm b d, ← hb]
  have hbase : (2 : ℕ) ^ a < 3 ^ b := by
    by_contra! h
    exact (not_le_of_gt hstrict) (by rw [htwo, hthree]; exact Nat.pow_le_pow_left h d)
  let j := d - 1
  have hj : j + 1 = d := by omega
  have hgap := pow_gap hbase j
  rw [hj, ← htwo, ← hthree] at hgap
  have hres : ((2 : ℕ) ^ a) ^ j ≤ 3 ^ n % 2 ^ k := by
    rw [first_wrap_remainder hlo hhi]
    omega
  have hia : i < a := by
    by_contra! hai
    have hpow : (2 : ℕ) ^ a ≤ 3 ^ i :=
      (Nat.pow_le_pow_right (by norm_num) hai).trans (Nat.pow_le_pow_left (by norm_num) i)
    have hprod := Nat.mul_le_mul hres hpow
    rw [← pow_succ, hj, ← htwo] at hprod
    exact (not_le_of_gt hi) hprod
  have ha3 : a ^ 3 ≤ k ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    calc
      a ^ 3 * k ≤ a ^ 3 * d ^ 3 := Nat.mul_le_mul_left _ hdlarge
      _ = (d * a) ^ 3 := by rw [mul_pow, mul_comm]
      _ = k ^ 2 * k := by rw [← ha, ← pow_succ]
  exact (pow_lt_pow_left₀ hia (Nat.zero_le i) (by decide : (3 : ℕ) ≠ 0)).trans_le ha3

private theorem pow_le_at_nExc (k : ℕ) : (2 : ℕ) ^ k ≤ 3 ^ nExc k := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hLog : 0 < Real.logb 2 3 := Real.logb_pos hb (by norm_num)
  have h := (div_le_iff₀ hLog).mp (Nat.le_ceil ((k : ℝ) / Real.logb 2 3))
  have hr : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ nExc k := by
    apply (Real.logb_le_logb hb (by positivity) (by positivity)).mp
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
    exact h
  exact_mod_cast hr

private theorem single_wrap_index {k n : ℕ} (hn : nExc k ≤ n)
    (hwrap : (3 : ℕ) ^ n < 2 * 2 ^ k) : n = nExc k := by
  by_contra hne
  have hstep : nExc k + 1 ≤ n := by omega
  have hpow := pow_le_at_nExc k
  have h : (2 : ℕ) * 2 ^ k ≤ 3 ^ n := calc
    2 * 2 ^ k ≤ 3 ^ nExc k * 3 := by omega
    _ = 3 ^ (nExc k + 1) := (pow_succ _ _).symm
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hstep
  exact (not_le_of_gt hwrap) h

private theorem delay_of_cube {i k : ℕ} (hi : i ^ 3 < k ^ 2) :
    (i : ℝ) < (k : ℝ) ^ (1 / (3 / 2 : ℝ)) := by
  have hp : (i : ℝ) ^ (3 : ℕ) < (k : ℝ) ^ (2 : ℕ) := by exact_mod_cast hi
  have heq : ((k : ℝ) ^ (1 / (3 / 2 : ℝ))) ^ (3 : ℕ) = (k : ℝ) ^ (2 : ℕ) := calc
    _ = (k : ℝ) ^ ((1 / (3 / 2 : ℝ)) * (3 : ℝ)) :=
      (Real.rpow_mul_natCast (by positivity) _ 3).symm
    _ = _ := by
      rw [show (1 / (3 / 2 : ℝ)) * 3 = (2 : ℝ) by norm_num, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
      exact Real.rpow_natCast _ _
  rw [← heq] at hp
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hp

private theorem weaken_exponent {k : ℕ} {c b : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (hcb : c ≤ b) :
    (k : ℝ) ^ (1 / b) ≤ (k : ℝ) ^ (1 / c) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (one_div_le_one_div_of_le hc hcb)

/-- Use the smallest of the three constants and the largest of the thresholds. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_486980.main := by
  intro h1 h2 h3
  obtain ⟨c₂, hc₂, K₂, h₂⟩ := h2
  obtain ⟨c₃, hc₃, K₃, h₃⟩ := h3
  let c : ℝ := min (3 / 2) (min c₂ c₃)
  have hc : 1 < c := lt_min (by norm_num) (lt_min hc₂ hc₃)
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hc1 : c ≤ 3 / 2 := min_le_left _ _
  have hc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, max 1 (max K₂ K₃), ?_⟩
  intro k hk n hnlo hnhi i hi
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : K₂ ≤ k := ((le_max_left K₂ K₃).trans (le_max_right 1 _)).trans hk
  have hk3 : K₃ ≤ k := ((le_max_right K₂ K₃).trans (le_max_right 1 _)).trans hk
  by_cases hw : (3 : ℕ) ^ n < 2 * 2 ^ k
  · have hlo : (2 : ℕ) ^ k ≤ 3 ^ n :=
      (pow_le_at_nExc k).trans (Nat.pow_le_pow_right (by norm_num) hnlo)
    by_cases hd : k ≤ (Nat.gcd k n) ^ 3
    · exact (delay_of_cube (h1 k n i hk1 hlo hw hd hi)).trans_le (weaken_exponent hk1 hcpos hc1)
    · rw [first_wrap_remainder hlo hw] at hi
      have hne := single_wrap_index hnlo hw
      subst n
      exact (h₂ k hk2 hw (lt_of_not_ge hd) i hi).trans_le (weaken_exponent hk1 hcpos hc2)
  · exact (h₃ k hk3 n hnlo hnhi (le_of_not_gt hw) i hi).trans_le (weaken_exponent hk1 hcpos hc3)

end OMA.R_mo_486980_R1
