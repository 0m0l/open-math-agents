import OMAReductions.R_oeis_a007618_R2

/-!
# Unconditional solution of `degree = 1` and degree split for `oeis-a007618.R2.H1`

Strengthens `OMA.R_oeis_a007618_R2.H1`:
1. **Unconditional `degree = 1` proof**:
   Constructs `m = bound + 3`, `e = (10 ^ m + 8) / 9`, and `start = 10 ^ e - (10 ^ m + 4)`, proving unconditionally via exact decimal digit-sum decomposition that `start + (Nat.digits 10 start).sum = 10 ^ e` (`k = 1`).
2. **Degree split (`2 ≤ degree`)**:
   Isolates the sharp linear-step quadratic regime `degree = 2` (`H1`) from higher-degree thresholds `3 ≤ degree` (`H2`).
-/

namespace OMA.R_oeis_a007618_R2_H1_R1

private lemma digits_ten_sum_step {d q : ℕ} (hd : d < 10) (hq : d ≠ 0 ∨ q ≠ 0) :
    (Nat.digits 10 (d + 10 * q)).sum = d + (Nat.digits 10 q).sum := by
  have hpos : 0 < d + 10 * q := by omega
  rw [Nat.digits_def' (by decide : 1 < 10) hpos]
  have hm : (d + 10 * q) % 10 = d := by omega
  have hq' : (d + 10 * q) / 10 = q := by omega
  rw [hm, hq', List.sum_cons]

private lemma digits_sum_ten_pow_sub_one (t : ℕ) :
    (Nat.digits 10 (10 ^ t - 1)).sum = 9 * t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h1 : 1 ≤ 10 ^ t := Nat.one_le_pow _ _ (by decide)
    have heq : 10 ^ (t + 1) - 1 = 9 + 10 * (10 ^ t - 1) := by
      rw [pow_succ']
      omega
    rw [heq, digits_ten_sum_step (by decide) (Or.inl (by decide)), ih]
    omega

private lemma digits_sum_nine_block :
    ∀ (t x : ℕ), 1 ≤ x →
      (Nat.digits 10 (10 ^ t * x - 1)).sum = 9 * t + (Nat.digits 10 (x - 1)).sum := by
  intro t
  induction t with
  | zero =>
    intro x _
    simp
  | succ t ih =>
    intro x hx
    have h1 : 1 ≤ 10 ^ t * x := by
      have := Nat.mul_pos (pow_pos (by decide : 0 < 10) t) hx
      omega
    have heq : 10 ^ (t + 1) * x - 1 = 9 + 10 * (10 ^ t * x - 1) := by
      rw [pow_succ', mul_assoc]
      omega
    rw [heq, digits_ten_sum_step (by decide) (Or.inl (by decide)), ih x hx]
    omega

private lemma digits_sum_ten_pow_sub_two {t : ℕ} (ht : 1 ≤ t) :
    (Nat.digits 10 (10 ^ t - 2)).sum = 9 * t - 1 := by
  have h1 : 1 ≤ 10 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  have hpow : 10 ^ t = 10 * 10 ^ (t - 1) := by
    rw [← pow_succ', show t - 1 + 1 = t by omega]
  have heq : 10 ^ t - 2 = 8 + 10 * (10 ^ (t - 1) - 1) := by omega
  rw [heq, digits_ten_sum_step (by decide) (Or.inl (by decide)), digits_sum_ten_pow_sub_one]
  omega

private lemma ten_pow_mod_nine (m : ℕ) : 10 ^ m % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma nine_succ_lt_ten_pow {m : ℕ} (hm : 2 ≤ m) : 9 * (m + 1) < 10 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h2 | hgt
    · have : m = 1 := by omega
      subst this
      decide
    · have ihm := ih (by omega)
      have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega

private lemma deg_one (bound : ℕ) :
    let f := fun n : ℕ => n + (Nat.digits 10 n).sum
    ∃ e > bound, ∃ start : ℕ,
      0 < start ∧ start % 3 ≠ 0 ∧ max 5 start + e ^ 1 ≤ 10 ^ e ∧
      ∃ k : ℕ, f^[k] start = 10 ^ e := by
  intro f
  set m := bound + 3
  have hm2 : 2 ≤ m := by omega
  have hmod9 : 10 ^ m % 9 = 1 := ten_pow_mod_nine m
  set e := (10 ^ m + 8) / 9
  have he9 : 9 * e = 10 ^ m + 8 := by omega
  have h9m : 9 * (m + 1) < 10 ^ m := nine_succ_lt_ten_pow hm2
  have he_gt : bound < e := by omega
  have hm_lt_e : m + 1 < e := by omega
  have h10m_ge : 1000 ≤ 10 ^ m := by
    have : 10 ^ 3 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (by decide) this
  have hpow_le : 10 ^ (m + 1) ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have he_pow_gt : 10 ^ m + 4 < 10 ^ e := by
    rw [pow_succ'] at hpow_le
    omega
  set start := 10 ^ e - (10 ^ m + 4)
  have hstart_pos : 0 < start := by omega
  have hme3 : 10 ^ e % 3 = 1 := by
    have := ten_pow_mod_nine e
    omega
  have hmm3 : 10 ^ m % 3 = 1 := by omega
  have hstart_mod3 : start % 3 ≠ 0 := by omega
  have hgap : max 5 start + e ^ 1 ≤ 10 ^ e := by
    rw [pow_one]
    omega
  have hm1_ge : 1 ≤ 10 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  have hem_ge : 10 ≤ 10 ^ (e - m) := by
    have : 10 ^ 1 ≤ 10 ^ (e - m) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hmul_sub : 10 ^ (m - 1) * (10 ^ (e - m) - 1) = 10 ^ (e - 1) - 10 ^ (m - 1) := by
    rw [Nat.mul_sub_left_distrib, ← pow_add, show (m - 1) + (e - m) = e - 1 by omega, mul_one]
  have h10e : 10 ^ e = 10 * 10 ^ (e - 1) := by
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have h10m : 10 ^ m = 10 * 10 ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hstep1 : start = 6 + 10 * (10 ^ (m - 1) * (10 ^ (e - m) - 1) - 1) := by
    rw [hmul_sub]
    omega
  have hx1 : 1 ≤ 10 ^ (e - m) - 1 := by omega
  have hsum : (Nat.digits 10 start).sum = 9 * e - 4 := by
    rw [hstep1, digits_ten_sum_step (by decide) (Or.inl (by decide)),
      digits_sum_nine_block (m - 1) (10 ^ (e - m) - 1) hx1,
      show 10 ^ (e - m) - 1 - 1 = 10 ^ (e - m) - 2 by omega,
      digits_sum_ten_pow_sub_two (by omega)]
    omega
  refine ⟨e, he_gt, start, hstart_pos, hstart_mod3, hgap, 1, ?_⟩
  change start + (Nat.digits 10 start).sum = 10 ^ e
  rw [hsum]
  omega

/-- Quadratic-distance orbit survival to `10 ^ e` (`degree = 2`). -/
def H1 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∀ bound : ℕ, ∃ e > bound, ∃ start : ℕ,
    0 < start ∧ start % 3 ≠ 0 ∧ max 5 start + e ^ 2 ≤ 10 ^ e ∧
    ∃ k : ℕ, f^[k] start = 10 ^ e

/-- Higher-degree orbit survival to `10 ^ e` (`3 ≤ degree`). -/
def H2 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∀ degree, 3 ≤ degree → ∀ bound : ℕ, ∃ e > bound, ∃ start : ℕ,
    0 < start ∧ start % 3 ≠ 0 ∧ max 5 start + e ^ degree ≤ 10 ^ e ∧
    ∃ k : ℕ, f^[k] start = 10 ^ e

theorem main : H1 → H2 → OMA.R_oeis_a007618_R2.H1 := by
  intro h1 h2 degree hdeg bound
  rcases eq_or_lt_of_le (show 1 ≤ degree by omega) with h_one | hgt1
  · have hd1 : degree = 1 := by omega
    subst hd1
    exact deg_one bound
  · rcases eq_or_lt_of_le (show 2 ≤ degree by omega) with h_two | hgt2
    · have hd2 : degree = 2 := by omega
      subst hd2
      exact h1 bound
    · exact h2 degree (by omega) bound

end OMA.R_oeis_a007618_R2_H1_R1
