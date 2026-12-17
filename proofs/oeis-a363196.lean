import OMAStatements.S_oeis_a363196
import Mathlib

/-! Robert Israel's A363196, statement PR #24686 and first proof PR #24692.
We retain the modular digit test and the period-20 obstruction from that proof.
Starting the lift at 70001 permits the digit 7 to propagate in one induction. -/

namespace OMA.A363196Proof

open OMA.S_oeis_a363196

/-- The definition in terms of `x / 10^i % 10`. -/
theorem R_iff (x n : ℕ) :
    RightmostSevenAt x n ↔ x / 10 ^ n % 10 = 7 ∧ ∀ i < n, x / 10 ^ i % 10 ≠ 7 := by
  simp only [RightmostSevenAt, Nat.getD_digits _ _ (by decide : 2 ≤ 10)]

private theorem digit_eq {x y i : ℕ} (h : x ≡ y [MOD 10^(i+1)]) :
    x / 10^i % 10 = y / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) h

private theorem R_congr {x y n : ℕ} (h : x ≡ y [MOD 10^(n+1)]) :
    RightmostSevenAt x n ↔ RightmostSevenAt y n := by
  have eq (i : ℕ) (hi : i ≤ n) : x / 10^i % 10 = y / 10^i % 10 :=
    digit_eq (h.of_dvd (pow_dvd_pow _ (by omega)))
  rw [R_iff, R_iff, eq n le_rfl]
  grind

theorem pow3_mod100 (k : ℕ) : 3 ^ k % 100 = 3 ^ (k % 20) % 100 := by
  conv_lhs => rw [← Nat.div_add_mod k 20, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (3 ^ 20)]
  norm_num

/-- `n = 1`: no `k` works. -/
theorem not_one (k : ℕ) : ¬ RightmostSevenAt (3 ^ k) 1 := by
  have hp : 3 ^ k % 10 ^ (1 + 1) = 3 ^ (k % 20) % 10 ^ (1 + 1) := by
    rw [show (10 : ℕ) ^ (1 + 1) = 100 by norm_num]
    exact pow3_mod100 k
  rw [R_congr hp, R_iff]
  have key : ∀ r < 20, ¬ (3 ^ r / 10 ^ 1 % 10 = 7 ∧ ∀ i < 1, 3 ^ r / 10 ^ i % 10 ≠ 7) := by decide
  exact key _ (Nat.mod_lt _ (by norm_num))

/-- The rightmost 7 of `1 + 7*10^n` (`n ≥ 1`) is at the `10^n` position. -/
theorem target (n : ℕ) (hn : 1 ≤ n) : RightmostSevenAt (1 + 7 * 10 ^ n) n := by
  rw [R_iff]
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  constructor
  · rw [Nat.add_mul_div_right _ _ (by omega : 0 < 10 ^ n)]
    have h0 : 1 / 10 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · intro i hi
    have h : 1 + 7*10^n ≡ 1 [MOD 10^n] := Nat.add_mul_modulus_modEq_iff.mpr .rfl
    rw [digit_eq (i := i) (h.of_dvd (pow_dvd_pow _ hi))]
    have h1 : 1 / 10 ^ i % 10 ≤ 1 := (Nat.mod_le _ _).trans (Nat.div_le_self 1 _)
    exact ne_of_lt (lt_of_le_of_lt h1 (by norm_num))


/-- A power ending in 7, then zeros, then 1 lifts to the same pattern
with one more zero by taking its tenth power. -/
private theorem lift (j : ℕ) : ∃ k : ℕ, ∃ e : ℤ,
    (3 : ℤ)^k = 1 + (7 + 10*e) * 10^(j+4) := by
  induction j with
  | zero =>
    exact ⟨3500, (3^3500 : ℤ) / 100000, by decide +kernel⟩
  | succ j ih =>
    obtain ⟨k, e, he⟩ := ih
    let a := (7 + 10*e) * 10^(j+4)
    obtain ⟨q, hq⟩ := sq_dvd_add_pow_sub_sub a (1 : ℤ) 10
    norm_num only [one_pow, Nat.cast_ofNat] at hq
    refine ⟨k*10, e + (7 + 10*e)^2 * 10^(j+2) * q, ?_⟩
    rw [pow_mul, he]
    dsimp [a] at hq
    linear_combination (norm := ring_nf) hq

end OMA.A363196Proof

open OMA.A363196Proof OMA.S_oeis_a363196 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363196.main := by
  intro n
  by_cases h : ∃ k : ℕ, RightmostSevenAt (3 ^ k) n
  · obtain ⟨k, hk⟩ := h
    have hn : n ≠ 1 := fun e => not_one k (e ▸ hk)
    simp [a, dif_pos (show ∃ k, RightmostSevenAt (3 ^ k) n from ⟨k, hk⟩), hn]
  · simp only [a, dif_neg h, true_iff]
    by_contra hn
    apply h
    match n with
    | 0 => exact ⟨3, (R_iff _ _).2 (by decide)⟩
    | 1 => contradiction
    | 2 => exact ⟨6, (R_iff _ _).2 (by decide)⟩
    | 3 => exact ⟨37, (R_iff _ _).2 (by decide)⟩
    | j+4 =>
      obtain ⟨k, e, he⟩ := lift j
      have hm : 1 + 7*10^(j+4) ≡ 3^k [MOD 10^(j+4+1)] := by
        rw [Nat.modEq_iff_dvd]
        push_cast
        exact ⟨e, by rw [he]; ring⟩
      exact ⟨k, (R_congr hm).1 (target _ (by omega))⟩
