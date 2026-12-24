import OMAStatements.S_mse_5097283

namespace OMA.R_mse_5097283_R2

-- Credit: @bigdegenenergy

/-- The finite classification, expressed using only natural-number arithmetic. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10000 →
    ((2 ^ n - (3 ^ (n + 1) % 2 ^ n)) * 2 ^ n < 3 ^ n ↔
      n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10)

theorem nat_criterion (n : ℕ) :
    ((3 ^ (n + 1) % 2 ^ n : ℕ) : ℝ) > 2 ^ n - (3 / 2 : ℝ) ^ n ↔
      (2 ^ n - (3 ^ (n + 1) % 2 ^ n) : ℕ) * 2 ^ n < 3 ^ n := by
  have hr : (3 ^ (n + 1) % 2 ^ n : ℕ) ≤ 2 ^ n :=
    (Nat.mod_lt _ (by positivity)).le
  have hc : ((2 ^ n - (3 ^ (n + 1) % 2 ^ n) : ℕ) : ℝ) =
      (2 : ℝ) ^ n - ((3 ^ (n + 1) % 2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [show (3 / 2 : ℝ) ^ n = 3 ^ n / 2 ^ n by rw [div_pow],
    gt_iff_lt, sub_lt_comm, lt_div_iff₀ hp]
  -- Remove the natural-number casts after clearing the positive denominator.
  rw [← hc]
  norm_cast

/-- The remaining exclusion beyond the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    3 ^ n ≤ (2 ^ n - (3 ^ (n + 1) % 2 ^ n)) * 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_mse_5097283.main := by
  intro h1 h2 n hn
  rw [nat_criterion]
  by_cases hb : n ≤ 10000
  · exact h1 n hn hb
  · have hlarge : 10000 < n := lt_of_not_ge hb
    constructor
    · exact fun h => (not_lt_of_ge (h2 n hlarge) h).elim
    · intro h
      omega

end OMA.R_mse_5097283_R2
