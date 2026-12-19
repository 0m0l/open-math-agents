import OMAReductions.R_mse_4553718_R1

/-!
# Climbing `mse-4553718.R1.H1`

The platform hypothesis says that the multiplicative order of `2` modulo
`2n - 1` is a positive return time.  It splits into the positivity of that
order and the statement that the corresponding power of the out-shuffle
preserves colours.  The shuffle calculation is the same as in the proof
already merged on `main`.
-/

namespace OMA.R_mse_4553718_R1_H1_R1

open OMA.S_mse_4553718

namespace Shuffle

/-- Below the last position the out-shuffle is doubling modulo `m = 2n - 1`. -/
theorem shuffle_eq (n m y : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) (hy : y < m) :
    outShuffle n y = (2 * y) % m := by
  unfold outShuffle
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · have h1 : 2 * y = (2 * (y - n) + 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The last position is fixed. -/
theorem shuffle_last (n m : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) : outShuffle n m = m := by
  unfold outShuffle
  rw [if_neg (by omega)]
  omega

theorem iterate_eq (n m : ℕ) (hn : 0 < n) (hm : m = 2 * n - 1) (i : ℕ) (hi : i < m) (k : ℕ) :
    (outShuffle n)^[k] i = (2 ^ k * i) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shuffle_eq n m _ hn hm (Nat.mod_lt _ (by omega)),
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    ring

end Shuffle

/-- Positivity of the multiplicative order. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 0 < orderOf (2 : ZMod (2 * n - 1))

/-- The order really returns every colour to where it started. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → colorsReturn n (orderOf (2 : ZMod (2 * n - 1)))

theorem main : H1 → H2 → OMA.R_mse_4553718_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_mse_4553718_R1_H1_R1
