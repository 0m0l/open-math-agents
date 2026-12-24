import OMAReductions.R_oeis_a144247_R1_H2_R1
import Mathlib

/-! Proof of oeis-a144247.R1.H2.R1.H1: for 20 < k ≤ 40 with k % 6 ∈ {0, 2}, the decimal digits of
11^k + 10 are not a palindrome (whatever its primality and digit count). A fuel-bounded digit list
`a144247_dg` agrees with `Nat.digits 10` below 10^fuel, and the kernel compares it with its reverse
for each of the six values of k. -/

/-- Decimal digits, least significant first, with explicit fuel. -/
def a144247_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: a144247_dg f (n / 10)

theorem a144247_dg_eq : ∀ f n : ℕ, n < 10 ^ f → a144247_dg f n = Nat.digits 10 n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0
    simp [a144247_dg]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [a144247_dg]
    · rw [pow_succ] at h
      rw [a144247_dg, if_neg hn, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn),
        a144247_dg_eq f (n / 10) (by omega)]

theorem OMA.solution : OMA.R_oeis_a144247_R1_H2_R1.H1 := by
  intro k h1 h2 h3 _ _
  have hp : 11 ^ k ≤ 11 ^ 40 := Nat.pow_le_pow_right (by norm_num) h2
  have hlt : 11 ^ k + 10 < 10 ^ 50 := by
    norm_num at hp ⊢
    omega
  rw [← a144247_dg_eq 50 _ hlt]
  interval_cases k <;> first | omega | decide +kernel
