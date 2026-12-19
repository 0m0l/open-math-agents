import OMAReductions.R_oeis_a324309_R1_H1_R1
import Mathlib

open OMA.S_oeis_a324309

/-! Proof of oeis-a324309.R1.H1.R1.H1: for 126 < n ≤ 200 the decimal expansion of 2^n has two equal
adjacent digits. A fuel-bounded digit list agrees with `Nat.digits 10` below 10^fuel, and the
kernel finds the repeated digit for each n. -/

/-- Decimal digits, least significant first, with explicit fuel. -/
def a324309_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: a324309_dg f (n / 10)

theorem a324309_dg_eq : ∀ f n : ℕ, n < 10 ^ f → a324309_dg f n = Nat.digits 10 n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0
    simp [a324309_dg]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [a324309_dg]
    · rw [pow_succ] at h
      rw [a324309_dg, if_neg hn, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn),
        a324309_dg_eq f (n / 10) (by omega)]

theorem OMA.solution : OMA.R_oeis_a324309_R1_H1_R1.H1 := by
  intro n h1 h2
  have hp : 2 ^ n ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) h2
  have hlt : 2 ^ n < 10 ^ 70 := by
    norm_num at hp ⊢
    omega
  unfold HasDouble
  rw [← a324309_dg_eq 70 _ hlt]
  obtain ⟨d, -, hd⟩ : ∃ d, d < 10 ∧ [d, d] <:+: a324309_dg 70 (2 ^ n) := by
    interval_cases n <;> decide +kernel
  exact ⟨d, hd⟩
