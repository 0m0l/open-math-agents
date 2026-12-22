import OMAReductions.R_oeis_a070788_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

private theorem reverse_mod (n : ℕ) :
    Nat.ofDigits 10 (Nat.digits 10 n).reverse % 9 = n % 9 := by
  rw [Nat.ofDigits_mod 10 9, show 10 % 9 = 1 by decide, Nat.ofDigits_one, List.sum_reverse]
  exact (Nat.modEq_nine_digits_sum n).symm

theorem OMA.solution : OMA.R_oeis_a070788_R1.H1 := by
  intro n
  change (3 ∣ n + Nat.ofDigits 10 (Nat.digits 10 n).reverse ↔ 3 ∣ n) ∧
    (9 ∣ n + Nat.ofDigits 10 (Nat.digits 10 n).reverse ↔ 9 ∣ n)
  have h := reverse_mod n
  constructor <;> omega
