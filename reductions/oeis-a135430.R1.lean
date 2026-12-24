import OMAStatements.S_oeis_a135430

-- Reduction oeis-a135430.R1 of A135430: Ramanujan's tau function never takes the values 2 and -2.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `|tau n| = 2` reduces to prime powers

Since `tau` is multiplicative (Mordell 1917), a factorisation `n = a * b` into coprime parts
gives `|tau a| * |tau b| = 2`, so one of the two factors has absolute value `2`. By induction
over the coprime factorisation, `|tau n| = 2` forces `|tau (p ^ k)| = 2` for some prime power.

* `H1` is known: the multiplicativity of `tau` (Mordell).
* `H2` is the open core: `|tau (p ^ k)| ≠ 2` for every prime `p` and `k ≥ 1`.

`tau 1 = 1` is proved here.
-/

namespace OMA.R_oeis_a135430_R1

open OMA.S_oeis_a135430

/-- Known (Mordell): `tau` is multiplicative. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → tau (m * n) = tau m * tau n

/-- Open core: `tau` does not take the values `2`, `-2` at prime powers. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 0 < k → |tau (p ^ k)| ≠ 2

lemma tau_one : tau 1 = 1 := by
  simp [tau, Polynomial.coeff_zero_eq_eval_zero]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135430.main := by
  intro h1 h2
  have key : ∀ n : ℕ, 0 < n → |tau n| ≠ 2 := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk => intro _; exact h2 p k hp hk
    | zero => intro h; omega
    | one => intro _; rw [tau_one]; norm_num
    | coprime a b ha hb hab iha ihb =>
      intro _ h
      rw [h1 a b (by omega) (by omega) hab, abs_mul] at h
      have ha2 := iha (by omega)
      have hb2 := ihb (by omega)
      have hdvd : |tau a| ∣ 2 := ⟨|tau b|, h.symm⟩
      have hle : |tau a| ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
      have hnn : 0 ≤ |tau a| := abs_nonneg _
      have hcases : |tau a| = 0 ∨ |tau a| = 1 ∨ |tau a| = 2 := by omega
      rcases hcases with h0 | h0 | h0
      · rw [h0] at h; omega
      · rw [h0] at h; omega
      · exact ha2 h0
  exact key

end OMA.R_oeis_a135430_R1
