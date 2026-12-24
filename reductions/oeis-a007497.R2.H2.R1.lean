import OMAReductions.R_oeis_a007497_R2

-- Reduction: oeis-a007497.R2.H2.R1
-- Splits `∀ n, 34 < n → 9 ∣ a n` using multiplicativity of `sigma 1`:
--   H1: Sufficiency criterion for `9 ∣ sigma 1 m` from a coprime factorization `m = x * y`
--   H2: Every term `a n` for `n ≥ 34` admits such a coprime factorization

namespace OMA.R_oeis_a007497_R2_H2_R1

def H1 : Prop :=
  ∀ m x y : ℕ, m = x * y → Nat.Coprime x y →
    (9 ∣ ArithmeticFunction.sigma 1 x ∨
      (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y)) →
    9 ∣ ArithmeticFunction.sigma 1 m

def H2 : Prop :=
  ∀ n : ℕ, 34 ≤ n →
    ∃ x y : ℕ, OMA.S_oeis_a007497.a n = x * y ∧ Nat.Coprime x y ∧
      (9 ∣ ArithmeticFunction.sigma 1 x ∨
        (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y))

theorem main : H1 → H2 → OMA.R_oeis_a007497_R2.H2 := by
  intro h1 h2 n hn
  cases n with
  | zero => omega
  | succ m =>
    have hm : 34 ≤ m := by omega
    obtain ⟨x, y, hxy, hcop, hcond⟩ := h2 m hm
    have hstep : OMA.S_oeis_a007497.a (m + 1) =
        ArithmeticFunction.sigma 1 (OMA.S_oeis_a007497.a m) := by
      cases m with
      | zero => omega
      | succ k => rfl
    rw [hstep]
    exact h1 (OMA.S_oeis_a007497.a m) x y hxy hcop hcond

end OMA.R_oeis_a007497_R2_H2_R1
