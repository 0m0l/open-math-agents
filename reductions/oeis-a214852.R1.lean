import OMAStatements.S_oeis_a214852

-- Credit: @TheBeems
-- Global digit count issue: desk #647258. Finite checks: desk #1102627.
namespace OMA.R_oeis_a214852_R1

open OMA.S_oeis_a214852

private theorem decay (d : ℕ) (hd : d ≠ 0) :
    3 * ((1 / 3 : ℚ) ^ d) ^ 2 ≤ (1 / 3 : ℚ) ^ d := by
  have bound : ∀ t : ℕ, (1 / 3 : ℚ) ^ t ≤ 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      linarith
  have hu : 3 * (1 / 3 : ℚ) ^ d ≤ 1 := by
    cases d with
    | zero => exact (hd rfl).elim
    | succ t =>
      rw [pow_succ]
      linarith [bound t]
  have hp : 0 ≤ (1 / 3 : ℚ) ^ d := by positivity
  simpa only [one_mul, mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hu hp

-- Lower mass for the narrower weight on arbitrarily late blocks.
def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    (X : ℚ) < 3 * ∑ k ∈ Finset.Ico (X ^ 2) (2 * X ^ 2),
      ((1 / 3 : ℚ) ^ ((binaryZeroCount (Nat.fib k) - binaryOneCount (Nat.fib k)) +
        (binaryOneCount (Nat.fib k) - binaryZeroCount (Nat.fib k)))) ^ 2

-- Eventual upper mass for the broader weight.
def H2 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (∑ k ∈ Finset.Ico (X ^ 2) (2 * X ^ 2),
      (1 / 3 : ℚ) ^ ((binaryZeroCount (Nat.fib k) - binaryOneCount (Nat.fib k)) +
        (binaryOneCount (Nat.fib k) - binaryZeroCount (Nat.fib k)))) ≤ (X : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214852.main := by
  intro h1 h2
  change Set.Infinite {k : ℕ | IsTerm k}
  intro hfin
  obtain ⟨B, hb⟩ := hfin.bddAbove
  obtain ⟨N, hn⟩ := h2
  obtain ⟨X, hx, hl⟩ := h1 (B + N + 1)
  have hu := hn X (by omega)
  apply (not_lt_of_ge hu)
  apply lt_of_lt_of_le hl
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hkx := (Finset.mem_Ico.mp hk).1
  have hsq : X ≤ X ^ 2 := by nlinarith [show 1 ≤ X by omega]
  apply decay
  intro he
  have heq : binaryZeroCount (Nat.fib k) = binaryOneCount (Nat.fib k) := by omega
  have hle : k ≤ B := hb (show k ∈ {i : ℕ | IsTerm i} from heq)
  omega

end OMA.R_oeis_a214852_R1
