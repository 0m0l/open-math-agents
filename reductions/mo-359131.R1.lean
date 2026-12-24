import OMAStatements.S_mo_359131

/-!
# Reduction mo-359131.R1: the trivial exponent `k = 1`, squares, and higher powers

For `k = 1` every totient is a first power, so `S = {n}` works for all `n ≥ 1`. `main` proves this.
The content is `k ≥ 2`. For `k = 2` the totients that are perfect squares are a classical
multiplicative family, with `φ(2^(2j+1)) = 4^j`, `φ(5) = 4`, and so on, that is dense enough for a direct
additive argument. Exponents `k ≥ 3` need higher-power totients, a sparser family. The steps are:

* `H1`: `k = 2`;
* `H2`: every `k ≥ 3`.
-/

namespace OMA.R_mo_359131_R1

/-- `k = 2`: every large `n` is a sum of two distinct positive integers whose totients are squares. -/
def H1 : Prop :=
  ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = 2 ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ 2

/-- `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

theorem main : H1 → H2 → type_of% @OMA.S_mo_359131.main := by
  intro h1 h2 k hk
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | h3
  · refine ⟨1, fun n hn => ⟨{n}, Finset.card_singleton n, ?_, by simp, ?_⟩⟩
    · simp only [Finset.mem_singleton]
      omega
    · intro m _
      exact ⟨Nat.totient m, (pow_one _).symm⟩
  · exact h1
  · exact h2 k h3

end OMA.R_mo_359131_R1
