import FormalConjectures.ErdosProblems.«951»

namespace OMA.R_Erdos951_erdos_951_variants_beurling_R1

/--
Reduces Beurling's conjecture (`Erdos951.erdos_951.variants.beurling`) to its contrapositive
pure-integer discrepancy form along natural numbers: any strictly increasing unbounded sequence
`a : ℕ → ℝ` with `1 < a 0` that differs from the prime sequence at some index `i` must have
`|N_a(n) - n| * m > Nat.log 2 n` for some `m > 0` and arbitrarily large `n : ℕ`, eliminating
`IsBeurlingPrimes`, `IsLittleO`, and `Real.log`.
-/
def H1 : Prop :=
  (∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → (∀ M : ℕ, ∃ i : ℕ, (M : ℝ) < a i) →
    (∃ i : ℕ, a i ≠ (Nat.nth Nat.Prime i : ℝ)) →
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, ∃ n ≥ N,
      Nat.log 2 n < Int.natAbs (({k : ℕ →₀ ℕ | beurlingInteger a k ≤ (n : ℝ)}.ncard : ℤ) - (n : ℤ)) * m) →
  ∀ a : ℕ → ℝ, IsBeurlingPrimes a →
    ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[Filter.atTop] Real.log) →
    a = Nat.cast ∘ Nat.nth Nat.Prime

def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → (∀ M : ℕ, ∃ i : ℕ, (M : ℝ) < a i) →
    (∃ i : ℕ, a i ≠ (Nat.nth Nat.Prime i : ℝ)) →
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, ∃ n ≥ N,
      Nat.log 2 n < Int.natAbs (({k : ℕ →₀ ℕ | beurlingInteger a k ≤ (n : ℝ)}.ncard : ℤ) - (n : ℤ)) * m

theorem main : H1 → H2 → type_of% @Erdos951.erdos_951.variants.beurling :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos951_erdos_951_variants_beurling_R1
