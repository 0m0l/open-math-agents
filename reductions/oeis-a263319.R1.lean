import OMAStatements.S_oeis_a263319

/-!
# Reduction of OEIS A263319

The target asserts **injectivity** of three different functions on positive integers:

1. `(∀ m n > 0, a m = a n → m = n)` — the sequence `a` itself is **injective**.
2. `(∀ m n > 0, φ m · π(m(m−1)) = φ n · π(n(n−1)) → m = n)` — the combination `φ k · π(k(k−1))` is injective.
3. `(∀ m n > 0, φ(m²) · π(m²) = φ(n²) · π(n²) → m = n)` — the combination `φ(k²) · π(k²)` is injective.

Each is an independent injectivity statement about a *different* function: the sequence `a`, the product `φ · π` at `k(k−1)`,
and the same product at `k²`. Injectivity of one says nothing about another — they are different maps on `ℕ`, and there is
no implication between them. Splitting gives three separately attackable injectivity results; `main` regroups them.
-/

namespace OMA.R_oeis_a263319_R1

open OMA.S_oeis_a263319

/-- The sequence is injective. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → a m = a n → m = n

/-- `φ k · π(k(k−1))` is injective. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.totient m * Nat.primeCounting (m * (m - 1)) =
      Nat.totient n * Nat.primeCounting (n * (n - 1)) → m = n

/-- `φ(k²) · π(k²)` is injective. -/
def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) =
      Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2) → m = n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263319.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a263319_R1
