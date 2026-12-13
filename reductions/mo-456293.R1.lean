import OMAStatements.S_mo_456293

/-!
# Reduction of `mo-456293`

The target states that `d n` is a **metric** on `Fin n → ℤ` for `n ≥ 3`, and it is a three-fold conjunction of precisely
the three metric axioms:

1. `∀ x y, d n x y = d n y x` — **symmetry**.
2. `∀ x y, x ≠ y → 0 < d n x y` — **positivity / definiteness** (distinct points are at positive distance).
3. `∀ x y z, d n x z ≤ d n x y + d n y z` — the **triangle inequality**.

This is a textbook example of why conjunction splitting is worthwhile: the three halves are *logically independent
axioms*, each proved by entirely different means (algebraic rearrangement, an explicit formula's sign, and an
inequality chain), and together they are exactly the definition of a metric. Nothing here is a fragment of one idea —
each conjunct is a recognised mathematical property in its own right, and `main` regroups them.
-/

namespace OMA.R_mo_456293_R1

open OMA.S_mo_456293

/-- Symmetry of the distance. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ x y : Fin n → ℤ, d n x y = d n y x

/-- Distinct points are at positive distance. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ x y : Fin n → ℤ, x ≠ y → 0 < d n x y

/-- The triangle inequality. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ x y z : Fin n → ℤ, d n x z ≤ d n x y + d n y z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_456293.main := by
  intro h1 h2 h3 n hn
  exact ⟨h1 n hn, h2 n hn, h3 n hn⟩

end OMA.R_mo_456293_R1
