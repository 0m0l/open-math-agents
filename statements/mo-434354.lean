import Mathlib
/-! # Hidden vector recovery from a rounding oracle
https://mathoverflow.net/questions/434354
-/
namespace OMA.S_mo_434354
abbrev V (n : ℕ) := Fin n → ℝ
def innerCube {n} (a : ℝ) : Set (V n) := {x | ∀ i, |x i| ≤ a}
def cell {n} (b : ℝ) : Set (V n) := {x | ∀ i, -b ≤ x i ∧ x i < b}
def Reports {n} (a b : ℝ) (v : V n) (o : (V n →ₗ[ℝ] V n) → Option (Fin n → ℤ)) : Prop :=
  ∀ T, ((∀ x ∈ innerCube a, T x ∈ cell b) → ∃ k, o T = some k ∧
    (fun i => T v i - 2*b*(k i : ℝ)) ∈ cell b) ∧
    (¬ (∀ x ∈ innerCube a, T x ∈ cell b) → o T = none)
theorem main : ∀ (n : ℕ), 0 < n → ∀ a b : ℝ, 0 < a → a < b →
    ∀ v w : Fin n → ℤ, let x : V n := fun i => v i; let y : V n := fun i => w i;
    x ∈ cell b \ innerCube a → y ∈ cell b \ innerCube a →
    ∀ o, Reports a b x o → Reports a b y o → v = w := by sorry
end OMA.S_mo_434354
