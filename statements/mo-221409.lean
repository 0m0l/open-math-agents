import Mathlib.Computability.Primrec.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic

/-!
# Nearly self-distributive Laver-table-like families

MathOverflow question 221409 by Joseph Van Name (https://mathoverflow.net/questions/221409).
The density requirement in the first question is imposed at every level. The row label
`v` is positive, and the levels selected by `f` must contain that row. The second
question asks about a family with density strictly above the bound at every level that
fails the identity at some level.
-/

namespace OMA.S_mo_221409

/-- The labels at level `n` are the natural numbers from one through `2 ^ n`. -/
def IsEntry (n x : ℕ) : Prop := 1 ≤ x ∧ x ≤ 2 ^ n

/-- The bonding map from level `n + 1` to level `n` on the valid labels. -/
def project (n x : ℕ) : ℕ :=
  if x ≤ 2 ^ n then x else x - 2 ^ n

/-- The row indexed by `x` at level `n` repeats its strictly increasing first
`2 ^ m` entries, with the period exponent `m` bounded by `n`. -/
def HasRowPeriod (op : ℕ → ℕ → ℕ → ℕ) (n x m : ℕ) : Prop :=
  IsEntry n x ∧ m ≤ n ∧
    (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 2 ^ m → op n x a < op n x b) ∧
    (∀ y : ℕ, 1 ≤ y → y + 2 ^ m ≤ 2 ^ n → op n x y = op n x (y + 2 ^ m))

/-- A compatible sequence of operations on the specified finite tables. -/
def IsLaverFamily (op : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ n x y, IsEntry n x → IsEntry n y → IsEntry n (op n x y)) ∧
  (∀ n x, IsEntry n x → op n (2 ^ n) x = x) ∧
  (∀ n x, 1 ≤ x → x < 2 ^ n → op n x 1 = x + 1) ∧
  (∀ n x, IsEntry n x → op n x (2 ^ n) = 2 ^ n) ∧
  (∀ n x y, IsEntry (n + 1) x → IsEntry (n + 1) y →
    project n (op (n + 1) x y) = op n (project n x) (project n y)) ∧
  (∀ n x, IsEntry n x → ∃ m, HasRowPeriod op n x m)

/-- Fraction of ordered triples satisfying left self-distributivity at one level. -/
noncomputable def density (op : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  let entries := Finset.Icc 1 (2 ^ n)
  let triples := entries.product (entries.product entries)
  let count := (triples.filter fun t =>
    op n t.1 (op n t.2.1 t.2.2) = op n (op n t.1 t.2.1) (op n t.1 t.2.2)).card
  (count : ℝ) / (8 : ℝ) ^ n

theorem main :
    (∀ δ : ℝ, δ < 1 → ∀ v : ℕ, 1 ≤ v →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧ (∀ n : ℕ, δ ≤ density op n) ∧
        ∃ f : ℕ → ℕ, Nat.Primrec f ∧
          ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ HasRowPeriod op (f n) v m) ∧
    (∀ δ : ℝ, δ < 1 →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧
        (∃ n : ℕ, density op n < 1) ∧ (∀ n : ℕ, δ < density op n)) := by
  sorry

end OMA.S_mo_221409
