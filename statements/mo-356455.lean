import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolvent smoothing does not imply uniform semigroup smoothing

Source: https://mathoverflow.net/questions/356455

The counterexample is a disjoint union of reflecting birth-death chains
with birth rate m^4, death rate one, and distance scaled by m^(-4) in block m.
The resolvent generator equation yields a uniform Lipschitz estimate.
At time one, concentration of the birth count separates initial states
0 and m^3 by a fixed probability gap even as their distance goes to zero.
The checked statements concern detailed balance, the resolvent estimate,
the pathwise threshold bounds, and the small-distance obstruction.
-/

namespace OMA.S_mo_356455

def births : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + births rest

def deaths : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 0 else 1) + deaths rest

def evolve (cap : ℕ) : ℕ → List Bool → ℕ
  | x, [] => x
  | x, b :: rest =>
      evolve cap (if b then min cap (x + 1) else x - 1) rest

theorem main :
    (∀ (r : ℝ) (i : ℕ), r ^ i * r = r ^ (i + 1)) ∧
    (∀ (cap : ℕ) (r α M : ℝ), 1 < r → 0 < α →
      ∀ f g : ℕ → ℝ, (∀ i, |f i| ≤ M) → (∀ i, |g i| ≤ M / α) →
      (∀ i < cap, r * (g (i + 1) - g i) =
        α * g i - f i + if i = 0 then 0 else g i - g (i - 1)) →
      ∀ i k : ℕ, i + k ≤ cap →
        |g (i + k) - g i| ≤ (k : ℝ) * (2 * M / (r - 1))) ∧
    (∀ (r j : ℕ) (path : List Bool), 2 * births path < 2 * r + j →
      2 * evolve (4 * r) 0 path < 2 * r + j) ∧
    (∀ (r j : ℕ) (path : List Bool), j + births path ≤ 4 * r →
      4 * r ≤ 4 * births path + j → 4 * deaths path ≤ j →
      2 * r + j ≤ 2 * evolve (4 * r) j path) ∧
    (∀ low high : ℕ → ℝ, (∀ m ≥ 8, (1 / 2 : ℝ) ≤ high m - low m) →
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 8 ≤ m ∧ (1 : ℝ) / m < δ ∧
        (1 / 2 : ℝ) ≤ |high m - low m|) := by
  sorry


end OMA.S_mo_356455
