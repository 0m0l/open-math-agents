import Mathlib

/-!
# Can an endotactic stochastic mass-action system of order three explode?

Source: https://arxiv.org/abs/2409.05340
Credit: @SkylerIreland

A reaction network has species `1, …, d` and finitely many reactions `y → y'` with complexes
`y ≠ y'` in `ℤ_{≥0}^d`. The order of the network is the largest molecularity `|y| = ∑ᵢ yᵢ` of a
source complex. The network is endotactic if, for every `u ∈ ℝ^d`, every reaction `y → y'` with
`⟨u, y' - y⟩ ≠ 0` whose source `y` maximises `⟨u, ·⟩` among the sources of all such reactions
satisfies `⟨u, y' - y⟩ < 0`. With rate constants `k_{y → y'} > 0`, the stochastic mass-action
system is the continuous-time Markov chain on `ℤ_{≥0}^d` that jumps from `x` to `x + y' - y` at
rate `k_{y → y'} ∏ᵢ xᵢ! / (xᵢ - yᵢ)!` (zero if some `yᵢ > xᵢ`). It is explosive if, from some
initial state, it makes infinitely many jumps in finite time with positive probability. Is there an
endotactic network of order at most `3`, with positive rate constants, whose stochastic
mass-action system is explosive?

The reactions are `y r → y' r` for `r : Fin m`. The propensity is `k r ∏ᵢ (xᵢ).descFactorial (y r i)`,
which is `xᵢ! / (xᵢ - yᵢ)!` for `yᵢ ≤ xᵢ` and `0` otherwise, so the truncated subtraction in
`x - y r + y' r` does no harm. As in the source's own Lean statement (`IsStochExplosive` of
github.com/elie-baaklini/crnt-open-problems), explosion is stated by Reuter's criterion
(Reuter, Acta Math. 97 (1957)): the minimal chain explodes from some initial state with positive
probability exactly when `L u = u` has a solution `u` with `0 ≤ u ≤ 1` that is not identically
zero, where `(L f)(x) = ∑ᵣ λᵣ(x) (f(x - y r + y' r) - f(x))` is the generator.
-/

namespace OMA.S_crnt_endotactic_explosion_order_three

/-- The stochastic mass-action propensity of reaction `r` at the state `x`. -/
def propensity {d m : ℕ} (y : Fin m → Fin d → ℕ) (k : Fin m → ℝ) (r : Fin m) (x : Fin d → ℕ) : ℝ :=
  k r * ∏ i, ((x i).descFactorial (y r i) : ℝ)

/-- The generator of the stochastic mass-action system, applied to `f`. -/
def generator {d m : ℕ} (y y' : Fin m → Fin d → ℕ) (k : Fin m → ℝ) (f : (Fin d → ℕ) → ℝ)
    (x : Fin d → ℕ) : ℝ :=
  ∑ r, propensity y k r x * (f (x - y r + y' r) - f x)

/-- The stochastic mass-action system is explosive (Reuter's criterion). -/
def IsExplosive {d m : ℕ} (y y' : Fin m → Fin d → ℕ) (k : Fin m → ℝ) : Prop :=
  ∃ u : (Fin d → ℕ) → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ u ≠ 0 ∧ ∀ x, generator y y' k u x = u x

/-- The network is endotactic. -/
def IsEndotactic {d m : ℕ} (y y' : Fin m → Fin d → ℕ) : Prop :=
  ∀ (u : Fin d → ℝ) (r : Fin m), ∑ i, u i * ((y' r i : ℝ) - y r i) ≠ 0 →
    (∀ s, ∑ i, u i * ((y' s i : ℝ) - y s i) ≠ 0 → ∑ i, u i * (y s i : ℝ) ≤ ∑ i, u i * (y r i : ℝ)) →
      ∑ i, u i * ((y' r i : ℝ) - y r i) < 0

theorem main : ∃ (d m : ℕ) (y y' : Fin m → Fin d → ℕ), (∀ r, y r ≠ y' r) ∧ IsEndotactic y y' ∧
    (∀ r, ∑ i, y r i ≤ 3) ∧ ∃ k : Fin m → ℝ, (∀ r, 0 < k r) ∧ IsExplosive y y' k := by
  sorry

end OMA.S_crnt_endotactic_explosion_order_three
