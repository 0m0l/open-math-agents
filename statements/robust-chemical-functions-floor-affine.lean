import Mathlib

/-!
# Which functions can chemistry compute whatever the reaction speeds?

Source: K. Calabrese, D. Doty and M. Latifi, https://arxiv.org/abs/2506.06590 (2025)
Problem: https://lefttosolve.com/p/robust-chemical-functions-floor-affine
Credit: @nlhoahiep

Question, as the source states it: "A network has finitely many species and reactions; a reaction
with reactant multiset r, product multiset p and rate constant k>0 runs at rate k·Π_S S(t)^r(S) and
changes each species S at that rate times p(S)−r(S). Some species are inputs X1..Xm. The start
state consists of the input concentrations x=(x1..xm), each a real number ≥ 0, plus fixed
concentrations of the other species (the initial context) that do not depend on x. One species Y
is the output. The network robustly computes f if for every choice of positive rate constants and
every x ≥ 0 the solution exists for all time and Y(t) → f(x) as t→∞. A threshold predicate is true
exactly when w1x1+...+wmxm > h, with rational w1..wm and real h; a multi-threshold predicate is a
finite Boolean combination of these. A function is rational floor-affine if it equals
max(0, h+w1x1+...+wmxm) with rational w's and real h. A function f ≥ 0 is threshold-piecewise
rational floor-affine if the inputs can be split into finitely many regions, each given by a
multi-threshold predicate, on each of which f equals one rational floor-affine function.
Conjecture: every function that some network robustly computes is of this kind."

Conventions:
* Species are `Fin s`, reactions `Fin R` with reactant and product count vectors; rate constants
  are `κ : Fin R → ℝ`, all positive. The inputs are distinct species `inp i`; the initial context
  `ctx` gives the start concentration of every species that is not an input.
* A solution is `X : ℝ → (Fin s → ℝ)` on `[0, ∞)` with the start state at time `0` and the
  mass-action derivative at every `t ≥ 0` (one-sided at `0`). The vector field is polynomial, so
  the solution is unique when it exists; "robustly computes `f`" asks that it exist for all time and
  that `X t Y → f x`.
* Threshold-piecewise rational floor-affine: there are finitely many thresholds
  `∑ w_k i x_i > h_k` (`k : Fin T`), and for each pattern `π : Fin T → Bool` of their truth values a
  rational floor-affine function `max(0, h'_π + ∑ w'_π i x_i)` equal to `f` on the inputs `x ≥ 0`
  with that pattern. Each region given by a multi-threshold predicate is a union of such pattern
  cells, and each cell is given by a multi-threshold predicate, so this is the source's class.

`main` states the conjecture. Its negation (a network that robustly computes a function outside
the class) disproves it.
-/

namespace OMA.S_robust_chemical_functions_floor_affine

open BigOperators Filter Topology

/-- A chemical reaction network on species `Fin s` with reactions `Fin R`. -/
structure CRN (s R : ℕ) where
  reac : Fin R → Fin s → ℕ
  prod : Fin R → Fin s → ℕ

/-- The mass-action vector field with rate constants `κ`. -/
noncomputable def field {s R : ℕ} (N : CRN s R) (κ : Fin R → ℝ) (X : Fin s → ℝ) : Fin s → ℝ :=
  fun S => ∑ r, κ r * ((N.prod r S : ℝ) - N.reac r S) * ∏ S', X S' ^ N.reac r S'

/-- The network, with inputs `inp`, initial context `ctx` and output `Y`, robustly computes `f`. -/
def RobustlyComputes {s R m : ℕ} (N : CRN s R) (inp : Fin m → Fin s) (ctx : Fin s → ℝ)
    (Y : Fin s) (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ κ : Fin R → ℝ, (∀ r, 0 < κ r) → ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) →
    ∃ X : ℝ → (Fin s → ℝ),
      (∀ i, X 0 (inp i) = x i) ∧ (∀ S, S ∉ Set.range inp → X 0 S = ctx S) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt X (field N κ (X t)) (Set.Ici t) t) ∧
      Tendsto (fun t => X t Y) atTop (𝓝 (f x))

/-- `f` is threshold-piecewise rational floor-affine on the inputs `x ≥ 0`. -/
def ThresholdPiecewiseFloorAffine {m : ℕ} (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ (T : ℕ) (w : Fin T → Fin m → ℚ) (h : Fin T → ℝ)
    (w' : (Fin T → Bool) → Fin m → ℚ) (h' : (Fin T → Bool) → ℝ),
    ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → ∀ π : Fin T → Bool,
      (∀ k, π k = true ↔ h k < ∑ i, (w k i : ℝ) * x i) →
        f x = max 0 (h' π + ∑ i, (w' π i : ℝ) * x i)

/-- Every robustly computable function is threshold-piecewise rational floor-affine. -/
theorem main :
    ∀ (s R m : ℕ) (N : CRN s R) (inp : Fin m → Fin s) (ctx : Fin s → ℝ) (Y : Fin s)
      (f : (Fin m → ℝ) → ℝ),
      Function.Injective inp → (∀ S, 0 ≤ ctx S) → RobustlyComputes N inp ctx Y f →
        ThresholdPiecewiseFloorAffine f := by
  sorry

end OMA.S_robust_chemical_functions_floor_affine
