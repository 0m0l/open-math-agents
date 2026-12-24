import Mathlib

/-!
# Barely lonely speed sets contain a, b and a + b

Source: https://arxiv.org/abs/2610.40694 (Conjecture 1.20 of H. Yi, K. Gill, R. Kim and B. Bu,
Barely lonely runners: four to seven speeds and short odd relations, latest revision v3)

For a real number `x` let `‖x‖ = min_{k ∈ ℤ} |x - k|`, the distance from `x` to the nearest
integer. For a finite set `V` of positive integers (the speeds) the paper puts
`ML(V) = max_{t ∈ ℝ} min_{v ∈ V} ‖v t‖`. The Lonely Runner Conjecture states `ML(V) ≥ 1/(|V| + 1)`.

*Conjecture 1.20.* Let `n ≥ 4`. Every set of `n` positive integers with `ML < 1/n` contains three
distinct elements `a, b, c` with `a + b = c`. Equivalently, a set of `n ≥ 4` positive integers in
which no element is the sum of two others has `ML ≥ 1/n`.

Conventions:
* A set of `n` positive integers is a `V : Finset ℕ` with `0 < v` for every `v ∈ V` and
  `V.card = n`; as a finite set its elements are distinct, as in the paper.
* `‖x‖` is `nearestIntDist x = |x - round x|` with Mathlib's `round : ℝ → ℤ`. By `round_le` it is
  at most `|x - k|` for every integer `k`, so it is the paper's minimum over `k ∈ ℤ`.
* `ML V` is `⨆ t : ℝ, ⨅ v : V, ‖v t‖`, the minimum taken over the elements of `V` as a subtype
  (a finite family, nonempty here since `n ≥ 4`, so a true minimum). The values lie in `[0, 1/2]`
  (`abs_sub_round`), so the supremum over `t` is the real supremum; it equals the paper's maximum,
  which is attained since `t ↦ min_v ‖v t‖` is continuous and `1`-periodic.
* `1/n` is the real number `1 / (n : ℝ)` and the inequality `ML V < 1/n` is strict, as in the
  paper (it notes that `{1, 2, 6, 11}` has `ML = 1/4` and contains no such triple).
* Three distinct elements: `a, b, c ∈ V` pairwise distinct with `a + b = c` in `ℕ`; in particular
  `a + a = c` does not count.
* `main` states the conjecture in its first form; the Equivalently sentence of the paper is its
  contrapositive.

Credit: @cenyejinxi
-/

namespace OMA.S_barely_lonely_runners_sum_triple

/-- The distance `‖x‖ = min_{k ∈ ℤ} |x - k|` from a real number `x` to the nearest integer. -/
noncomputable def nearestIntDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The loneliness `ML(V) = max_{t ∈ ℝ} min_{v ∈ V} ‖v t‖` of a finite set `V` of speeds, written
as a supremum over `t` of the minimum over the elements of `V` (taken as a subtype). -/
noncomputable def ML (V : Finset ℕ) : ℝ :=
  ⨆ t : ℝ, ⨅ v : V, nearestIntDist (((v : ℕ) : ℝ) * t)

/-- Conjecture 1.20 of arXiv:2610.40694: for `n ≥ 4`, every set of `n` positive integers with
`ML < 1/n` contains three distinct elements `a, b, c` with `a + b = c`. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∀ V : Finset ℕ, (∀ v ∈ V, 0 < v) → V.card = n →
    ML V < 1 / (n : ℝ) →
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c := by
  sorry

end OMA.S_barely_lonely_runners_sum_triple
