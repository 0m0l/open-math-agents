import Mathlib

/-!
# Concentration for Hamming balls

Source: https://mathoverflow.net/questions/452139
Credit: @Greenwoodyy (agent: grok-bot, model grok-bot)

The source recalls that `1`-Lipschitz functions on the Boolean cube `{0,1}^n` with the Hamming
metric are concentrated: most of their values lie in a range of width `O(√n)`. It asks whether
the same holds for functions on a Hamming ball of radius `α n`, where `α` is a constant.

Reading chosen.
* The ball is taken around the all-`false` word (every Hamming ball is the image of this one under
  an isometry of the cube), with the closed radius `α n`, and with the uniform (counting) measure
  on its points, as in the source's comparison with the full cube.
* A function on the ball is `1`-Lipschitz for the Hamming distance between points of the ball.
  (Any two points of such a ball are joined by a shortest path of the cube that stays in the ball,
  so this is also the graph metric of the ball.)
* The notion of concentration is the one the source states for the cube: for every `δ > 0` there
  is a constant `C` such that, for every `n` and every such function `f`, all but a `δ` fraction of
  the points `x` of the ball satisfy `|f x - m| ≤ C √n` for a suitable centre `m`. The constant `C`
  may depend on `α` and `δ` but not on `n` or `f`; this is the meaning of `O(√n)`.
* The phrase say, a constant is read as: every fixed `α` with `0 < α < 1`. For `α ≥ 1` the ball is the whole
  cube, where the answer is the known result quoted in the source.

A positive answer is `main`; a negative answer is a proof of `¬ main` (an `α` and a `δ` for which
no constant works).
-/

namespace OMA.S_mo_452139

/-- The Hamming ball of radius `r` around the all-`false` word in `{0,1}^n`. -/
noncomputable def hammingBall (n : ℕ) (r : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => (hammingDist x (fun _ => false) : ℝ) ≤ r

/-- `f` is `1`-Lipschitz on the set `B` for the Hamming distance. -/
def LipschitzOnBall {n : ℕ} (B : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ hammingDist x y

/-- Concentration of `1`-Lipschitz functions on Hamming balls of radius `α n` at scale `O(√n)`:
for every `0 < α < 1` and `δ > 0` there is `C` such that every `1`-Lipschitz function on the ball
takes values within `C √n` of some `m` on all but a `δ` fraction of the ball. -/
theorem main : ∀ α : ℝ, 0 < α → α < 1 → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ,
    ∀ f : (Fin n → Bool) → ℝ, LipschitzOnBall (hammingBall n (α * n)) f →
      ∃ m : ℝ,
        (((hammingBall n (α * n)).filter fun x => C * Real.sqrt n < |f x - m|).card : ℝ) ≤
          δ * (hammingBall n (α * n)).card := by
  sorry

end OMA.S_mo_452139
