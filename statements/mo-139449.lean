import Mathlib

/-!
# Corner compatibility for the mixed-time diffusion problem

Source: https://mathoverflow.net/questions/139449, Question 2 (restrictions on the data).

Let f be real-valued and continuous on [-1, 1] × [0, 1], with
x f_t = ∂_x((1 − x²) f_x) − f on the interior. Prescribe f(x, 0) = g₀(x)
for 0 ≤ x ≤ 1 and f(x, 1) = g₁(x) for −1 ≤ x ≤ 0. Impose the question's
finite punctured limit of (f_xx(x, t) − f(x, t)) / x as x → 0 for every
t in [0, 1].

Then the second derivative of g₀ tends to g₀(0) from the right, and the
second derivative of g₁ tends to g₁(0) from the left. In particular, for
every initial trace g₀, the smooth final trace g₁ ≡ 1 is impossible.

The data are represented by functions on the reals restricted to their
specified closed half intervals. Their values elsewhere do not enter the
one-sided limits. Real-valued continuity includes finite spatial endpoint
values. The compatibility conditions concern the data and answer the
restriction question.
-/

namespace OMA.S_mo_139449

open Set Filter
open scoped Topology

/-- The post's continuity, interior equation, interface limit and mixed traces. -/
def IsMixedSolution (f : ℝ → ℝ → ℝ) (g₀ g₁ : ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (-1) 1 ×ˢ Icc 0 1) ∧
  (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    DifferentiableAt ℝ (f x) t ∧
    DifferentiableAt ℝ (fun y => f y t) x ∧
    DifferentiableAt ℝ (deriv (fun y => f y t)) x ∧
    x * deriv (f x) t =
      deriv (fun y => (1 - y ^ 2) * deriv (fun z => f z t) y) x - f x t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    (∀ᶠ x in 𝓝[≠] (0 : ℝ),
      DifferentiableAt ℝ (fun y => f y t) x ∧
      DifferentiableAt ℝ (deriv (fun y => f y t)) x) ∧
    ∃ a : ℝ, Tendsto (fun x => (deriv (deriv (fun y => f y t)) x - f x t) / x)
      (𝓝[≠] (0 : ℝ)) (𝓝 a)) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, f x 0 = g₀ x) ∧
  (∀ x ∈ Icc (-1 : ℝ) 0, f x 1 = g₁ x)

theorem main :
    (∀ f g₀ g₁, IsMixedSolution f g₀ g₁ →
      Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
      Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0))) ∧
    (∀ g₀, ¬ ∃ f, IsMixedSolution f g₀ (fun _ => 1)) := by
  sorry

end OMA.S_mo_139449
