import Mathlib

/-!
# Midpoint convexity on large scales

Source: https://mathoverflow.net/questions/313265

Grelier and Raja, *On uniformly convex functions*, J. Math. Anal. Appl.
505 (2022), 125442, Definition 1.1 and the modulus following it
(https://doi.org/10.1016/j.jmaa.2021.125442), study a strictly positive
midpoint deficit for pairs separated by a fixed distance. The condition
in the question is nonnegativity of their modulus at scale one, so does
not itself require strict uniform convexity. The modulus is extended-real
because an arbitrary continuous function may have deficits unbounded below.

More precisely, among continuous functions the weak condition is the class
of pointwise limits of continuous functions uniformly convex at that fixed
scale. The approximants can be taken to be arbitrarily small positive
quadratic perturbations of the given function. Affine functions separate
the weak and strict conditions. A smooth example separates the large-scale
condition from ordinary convexity.
-/

namespace OMA.S_mo_313265

open Filter
open scoped Topology

noncomputable def gap (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f x + f y) / 2 - f ((x + y) / 2)

noncomputable def modulus (f : ℝ → ℝ) (r : ℝ) : EReal :=
  ⨅ p : {p : ℝ × ℝ // r ≤ |p.1 - p.2|}, ((gap f p.1.1 p.1.2 : ℝ) : EReal)

def largeScale (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x y, r ≤ |x-y| → f ((x+y)/2) ≤ (f x+f y)/2

def uniformAtScale (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y, r ≤ |x-y| → δ ≤ gap f x y

theorem main :
    (∀ (f : ℝ → ℝ) (r : ℝ), 0 < r → Continuous f →
      (largeScale f r ↔ 0 ≤ modulus f r) ∧
      (largeScale f r ↔
        ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n) ∧ uniformAtScale (g n) r) ∧
          ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      (largeScale f r → ∀ a : ℝ, 0 < a → ∀ x y, r ≤ |x-y| →
        a*r^2/4 ≤ gap (fun t => f t + a*t^2) x y)) ∧
    (largeScale (fun _ => 0) 1 ∧ ¬ uniformAtScale (fun _ => 0) 1) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ uniformAtScale f 1 ∧
      ¬ ConvexOn ℝ Set.univ f) := by
  sorry

end OMA.S_mo_313265
