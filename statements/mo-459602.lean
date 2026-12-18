import Mathlib

/-!
# Harmonic Weyl curvature does not imply zero radial Weyl curvature

Source: https://mathoverflow.net/questions/459602

Use the Riemannian Kasner metric on the single global chart with coordinates
`(s, y, x₁, x₂, x₃)` in `ℝ⁵`. The metric is
`exp(2s) ds² + exp(-s) dy² + exp(s) (dx₁² + dx₂² + dx₃²)`.
Thus the base is itself warped over the real line and both warping functions
depend only on `s`. The outer fiber is Euclidean three-space, hence Einstein.

We use the global orthonormal frame obtained by rescaling the coordinate
vectors. Brackets are computed by differentiating these vector fields.
The Koszul formula in this frame gives the Levi-Civita connection, whose
curvature is then contracted to obtain the Ricci and Weyl tensors.
-/

open scoped BigOperators

namespace OMA.S_mo_459602

abbrev Point := Fin 5 → ℝ

def delta (i j : Fin 5) : ℝ := if i = j then 1 else 0

noncomputable def exponent (i : Fin 5) : ℝ :=
  if i = 0 then 0 else if i = 1 then -1 / 2 else 1 / 2

noncomputable def frameExponent (i : Fin 5) : ℝ := if i = 0 then 1 else exponent i

noncomputable def weight (x : Point) (i : Fin 5) : ℝ :=
  Real.exp (frameExponent i * x 0)

noncomputable def innerWarp (x : Point) : ℝ := weight x 1

noncomputable def outerWarp (x : Point) : ℝ := weight x 2

noncomputable def metric (x u v : Point) : ℝ :=
  ∑ i, weight x i ^ 2 * u i * v i

noncomputable def frame (x : Point) (i : Fin 5) : Point :=
  fun k => Real.exp (-frameExponent i * x 0) * delta i k

noncomputable def direction (x : Point) (i : Fin 5) (f : Point → ℝ) : ℝ :=
  fderiv ℝ f x (frame x i)

/-- The components of the Lie bracket in the orthonormal frame. -/
noncomputable def bracket (x : Point) (i j k : Fin 5) : ℝ :=
  weight x k * (direction x i (fun y => frame y j k) -
    direction x j (fun y => frame y i k))

/-- The connection coefficients given by the Koszul formula in an orthonormal frame. -/
noncomputable def connection (x : Point) (i j k : Fin 5) : ℝ :=
  (bracket x i j k - bracket x j k i + bracket x k i j) / 2

/-- The component of `R(Eᵢ,Eⱼ)Eₖ` along `Eₗ`. -/
noncomputable def curvature (x : Point) (i j k l : Fin 5) : ℝ :=
  direction x i (fun y => connection y j k l) -
    direction x j (fun y => connection y i k l) +
    ∑ a, (connection x j k a * connection x i a l -
      connection x i k a * connection x j a l -
      bracket x i j a * connection x a k l)

noncomputable def ricci (x : Point) (j k : Fin 5) : ℝ :=
  ∑ i, curvature x i j k i

noncomputable def scalar (x : Point) : ℝ := ∑ i, ricci x i i

noncomputable def schouten (x : Point) (i j : Fin 5) : ℝ :=
  (ricci x i j - scalar x / 8 * delta i j) / 3

/-- The covariant derivative of the Schouten tensor in the orthonormal frame. -/
noncomputable def schoutenDerivative (x : Point) (i j k : Fin 5) : ℝ :=
  direction x i (fun y => schouten y j k) -
    ∑ a, (connection x i j a * schouten x a k + connection x i k a * schouten x j a)

noncomputable def weyl (x : Point) (i j k l : Fin 5) : ℝ :=
  curvature x i j k l -
    (delta i l * schouten x j k + delta j k * schouten x i l -
     delta i k * schouten x j l - delta j l * schouten x i k)

/-- The explicit smooth metric is a doubly warped Ricci-flat metric with zero
Weyl nullity. Its Weyl curvature is harmonic by the Schouten Codazzi criterion
since the Schouten tensor is identically zero. Every differentiable potential
with zero radial Weyl curvature is constant on the whole manifold, which also
rules out any nonconstant potential pulled back from the base. -/
theorem main :
    (∀ i (n : ℕ), ContDiff ℝ n (fun x => weight x i)) ∧
    (∀ x u, u ≠ 0 → 0 < metric x u u) ∧
    (∀ x u v, metric x u v =
      weight x 0 ^ 2 * u 0 * v 0 + innerWarp x ^ 2 * (u 1 * v 1) +
      outerWarp x ^ 2 * (u 2 * v 2 + u 3 * v 3 + u 4 * v 4)) ∧
    (∀ x, 0 < innerWarp x ∧ 0 < outerWarp x) ∧
    (∃ x y, innerWarp x ≠ innerWarp y ∧ outerWarp x ≠ outerWarp y) ∧
    (∀ x i j, metric x (frame x i) (frame x j) = delta i j) ∧
    (∀ x i j, ricci x i j = 0) ∧
    (∀ x i j k, schoutenDerivative x i j k = schoutenDerivative x j i k) ∧
    (∀ x v : Point,
      (∀ i j k, ∑ l, weyl x i j k l * v l = 0) → v = 0) ∧
    (∀ f : Point → ℝ, Differentiable ℝ f →
      (∀ x i j k, ∑ l, weyl x i j k l * direction x l f = 0) →
      ∀ x y, f x = f y) := by
  sorry

end OMA.S_mo_459602
