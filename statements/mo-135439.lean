import Mathlib

/-!
# Embedding of the product of two Grassmannians into a Grassmannian

Source: https://mathoverflow.net/questions/135439

Question. Let `Φ : G_{k₁}(ℝ^{n₁}) × G_{k₂}(ℝ^{n₂}) → G_k(ℝ^n)` be an embedding, where
`G_k(ℝ^n)` is the Grassmannian of `k`-planes in `ℝ^n`. Assume that
`k₁(n₁-k₁) + k₂(n₂-k₂) + 1 = k(n-k)`. Is it true that only two cases are possible:
`P¹ × P¹ → P³`, or `P^{m} → P^{m+1}`, where one factor is a point?

`main` states the claim from the question, which is a yes-or-no question.

Conventions.
* `Grass k n` models `G_k(ℝ^n)` as the set of real `n × n` orthogonal projection
  matrices of trace `k`, meaning symmetric idempotent matrices. The bijection
  sends `P` to its range. This set is a compact smooth submanifold of the
  normed ambient space `Fin n → Fin n → ℝ`.
* An embedding here means a smooth embedding. Both manifolds are compact
  submanifolds of Euclidean spaces. So a smooth embedding of the source into
  the target is the same as an ambient `C^∞` map `F` with two properties.
  First, `F` maps the source into the target. Second, `F` has a uniform lower
  Lipschitz bound on the source. This bound gives injectivity, injectivity of
  the differential on tangent vectors, and, by compactness, a homeomorphism
  onto the image. Every smooth map out of a compact submanifold extends to the
  whole ambient space, so asking for a global `F` loses nothing.
* The points `G_0(ℝ^n)` and `G_n(ℝ^n)` are allowed as factors, because the
  second listed case `P^{m} → P^{m+1}` needs one factor to be a point.
* `IsRP k n d` says that the parameters `(k, n)` give the real projective
  space `P^d`. For `d ≥ 1` this means `n = d + 1` and `k = 1` or `k = d`, since
  `P^{n-1} = G_1(ℝ^n) = G_{n-1}(ℝ^n)`. For `d = 0` it also allows a point,
  `k = 0` or `k = n`.
* The guards `k₁ ≤ n₁`, `k₂ ≤ n₂`, `k ≤ n` keep every Grassmannian nonempty, so
  the embedding hypothesis is never vacuous. They also keep the natural number
  subtractions in the dimension formula exact.
-/

namespace OMA.S_mo_135439

/-- The ambient normed space of real `n × n` arrays, with the sup norm. -/
abbrev Amb (n : ℕ) : Type := Fin n → Fin n → ℝ

/-- The Grassmannian `G_k(ℝ^n)`, as the set of orthogonal projection matrices
(symmetric and idempotent) of trace `k`. -/
def Grass (k n : ℕ) : Set (Amb n) :=
  {P | Matrix.transpose (Matrix.of P) = Matrix.of P ∧
       Matrix.of P * Matrix.of P = Matrix.of P ∧
       Matrix.trace (Matrix.of P) = (k : ℝ)}

/-- The source manifold `G_{k₁}(ℝ^{n₁}) × G_{k₂}(ℝ^{n₂})` inside its ambient space. -/
def Source (k₁ n₁ k₂ n₂ : ℕ) : Set (Amb n₁ × Amb n₂) :=
  Grass k₁ n₁ ×ˢ Grass k₂ n₂

/-- There is a smooth embedding of `G_{k₁}(ℝ^{n₁}) × G_{k₂}(ℝ^{n₂})` into `G_k(ℝ^n)`.
It is given by an ambient `C^∞` map that sends the source into the target and
has a uniform lower Lipschitz bound on the source. -/
def SmoothEmbeds (k₁ n₁ k₂ n₂ k n : ℕ) : Prop :=
  ∃ F : Amb n₁ × Amb n₂ → Amb n,
    (∀ m : ℕ, ContDiff ℝ m F) ∧
    Set.MapsTo F (Source k₁ n₁ k₂ n₂) (Grass k n) ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Source k₁ n₁ k₂ n₂, ∀ y ∈ Source k₁ n₁ k₂ n₂,
        c * ‖x - y‖ ≤ ‖F x - F y‖

/-- The parameters `(k, n)` give the real projective space `P^d`. For `d ≥ 1`
this means `G_1(ℝ^{d+1})` or `G_d(ℝ^{d+1})`. For `d = 0` it also allows a point,
`G_0(ℝ^n)` or `G_n(ℝ^n)`. -/
def IsRP (k n d : ℕ) : Prop :=
  (n = d + 1 ∧ (k = 1 ∨ k = d)) ∨ (d = 0 ∧ (k = 0 ∨ k = n))

/-- The claim from the question. Take a smooth embedding
`G_{k₁}(ℝ^{n₁}) × G_{k₂}(ℝ^{n₂}) → G_k(ℝ^n)` with
`k₁(n₁-k₁) + k₂(n₂-k₂) + 1 = k(n-k)`. Then it is either `P¹ × P¹ → P³`, or
`P^{m} → P^{m+1}` with one factor a point. -/
theorem main :
    ∀ k₁ n₁ k₂ n₂ k n : ℕ, k₁ ≤ n₁ → k₂ ≤ n₂ → k ≤ n →
      k₁ * (n₁ - k₁) + k₂ * (n₂ - k₂) + 1 = k * (n - k) →
      SmoothEmbeds k₁ n₁ k₂ n₂ k n →
      (IsRP k₁ n₁ 1 ∧ IsRP k₂ n₂ 1 ∧ IsRP k n 3) ∨
      ∃ m : ℕ,
        ((IsRP k₁ n₁ 0 ∧ IsRP k₂ n₂ m) ∨ (IsRP k₁ n₁ m ∧ IsRP k₂ n₂ 0)) ∧
        IsRP k n (m + 1) := by sorry

end OMA.S_mo_135439