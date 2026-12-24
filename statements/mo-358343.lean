import Mathlib

/-!
# Exceptional divisor with rho(E/D) > 1: the two rulings of the quadric exceptional divisor

Source: https://mathoverflow.net/questions/358343
Question (quoted): "It is true that $\rho(E/D)=1$ ? [...] if $X$ is smooth and $\dim(D)=\dim(X)-3$, the general
fibres are either $\mathbb{P}^2$ or $\mathbb{P}^1\times \mathbb{P}^1$; in the second case, are the two fibrations of
$\mathbb{P}^1\times \mathbb{P}^1$ numerically equivalent in $E$ ?"
A comment (T. Ducat) answers negatively with the blow-up of a (locally analytically) ordinary 3-fold node, whose
exceptional divisor is the smooth quadric surface $\{x^2+y^2+z^2+t^2=0\} \cong \mathbb{P}^1\times\mathbb{P}^1$.

Proved here: over any field `K`, for the quadric cone `x₀x₃ = x₁x₂` in `K⁴` (the split form of the node's quadric;
over `ℂ` it is a linear change of coordinates of `x²+y²+z²+t²`):
(a) every Segre vector `segre u v = (u₀v₀, u₀v₁, u₁v₀, u₁v₁)` lies on the quadric, and every nonzero point of the
    quadric is `segre u v` with `u, v ≠ 0` (the Segre map `ℙ¹ × ℙ¹ → Q` is onto);
(b) `segre u v` determines `(u, v)` up to `(u, v) ↦ (c u, c⁻¹ v)` (the Segre map is injective on `ℙ¹ × ℙ¹`);
(c) for `u ≠ 0` the first ruling `ruling1 u = {segre u v}` is a 2-dimensional subspace (a projective line in `Q`),
    and likewise `ruling2 v`;
(d) two lines of the same ruling through non-proportional parameters meet only in `0` (disjoint in `ℙ³`);
(e) a line of the first ruling and a line of the second ruling meet exactly in the span of `segre u v`
    (one point of `ℙ³`), and `segre u v ≠ 0`.
Relation to the question: this is the geometric core of the comment's counterexample to the last question: the two
rulings `f₁, f₂` of `E ≅ ℙ¹ × ℙ¹` satisfy `f₁·f₁ = 0` (disjoint fibres, (d)) and `f₁·f₂ = 1` ((e)), so no nonzero
multiples of the two fibre classes are numerically equivalent on `E`.
Not settled here: the step from (d),(e) to intersection numbers / numerical classes (Mathlib has no intersection
theory on surfaces); that the node blow-up is a divisorial contraction of Q-factorial terminal varieties; the
general question `ρ(E/D) = 1` and the 4-fold questions in the comments.
Modelling choices: points of `ℙ¹`, `ℙ³` are represented by nonzero vectors of `K²`, `K⁴`; lines of `ℙ³` by
2-dimensional subspaces, given as ranges of injective linear maps; "`[u] ≠ [u']` in `ℙ¹`" is written as
`u₀u'₁ - u₁u'₀ ≠ 0`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_358343

variable {K : Type*} [Field K]

/-- The Segre vector of `(u, v) ∈ K² × K²`: `(u₀v₀, u₀v₁, u₁v₀, u₁v₁)`. -/
def segre (u v : Fin 2 → K) : Fin 4 → K := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]

/-- The quadratic form `x₀x₃ - x₁x₂` whose zero set is the quadric `Q ≅ ℙ¹ × ℙ¹`. -/
def quad (x : Fin 4 → K) : K := x 0 * x 3 - x 1 * x 2

/-- The first ruling through `u`: the linear map `v ↦ segre u v` (its range is a line of `Q` when `u ≠ 0`). -/
def ruling1 (u : Fin 2 → K) : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := segre u v
  map_add' a b := by ext i; fin_cases i <;> simp [segre] <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp [segre] <;> ring

/-- The second ruling through `v`: the linear map `u ↦ segre u v`. -/
def ruling2 (v : Fin 2 → K) : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun u := segre u v
  map_add' a b := by ext i; fin_cases i <;> simp [segre] <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp [segre] <;> ring

theorem main :
    -- (a) the Segre image is exactly the (nonzero part of the) quadric
    (∀ u v : Fin 2 → K, quad (segre u v) = 0) ∧
    (∀ x : Fin 4 → K, x ≠ 0 → quad x = 0 → ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧ x = segre u v) ∧
    -- (b) injectivity of the Segre map on ℙ¹ × ℙ¹
    (∀ u v u' v' : Fin 2 → K, u ≠ 0 → v ≠ 0 → segre u v = segre u' v' →
      ∃ c : K, c ≠ 0 ∧ u' = c • u ∧ v = c • v') ∧
    -- (c) the rulings are lines
    (∀ u : Fin 2 → K, u ≠ 0 → Function.Injective (ruling1 u)) ∧
    (∀ v : Fin 2 → K, v ≠ 0 → Function.Injective (ruling2 v)) ∧
    -- (d) distinct lines of the same ruling are disjoint
    (∀ u u' : Fin 2 → K, u 0 * u' 1 - u 1 * u' 0 ≠ 0 →
      LinearMap.range (ruling1 u) ⊓ LinearMap.range (ruling1 u') = ⊥) ∧
    (∀ v v' : Fin 2 → K, v 0 * v' 1 - v 1 * v' 0 ≠ 0 →
      LinearMap.range (ruling2 v) ⊓ LinearMap.range (ruling2 v') = ⊥) ∧
    -- (e) lines of different rulings meet in exactly one point
    (∀ u v : Fin 2 → K, u ≠ 0 → v ≠ 0 → segre u v ≠ 0 ∧
      LinearMap.range (ruling1 u) ⊓ LinearMap.range (ruling2 v) = K ∙ segre u v) := by
  sorry

end OMA.S_mo_358343
