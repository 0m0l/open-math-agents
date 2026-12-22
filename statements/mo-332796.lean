import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Negative sectional curvature with a positive Hermitian sectional value

Source: https://mathoverflow.net/questions/332796/hermitian-sectional-curvature

This addresses the main question. The example is the indicated smooth metric on an open
neighborhood of the origin in real four-space, with its ordinary coordinate frame.
The displayed connection is verified to be symmetric and metric compatible. The curvature
uses its directional derivatives and is complexified in the coordinate frame over `ℂ`.
-/

open scoped BigOperators ContDiff

namespace OMA.S_mo_332796

abbrev V := Fin 4 → ℝ

def dot {K : Type*} [CommRing K] (u v : Fin 4 → K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def omega {K : Type*} [CommRing K] (u v : Fin 4 → K) : K :=
  u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2)

def rot (u : V) : V := fun i ↦
  if i.val = 0 then -u 1 else if i.val = 1 then u 0 else if i.val = 2 then -u 3 else u 2

noncomputable def scale (x : V) : ℝ := 1 + dot x x / 2

noncomputable def metric (x u v : V) : ℝ :=
  scale x * dot u v + 2 * omega x u * omega x v

noncomputable def lower (x u v : V) : V :=
  (1 / 2 : ℝ) • (dot x u • v + dot x v • u - dot u v • x) +
    (2 : ℝ) • (omega x v • rot u + omega x u • rot v)

noncomputable def inverseMetric (x y : V) : V :=
  (1 / scale x : ℝ) • y -
    (2 * dot (rot x) y / (scale x * (scale x + 2 * dot x x))) • rot x

noncomputable def connection (x u v : V) : V := inverseMetric x (lower x u v)

/-- Directional derivative in the standard affine chart. -/
noncomputable def along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E) (x h : V) : E := deriv (fun t : ℝ ↦ f (x + t • h)) 0

/-- The convention is `R(u,v,z,w) = g(R(u,v)w,z)`. Constant coordinate vector fields commute. -/
noncomputable def curvature (x u v z w : V) : ℝ :=
  metric x
    (along (fun p ↦ connection p v w) x u - along (fun p ↦ connection p u w) x v +
      connection x u (connection x v w) - connection x v (connection x u w)) z

def unit (i : Fin 4) : V := fun j ↦ if j = i then 1 else 0

noncomputable def hermitian (x : V) (u v : Fin 4 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (curvature x (unit i) (unit j) (unit k) (unit l) : ℂ) *
    u i * v j * (star (u k)) * (star (v l))

theorem main :
    ContDiff ℝ ∞ (fun p : V × V × V ↦ metric p.1 p.2.1 p.2.2) ∧
    (∀ x u v, metric x u v = metric x v u) ∧
    (∀ x u, u ≠ 0 → 0 < metric x u u) ∧
    (∀ x u v, connection x u v = connection x v u) ∧
    (∀ x u v w, along (fun p ↦ metric p v w) x u =
      metric x (connection x u v) w + metric x v (connection x u w)) ∧
    ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧
      (∀ x ∈ U, ∀ u v, curvature x u v u v ≤ 0) ∧
      ∃ u v, hermitian 0 u v = 4 := by
  sorry

end OMA.S_mo_332796
