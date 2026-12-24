import Mathlib

/-!
# A non-Hausdorff manifold with no metric tensor of any signature

Source: https://mathoverflow.net/questions/267820

Credit: @pankajarm

Question: manifolds are not assumed Hausdorff (as in Hicks' notes). Does every such manifold
admit a metric tensor of a given signature `(p,q)`, as paracompact Hausdorff manifolds do?

Answer formalized here: no. Take two copies of the real line (the lower sheet and the upper
sheet) and identify the point `x > 0` of the lower sheet with the point `x ^ 2` of the upper
sheet. This is a smooth one-dimensional manifold (both inclusions are open embeddings that
cover the space, and the transition map `x ↦ x ^ 2` on `(0, ∞)` is smooth with smooth inverse
`√·`), it is not Hausdorff (the two origins cannot be separated), and it carries no continuous
nondegenerate symmetric 2-tensor at all, so no metric tensor of signature `(1,0)` or `(0,1)`,
smooth or merely continuous.

Reading choices:
* The space is the quotient of `Bool × ℝ` (sheet `false` = lower, `true` = upper) by the
  identification above, with the quotient topology; the charts are the two sheet inclusions.
* In dimension one a symmetric 2-tensor is given in each chart by one coefficient function
  `g b : ℝ → ℝ` (the tensor is `g b x · dx ⊗ dx`). It is nondegenerate exactly when the
  coefficient never vanishes; this covers both possible signatures at once. Compatibility on
  the overlap is the tensor transformation law: the lower coefficient at `x` equals the upper
  coefficient at `x ^ 2` times the square of the derivative of the transition map at `x`.
* We rule out continuous coefficients, which is stronger than ruling out smooth ones.
-/

namespace OMA.S_mo_267820

open Set

/-- The transition map from the lower sheet to the upper sheet, used on `(0, ∞)`. -/
def lift (x : ℝ) : ℝ := x ^ 2

/-- Send each point to its representative: positive points of the lower sheet move to the
upper sheet via `lift`, all other points stay where they are. -/
noncomputable def representative (p : Bool × ℝ) : Bool × ℝ :=
  if p.1 = false ∧ 0 < p.2 then (true, lift p.2) else p

/-- Two points are identified when they have the same representative. -/
def Identified (p q : Bool × ℝ) : Prop :=
  representative p = representative q

/-- The glued space, with the quotient topology. -/
abbrev Glued := Quot Identified

/-- The inclusion of a sheet: the inverse of the chart on that sheet. -/
def sheet (b : Bool) (x : ℝ) : Glued := Quot.mk _ (b, x)

/-- A continuous nondegenerate symmetric 2-tensor on the glued space, described by its
coefficient in each chart and the transformation law on the overlap. -/
def IsMetricTensor (g : Bool → ℝ → ℝ) : Prop :=
  (∀ b, Continuous (g b)) ∧ (∀ b x, g b x ≠ 0) ∧
    ∀ x : ℝ, 0 < x → g false x = deriv lift x ^ 2 * g true (lift x)

/-- The glued line is a smooth non-Hausdorff manifold carrying no metric tensor of any
signature. -/
theorem main :
    (∀ b : Bool, Topology.IsOpenEmbedding (sheet b)) ∧
      (∀ p : Glued, ∃ b x, sheet b x = p) ∧
      (∀ x y : ℝ, sheet false x = sheet true y ↔ 0 < x ∧ y = lift x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) lift (Ioi 0) ∧
      MapsTo lift (Ioi 0) (Ioi 0) ∧ MapsTo Real.sqrt (Ioi 0) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), Real.sqrt (lift x) = x ∧ lift (Real.sqrt x) = x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) ∧
      ¬ T2Space Glued ∧
      ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g := by
  sorry

end OMA.S_mo_267820
