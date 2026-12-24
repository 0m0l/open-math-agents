import Mathlib

/-!
# The Cartan 3-form on a compact simply connected Lie group

Source: https://mathoverflow.net/questions/62998/cartan-3-form-on-a-lie-group-g

The mathematical claim in the question is that the Cartan 3-form is the generator of
`H³(G, ℝ)` for every connected, simply connected, compact Lie group `G`.
We read “the generator” in the one-dimensional sense used in the discussion: the
class of the form is a one-element real basis. We express this in de Rham cohomology,
so every smooth closed 3-form is cohomologous to a unique real multiple of the
Cartan 3-form. We use the Wess–Zumino normalization: the value at the identity
is minus the invariant inner product of the first vector with the bracket of the
other two. Left translation gives the form at every group element.

The Lie group hypotheses are those of the question, so they include dimension zero.
The compact simple case mentioned in the comments has an additional hypothesis.
-/

namespace OMA.S_mo_62998

open scoped Manifold ContDiff

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G]

/-- A field of alternating covectors on the tangent bundle. -/
abbrev Form (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] (k : ℕ) :=
  (x : G) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ

/-- The coordinate expression of a form, obtained by pullback along the inverse chart. -/
noncomputable def inChart {k : ℕ} (α : Form E G k) (p : G) (y : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  let e := chartAt E p
  (α (e.symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => e.symm z) y)

/-- Each coordinate expression is smooth on the chart target. -/
def Smooth {k : ℕ} (α : Form E G k) : Prop :=
  ∀ p : G, ContDiffOn ℝ ∞ (inChart α p) (chartAt E p).target

/-- The exterior derivative vanishes in every chart. -/
def Closed {k : ℕ} (α : Form E G k) : Prop :=
  Smooth α ∧ ∀ (p : G) (y : E), y ∈ (chartAt E p).target →
    extDerivWithin (inChart α p) (chartAt E p).target y = 0

/-- A smooth 3-form is exact when it is the exterior derivative of a smooth 2-form. -/
def Exact (α : Form E G 3) : Prop :=
  ∃ β : Form E G 2, Smooth β ∧
    ∀ (p : G) (y : E), y ∈ (chartAt E p).target →
      extDerivWithin (inChart β p) (chartAt E p).target y = inChart α p y

variable [Group G]

/-- The real Lie algebra of the Lie group, realized as the tangent space at the identity. -/
abbrev LieAlg (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] :=
  GroupLieAlgebra 𝓘(ℝ, E) G

/-- Translate a tangent vector back to the identity by left multiplication by the inverse. -/
noncomputable def maurerCartan (x : G) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] LieAlg E G :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => x⁻¹ * z) x

theorem main :
    ∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
      [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [ConnectedSpace G] [SimplyConnectedSpace G]
      (B : LieAlg E G →ₗ[ℝ] LieAlg E G →ₗ[ℝ] ℝ),
      (∀ u v, B u v = B v u) →
      (∀ u, u ≠ 0 → 0 < B u u) →
      (∀ u v w : LieAlg E G, B ⁅u, v⁆ w + B v ⁅u, w⁆ = 0) →
      ∃ α : Form E G 3,
        (∀ (x : G) (v : Fin 3 → TangentSpace 𝓘(ℝ, E) x),
          α x v = -B (maurerCartan x (v 0))
            ⁅maurerCartan x (v 1), maurerCartan x (v 2)⁆) ∧
        Closed α ∧
        ∀ η : Form E G 3, Closed η → ∃! r : ℝ, Exact (η - r • α) := by
  sorry

end OMA.S_mo_62998
