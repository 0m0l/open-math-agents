import Mathlib

/-!
# Mixed brackets and horizontal integrability

Source: https://mathoverflow.net/questions/309269

The first two assertions use the vertical projection of a smooth tangent splitting.
This includes the orthogonal splitting of a Riemannian submersion, with vertical
space the kernel of its differential. The third assertion describes the infinitesimal
action of a principal bundle using the differential of each orbit map at the identity.
This differential has the same value on a Lie algebra element as differentiating its
one-parameter subgroup acting on the point. The example uses the additive real group.
-/

namespace OMA.S_mo_309269

open Bundle VectorField
open scoped Manifold ContDiff

section Splitting

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev FieldOn (E : Type*) (M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p

abbrev Projection (E : Type*) (M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p

def Smooth [IsManifold 𝓘(ℝ, E) 1 M] (X : FieldOn E M) : Prop := CMDiff ∞ (T% X)

def Horizontal (P : Projection E M) (X : FieldOn E M) : Prop := ∀ p, P p (X p) = 0

def Vertical (P : Projection E M) (U : FieldOn E M) : Prop := ∀ p, P p (U p) = U p

noncomputable def oNeill (P : Projection E M) (X Y : FieldOn E M) : FieldOn E M :=
  fun p ↦ (2 : ℝ)⁻¹ • P p (mlieBracket 𝓘(ℝ, E) X Y p)

end Splitting

section Orbit

variable {E M G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F G]

/-- The value at a point of the fundamental field of a Lie algebra element. -/
noncomputable def fundamental (act : G → M → M) (v : TangentSpace 𝓘(ℝ, F) (1 : G)) :
    FieldOn E M := fun p ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun g ↦ act g p) 1 v

end Orbit

abbrev Plane := ℝ × ℝ
abbrev ProductBundle := Plane × ℝ

/-- The two horizontal lifts for the metric `dx² + dy² + (dt - x² dy)²`. -/
noncomputable def liftX : ProductBundle → ProductBundle := fun _ ↦ ((1, 0), 0)
noncomputable def liftY : ProductBundle → ProductBundle := fun p ↦ ((0, 1), p.1.1 ^ 2)

noncomputable def verticalProjection (p v : ProductBundle) : ProductBundle :=
  (0, v.2 - p.1.1 ^ 2 * v.1.2)

noncomputable def metric (p u v : ProductBundle) : ℝ :=
  u.1.1 * v.1.1 + u.1.2 * v.1.2 + (verticalProjection p u).2 * (verticalProjection p v).2

noncomputable def translation (a : ℝ) (p : ProductBundle) : ProductBundle := (p.1, p.2 + a)

theorem main :
    (∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (P : Projection E M),
      (∀ p v, P p (P p v) = P p v) →
      (∀ X, Smooth X → Smooth (fun p ↦ P p (X p))) →
      ((∀ X U, Smooth X → Smooth U → Horizontal P X → Vertical P U →
        mlieBracket 𝓘(ℝ, E) X U = 0) ↔
        ∀ p : M, P p = 0 ∨ P p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)) ∧
      ((∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
        Horizontal P (mlieBracket 𝓘(ℝ, E) X (oNeill P X Y))) ↔
       (∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
        Horizontal P (mlieBracket 𝓘(ℝ, E) X Y)))) ∧
    (∀ {E M G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [Group G] [TopologicalSpace G]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F G]
      (P : Projection E M) (act : G → M → M),
      (∀ p, Function.Injective (fun v ↦ fundamental (E := E) (F := F) act v p)) →
      (∀ p, Set.range (fun v ↦ fundamental (E := E) (F := F) act v p) = {u | P p u = u}) →
      ∀ W, Vertical P W →
        (∀ p, ∃! v, fundamental (E := E) (F := F) act v p = W p) ∧
        ((∃ v, fundamental (E := E) (F := F) act v = W) ↔
          ∀ p q, ∃ v, fundamental (E := E) (F := F) act v p = W p ∧
            fundamental (E := E) (F := F) act v q = W q)) ∧
    ((∀ p, verticalProjection p (liftX p) = 0 ∧ verticalProjection p (liftY p) = 0) ∧
      (∀ p u v, metric p u (0, v) = 0 ↔ verticalProjection p u = 0 ∨ v = 0) ∧
      (∀ p u v, verticalProjection p u = 0 → verticalProjection p v = 0 →
        metric p u v = u.1.1 * v.1.1 + u.1.2 * v.1.2) ∧
      (∀ p u, u ≠ 0 → 0 < metric p u u) ∧
      (∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
        fderiv ℝ (fun a : ℝ ↦ translation a p) 0 p.1.1) ∧
      ¬ ∃ v : ℝ, ∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
        fderiv ℝ (fun a : ℝ ↦ translation a p) 0 v) := by sorry

end OMA.S_mo_309269
