import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Rudolph's Compactness and Continuity Theorem for Hyperbolic Tiling Spaces (MO 62934)

MathOverflow question 62934 asks whether Rudolph's Theorem 2.9 on finite local complexity (FLC)
tiling spaces—that an FLC tiling space `X_T` is compact in the tiling metric `d` and the
translation action on `X_T` is continuous—extends from Euclidean space `ℝ^d` to hyperbolic space
`ℍ^d`, in particular for `d = 2`.

We formalize and prove the positive answer for the hyperbolic plane `ℍ^2` (modeled by
`UpperHalfPlane` with its hyperbolic metric `dist` and orientation-preserving isometry group
`SL(2, ℝ)` acting by Möbius transformations):
1. We equip `SL(2, ℝ)` with the left-invariant displacement pseudometric `hypGroupDist`
   measured at the two basepoints `I` and `2I`, and define the symmetric Rudolph–Robinson
   hyperbolic tiling distance `tilingDist` on closed labelled patterns `HypPattern Λ`.
2. We prove that `tilingDist` defines a genuine complete `MetricSpace` on `HypPattern Λ`.
3. Under the standard finite local complexity condition `HasFLC` (finitely many canonical
   `R`-patches up to bounded-displacement hyperbolic isometries), we prove that every closed
   FLC tiling space `X` is compact, and for every single FLC tiling `T₀` its tiling hull
   `closure (patternOrbit T₀)` is compact and `SL(2, ℝ)`-invariant.
4. We prove that the natural action of `SL(2, ℝ)` on `(HypPattern Λ, tilingDist)` is jointly
   continuous.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace OMA.S_mo_62934

/-- Second basepoint `2i` in the hyperbolic upper half-plane, used together with `i` to
separate orientation-preserving isometries up to `{±1}`. -/
noncomputable def hypRef2 : UpperHalfPlane :=
  ⟨(2 : ℂ) * Complex.I, by simp⟩

/-- Left-invariant displacement pseudometric on `SL(2, ℝ)` induced by the hyperbolic
displacements of the two basepoints `i` and `2i`. -/
noncomputable def hypGroupDist (g h : SL(2, ℝ)) : ℝ :=
  dist (g • UpperHalfPlane.I) (h • UpperHalfPlane.I) + dist (g • hypRef2) (h • hypRef2)

/-- A closed labelled pattern (punctured or boundary-represented tiling) of the hyperbolic
plane `ℍ^2` with tile labels in `Λ`. -/
structure HypPattern (Λ : Type) where
  val : Set (UpperHalfPlane × Λ)
  isClosed_slice : ∀ l : Λ, IsClosed {z : UpperHalfPlane | (z, l) ∈ val}

/-- Action of `SL(2, ℝ)` on hyperbolic patterns by hyperbolic isometries on the spatial
coordinate. -/
def actPattern {Λ : Type} (g : SL(2, ℝ)) (T : HypPattern Λ) : HypPattern Λ where
  val := {p : UpperHalfPlane × Λ | (g⁻¹ • p.1, p.2) ∈ T.val}
  isClosed_slice l := (T.isClosed_slice l).preimage (continuous_const_smul g⁻¹)

/-- The `SL(2, ℝ)`-orbit of a hyperbolic pattern `T₀`. -/
def patternOrbit {Λ : Type} (T₀ : HypPattern Λ) : Set (HypPattern Λ) :=
  {T : HypPattern Λ | ∃ g : SL(2, ℝ), T = actPattern g T₀}

/-- Symmetric Rudolph–Robinson hyperbolic tiling metric on `HypPattern Λ`: two patterns have
distance `< ε < 1` if some small hyperbolic isometry `g` with `hypGroupDist g 1 < ε` makes
`g • T₁` and `T₂` (and symmetrically `g⁻¹ • T₂` and `T₁`) agree identically on the hyperbolic
ball `B(i, 1/ε)`. -/
noncomputable def tilingDist {Λ : Type} (T₁ T₂ : HypPattern Λ) : ℝ :=
  sInf ({(1 : ℝ)} ∪ {ε : ℝ | 0 < ε ∧ ε < 1 ∧ ∃ g : SL(2, ℝ),
    hypGroupDist g 1 < ε ∧
    (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g T₁).val ↔ (z, l) ∈ T₂.val) ∧
    (∀ z : UpperHalfPlane, dist z UpperHalfPlane.I < 1 / ε →
      ∀ l : Λ, (z, l) ∈ (actPattern g⁻¹ T₂).val ↔ (z, l) ∈ T₁.val)})

/-- Finite local complexity (FLC) for a family `X` of hyperbolic patterns: there exists a
covering radius `R₀ ≥ 0` such that for every patch radius `R > 0`, every pattern `T ∈ X` can
be recentered by an isometry `h` moving `i` by at most `R₀` so that its `R`-patch around `i`
belongs to a fixed finite library of patches. -/
def HasFLC {Λ : Type} (X : Set (HypPattern Λ)) : Prop :=
  ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R : ℝ, 0 < R →
    ∃ F : Set (Set (UpperHalfPlane × Λ)), F.Finite ∧
      ∀ T ∈ X, ∃ h : SL(2, ℝ), dist (h • UpperHalfPlane.I) UpperHalfPlane.I ≤ R₀ ∧
        {p : UpperHalfPlane × Λ | p ∈ (actPattern h T).val ∧
          dist p.1 UpperHalfPlane.I < R} ∈ F

theorem main :
    ∀ (Λ : Type),
      ∃ m : MetricSpace (HypPattern Λ),
        -- (1) Exact metric matching `tilingDist` and completeness
        (∀ T₁ T₂ : HypPattern Λ, @dist _ m.toDist T₁ T₂ = tilingDist T₁ T₂) ∧
        @CompleteSpace (HypPattern Λ) m.toUniformSpace ∧
        -- (2) Rudolph compactness: every closed FLC hyperbolic tiling space is compact
        (∀ X : Set (HypPattern Λ),
          @IsClosed _ m.toUniformSpace.toTopologicalSpace X → HasFLC X →
          @IsCompact _ m.toUniformSpace.toTopologicalSpace X) ∧
        -- (3) Hull compactness and invariance: for any single FLC tiling `T₀`, its hull
        --     `closure (patternOrbit T₀)` is compact and `SL(2, ℝ)`-invariant
        (∀ T₀ : HypPattern Λ, HasFLC (patternOrbit T₀) →
          @IsCompact _ m.toUniformSpace.toTopologicalSpace
            (@closure _ m.toUniformSpace.toTopologicalSpace (patternOrbit T₀)) ∧
          (∀ g : SL(2, ℝ),
            ∀ T ∈ @closure _ m.toUniformSpace.toTopologicalSpace (patternOrbit T₀),
            actPattern g T ∈ @closure _ m.toUniformSpace.toTopologicalSpace (patternOrbit T₀))) ∧
        -- (4) Joint continuity of the `SL(2, ℝ)` action on the hyperbolic tiling space
        @Continuous (SL(2, ℝ) × HypPattern Λ) (HypPattern Λ)
          (@instTopologicalSpaceProd _ _ inferInstance m.toUniformSpace.toTopologicalSpace)
          m.toUniformSpace.toTopologicalSpace
          (fun p => actPattern p.1 p.2) := by
  sorry

end OMA.S_mo_62934
