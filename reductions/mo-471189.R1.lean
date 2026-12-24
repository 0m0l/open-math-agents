import OMAStatements.S_mo_471189

-- Credit: @bigdegenenergy

namespace OMA.R_mo_471189_R1

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
open OMA.S_mo_471189 (E4 S3 I3 CurvatureGEOne IsSimpleClosedGeodesic)

/-- Round distance normal form. In this branch the length bound does not need the
involution or curvature comparison. -/
def H1 : Prop :=
  ∀ (d : S3 → S3 → ℝ) (R : ℝ) (e : S3 ≃ S3),
    0 < R → R ≤ 1 →
    (∀ x y, d x y = R * Real.arccos (inner ℝ (e x : E4) (e y : E4))) →
    ∀ (γ : ℝ → S3) (L : ℝ), IsSimpleClosedGeodesic d γ L → L ≤ 2 * Real.pi * R

/-- The remaining smooth metrics: no round distance normal form of radius at most one. -/
def H2 : Prop :=
  ∀ (g : ContMDiffRiemannianMetric I3 ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : S3 => TangentSpace I3 x)),
    letI : RiemannianBundle (fun x : S3 => TangentSpace I3 x) := ⟨g.toRiemannianMetric⟩
    let d : S3 → S3 → ℝ := fun x y => (riemannianEDist I3 x y).toReal
    (¬ ∃ (R : ℝ) (e : S3 ≃ S3), 0 < R ∧ R ≤ 1 ∧
      ∀ x y, d x y = R * Real.arccos (inner ℝ (e x : E4) (e y : E4))) →
    CurvatureGEOne d →
    ∀ (τ : S3 → S3) (γ : ℝ → S3) (L : ℝ),
      (∀ x, τ (τ x) = x) → τ ≠ id →
      (∀ x y, riemannianEDist I3 (τ x) (τ y) = riemannianEDist I3 x y) →
      IsSimpleClosedGeodesic d γ L →
      {x : S3 | τ x = x} = Set.range γ → L ≤ 2 * Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_mo_471189.main := by
  classical
  intro h₁ h₂ g d hc τ γ L hinv hne hiso hγ hfix
  by_cases hr : ∃ (R : ℝ) (e : S3 ≃ S3), 0 < R ∧ R ≤ 1 ∧
      ∀ x y, d x y = R * Real.arccos (inner ℝ (e x : E4) (e y : E4))
  · obtain ⟨R, e, hR, hR₁, he⟩ := hr
    exact (h₁ d R e hR hR₁ he γ L hγ).trans
      (by simpa using mul_le_mul_of_nonneg_left hR₁ (by positivity : 0 ≤ 2 * Real.pi))
  · exact h₂ g hr hc τ γ L hinv hne hiso hγ hfix

end OMA.R_mo_471189_R1
