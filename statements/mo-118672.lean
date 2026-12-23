import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Geodesic reversibility without a reversible-plus-exact decomposition on S²

Source: https://mathoverflow.net/questions/118672/reversibility-vs-geodesic-reversibility-for-finsler-metrics-on-the-two-sphere
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The extremals in the question are regular solutions of the
Euler–Lagrange equation for the positively homogeneous length integrand.
This equation permits changes of parameter that preserve orientation.
Geodesic reversibility asks that reversing the orientation also
produce an extremal.
-/

namespace OMA.S_mo_118672

open Bundle Manifold Set
open scoped ContDiff Manifold

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev FinslerField := (x : Sphere) → TangentSpace (𝓡 2) x → ℝ

def inChart (F : FinslerField) (p : Sphere) (q v : E) : ℝ :=
  let inv := (chartAt E p).symm
  F (inv q) (mfderiv (𝓡 2) (𝓡 2) inv q v)

def IsFinslerMetric (F : FinslerField) : Prop :=
  (∀ x : Sphere, F x 0 = 0 ∧
    ∀ v : TangentSpace (𝓡 2) x, (v ≠ 0 → 0 < F x v) ∧
      ∀ a : ℝ, 0 < a → F x (a • v) = a * F x v) ∧
  ∀ p : Sphere,
    let c := chartAt E p
    ContDiffOn ℝ ∞ (fun z : E × E => inChart F p z.1 z.2)
      (c.target ×ˢ {v : E | v ≠ 0}) ∧
    ∀ q ∈ c.target, ∀ v w : E, v ≠ 0 → w ≠ 0 →
      let energy := fun v' : E => (inChart F p q v') ^ 2 / 2
      0 < fderiv ℝ (fderiv ℝ energy) v w w

/-- Regular extremals of length on an open parameter interval. -/
def IsLengthGeodesic (F : FinslerField) (γ : ℝ → Sphere) (a b : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo a b) ∧
  ∀ t ∈ Ioo a b, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (show ℝ from 1) ≠ 0 ∧
    ∀ p : Sphere, γ t ∈ (chartAt E p).source → ∀ i : Fin 2,
      let position := fun s : ℝ => chartAt E p (γ s)
      let velocity := fun s : ℝ => deriv position s
      let e := EuclideanSpace.single i (1 : ℝ)
      deriv (fun s : ℝ => fderiv ℝ (inChart F p (position s)) (velocity s) e) t =
        fderiv ℝ (fun q : E => inChart F p q (velocity t)) (position t) e

def IsGeodesicallyReversible (F : FinslerField) : Prop :=
  ∀ (a b : ℝ) (γ : ℝ → Sphere), a < b →
    IsLengthGeodesic F γ a b → IsLengthGeodesic F (fun t => γ (-t)) (-b) (-a)

def HasReversibleExactDecomposition (F : FinslerField) : Prop :=
  ∃ (G : FinslerField) (f : Sphere → ℝ),
    IsFinslerMetric G ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ (x : Sphere) (v : TangentSpace (𝓡 2) x),
      let df : ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x v
      G x (-v) = G x v ∧ F x v = G x v + df

theorem main :
    ∃ F : FinslerField,
      IsFinslerMetric F ∧ IsGeodesicallyReversible F ∧
        ¬ HasReversibleExactDecomposition F := by
  sorry

end

end OMA.S_mo_118672
