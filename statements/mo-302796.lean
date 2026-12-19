import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Boundary of a cotangent bundle in adapted coordinates

Source: https://mathoverflow.net/questions/302796
Credit: @samuelkahessay

Work in arbitrary collar coordinates (x,t), t ≥ 0, with inward normal
ν = ∂t. E is the boundary coordinate space. In a cotangent chart the
fiber is unrestricted, so the boundary is cut out by t = 0 as well.
The coordinate calculations below give the structure along every such
collar. Fixing the collar fixes the normal used to split covectors by
restriction and evaluation on ν. Both operations are intrinsic given
ν, hence agree across charts adapted to the same collar.

Thus the boundary is the jet bundle after this choice, and the full
cotangent of the doubled collar gives the local extension across it.
Only its one-sided part models the original collar. We include the
differential obstruction to identifying a full open neighborhood in
the two-sided model with one at any actual boundary point.

The conormal line is the pullback of the base conormal. In a connection
splitting with orthogonal horizontal and vertical factors and unit base
normal, the questioner's lift (ν,∇ν s) is orthogonal to the boundary
exactly when its vertical part vanishes. Without a metric the normal
class is still defined modulo boundary tangents.

We calculate the restricted Liouville form and compare its differential
with that of the standard contact form dz − λ on jets. The common
characteristic line is the z-direction, annihilated by λ but normalized
by dz − λ. Finally the ambient Lagrangian hypothesis gives an additional
identification of the normal quotient of M in W with the cotangent fiber
by symplectic pairing. The intrinsic collar formulas need no ambient
hypothesis, including contact type of the ambient boundary.
-/

noncomputable section

namespace OMA.S_mo_302796
open Module Filter Topology

abbrev Cov (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Cot := (E × ℝ) × Cov (E × ℝ)
abbrev Jet := E × Cov E × ℝ

variable {E}
def restrictCov (p : Cov (E × ℝ)) : Cov E :=
  p.comp (ContinuousLinearMap.inl ℝ E ℝ)

def extendCov (p : Cov E) (r : ℝ) : Cov (E × ℝ) :=
  p.comp (ContinuousLinearMap.fst ℝ E ℝ) + r • ContinuousLinearMap.snd ℝ E ℝ

def includeJet (j : Jet E) : Cot E := ((j.1, 0), extendCov j.2.1 j.2.2)

def liouville (j v : Jet E) : ℝ := j.2.1 v.1

def contact (j v : Jet E) : ℝ := v.2.2 - liouville j v

/-- Exterior derivative in coordinates, evaluated on constant vector fields. -/
def exterior (a : Jet E → Jet E → ℝ) (j v w : Jet E) : ℝ :=
  fderiv ℝ (fun y => a y w) j v - fderiv ℝ (fun y => a y v) j w

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E],
    (∃ e : Cov (E × ℝ) ≃ₗ[ℝ] Cov E × ℝ,
      (∀ p, e p = (restrictCov p, p (0, 1))) ∧
      ∀ p r, e.symm (p, r) = extendCov p r) ∧
    (∀ q : Cot E, q.1.2 = 0 ↔ ∃! j : Jet E, includeJet j = q) ∧
    (∀ L : Cov (Cot E), (∀ v : Cot E, v.1.2 = 0 → L v = 0) ↔
      ∃! c : ℝ, ∀ v : Cot E, L v = c * v.1.2) ∧
    (∀ g : Cov (E × ℝ) →ₗ[ℝ] Cov (E × ℝ) →ₗ[ℝ] ℝ, (∀ k, g k k = 0 → k = 0) →
      ∀ k, (∀ v : Cot E, v.1.2 = 0 → v.1.2 + g k v.2 = 0) ↔ k = 0) ∧
    (∀ (F : Cot E → Cot E) x, DifferentiableAt ℝ F x →
      (∀ᶠ y in 𝓝 x, 0 ≤ (F y).1.2) → (F x).1.2 = 0 →
      ¬Function.Surjective (fderiv ℝ F x)) ∧
    (∀ j : Jet E,
      (∀ v, (includeJet j).2 (includeJet v).1 = liouville j v) ∧
      (∀ v w, exterior contact j v w = w.2.1 v.1 - v.2.1 w.1 ∧
        exterior liouville j v w = -exterior contact j v w) ∧
      (∀ v, (∀ w, exterior contact j v w = 0) ↔ v.1 = 0 ∧ v.2.1 = 0) ∧
      contact j (0, 0, 1) = 1 ∧ liouville j (0, 0, 1) = 0) ∧
    ∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (Ω : W ≃ₗ[ℝ] Dual ℝ W),
      (∀ w z, Ω w z = -Ω z w) → ∀ i : (E × ℝ) →ₗ[ℝ] W, Function.Injective i →
      (∀ w, (∀ v, Ω w (i v) = 0) ↔ w ∈ LinearMap.range i) →
      ∃ e : (W ⧸ LinearMap.range i) ≃ₗ[ℝ] Cov (E × ℝ),
        ∀ w v, e (Submodule.Quotient.mk w) v = Ω w (i v) := by
  sorry

end OMA.S_mo_302796
