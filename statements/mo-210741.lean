import Mathlib

/-!
# An annular obstruction to compact volume-preserving null geodesic dynamics

Source: https://mathoverflow.net/questions/210741

The compact annulus has its induced smooth structure, exhibited below using
open ambient charts whose second coordinate is the squared radius. Their
differentials are mutual inverses, so the differential equations use the
actual Cartesian tangent vectors. The metric is the polarization of
angular momentum times the modified radial covector.

The affine assertion excludes every compact invariant model inside the
nonzero null cone that meets every ray. The second assertion concerns
arbitrary positively reparametrized generators on the positive angular ray
component. For a planar volume form ρ dx ∧ dy, the contraction with its
generator is the one-form `contractArea (fun p => ρ p • U p)`. Its exterior
derivative is the Lie derivative of the area form by Cartan's formula.
-/

open Set Filter
open scoped ContinuousAlternatingMap
noncomputable section

namespace OMA.S_mo_210741

abbrev Plane := ℝ × ℝ

def r2 (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def annulus : Set Plane := {p | (1 : ℝ) / 4 ≤ r2 p ∧ r2 p ≤ 4}

def angular (p v : Plane) : ℝ := p.1 * v.2 - p.2 * v.1

def radial (p v : Plane) : ℝ := p.1 * v.1 + p.2 * v.2 + (r2 p - 1) / 2 * angular p v

def metric (p u v : Plane) : ℝ :=
  angular p u * radial p v + radial p u * angular p v

def permute (swap : Bool) (p : Plane) : Plane := if swap then (p.2, p.1) else p

def chart (s : Bool) (p : Plane) : Plane := ((permute s p).1, r2 p)

def unchart (s : Bool) (ε : ℝ) (q : Plane) : Plane :=
  permute s (q.1, ε * Real.sqrt (q.2 - q.1 ^ 2))

def sector (s : Bool) (ε : ℝ) : Set Plane := {p | 0 < ε * (permute s p).2}

def chartTarget : Set Plane := {q | 0 < q.2 - q.1 ^ 2}

def chartMetric (p : Plane) : LinearMap.BilinForm ℝ Plane where
  toFun u :=
    { toFun := metric p u
      map_add' := by
        intro v w
        change metric p u (v + w) = metric p u v + metric p u w
        simp only [metric, radial, angular, Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := by
        intro a v
        change metric p u (a • v) = a * metric p u v
        simp only [metric, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change metric p (u + v) w = metric p u w + metric p v w
    simp only [metric, radial, angular, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro w
    change metric p (a • u) w = a * metric p u w
    simp only [metric, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

def step (a : ℝ) (p w : Plane) : Plane := (p.1 + a * w.1, p.2 + a * w.2)

def metricDerivative (p d u w : Plane) : ℝ :=
  deriv (fun a => metric (step a p d) u w) 0

def christoffelLower (p u v w : Plane) : ℝ :=
  (metricDerivative p u v w + metricDerivative p v u w - metricDerivative p w u v) / 2

def isAffineAcceleration (p v a : Plane) : Prop :=
  ∀ w, metric p a w + christoffelLower p v v w = 0

def nullGeodesicOn (I : Set ℝ) (q v : ℝ → Plane) : Prop :=
  ∀ t ∈ I, q t ∈ annulus ∧ metric (q t) (v t) (v t) = 0 ∧ HasDerivAt q (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ isAffineAcceleration (q t) (v t) a

def hasRayRepresentatives (K : Set (Plane × Plane)) : Prop :=
  ∀ p ∈ annulus, ∀ v : Plane, v ≠ 0 → metric p v v = 0 →
    ∃ c : ℝ, c ≠ 0 ∧ (p, c • v) ∈ K

def affineInvariant (K : Set (Plane × Plane)) : Prop :=
  ∀ (I : Set ℝ) (q v : ℝ → Plane), 0 ∈ I → Convex ℝ I → nullGeodesicOn I q v →
    (q 0, v 0) ∈ K → ∀ t ∈ I, (q t, v t) ∈ K

def innerAnnulus : Set Plane := {p | (1 : ℝ) / 4 < r2 p ∧ r2 p < 4}

def representsPositiveNullField (U : Plane → Plane) : Prop :=
  ∀ p ∈ innerAnnulus, metric p (U p) (U p) = 0 ∧ 0 < angular p (U p)

abbrev OneForm := Plane [⋀^Fin 1]→L[ℝ] ℝ

def linearOneForm : (Plane →L[ℝ] ℝ) →L[ℝ] OneForm :=
  (show (Plane →L[ℝ] ℝ) →ₗ[ℝ] OneForm from
    { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
      map_add' := by intro f g; ext v; rfl
      map_smul' := by intro c f; ext v; rfl }).mkContinuous 1 (fun f => by
        change ‖ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1) f‖ ≤ 1 * ‖f‖
        rw [ContinuousAlternatingMap.norm_ofSubsingleton, one_mul])

def contractAreaLinear : Plane →L[ℝ] OneForm :=
  linearOneForm.comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) -
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)))

def contractArea (X : Plane → Plane) (p : Plane) : OneForm := contractAreaLinear (X p)

theorem main :
    IsCompact annulus ∧
    (∀ p ∈ annulus, ∃ s ε, ε ^ 2 = 1 ∧ p ∈ sector s ε ∧
      IsOpen (sector s ε) ∧ IsOpen chartTarget ∧
      ContDiff ℝ ⊤ (chart s) ∧ ContDiffOn ℝ ⊤ (unchart s ε) chartTarget ∧
      MapsTo (chart s) (sector s ε) chartTarget ∧ MapsTo (unchart s ε) chartTarget (sector s ε) ∧
      LeftInvOn (unchart s ε) (chart s) (sector s ε) ∧
      RightInvOn (unchart s ε) (chart s) chartTarget ∧
      (∀ q, q ∈ annulus ↔ (chart s q).2 ∈ Icc ((1 : ℝ) / 4) 4) ∧
      (fderiv ℝ (unchart s ε) (chart s p)).comp (fderiv ℝ (chart s) p) =
        ContinuousLinearMap.id ℝ Plane ∧
      (fderiv ℝ (chart s) p).comp (fderiv ℝ (unchart s ε) (chart s p)) =
        ContinuousLinearMap.id ℝ Plane) ∧
    ContDiff ℝ ⊤ (fun z : Plane × Plane × Plane => chartMetric z.1 z.2.1 z.2.2) ∧
    (∀ p ∈ annulus,
      chartMetric p (1, 0) (1, 0) * chartMetric p (0, 1) (0, 1) -
        chartMetric p (1, 0) (0, 1) * chartMetric p (0, 1) (1, 0) < 0) ∧
    (¬ ∃ K : Set (Plane × Plane), IsCompact K ∧ hasRayRepresentatives K ∧ affineInvariant K) ∧
    (¬ ∃ U : Plane → Plane, ∃ ρ : Plane → ℝ,
      DifferentiableOn ℝ U innerAnnulus ∧ DifferentiableOn ℝ ρ innerAnnulus ∧
      (∀ p ∈ innerAnnulus, 0 < ρ p) ∧ representsPositiveNullField U ∧
      (∀ p ∈ innerAnnulus, extDeriv (contractArea (fun q => ρ q • U q)) p = 0)) := by
  sorry

end OMA.S_mo_210741
