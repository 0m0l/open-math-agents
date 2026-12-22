import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# MathOverflow 309385
Source: https://mathoverflow.net/questions/309385
Credit: @agi2029

The question: for a flame governed by
  u_t + C(u) u_x + (D(u) u_x)_x + R(u) = 0,  u(-inf) = u_- (unburned),
look for traveling waves u(x + c t) with c > 0. When do they exist, and what
constraints fall on the reaction term R and on the unburned state?

What is stated below (a front is a traveling wave whose profile tends to two
states, with slope tending to 0 at both ends):
1. Any system (u in R^n, continuous C, D, R; the question's own equation):
   the reaction must vanish at the unburned state and at the burnt state.
   So a reaction that is active at the unburned state (e.g. pure Arrhenius
   kinetics, R(u_-) /= 0) admits no front at any speed ("cold boundary").
2. Scalar flame (C = kappa a constant flow, D = -d with d > 0, R = -f, any
   continuous f): relative to the flow, the front advances into the unburned
   gas (c + kappa > 0) exactly when the net reaction integral from the
   unburned to the burnt state is positive; it stands still (c + kappa = 0)
   exactly when that integral is 0, and recedes exactly when it is negative.
3. Ignition / bistable reaction f(u) = u (1 - u) (u - a) (threshold a),
   d = 1: for every a and kappa a front 0 -> 1 exists with
   c = sqrt 2 * (1/2 - a) - kappa, and a front with c + kappa > 0 exists iff
   a < 1/2 (the heat release must outweigh the ignition threshold).
Not covered: stability of the waves, and the choice of numerical method.
-/
namespace OMA.S_mo_309385
open Filter Topology

/-- The question's traveling-wave equation for a system, theta = x + c t:
  c u' + C(u) u' + (D(u) u')' + R(u) = 0, with `v = u'` and `w = (D(u) u')'`.
  The profile tends to `uL` at -inf and `uR` at +inf, its slope to 0. -/
def SystemFront (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ)
    (u v w : ℝ → Fin n → ℝ) : Prop :=
  (∀ θ, HasDerivAt u (v θ) θ) ∧
  (∀ θ, HasDerivAt (fun s => Matrix.mulVec (D (u s)) (v s)) (w θ) θ) ∧
  (∀ θ, c • v θ + Matrix.mulVec (C (u θ)) (v θ) + w θ + R (u θ) = 0) ∧
  Tendsto u atBot (𝓝 uL) ∧ Tendsto u atTop (𝓝 uR) ∧
  Tendsto v atBot (𝓝 0) ∧ Tendsto v atTop (𝓝 0)

/-- Scalar case C = kappa, D = -d, R = -f: c U' + kappa U' - d U'' - f(U) = 0,
  with `V = U'` and `W = U''`. -/
def Front (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ) : Prop :=
  (∀ θ, HasDerivAt U (V θ) θ) ∧ (∀ θ, HasDerivAt V (W θ) θ) ∧
  (∀ θ, c * V θ + κ * V θ - d * W θ - f (U θ) = 0) ∧
  Tendsto U atBot (𝓝 uL) ∧ Tendsto U atTop (𝓝 uR) ∧
  Tendsto V atBot (𝓝 0) ∧ Tendsto V atTop (𝓝 0)

/-- Ignition / bistable reaction with threshold `a`. -/
def cubic (a u : ℝ) : ℝ := u * (1 - u) * (u - a)

theorem main :
    (∀ (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ)
      (u v w : ℝ → Fin n → ℝ),
      Continuous C → Continuous D → Continuous R →
      SystemFront n C D R c uL uR u v w → R uL = 0 ∧ R uR = 0) ∧
    (∀ (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ),
      0 < d → Continuous f → uL ≠ uR → Front κ d c f uL uR U V W →
      f uL = 0 ∧ f uR = 0 ∧
      (0 < c + κ ↔ 0 < ∫ s in uL..uR, f s) ∧
      (c + κ = 0 ↔ ∫ s in uL..uR, f s = 0) ∧
      (c + κ < 0 ↔ ∫ s in uL..uR, f s < 0)) ∧
    (∀ a κ : ℝ, ∃ U V W, Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W) ∧
    (∀ a κ : ℝ, (∃ c U V W, 0 < c + κ ∧ Front κ 1 c (cubic a) 0 1 U V W) ↔ a < 1/2) := by
  sorry
end OMA.S_mo_309385
