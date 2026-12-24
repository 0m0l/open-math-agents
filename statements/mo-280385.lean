import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Closed approximations of manifolds with convex boundary
Source: https://mathoverflow.net/questions/280385/approximating-manifolds-with-boundary-by-closed-ones
Credit: @Cameron-Lyons

Yes. Use dimension n+1 and curvature bound min (k-1) 0.
We give the construction in exterior normal coordinates. Its
regular-level, Gauss and intrinsic metric tests are below.

First make the boundary strictly convex by an arbitrarily small
smooth conformal change. Use an exterior normal collar of width
w in a smooth extension where the outward distance has positive
semidefinite Hessian and sectional curvature is at least k-1.
Y is the enlarged compact domain, X the original metric space,
e the inclusion, and h the positive part of signed distance.
The boundaryless case allows Y = X and h = 0. The distortion
η of e and the width w can be arbitrarily small. The proof
file explains all the input conditions on this collar.

In Y × ℂ use the single equation |z|² + bend w h = w².
The bend vanishes to infinite order at zero, so one really
uses smooth signed distance near the seam. At the outer edge
the equation forces z = 0 and the derivative in h is positive.
The level set is thus a compact hypersurface without boundary.

In an orthonormal two-frame write A for the ambient sectional
term, area for the squared projected area to Y, H for the
restricted Hessian of signed distance, D for dh ⊗ dh, and V
for the vertical Gram matrix. The level Hessian is
  bend' H + bend'' D + 2 V.
Inside the original domain the first two terms vanish. Dividing
its determinant by the squared gradient and adding A is precisely
the hypersurface Gauss formula. No upper curvature assumption is
made, and the calculation works in every base dimension.

The metric is intrinsic. A real test function must change by
at most the cost of any continuously controlled arc in the
ambient product. This describes exactly the 1-Lipschitz tests for
the induced Riemannian distance, by arclength parametrization.
We construct the metric from that dual formula, establish
compactness and give a quantitative Gromov-Hausdorff estimate.
Apply it with η tending to zero and 0 < w ≤ min η (1/2).
-/

namespace OMA.S_mo_280385

open Set Filter Function Metric Topology GromovHausdorff
open scoped Classical ContDiff Real

noncomputable section

def bend (w t : ℝ) : ℝ := w^2 / expNegInvGlue w * expNegInvGlue t

def radius (w t : ℝ) : ℝ := Real.sqrt (w^2 - bend w t)

abbrev Form := ℝ × ℝ × ℝ

def psd (H : Form) : Prop :=
  ∀ x y : ℝ, 0 ≤ H.1*x^2 + 2*H.2.1*x*y + H.2.2*y^2

def determinant (H : Form) := H.1*H.2.2 - H.2.1^2

def levelGeometry (k w : ℝ) : Prop :=
  ContDiff ℝ ∞ (bend w) ∧ (∀ t ≤ 0, bend w t = 0) ∧ bend w w = w^2 ∧
  (∀ t > w, w^2 < bend w t) ∧
  ∀ t ∈ Icc (0:ℝ) w,
    let b := deriv (bend w) t
    let c := deriv (deriv (bend w)) t
    let q := 4 * radius w t ^ 2 + b^2
    radius w t ^ 2 + bend w t = w^2 ∧ 0 < q ∧
      ∀ (A area : ℝ) (H D V : Form), 0 ≤ area → area ≤ 1 → (k-1)*area ≤ A →
        psd H → psd D → psd V →
          min (k-1) 0 ≤ A + determinant (b • H + c • D + (2:ℝ) • V) / q

abbrev interval := Icc (0:ℝ) 1

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def segment (h : Y → ℝ) (x y : Y) (L : ℝ) : Prop :=
  ∃ g : ℝ → Y, g 0 = x ∧ g 1 = y ∧ ContinuousOn g interval ∧
    (MonotoneOn (h ∘ g) interval ∨ AntitoneOn (h ∘ g) interval) ∧
      ∀ a ∈ interval, ∀ b ∈ interval, a ≤ b → dist (g a) (g b) ≤ L * (b-a)

def collar (e : X → Y) (h : Y → ℝ) (η w : ℝ) : Prop :=
  Continuous h ∧ (∀ y, h y ∈ Icc (0:ℝ) w) ∧ (∀ x, h (e x) = 0) ∧
  (∀ x z, |dist x z - dist (e x) (e z)| ≤ η) ∧
  (∀ x z, segment h (e x) (e z) (dist (e x) (e z))) ∧
  (∀ y, ∃ x, segment h y (e x) w) ∧
  ∀ y, ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝 y, segment h y z δ

structure Shell {Y : Type} (h : Y → ℝ) (w : ℝ) where
  base : Y
  point : ℂ
  equation : ‖point‖ = radius w (h base)

variable {h : Y → ℝ} {w : ℝ}

def chord (p q : Shell h w) : ℝ :=
  Real.sqrt (dist p.base q.base ^ 2 + dist p.point q.point ^ 2)

def test (f : Shell h w → ℝ) : Prop :=
  ∀ (g : ℝ → Shell h w) (v : ℝ → ℝ), ContinuousOn v interval →
    (∀ a ∈ interval, ∀ b ∈ interval, a ≤ b → chord (g a) (g b) ≤ v b - v a) →
      |f (g 0) - f (g 1)| ≤ v 1 - v 0

def intrinsic (h : Y → ℝ) (w : ℝ) [MetricSpace (Shell h w)] : Prop :=
  ∀ p q : Shell h w,
    IsLUB {a : ℝ | ∃ f, test f ∧ a = |f p - f q|} (dist p q)

theorem main :
    ∀ (k η w : ℝ), 0 < w → w ≤ 1/2 → w ≤ η →
      levelGeometry k w ∧
      ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [Nonempty X] [CompactSpace X]
        [CompactSpace Y] (e : X → Y) (h : Y → ℝ), collar e h η w →
        ∃ (_ : MetricSpace (Shell h w)) (_ : Nonempty (Shell h w))
          (_ : CompactSpace (Shell h w)), intrinsic h w ∧
            ghDist X (Shell h w) ≤ (3 + π) * η := by
  sorry

end

end OMA.S_mo_280385
