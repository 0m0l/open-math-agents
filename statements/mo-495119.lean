import Mathlib

/-!
# Compactness of mean convex surfaces

Source: https://mathoverflow.net/questions/495119/compactness-of-mean-convex-surfaces

The question asks whether a varifold limit of connected hypersurfaces with uniformly
bounded areas, uniformly positive and bounded mean curvatures, and uniformly bounded
intrinsic `C^{1,α}` norms of mean curvature is a multiplicity-one embedded `C³`
hypersurface, with local graphical `C³` convergence.

We state the claim in the flat cylinder `(ℝ / 2ℤ) × ℝ`, an ambient Riemannian
manifold of dimension two. The hypersurfaces are smooth embedded closed curves,
parametrized by a circle of period `2π`. Lifts may have any integer winding number.
Their images are connected because they are continuous images of the parameter
circle. Length and signed curvature are computed in the Euclidean covering plane.
The three bounds in `CurvatureBound` are an equivalent intrinsic `C^{1,α}` norm
bound with a uniform constant.

A varifold is described by its test integrals. A bundle point records projected
position and the doubled-angle coordinates of an unoriented tangent line. Weak
convergence is tested by continuous functions of compact support. The support of
the weight is detected by positive tent functions of arbitrarily small radii.
In a tangent-aligned local chart, multiplicity one means the test integral is
the arclength integral of the single graph. Local `C³` convergence uses uniform
convergence of the height and its first three derivatives on compact subintervals.
-/

namespace OMA.S_mo_495119

open Filter Set

abbrev Plane := ℝ × ℝ
abbrev Cylinder := AddCircle (2 : ℝ) × ℝ
abbrev Bundle := Cylinder × Plane
abbrev Varifold := C(Bundle, ℝ) → ℝ
abbrev Curve := ℝ → Plane

noncomputable def project (p : Plane) : Cylinder := (↑p.1, p.2)

noncomputable def speed (q : Curve) (t : ℝ) : ℝ :=
  Real.sqrt (deriv (fun s => (q s).1) t ^ 2 + deriv (fun s => (q s).2) t ^ 2)

noncomputable def line (q : Curve) (t : ℝ) : Plane :=
  let x := deriv (fun s => (q s).1) t
  let y := deriv (fun s => (q s).2) t
  ((x ^ 2 - y ^ 2) / speed q t ^ 2, (2 * x * y) / speed q t ^ 2)

noncomputable def curvature (q : Curve) (t : ℝ) : ℝ :=
  (deriv (fun s => (q s).1) t * iteratedDeriv 2 (fun s => (q s).2) t -
    deriv (fun s => (q s).2) t * iteratedDeriv 2 (fun s => (q s).1) t) /
    speed q t ^ 3

noncomputable def startAngle : ℝ := -Real.pi / 2

noncomputable def endAngle : ℝ := 3 * Real.pi / 2

noncomputable def length (q : Curve) : ℝ :=
  ∫ t in startAngle..endAngle, speed q t

noncomputable def arcDist (q : Curve) (s t : ℝ) : ℝ :=
  sInf (Set.range fun k : ℤ => |∫ u in s..(t + (k : ℝ) * (2 * Real.pi)), speed q u|)

noncomputable def arcDerivCurvature (q : Curve) (t : ℝ) : ℝ :=
  deriv (curvature q) t / speed q t

def EmbeddedCurve (q : Curve) : Prop :=
  ContDiff ℝ ⊤ q ∧ (∀ t, 0 < speed q t) ∧
    Function.Periodic (project ∘ q) (2 * Real.pi) ∧
    ∀ s t, project (q s) = project (q t) →
      (s : Real.Angle) = (t : Real.Angle)

def CurvatureBound (q : Curve) (α c C K : ℝ) : Prop :=
  (∀ t, c < curvature q t ∧ curvature q t < C ∧ |curvature q t| ≤ K ∧
    |arcDerivCurvature q t| ≤ K) ∧
  ∀ s t, |arcDerivCurvature q s - arcDerivCurvature q t| ≤
    K * Real.rpow (arcDist q s t) α

noncomputable def curveIntegral (q : Curve) (a b : ℝ) (φ : C(Bundle, ℝ)) : ℝ :=
  ∫ t in a..b, φ (project (q t), line q t) * speed q t

noncomputable def induced (q : Curve) : Varifold := curveIntegral q startAngle endAngle

noncomputable def tent (p : Cylinder) (ε : ℝ) : C(Bundle, ℝ) where
  toFun z := max 0 (ε - dist z.1 p) * max 0 (2 - ‖z.2‖)
  continuous_toFun := by fun_prop

def liftedSupport (V : Varifold) : Set Plane :=
  {p | ∀ ε > 0, 0 < V (tent (project p) ε)}

def WeakLimit (Y : ℕ → Curve) (V : Varifold) : Prop :=
  ∀ φ : C(Bundle, ℝ), HasCompactSupport φ →
    Tendsto (fun n => induced (Y n) φ) atTop (nhds (V φ))

def chart (p : Plane) (a b t z : ℝ) : Plane :=
  (p.1 + (a * t - b * z), p.2 + (b * t + a * z))

def window (p : Plane) (a b δ η : ℝ) : Set Plane :=
  {x | ∃ t ∈ Ioo (-δ) δ, ∃ z ∈ Ioo (-η) η, x = chart p a b t z}

def HasGraph (S : Set Plane) (p : Plane) (a b δ η : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 g (Ioo (-δ) δ) ∧
    (∀ t ∈ Ioo (-δ) δ, g t ∈ Ioo (-η) η) ∧
    ∀ t ∈ Ioo (-δ) δ, ∀ z ∈ Ioo (-η) η, chart p a b t z ∈ S ↔ z = g t

def GraphicalLimit (Y : ℕ → Curve) (V : Varifold) : Prop :=
  ∀ p ∈ liftedSupport V, ∃ (a b δ η : ℝ) (g : ℝ → ℝ),
    a ^ 2 + b ^ 2 = 1 ∧ 0 < δ ∧ 0 < η ∧
    Set.InjOn project (window p a b δ η) ∧ g 0 = 0 ∧ HasDerivAt g 0 0 ∧
    HasGraph (liftedSupport V) p a b δ η g ∧
    (∀ φ : C(Bundle, ℝ), HasCompactSupport φ →
      (∀ z : Bundle, z.1 ∉ project '' window p a b δ η → φ z = 0) →
      V φ = curveIntegral (fun t => chart p a b t (g t)) (-δ) δ φ) ∧
    ∃ h : ℕ → ℝ → ℝ,
      (∀ᶠ n in atTop, HasGraph (project ⁻¹' Set.range (project ∘ Y n)) p a b δ η (h n)) ∧
      ∀ k : ℕ, k ≤ 3 → ∀ r ∈ Ioo 0 δ, ∀ ε > 0,
        ∀ᶠ n in atTop, ∀ t ∈ Icc (-r) r,
          |iteratedDeriv k (h n) t - iteratedDeriv k g t| < ε

/-- The proposed multiplicity-one graphical compactness conclusion, in the flat cylinder. -/
theorem main :
    ∀ (Y : ℕ → Curve) (V : Varifold) (α c C K A : ℝ),
      0 < α → α < 1 → 0 < c →
      (∀ n, EmbeddedCurve (Y n) ∧ CurvatureBound (Y n) α c C K ∧ length (Y n) ≤ A) →
      WeakLimit Y V → GraphicalLimit Y V := by
  sorry

end OMA.S_mo_495119
