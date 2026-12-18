import Mathlib

/-!
# Extension of Sobolev Functions

Source: https://mathoverflow.net/questions/197844
Asked by Mrinmay.
Credit: @evnsnclr

For the region under a positive Lipschitz graph over a bounded convex
domain, suppose a real-valued function is continuously differentiable up
to the boundary and vanishes on the bottom. For every real p > 1 and
every positive tolerance, does it extend to a zero-boundary Sobolev
function on the upper half-space with p-gradient energy outside the
region below that tolerance?

The first paragraph uses n = d + 1, with the first d coordinates in
EuclideanSpace and the last coordinate as height. A domain D is nonempty
and open, with connectedness supplied by convexity. Its boundedness and
the boundedness of Ω are metric boundedness. A is Lipschitz on the subtype
D and strictly positive there. The displayed region includes the bottom
and is a domain relative to the closed upper half-space, as dictated by
the non-strict lower inequality. The half-space in the question itself
has strictly positive height.

In the C¹ hypothesis, u is represented by an ambient real-valued function
with continuous differentiability on the closure in the sense of
ContDiffOn. The vanishing condition is pointwise on the bottom of that
closure. The restriction equality uses a representative of the Sobolev
function, with values assigned also on the included bottom. The Sobolev
condition and energy use only values in the open half-space, and the
representative can be assigned the prescribed values on the volume-null
bottom.

The notation W₀¹ᵖ uses the closure of smooth functions compactly
supported in the open half-space in the full W¹ᵖ norm. The weak gradient
is a Euclidean vector, characterized by integration by parts against
these tests in every constant direction. Both components of the
Sobolev norm use Lebesgue measure restricted to the half-space. The
exterior energy uses the Lebesgue integral of the Euclidean gradient
norm to the real power p over the half-space minus the displayed region.

Numerical controls used d = 1, D = (0, 1), A = 1, u(x, y) = y, p = 2.
Membership checks included the bottom at (0.5, 0) only in Ω, an interior
point in both regions, and the top and vertical side outside Ω.
For a trial extension given by a horizontal plateau with linear ramps
on (-1, 0) and (1, 2) times a vertical tent on (0, 2) peaking at 1,
midpoint quadrature at spacing 0.005 gave exterior energy 3.666650.
It matched the squared gradient discrepancy against the vertical unit
vector times the indicator of Ω from the posted answer. The elementary
piecewise integral gives 11/3, and the interior energy was 1.
-/

namespace OMA.S_mo_197844

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def basePoint {d : ℕ} (x : Euclidean (d + 1)) : Euclidean d :=
  WithLp.toLp 2 (fun i => x (Fin.castSucc i))

def height {d : ℕ} (x : Euclidean (d + 1)) : ℝ :=
  x (Fin.last d)

def halfSpace (d : ℕ) : Set (Euclidean (d + 1)) :=
  {x | 0 < height x}

def graphRegion {d : ℕ} (D : Set (Euclidean d)) (A : D → ℝ) :
    Set (Euclidean (d + 1)) :=
  {x | ∃ hx : basePoint x ∈ D, 0 ≤ height x ∧ height x < A ⟨basePoint x, hx⟩}

def IsTestFunction {d : ℕ} (φ : Euclidean (d + 1) → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
    HasCompactSupport φ ∧ tsupport φ ⊆ halfSpace d

def HasWeakGradient {d : ℕ} (v : Euclidean (d + 1) → ℝ)
    (g : Euclidean (d + 1) → Euclidean (d + 1)) : Prop :=
  ∀ (φ : Euclidean (d + 1) → ℝ) (e : Euclidean (d + 1)),
    IsTestFunction φ →
    (∫ x in halfSpace d, v x * (fderiv ℝ φ x) e) =
      -(∫ x in halfSpace d, ⟪g x, e⟫_ℝ * φ x)

def IsZeroTraceSobolev {d : ℕ} (p : ℝ) (v : Euclidean (d + 1) → ℝ)
    (g : Euclidean (d + 1) → Euclidean (d + 1)) : Prop :=
  let μ := volume.restrict (halfSpace d)
  let q := ENNReal.ofReal p
  MemLp v q μ ∧ MemLp g q μ ∧ HasWeakGradient v g ∧
    ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ φ : Euclidean (d + 1) → ℝ, IsTestFunction φ ∧
        eLpNorm (fun x => v x - φ x) q μ +
          eLpNorm (fun x => g x - gradient φ x) q μ < δ

theorem main :
    ∀ (d : ℕ) (D : Set (Euclidean d)) (A : D → ℝ),
    D.Nonempty → IsOpen D → Convex ℝ D → Bornology.IsBounded D →
    (∀ x, 0 < A x) → (∃ K : NNReal, LipschitzWith K A) →
    Bornology.IsBounded (graphRegion D A) →
    ∀ (u : Euclidean (d + 1) → ℝ),
    ContDiffOn ℝ 1 u (closure (graphRegion D A)) →
    (∀ x ∈ closure (graphRegion D A), height x = 0 → u x = 0) →
    ∀ (p : ℝ), 1 < p → ∀ (ε : ℝ), 0 < ε →
    ∃ (v : Euclidean (d + 1) → ℝ) (g : Euclidean (d + 1) → Euclidean (d + 1)),
      IsZeroTraceSobolev p v g ∧
        (∀ x ∈ graphRegion D A, v x = u x) ∧
        (∫⁻ x in halfSpace d \ graphRegion D A, ENNReal.ofReal (‖g x‖ ^ p)) <
          ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_197844

