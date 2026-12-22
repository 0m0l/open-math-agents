import Mathlib

/-!
# Approximation of a Sobolev surface by a smooth surface

Source: https://mathoverflow.net/questions/344745
Asker: Raz Kupferman
-/

namespace OMA.S_mo_344745

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

noncomputable abbrev surfaceChart (x : M) := extChartAt (𝓡∂ 2) x

def Oriented : Prop :=
  ∃ sign : M → M → ℝ,
    (∀ x, ContinuousOn (sign x) (surfaceChart x).source) ∧
    (∀ x p, p ∈ (surfaceChart x).source → sign x p = 1 ∨ sign x p = -1) ∧
    ∀ (x y p : M), p ∈ (surfaceChart x).source → p ∈ (surfaceChart y).source →
      (surfaceChart x) p ∈ interior (surfaceChart x).target →
      0 < sign x p * sign y p *
        (fderiv ℝ ((surfaceChart y) ∘ (surfaceChart x).symm)
          ((surfaceChart x) p)).toLinearMap.det

def IsChartPatch (x : M) (U : Set M) : Prop :=
  IsOpen U ∧ closure U ⊆ (surfaceChart x).source

def coordinateDomain (x : M) (U : Set M) : Set Plane :=
  interior (surfaceChart x '' U)

end Coordinates

def HasWeakPartial (U : Set Plane) (i : Fin 2) (f g : Plane → Space) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, (fderiv ℝ φ x (PiLp.single 2 i 1)) • f x) =
      -(∫ x in U, φ x • g x)

structure W22Data (U : Set Plane) (f : Plane → Space) where
  first : Fin 2 → Plane → Space
  second : Fin 2 → Fin 2 → Plane → Space
  functionLp : MemLp f 2 (volume.restrict U)
  firstLp : ∀ i, MemLp (first i) 2 (volume.restrict U)
  secondLp : ∀ i j, MemLp (second i j) 2 (volume.restrict U)
  weakFirst : ∀ i, HasWeakPartial U i f (first i)
  weakSecond : ∀ i j, HasWeakPartial U j (first i) (second i j)

def ConvergesL2 (U : Set Plane) (f : Plane → Space) (g : ℕ → Plane → Space) : Prop :=
  Tendsto (fun n => eLpNorm (fun x => g n x - f x) 2 (volume.restrict U)) atTop (𝓝 0)

section Approximation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

def W22FullRank (f : M → Space) : Prop :=
  ∀ (x : M) (U : Set M), IsChartPatch x U →
    ∃ d : W22Data (coordinateDomain x U) (f ∘ (surfaceChart x).symm),
      ∀ᵐ z ∂volume.restrict (coordinateDomain x U),
        LinearIndependent ℝ (fun i => d.first i z)

def ConvergesW22 (f : M → Space) (g : ℕ → M → Space) : Prop :=
  ∀ (x : M) (U : Set M), IsChartPatch x U →
    let V := coordinateDomain x U
    let e := (surfaceChart x).symm
    ∃ (d : W22Data V (f ∘ e)) (a : ∀ n, W22Data V (g n ∘ e)),
      ConvergesL2 V (f ∘ e) (fun n => g n ∘ e) ∧
      (∀ i, ConvergesL2 V (d.first i) (fun n => (a n).first i)) ∧
      (∀ i j, ConvergesL2 V (d.second i j) (fun n => (a n).second i j))

end Approximation

/--
Raz Kupferman asks whether every W^{2,2} map from a compact oriented surface with boundary
to Euclidean three-space whose weak differential has rank two almost everywhere is the
strong W^{2,2} limit of a sequence of smooth immersions.
Source: https://mathoverflow.net/questions/344745

The opening sentence fixes the smooth real two-dimensional half-space model and the
usual Hausdorff and second-countable manifold conventions. Manifolds with boundary
may have empty boundary. An orientation is a choice of locally constant chart signs
for which every transition between signed charts preserves orientation on its interior.

The sentence allowing any Riemannian metric is implemented by testing with Euclidean
Lebesgue measure on relatively compact chart patches. The patches are open in the
manifold and can reach the boundary. In half-space coordinates their Euclidean
interiors omit the boundary line, which has measure zero. On a compact surface the
patchwise L² conditions on the function and its weak partials through order two give
the usual W^{2,2} space and its strong convergence. Full rank refers to linear
independence of the two first weak partials, as in the rank hypothesis.

The question asks for smooth immersions, so the approximating maps are smooth up to
the boundary with injective tangent differential at every point, including boundary
points. There is no prescribed boundary value.

Controls. The planar inclusion has Gram determinant 1 and zero second partials.
For (x, y) ↦ (x² - y², 2xy, 0), sampled circles of radii 0, 1/4, 1/2, and 1
gave Gram determinants 0, 1/16, 1, and 16, matching 16r⁴. The half-angle
quaternion lift of the derivative frame on a positive-radius circle has antipodal
endpoints. For sqrt(t) on a half-space patch with unit tangential width, the squared
second partial integrated over ε < t < 1 grows from 3/32 to 255/32 as ε falls from
1/2 to 1/16, matching the failure of L² integrability up to the boundary.
-/
theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M],
    Oriented (M := M) → ∀ f : M → Space, W22FullRank f →
    ∃ g : ℕ → M → Space,
      (∀ n, ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ (g n) ∧
        ∀ p, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) (g n) p)) ∧
      ConvergesW22 f g := by
  sorry

end OMA.S_mo_344745
