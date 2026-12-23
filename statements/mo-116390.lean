import Mathlib

/-!
# Is there a Hodge isomorphism theorem for part-tangential, part-normal, harmonic differential forms?
-/

namespace OMA.S_mo_116390

open Set
open scoped Manifold ContDiff

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Form (n p : ℕ) (M : Type*) :=
  M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ

/-- Full space or a closed half-space. In dimension zero both descriptions give full space. -/
def IsBoundaryModel {n : ℕ} {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (Coordinates n) H) : Prop :=
  range I = univ ∨
    range I = {v | ∀ j : Fin n, j.val = 0 → 0 ≤ v j}

section Forms

variable {n p : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ (Coordinates n) H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A form in the coordinates of the chart at x, obtained by pulling back along its inverse. -/
noncomputable def formInChart (w : Form n p M) (x : M) (y : Coordinates n) :
    Coordinates n [⋀^Fin p]→L[ℝ] ℝ :=
  let z := (extChartAt I x).symm y
  (w z).compContinuousLinearMap (tangentCoordChange I x z z)

def IsSmoothForm (w : Form n p M) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (formInChart I w x) (extChartAt I x).target

noncomputable def exteriorDerivative (w : Form n p M) : Form n (p + 1) M :=
  fun x ↦ extDerivWithin (formInChart I w x) (extChartAt I x).target (extChartAt I x x)

abbrev SmoothMetric (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  Bundle.ContMDiffRiemannianMetric I ∞ (Coordinates n) (TangentSpace I : M → Type)

def IsOrthonormalFrame (g : SmoothMetric I M) (x : M) (e : Fin n → Coordinates n) : Prop :=
  ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0

def IsOrientedVolume (g : SmoothMetric I M) (vol : Form n n M) : Prop :=
  IsSmoothForm I vol ∧
    ∀ x e, IsOrthonormalFrame I g x e → |vol x e| = 1

/-- The Hodge star evaluated on the last n - p vectors of each orthonormal frame. -/
def IsHodgeStar (g : SmoothMetric I M) (vol : Form n n M) (hp : p ≤ n)
    (w : Form n p M) (σ : Form n (n - p) M) : Prop :=
  ∀ x e, IsOrthonormalFrame I g x e →
    σ x (fun j ↦ e ⟨p + j.val, by omega⟩) =
      vol x e * w x (fun j ↦ e (Fin.castLE hp j))

end Forms

section Boundary

variable {n m p : ℕ} {H K M S : Type*}
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace S]
  (I : ModelWithCorners ℝ (Coordinates n) H) (J : ModelWithCorners ℝ (Coordinates m) K)
  [ChartedSpace H M] [ChartedSpace K S]

def IsSmoothEmbedding (i : S → M) : Prop :=
  Topology.IsEmbedding i ∧ ContMDiff J I ∞ i ∧ ∀ x, Function.Injective (mfderiv J I i x)

def PullbackVanishes (i : S → M) (w : Form n p M) : Prop :=
  ∀ x : S, (w (i x)).compContinuousLinearMap (mfderiv J I i x) = 0

variable [IsManifold I ∞ M]

def RelativeCocycle (i : S → M) (p : ℕ) :=
  {w : Form n p M // IsSmoothForm I w ∧ PullbackVanishes I J i w ∧ exteriorDerivative I w = 0}

def RelativelyExact (i : S → M) (p : ℕ) : Form n p M → Prop :=
  match p with
  | 0 => fun w ↦ w = 0
  | k + 1 => fun w ↦
      ∃ η : Form n k M, IsSmoothForm I η ∧ PullbackVanishes I J i η ∧ exteriorDerivative I η = w

def RelativeDeRham (i : S → M) (p : ℕ) :=
  Quot (fun α β : RelativeCocycle I J i p ↦ RelativelyExact I J i p (α.val - β.val))

end Boundary

/--
MathOverflow question by Enok
https://mathoverflow.net/questions/116390

Every relative de Rham class of the pair (M, B) has a unique smooth harmonic representative
whose Hodge star pulls back to zero on A and whose own pullback is zero on B.

The opening sentence gives a compact oriented smooth Riemannian manifold with boundary. We use
ordinary smooth half-space charts, including the full-space model for empty boundary. The smooth
metric and its unit volume form encode the Riemannian metric and orientation. In the opening
definitions of the boundary and harmonic conditions, pullback uses the differential of the
inclusion and d* w = 0 is expressed as d (⋆w) = 0. Smoothness of differential forms is up to
the boundary. The displayed boundary decomposition is read as a decomposition into embedded
smooth codimension-one pieces with boundary, with their inclusions denoted by a and b.
The question quantifies over relative de Rham classes, so we use closed smooth forms with zero
pullback to B modulo differentials of smooth forms with zero pullback to B. In degree zero
only the zero form is exact. Degrees run from zero through the dimension, as in the question
about differential p-forms and the complementary degree n - p. Higher degrees have only the
zero form and the zero class.

Not stated here: the purely tangential and purely normal Hodge theorems and the Lefschetz
duality statements serve as background for the question. The theorem tests the mixed claim
under the displayed hypotheses.

On a four-point interval grid the discrete derivative had nullity one, dropping to zero when
one endpoint was required to vanish, as expected in degree zero. On the unit-height flat
cylinder with A and B each occupying half of each boundary circle, the axial differential had
zero pullback on B and sampled integral one along an axial path joining its two components.
The sampled mixed traces on holomorphic Laurent modes of orders -3 through 3 had real rank
14 out of 14, consistent with vanishing of smooth mixed harmonic one-forms on that cylinder.
-/
theorem main :
    ∀ (n p : ℕ) (hp : p ≤ n)
    {H HA HB M A B : Type*}
    [TopologicalSpace H] [TopologicalSpace HA] [TopologicalSpace HB]
    [TopologicalSpace M] [TopologicalSpace A] [TopologicalSpace B]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (I : ModelWithCorners ℝ (Coordinates n) H)
    (IA : ModelWithCorners ℝ (Coordinates (n - 1)) HA)
    (IB : ModelWithCorners ℝ (Coordinates (n - 1)) HB)
    [ChartedSpace H M] [ChartedSpace HA A] [ChartedSpace HB B]
    [IsManifold I ∞ M] [IsManifold IA ∞ A] [IsManifold IB ∞ B]
    (hI : IsBoundaryModel I) (hIA : IsBoundaryModel IA) (hIB : IsBoundaryModel IB)
    (a : A → M) (b : B → M)
    (ha : IsSmoothEmbedding I IA a) (hb : IsSmoothEmbedding I IB b)
    (hcover : range a ∪ range b = I.boundary M)
    (hA : a '' IA.boundary A = range a ∩ range b)
    (hB : b '' IB.boundary B = range a ∩ range b)
    (g : SmoothMetric I M) (vol : Form n n M) (hvol : IsOrientedVolume I g vol)
    (c : RelativeDeRham I IB b p), ∃! w : RelativeCocycle I IB b p,
      Quot.mk _ w = c ∧
        ∃ σ : Form n (n - p) M, IsSmoothForm I σ ∧ IsHodgeStar I g vol hp w.val σ ∧
          exteriorDerivative I σ = 0 ∧ PullbackVanishes I IA a σ := by
  sorry

end OMA.S_mo_116390
