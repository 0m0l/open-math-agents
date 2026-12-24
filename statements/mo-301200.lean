import Mathlib

/-!
# An isocline geodesic characterization of two-dimensional flat metrics

Source: https://mathoverflow.net/questions/301200
Asked by Ali Taghavi.

Suppose every geodesic foliation on a neighborhood of any point admits a
locally transverse geodesic through that point which meets the leaves at a
constant angle. Must the metric be flat?

The opening sentence specifies a Riemannian metric on an open subset of the
plane. Here the plane has two real coordinates and the metric is a smooth field
of positive definite symmetric matrices on that open set. We use ambient
functions to represent local data. Derivatives are evaluated at interior points,
where they depend only on the local data.

In the Local Property, a foliation by geodesics around the point is represented
by a smooth unit tangent field on an open neighborhood, with geodesic integral
curves. A smooth one-dimensional foliation admits such a field after shrinking
around the point and choosing a local orientation. The local transversal is
parametrized by arc length on an open interval about zero, with zero mapping to
the given point. For the constant angle in the Local Property, the inner product
of the two unit tangents is constant with absolute value less than one. This is
equivalent to a constant angle between unoriented tangent lines: a continuous
signed cosine of constant absolute value is constant on the interval. The
strict inequality expresses transversality and includes the right angle.

The question asks whether the metric is flat. We express flatness by the
vanishing of every component of the Riemann curvature tensor.

Not stated here: the limit-cycle motivation and the follow-up in the comments
about a particular quadratic vector field are separate from the implication.

Controls used centered differences with step 0.0001. All curvature components
agreed within 0.000001 with zero for the Euclidean metric in Cartesian and polar
coordinates and with the curvature tensor for curvature minus one in the upper
half-plane metric. For four transverse unit directions (a, b) through (1, 0),
the cosine was constant for horizontal leaves, and its derivative for Bryant’s
radial leaves was positive and agreed with b² within 0.0000001.
-/

namespace OMA.S_mo_301200

open scoped BigOperators ContDiff Matrix

abbrev Plane := Fin 2 → ℝ

abbrev MetricField := Plane → Matrix (Fin 2) (Fin 2) ℝ

def IsRiemannianMetricOn (U : Set Plane) (g : MetricField) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => g x i j) U) ∧
    ∀ x ∈ U, (g x).PosDef

def metricPairing (g : MetricField) (x u v : Plane) : ℝ :=
  ∑ i, ∑ j, g x i j * u i * v j

noncomputable def coordDeriv (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def christoffel (g : MetricField) (x : Plane) (i j k : Fin 2) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (coordDeriv (fun y => g y j l) x k +
     coordDeriv (fun y => g y k l) x j -
     coordDeriv (fun y => g y j k) x l)

noncomputable def connectionTerm (g : MetricField) (x u v : Plane) : Plane :=
  fun i => ∑ j, ∑ k, christoffel g x i j k * u j * v k

def IsGeodesicFoliationOn (V : Set Plane) (g : MetricField) (X : Plane → Plane) : Prop :=
  ContDiffOn ℝ ∞ X V ∧
    ∀ x ∈ V, metricPairing g x (X x) (X x) = 1 ∧
      fderiv ℝ X x (X x) + connectionTerm g x (X x) (X x) = 0

def IsIsoclineThrough (V : Set Plane) (g : MetricField) (X : Plane → Plane)
    (x : Plane) : Prop :=
  ∃ (ε c : ℝ) (α : ℝ → Plane), 0 < ε ∧ |c| < 1 ∧ α 0 = x ∧
    ContDiffOn ℝ ∞ α (Set.Ioo (-ε) ε) ∧
    ∀ t ∈ Set.Ioo (-ε) ε,
      α t ∈ V ∧
      metricPairing g (α t) (deriv α t) (deriv α t) = 1 ∧
      deriv (deriv α) t + connectionTerm g (α t) (deriv α t) (deriv α t) = 0 ∧
      metricPairing g (α t) (deriv α t) (X (α t)) = c

def HasLocalIsoclines (U : Set Plane) (g : MetricField) : Prop :=
  ∀ x ∈ U, ∀ (V : Set Plane), IsOpen V → x ∈ V → V ⊆ U →
    ∀ (X : Plane → Plane), IsGeodesicFoliationOn V g X → IsIsoclineThrough V g X x

/-- Component of R(∂k, ∂l) ∂j in coordinate direction i. -/
noncomputable def curvature (g : MetricField) (x : Plane) (i j k l : Fin 2) : ℝ :=
  coordDeriv (fun y => christoffel g y i l j) x k -
    coordDeriv (fun y => christoffel g y i k j) x l +
    ∑ m, (christoffel g x i k m * christoffel g x m l j -
      christoffel g x i l m * christoffel g x m k j)

def IsFlatOn (U : Set Plane) (g : MetricField) : Prop :=
  ∀ x ∈ U, ∀ i j k l : Fin 2, curvature g x i j k l = 0

theorem main :
    ∀ (U : Set Plane) (g : MetricField), IsOpen U → IsRiemannianMetricOn U g →
      HasLocalIsoclines U g → IsFlatOn U g := by
  sorry

end OMA.S_mo_301200
