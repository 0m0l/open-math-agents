import Mathlib

/-!
# Transverse zeroes of sections for the Sasaki metric

Source: https://mathoverflow.net/questions/315791

We use the path formula for the squared Sasaki distance on each connected
component. For a base path `c` of length `L` and parallel transport `P`,
the infimum of lengths of its lifts from `v` to `w` is
`sqrt (L^2 + ||P v - w||^2)`. Indeed, in a parallel frame the speed
of a lift is the Euclidean norm of the pair consisting of base speed
and fibre speed. The triangle inequality for the integral of this pair
gives the lower bound. For equality, interpolate linearly in the parallel
frame, using normalized base arclength as the interpolation parameter.
If the base path is constant, use the ordinary line segment in the fibre.
Taking the infimum over the piecewise C^1 base paths gives the formula
below. The input data are these paths, their lengths, and their parallel
transports; no invariance of the fibres under ambient isometries is assumed.

A compact manifold has finitely many open connected components, each
with bounded intrinsic distance. The tangent bundle over each component
is connected, so an ambient isometry permutes these bundle components.
We use the inverse of the isometry in the question, so it sends the zero
section to the graph. Transversality implies isolated zeroes: in a local
trivialization the fibre derivative of the section at a zero is surjective
between spaces of equal dimension, hence invertible. The theorem only
needs this weaker isolated-zero condition, in particular covering the
real-analytic case as well. There are no zeroes on nonsingleton components
and at most one per component in general.
-/

namespace OMA.S_mo_315791

structure SasakiData {B : Type*} [MetricSpace B] (E : B → Type*)
    [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)] where
  Path : B → B → Type*
  length : {p q : B} → Path p q → ℝ
  transport : {p q : B} → Path p q → E p ≃ₗᵢ[ℝ] E q
  path_nonempty : ∀ p q, Nonempty (Path p q)
  length_glb : ∀ p q, IsGLB (Set.range (fun c : Path p q => length c)) (dist p q)
  constant : ∀ p, Path p p
  length_constant : ∀ p, length (constant p) = 0
  transport_constant : ∀ p v, transport (constant p) v = v

variable {B : Type*} [MetricSpace B] {E : B → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]

/-- Squared length of the shortest lift of a given base path. -/
noncomputable def SasakiData.cost (G : SasakiData E) (a b : Σ p, E p)
    (c : G.Path a.1 b.1) : ℝ :=
  G.length c ^ 2 + ‖G.transport c a.2 - b.2‖ ^ 2

/-- Squared Sasaki distance, expressed through parallel transport. -/
noncomputable def SasakiData.distSq (G : SasakiData E) (a b : Σ p, E p) : ℝ :=
  sInf (Set.range (G.cost a b))

def zeroSection (p : B) : Σ p, E p := ⟨p, 0⟩

/-- A transverse zero set is empty on every nonsingleton component and has
finite cardinality at most the number of components in all dimensions. -/
theorem main :
    ∀ {I : Type*} [Fintype I] {M : I → Type*}
    [∀ i, MetricSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    {V : ∀ i, M i → Type*} [∀ i p, NormedAddCommGroup (V i p)]
    [∀ i p, NormedSpace ℝ (V i p)]
    (G : ∀ i, SasakiData (V i))
    (bounded : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ p q : M i, dist p q ≤ D)
    (perm : Equiv.Perm I)
    (iso : ∀ i, (Σ p, V i p) ≃ (Σ p, V (perm i) p))
    (hiso : ∀ i a b, (G (perm i)).distSq (iso i a) (iso i b) = (G i).distSq a b)
    (X : ∀ i p, V i p)
    (hgraph : ∀ i, Set.range (fun p => iso i (zeroSection p)) =
      Set.range (fun p => (⟨p, X (perm i) p⟩ : Σ q, V (perm i) q)))
    (hisoZero : ∀ i p, X i p = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ q, dist q p < r → X i q = 0 → q = p),
    (∀ i, Nontrivial (M i) → ∀ p, X i p ≠ 0) ∧
    Finite {p : (Σ i, M i) // X p.1 p.2 = 0} ∧
    Nat.card {p : (Σ i, M i) // X p.1 p.2 = 0} ≤ Fintype.card I := by
  sorry

end OMA.S_mo_315791
