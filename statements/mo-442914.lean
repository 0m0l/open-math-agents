import Mathlib

namespace OMA.S_mo_442914

open Set Topology
open scoped ContDiff Manifold

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Directions (d r : ℕ) := {v : Fin r → Fin d // Monotone v}

noncomputable instance (d r : ℕ) : Fintype (Directions d r) :=
  Fintype.ofFinite _

abbrev JetCoordinates (m n k : ℕ) :=
  Euclid m × Euclid n × (∀ r : Fin k, Directions m (r.val + 1) → Euclid n)

section

variable {m n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Euclid m) M]
  [TopologicalSpace N] [ChartedSpace (Euclid n) N]

abbrev SmoothMaps (m n : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N] :=
  C^∞⟮𝓡 m, M; 𝓡 n, N⟯

/-- The coordinates of a jet section in a fixed pair of source and target charts.
For each positive order, the nondecreasing tuples select the independent partials. -/
noncomputable def sectionCoordinates (k : ℕ) (a : M) (b : N) (g : M → N)
    (u : Euclid m) : JetCoordinates m n k :=
  let v := chartAt (Euclid n) b ∘ g ∘ (chartAt (Euclid m) a).symm
  (u, v u, fun r i =>
    iteratedFDeriv ℝ (r.val + 1) v u (fun j => EuclideanSpace.single (i.val j) 1))

structure JetData (m n k : ℕ) (M N : Type*) where
  source : M
  target : N
  coordinates : M → N → Option (JetCoordinates m n k)

noncomputable def jetData (k : ℕ) (g : M → N) (x : M) : JetData m n k M N := by
  classical
  exact
    { source := x
      target := g x
      coordinates := fun a b =>
        if x ∈ (chartAt (Euclid m) a).source ∧ g x ∈ (chartAt (Euclid n) b).source then
          some (sectionCoordinates k a b g (chartAt (Euclid m) a x))
        else none }

/-- Jets are the coordinate data realized by maps smooth on a neighborhood of the source. -/
def Jet (m n k : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euclid m) M]
    [TopologicalSpace N] [ChartedSpace (Euclid n) N] :=
  {p : JetData m n k M N // ∃ (g : M → N) (U : Set M),
    IsOpen U ∧ p.source ∈ U ∧ ContMDiffOn (𝓡 m) (𝓡 n) ∞ g U ∧
      jetData k g p.source = p}

noncomputable def jet (k : ℕ) (g : SmoothMaps m n M N) (x : M) :
    Jet m n k M N :=
  ⟨jetData k g x, ⟨g, univ, isOpen_univ, mem_univ x, g.contMDiff.contMDiffOn, rfl⟩⟩

instance (k : ℕ) : TopologicalSpace (Jet m n k M N) :=
  TopologicalSpace.generateFrom
    {S | ∃ (a : M) (b : N) (U : Set (JetCoordinates m n k)), IsOpen U ∧
      S = {p | ∃ z ∈ U, p.val.coordinates a b = some z}}

/-- Finite-order jet graph conditions on all of M generate the strong topology. -/
abbrev strongWhitneyTopology : TopologicalSpace (SmoothMaps m n M N) :=
  TopologicalSpace.generateFrom
    {S | ∃ (r : ℕ) (U : Set (Jet m n r M N)), IsOpen U ∧
      S = {g | ∀ x, jet r g x ∈ U}}

/-- A local defining submersion for an embedded jet submanifold of codimension c. -/
def DefinesJetSubmanifold {k c : ℕ} (V : Set (Jet m n k M N))
    (a : M) (b : N) (p : JetCoordinates m n k)
    (h : JetCoordinates m n k → Euclid c) : Prop :=
  ∃ U : Set (JetCoordinates m n k), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ h U ∧
    (∀ z ∈ U, Function.Surjective (fderiv ℝ h z)) ∧
    ∀ (q : Jet m n k M N) (z : JetCoordinates m n k), z ∈ U →
      q.val.coordinates a b = some z →
      (q ∈ V ↔ h z = 0)

def IsJetSubmanifold {k : ℕ} (V : Set (Jet m n k M N)) (c : ℕ) : Prop :=
  ∀ p ∈ V, ∃ (a : M) (b : N) (z : JetCoordinates m n k)
    (h : JetCoordinates m n k → Euclid c),
    p.val.coordinates a b = some z ∧ DefinesJetSubmanifold V a b z h

/-- Transversality is surjectivity after differentiating in the normal directions. -/
def JetTransverse {k : ℕ} (g : SmoothMaps m n M N) (V : Set (Jet m n k M N))
    (c : ℕ) : Prop :=
  ∀ x, jet k g x ∈ V → ∃ (a : M) (b : N) (z : JetCoordinates m n k)
    (h : JetCoordinates m n k → Euclid c),
    (jet k g x).val.coordinates a b = some z ∧ DefinesJetSubmanifold V a b z h ∧
    Function.Surjective
      (fderiv ℝ (h ∘ sectionCoordinates k a b g) (chartAt (Euclid m) a x))

/-- A compact embedded submanifold of full dimension, with boundary allowed. -/
def IsCompactFullDimensionalSubmanifold (L : Set M) : Prop :=
  IsCompact L ∧
    ∀ x ∈ L, x ∉ interior L →
      ∃ (e : PartialDiffeomorph (𝓡 m) (𝓡 m) M (Euclid m) ∞) (i : Fin m),
        x ∈ e.source ∧
        ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y i

/--
Source: https://mathoverflow.net/questions/442914, asked by asymmetriad.
Credit: @evnsnclr

This states the first question, on relative Thom transversality.
Suppose the k-jet extension of a smooth map f avoids V on the complement of the ambient
interior of L. Every strong Whitney neighborhood of f contains a smooth map
g that agrees with f on that complement and whose k-jet is transverse to V.

The opening smooth-manifold and smooth-map assumptions use the usual finite-dimensional
Hausdorff, second-countable, boundaryless conventions for M and N. The same-dimension
submanifold L is embedded, with boundary allowed as in the discussion of approaching ∂L.
The opening hypothesis on V is read as a smooth embedded submanifold without boundary
of some codimension c. V may be nonclosed. The stated jet avoidance hypothesis includes
the parenthetical case of avoidance after projection to N. Jet coordinates record source,
target, and independent positive-order partials through order k, with k = 0 allowed.

The requested strong Whitney topology is generated by finite-order jet conditions on
all of M, in keeping with the paragraph contrasting finite-order control with
Michor’s D-topology. The fixed restriction uses M outside the interior of L, as in
the jet avoidance and later gluing sentences. The two maps being restricted are g
and f, resolving the printed N and missing prime in the requested equality.

Not stated here: the proposed D-topology proof and the requests for alternative proofs
and references, which concern how to establish the approximation claim.

Miller’s Theorem 1.2.9 on page 36 implies the claim by taking the closed set
to be the complement of the ambient interior of L.
https://escholarship.org/uc/item/9bq7c823

Controls. In identity charts, exact rational differences of the quadratic
7 + 2x + 3y + 5x² + 11xy + 13y² at (2, −1) matched its analytic value (19),
gradient (11, −1), and independent second partials (10, 11, 26) in the
orders recorded for k = 0, 1, 2. For the first-derivative-zero submanifold
of J¹(ℝ, ℝ), exact differences gave normal derivatives 2 and 0 at zero
for t² and t⁴, respectively, matching the expected transversality tests.
Lean checks in Euclidean charts also verified the order-zero coordinates, the
order-one coordinates of the identity, and the vanishing positive-order coordinates
of a constant through order two. Lean checked transversality to the empty set.
-/
theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 m) ∞ M]
      [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 n) ∞ N]
      (k c : ℕ) (L : Set M), IsCompactFullDimensionalSubmanifold (m := m) L →
      ∀ (f : SmoothMaps m n M N) (V : Set (Jet m n k M N)), IsJetSubmanifold V c →
        Disjoint (jet k f '' (interior L)ᶜ) V →
        ∀ W : Set (SmoothMaps m n M N), W ∈ @nhds _ strongWhitneyTopology f →
          ∃ g ∈ W, JetTransverse g V c ∧ EqOn g f (interior L)ᶜ := by
  sorry

end

end OMA.S_mo_442914
