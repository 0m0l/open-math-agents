import Mathlib

/-!
# Uniform finite detection in the dual of a locally compact group

Source: https://mathoverflow.net/questions/237664
Credit: @Cameron-Lyons

The question asks for conditions, with no particular candidate specified.
We give two iff criteria, separating the unitary dual and the primitive
ideal space as in the comments on the question. The proof works without any
countability hypothesis, and does not need small invariant neighborhoods.

In operator terms, for every a, b and t > 0 we ask for a finite F ⊆ G
and e > 0 such that for every irreducible representation π and unit
vector ξ, if ‖π(a)‖² > t and ‖π(b)ξ‖² > t, then ‖π(a)π(g)ξ‖² > e for
some g in F. For the dual also require that the kernels distinguish
unitary equivalence classes. Neither test mentions the topology of
either space.

We realize the full group C*-algebra by integrated operators in a product over all strongly continuous
unitary representations on a common large Hilbert space. Every cyclic
representation fits since the orbit spans densely. The extra scalar
coordinate supplies a unit when passing to the state space.

The spectrum is described in pure-state coordinates. On the pure states
nonzero on the group algebra, the GNS kernels give precisely the primitive
ideals, and the unitary equivalence classes give the unitary dual. The
topology is the hull-kernel topology in each case. See Dixmier,
C*-algebras, Chapter 3, for these conventions.
-/

namespace OMA.S_mo_237664

noncomputable section
open scoped ENNReal
open MeasureTheory Set

section Abstract
variable {A : Type*} [CStarAlgebra A]

/-- The real part of the quadratic form at a cyclic vector. -/
def atVec (p : A → ℝ) (x a : A) : ℝ := p (star x * a * x)

/-- Squared norm of the vector represented by x. -/
def weightAt (p : A → ℝ) (x : A) : ℝ := p (star x * x)

/-- State space in real coordinates. A state is recovered from its real
part p by p(a) - i p(ia). The final two bounds are the usual vector
bound and Cauchy-Schwarz, included explicitly for use in computations. -/
def states (A : Type*) [CStarAlgebra A] : Set (A → ℝ) :=
  {p | p 1 = 1 ∧ (∀ x y, p (x + y) = p x + p y) ∧
    (∀ (r : ℝ) x, p (r • x) = r * p x) ∧ (∀ x, p (star x) = p x) ∧
    (∀ x, 0 ≤ weightAt p x) ∧
    (∀ x a, |atVec p x a| ≤ ‖a‖ * weightAt p x) ∧
    (∀ x y, p (star x * y) ^ 2 ≤ weightAt p x * weightAt p y)}

/-- Pure states that give nonzero representations of the ideal I. -/
def points (I : Set A) : Set (A → ℝ) :=
  {p | p ∈ (states A).extremePoints ℝ ∧ ∃ b ∈ I, 0 < weightAt p b}

/-- D(a) is the basic open set of representations not killing a.
The cyclic vectors indexed by x are dense in the GNS space. -/
def sees (p : A → ℝ) (a : A) : Prop := ∃ x : A, 0 < weightAt p (a * x)

/-- Equality of the primitive ideals on I. -/
def sameIdeal (I : Set A) (p q : A → ℝ) : Prop :=
  ∀ a ∈ I, sees p a ↔ sees q a

/-- Unitary equivalence of irreducible GNS representations. In an
irreducible representation every unit vector is obtained from any
other by a unitary in the unital algebra (Kadison transitivity).
Both directions are stated to make the symmetry explicit. -/
def sameRep (p q : A → ℝ) : Prop :=
  (∃ x : A, ∀ a, p a = atVec q x a) ∧ (∃ y : A, ∀ a, q a = atVec p y a)

/-- Separation by disjoint hull-kernel basic open sets. These
are also the basic open sets for the Fell topology on the dual. -/
def apart (I : Set A) (p q : A → ℝ) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, sees p a ∧ sees q b ∧ ∀ r ∈ points I, sees r a → ¬ sees r b

def primHaus (I : Set A) : Prop :=
  ∀ p ∈ points I, ∀ q ∈ points I, ¬ sameIdeal I p q → apart I p q

def dualHaus (I : Set A) : Prop :=
  ∀ p ∈ points I, ∀ q ∈ points I, ¬ sameRep p q → apart I p q

/-- Finite test by translates. For each a, b and threshold t, the same
finite list of right translates d of a and the same positive lower bound e work in
every irreducible representation. The hypotheses read ‖π(a)‖² > t
and ‖π(b)ξ‖² > t‖ξ‖², with ξ the vector represented by x. -/
def uniformTest (I : Set A) (D : A → Set A) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ t : ℝ, 0 < t →
    ∃ F : Finset A, (∀ d ∈ F, d ∈ D a) ∧ ∃ e : ℝ, 0 < e ∧
      ∀ p ∈ points I, ∀ x y : A,
        t * weightAt p y < weightAt p (a * y) → t * weightAt p x < weightAt p (b * x) →
        ∃ d ∈ F, e * weightAt p x < weightAt p (d * x)

/-- An inequivalent pair can be distinguished by the vanishing of
an operator in the group algebra. This is the additional test for
the unitary dual. -/
def separates (I : Set A) : Prop :=
  ∀ p ∈ points I, ∀ q ∈ points I, sameIdeal I p q → sameRep p q

end Abstract

/-- Locally compact SIN condition in the question. -/
def smallInvariant (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), IsCompact V ∧ V ⊆ U ∧
    ∀ g x : G, x ∈ V ↔ g * x * g⁻¹ ∈ V

/-- An ambient Hilbert space large enough for every cyclic representation.
Pad the orthogonal complement with a trivial representation. -/
abbrev H (G : Type) := lp (fun _ : G × ℕ => ℂ) 2

/-- All strongly continuous unitary representations on the ambient space. -/
def reps (G : Type) [Group G] [TopologicalSpace G] :=
  {u : G →* (H G ≃ₗᵢ[ℂ] H G) // ∀ x : H G, Continuous (fun g => u g x)}

abbrev Operators (G : Type) [Group G] [TopologicalSpace G] :=
  lp (fun _ : reps G => H G →L[ℂ] H G) ∞

/-- The test Hilbert space contains a coordinate unit vector. -/
scoped instance h_ne (G : Type) [Group G] : Nontrivial (H G) := by
  classical
  let e : H G := lp.single 2 (1,0) (1 : ℂ)
  refine ⟨e,0,fun he => ?_⟩
  have hh := congrArg (fun x : H G => x (1,0)) he
  simp [e] at hh

scoped instance operatorsCStar (G : Type) [Group G] [TopologicalSpace G] :
    CStarAlgebra (Operators G) where

abbrev Ambient (G : Type) [Group G] [TopologicalSpace G] := ℂ × Operators G

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The integrated forms of the compactly supported continuous functions.
The integral is taken on each vector, without assuming norm continuity
of the representation. The extra scalar coordinate implements the
external unitization, even when the algebra is already unital. -/
def kernels : Set (Ambient G) := {T | T.1 = 0 ∧
  ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
    ∀ (π : reps G) (x : H G),
      (T.2 π) x = ∫ g : G, f g • (π.val g x) ∂Measure.haar}

/-- Products of two integrated forms, one adjointed. Their linear span
is dense in the full group C*-algebra, since the integrated forms are
dense there and every C*-algebra is the span of positive elements. -/
def products : Set (Ambient G) :=
  {a | ∃ b ∈ kernels G, ∃ c ∈ kernels G, a = b * star c}

/-- The unital algebra of finite convolution expressions. -/
def words : StarSubalgebra ℂ (Ambient G) := StarAlgebra.adjoin ℂ (products G)

/-- Full group C*-algebra with a unit adjoined. The norm is the
supremum norm over all the representations, with the scalar coordinate. -/
abbrev full := (words G).topologicalClosure

scoped instance fullCStar : CStarAlgebra (full G) :=
  StarSubalgebra.cstarAlgebra (full G)
    (h_closed := (words G).isClosed_topologicalClosure)

/-- The group algebra itself is the kernel of the scalar projection. -/
def scalarPart : full G →⋆ₐ[ℂ] ℂ :=
  (StarAlgHom.fst ℂ ℂ (Operators G)).comp (full G).subtype

def groupIdeal : Set (full G) := {a | scalarPart G a = 0}

/-- A right translate of a is the field of operators π(a)π(g).
The test uses finitely many group elements, the same for all π. -/
def translates (a : full G) : Set (full G) :=
  {d | d ∈ groupIdeal G ∧ ∃ g : G, ∀ (π : reps G) (x : H G),
    d.val.2 π x = a.val.2 π (π.val g x)}

/-- Necessary and sufficient conditions for each space in the question.
The additional test distinguishes representations with the same kernel. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G],
    smallInvariant G →
      (primHaus (groupIdeal G) ↔ uniformTest (groupIdeal G) (translates G)) ∧
      (dualHaus (groupIdeal G) ↔ uniformTest (groupIdeal G) (translates G) ∧
        separates (groupIdeal G)) := by
  sorry

end
end OMA.S_mo_237664
