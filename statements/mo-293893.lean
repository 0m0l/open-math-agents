import Mathlib

/-!
# Eilenberg–Steenrod axioms for Lawson homology

Source: https://mathoverflow.net/questions/293893/eilenberg-steenrod-axioms-for-lawson-homology

The question asks whether the Lawson groups of complex projective varieties, at fixed
cycle dimension, form an ordinary Eilenberg–Steenrod homology theory. We state the
extension question on the two varieties needed to refute it: a point and the complex
projective line, at cycle dimension one. A positive answer to the source question
would give all the data in `main`, even if agreement were required only on underlying
sets of groups.

The complex projective line has analytic model `OnePoint ℂ` via the affine chart
`z ↦ [z : 1]` with `∞ ↦ [1 : 0]`. The Zariski closed sets on a point and on the
projective line are precisely the finite sets and the whole space. In these two
varieties an irreducible closed set has dimension one exactly when it has more than
one point. The effective one-cycle Chow space is discrete in both examples:
the point has only the zero cycle, and on the line each degree has just one
effective cycle, a multiple of the line of degree one. The cycle space uses
the quotient topology on pairs of effective cycles modulo equality of differences.

The homology data retain the consequences of the axioms used in the obstruction:
homotopy invariance, additivity on finite discrete spaces, the exact sequence of
a pair, and the relative group isomorphism for the disk with its boundary
collapsed. The last property is the good-pair quotient consequence of excision
and homotopy invariance, using the collar of the boundary. No dimension axiom is
needed in the obstruction.
-/

open Set Metric
open scoped ContinuousMap

namespace OMA.S_mo_293893

/-- One-dimensional irreducible subvarieties in the two Zariski models above. -/
def Curve (X : Type) :=
  {s : Set (CofiniteTopology X) // IsClosed s ∧ IsIrreducible s ∧ s.Nontrivial}

/-- Effective one-cycles with the Chow topology for the point and the line. -/
def Effective (X : Type) := Curve X →₀ ℕ
noncomputable instance (X : Type) : AddCommMonoid (Effective X) :=
  inferInstanceAs (AddCommMonoid (Curve X →₀ ℕ))

instance (X : Type) : TopologicalSpace (Effective X) := ⊥

instance (X : Type) : DiscreteTopology (Effective X) := ⟨rfl⟩

def cycleSetoid (X : Type) : Setoid (Effective X × Effective X) where
  r a b := a.1 + b.2 = b.1 + a.2
  iseqv := by
    change Equivalence (fun a b : (Curve X →₀ ℕ) × (Curve X →₀ ℕ) =>
      a.1 + b.2 = b.1 + a.2)
    refine ⟨fun _ => rfl, fun h => h.symm, ?_⟩
    intro a b c hab hbc
    ext x
    have h₁ := congrArg (fun f : Curve X →₀ ℕ => f x) hab
    have h₂ := congrArg (fun f : Curve X →₀ ℕ => f x) hbc
    simp only [Finsupp.add_apply] at h₁ h₂ ⊢
    omega

/-- The group completion, with the quotient topology. -/
def Cycles (X : Type) := Quotient (cycleSetoid X)

instance (X : Type) : TopologicalSpace (Cycles X) :=
  inferInstanceAs (TopologicalSpace (Quotient (cycleSetoid X)))

def zeroCycle (X : Type) : Cycles X :=
  Quotient.mk (cycleSetoid X) ((0, 0) : (Curve X →₀ ℕ) × (Curve X →₀ ℕ))

/-- The underlying set of weight-one Lawson homology in degree `n`. -/
def lawsonOne (X : Type) (n : ℕ) : Type :=
  if 2 ≤ n then HomotopyGroup (Fin (n - 2)) (Cycles X) (zeroCycle X) else Unit

abbrev Disk (k : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
abbrev Sphere (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

def diskBoundary (k : ℕ) : Set (Disk (k + 1)) :=
  {x | (x : EuclideanSpace ℝ (Fin (k + 1))) ∈
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}

/-- Absolute and relative groups and the parts of the ordinary homology axioms
used to test the Lawson groups. -/
structure HomologyData where
  H : ℕ → TopCat.{0} → AddCommGrpCat.{0}
  R : ℕ → (X : TopCat.{0}) → Set X → AddCommGrpCat.{0}
  homotopy : ∀ (n : ℕ) (X Y : TopCat.{0}), (X ≃ₕ Y) →
    Nonempty (H n X ≃+ H n Y)
  finiteDiscrete : ∀ (n : ℕ) (X : TopCat.{0}), Finite X → DiscreteTopology X →
    Subsingleton (H n (TopCat.of Unit)) → Subsingleton (H n X)
  incl : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X), H n (TopCat.of A) →+ H n X
  toRelative : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X), H n X →+ R n X A
  boundary : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X), R (n + 1) X A →+ H n (TopCat.of A)
  exactAbsolute : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X),
    Function.Exact (incl n X A) (toRelative n X A)
  exactRelative : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X),
    Function.Exact (toRelative (n + 1) X A) (boundary n X A)
  collapseDisk : ∀ (n k : ℕ) (p : Sphere (k + 1)), Nonempty
    (R n (TopCat.of (Disk (k + 1))) (diskBoundary k) ≃+
      R n (TopCat.of (Sphere (k + 1))) {p})

/-- Can ordinary homology groups agree with weight-one Lawson homology on
a point and the complex projective line? -/
theorem main :
    ∃ E : HomologyData,
      (∀ n : ℕ, Nonempty (E.H n (TopCat.of Unit) ≃ lawsonOne Unit n)) ∧
      (∀ n : ℕ, Nonempty (E.H n (TopCat.of (OnePoint ℂ)) ≃ lawsonOne (OnePoint ℂ) n)) := by
  sorry

end OMA.S_mo_293893
