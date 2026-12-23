import Mathlib

/-!
Ali Taghavi, MathOverflow 354928, asks what happens if the invertible matrices
used to define topological K-theory are replaced by left or right invertible
matrices. https://mathoverflow.net/questions/354928

We use the stable connected-component relation defining K₁ in Valette,
Introduction to the Baum–Connes Conjecture, §3.2. The usual classes embed in
each one-sided component monoid and are precisely its units. The monoids
are commutative over real or complex Banach algebras, by block swaps. The comparison is
surjective exactly when all finite matrix rings are directly finite. The
bounded operators on the complex Banach space of bounded sequences give a
counterexample to surjectivity for each side. At each size the identity
component is unchanged, which gives the same based higher homotopy groups.
For a nonunital complex Banach algebra the construction is applied to its
unitization as in Valette. At the scalar algebra the one-sided and ordinary
constructions coincide.
-/

namespace OMA.S_mo_354928

open scoped Matrix.Norms.Operator

universe u

/-- The two one-sided replacements of invertibility. -/
inductive Side
  | left
  | right

/-- The space of matrices used at one size. -/
def OneSidedSet {R : Type*} [Monoid R] (side : Side) : Set R :=
  match side with
  | .left => {a | ∃ b, b * a = 1}
  | .right => {a | ∃ b, a * b = 1}

/-- The space of two-sided invertible matrices. -/
def UnitSet (R : Type*) [Monoid R] : Set R := {a | IsUnit a}

abbrev Square (A : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) A

/-- Pad by an identity block and identify the indices with the larger finite interval. -/
def stabilize {A : Type*} [Ring A] {n k : ℕ} (h : n ≤ k) (a : Square A n) : Square A k :=
  let indices : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  Matrix.reindexRingEquiv A indices (Matrix.fromBlocks a 0 0 1)

/-- Valette's relation on representatives: same connected component at some common size. -/
def StableConnected {A : Type*} [NormedRing A]
    (spaces : (n : ℕ) → Set (Square A n)) {n m : ℕ}
    (a : Square A n) (b : Square A m) : Prop :=
  ∃ (k : ℕ) (ha : n ≤ k) (hb : m ≤ k),
    stabilize ha a ∈ connectedComponentIn (spaces k) (stabilize hb b)

/-- Invertibility of a stable one-sided class, spelled out using matrix multiplication. -/
def StableHasInverse {A : Type*} [NormedRing A]
    (side : Side) {n : ℕ} (a : Square A n) : Prop :=
  ∃ (k : ℕ) (h : n ≤ k) (b : Square A k), b ∈ OneSidedSet side ∧
    StableConnected (fun _ => OneSidedSet side) (stabilize h a * b) (1 : Square A k) ∧
    StableConnected (fun _ => OneSidedSet side) (b * stabilize h a) (1 : Square A k)

/-- Every one-sided class is represented by a two-sided invertible matrix. -/
def ComparisonSurjective (A : Type*) [NormedRing A] (side : Side) : Prop :=
  ∀ (n : ℕ) (a : Square A n), a ∈ OneSidedSet side →
    ∃ (m : ℕ) (b : Square A m), IsUnit b ∧
      StableConnected (fun _ => OneSidedSet side) a b

/-- Stable direct finiteness of a unital ring. -/
def StablyFinite (A : Type*) [Ring A] : Prop :=
  ∀ (n : ℕ) (a b : Square A n), b * a = 1 → a * b = 1

/-- Bounded operators on bounded complex sequences. -/
abbrev SequenceOperators :=
  BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ

theorem main : ∀ side : Side,
    (∀ (A : Type u) [NormedRing A] [CompleteSpace A],
      Equivalence (fun (a b : Sigma (fun n => OneSidedSet (R := Square A n) side)) =>
        StableConnected (fun _ => OneSidedSet side) a.2.val b.2.val) ∧
      (∀ (n m : ℕ) (a c : Square A n) (b d : Square A m),
        StableConnected (fun _ => OneSidedSet side) a b →
        StableConnected (fun _ => OneSidedSet side) c d →
        StableConnected (fun _ => OneSidedSet side) (a * c) (b * d)) ∧
      (∀ (n : ℕ) (a : Square A n), IsUnit a →
        connectedComponentIn (OneSidedSet side) a =
          connectedComponentIn (UnitSet (Square A n)) a) ∧
      (∀ (n m : ℕ) (a : Square A n) (b : Square A m), IsUnit a → IsUnit b →
        (StableConnected (fun _ => OneSidedSet side) a b ↔
          StableConnected (fun k => UnitSet (Square A k)) a b)) ∧
      (∀ [PreconnectedSpace A] (n : ℕ) (a b : Square A n),
        a ∈ OneSidedSet side → b ∈ OneSidedSet side →
        StableConnected (fun _ => OneSidedSet side) (a * b) (b * a)) ∧
      (∀ (n : ℕ) (a : Square A n), a ∈ OneSidedSet side →
        (StableHasInverse side a ↔ IsUnit a)) ∧
      (ComparisonSurjective A side ↔ StablyFinite A)) ∧
    ¬ ComparisonSurjective SequenceOperators side := by
  sorry

end OMA.S_mo_354928
