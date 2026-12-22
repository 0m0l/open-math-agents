import Mathlib

/-!
# On the choice content of Carathéodory's conformal mapping theorem

Source: https://mathoverflow.net/questions/299898
Credit: @Cameron-Lyons

Q1. A book of disks consists of copies of the closed disk, indexed by a
set, identified along their common boundary. Use the concrete subspace
of ℂ × (A → ℝ) below. Simultaneous embedded fillings of the bindings of
any family of nonempty books are equivalent to choice. The decoding
is unique, simply read the nonzero coordinate at the center.

Q2. No choice is needed for Carathéodory. We formalize the absoluteness
argument suggested by Andreas Blass in the comments, by giving an
equivalent universal-real statement with an arithmetic matrix. This
addresses the gap about new points in an outer universe. The closed
graph of a countable list is the entire homeomorphism and the two
moduli below certify it also on all new points.

Use fixed dense lists of rational points of the open disk and circle.
For example the circle list comes from rational stereographic parameters.
In the coded test only natural number quantifiers remain after supplying
the two sequences of complex numbers. Absolute summability and the values
of the sums at the sample points are arithmetic by the Cauchy criterion
and rational approximations. Equivalently put their real codes into the
universal quantifier and check limits using rational errors.

The metatheorem used here is the usual ZF transfer of universal-real
arithmetic consequences of ZFC. Given the data code r in ZF, apply the
classical theorem in L[r]. The arithmetic checks, including both moduli,
are absolute. Apply the reverse implication here in the outer universe.
All closure arguments work in ZF: approximate from the lists by the
least index meeting each tolerance; in compact Euclidean boxes use
finite subdivisions. This is a reduction to arithmetic absoluteness,
not an inference from the axioms reported by the Lean kernel.
-/

namespace OMA.S_mo_299898

open Filter Set Function Metric Topology
open scoped Topology

noncomputable section

abbrev D := ball (0:ℂ) 1
abbrev C := closedBall (0:ℂ) 1
abbrev S := sphere (0:ℂ) 1

def page {A : Type} [DecidableEq A] (a : A) (z : ℂ) : ℂ × (A → ℝ) :=
  (z, fun b => if b = a then 1 - ‖z‖ else 0)

def filling {A : Type} [DecidableEq A] (s : Set A) (F : ℂ → ℂ × (A → ℝ)) : Prop :=
  ContinuousOn F C ∧ InjOn F C ∧ (∀ z ∈ S, F z = (z,0)) ∧
  ∀ z ∈ C, ∃ a ∈ s, ∃ u ∈ C, F z = page a u

def books : Prop :=
  ∀ (A : Type) [DecidableEq A],
  (∀ (s : Set A) (a : A), a ∈ s → filling s (page a)) ∧
  (∀ (s : Set A) (F : ℂ → ℂ × (A → ℝ)), filling s F → ∃! a, a ∈ s ∧ (F 0).2 a ≠ 0) ∧
  ∀ (I : Type) (s : I → Set A),
    (∃ f : I → A, ∀ i, f i ∈ s i) ↔
      ∃ F : I → ℂ → ℂ × (A → ℝ), ∀ i, filling (s i) (F i)

def jordan (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧ InjOn f D ∧ Bornology.IsBounded (f '' D) ∧
  ∃ g : ℂ → ℂ, ContinuousOn g S ∧ InjOn g S ∧ g '' S = frontier (f '' D)

def extension (f F : ℂ → ℂ) : Prop :=
  ContinuousOn F C ∧ InjOn F C ∧ EqOn F f D ∧ F '' C = closure (f '' D) ∧
  F '' S = frontier (f '' D)

def caratheodory : Prop := ∀ f, jordan f → ∃ F, extension f F

def step (n : ℕ) : ℝ := 1 / (n+1:ℝ)
def rad (n : ℕ) : ℝ := 1 - step n

def values (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n * z^n

def modulus (s : Set ℕ) (x y : ℕ → ℂ) : Prop :=
  ∀ n, ∃ m, ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) < step m → dist (y i) (y j) < step n

def both (x y : ℕ → ℂ) : Prop := modulus univ x y ∧ modulus univ y x

def boundedList (w : ℕ → ℂ) : Prop := ∃ N : ℕ, ∀ i, ‖w i‖ ≤ (N:ℝ)

def tests (z w v : ℕ → ℂ) : Prop :=
  boundedList w ∧
  (∀ k, modulus {i | ‖z i‖ ≤ rad k} w z) ∧
  (∀ k, ∃ n, ∀ i, ‖z i‖ ≤ rad k → ∀ j, step n ≤ dist (w i) (v j)) ∧
  (∀ j n, ∃ i, dist (v j) (w i) < step n) ∧
  (∀ n, ∃ k, ∀ i, rad k < ‖z i‖ → ∃ j, dist (w i) (v j) < step n)

def arithmeticTest (z p : ℕ → ℂ) : Prop :=
  ∀ a v : ℕ → ℂ, (∀ k, Summable (fun n => ‖a n‖ * rad k ^ n)) →
    boundedList v → both p v → tests z (values a ∘ z) v → both z (values a ∘ z)

def codeGraph (x y : ℕ → ℂ) := closure (range (fun n => (x n,y n)))

theorem main :
    books ∧
    ∀ z p : ℕ → ℂ, range z ⊆ D → closure (range z) = C → closure (range p) = S →
      (caratheodory ↔ arithmeticTest z p) ∧
      ∀ f, jordan f → both z (f ∘ z) →
        ∃ F, extension f F ∧ ∀ x y, (x,y) ∈ codeGraph z (f ∘ z) ↔ x ∈ C ∧ y = F x := by
  sorry

end

end OMA.S_mo_299898
