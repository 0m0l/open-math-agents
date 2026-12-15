import Mathlib

/-!
# A weaker version of Randell Isotopy Theorem

MathOverflow, snaleimath, https://mathoverflow.net/questions/206289

The desired statement asks whether the complements at any two times in a continuous
one-parameter family of complex hyperplane arrangements with constant intersection
lattice have the same homotopy type.

In the desired statement, arrangements in ℂ^d are finite sets of distinct affine
complex hyperplanes. We index them by Fin n. Distinct hyperplanes can be labeled
continuously along an interval by lifting through the covering from ordered to
unordered configurations. We use continuous nonzero coefficient vectors and
continuous offsets. Hyperplane coefficients are defined up to a common nonzero
scalar. On a closed interval, continuous projective coefficient paths admit
continuous representatives by using local coordinate normalizations and matching
the scalar at the joins. The time interval is [0, 1], since any two times in a
real interval can be joined by their closed segment and reparametrized.

The constant lattice of intersection in the desired statement is expressed by
order isomorphisms of the posets of nonempty intersections ordered by reverse
inclusion. The empty subfamily intersects in the whole ambient space. The same
homotopy type means a homotopy equivalence of the complements with their subspace
topologies.

An exact rational check in ℂ² at times 0, 1/2 and 1 compared the pair intersections
of three translated lines and checked 75 complement membership comparisons under
the translation. A second family changed the number of distinct pair intersections
from one to three, so its intersection poset fails the constancy condition.

Not stated here: the request for confirmations and bibliographical references
does not give an additional mathematical proposition.
-/

namespace OMA.S_mo_206289

open scoped BigOperators

abbrev Time := Set.Icc (0 : ℝ) 1

abbrev Ambient (d : ℕ) := Fin d → ℂ

def hyperplane {d : ℕ} (a : Ambient d) (b : ℂ) : Set (Ambient d) :=
  {x | ∑ j, a j * x j = b}

def intersection {d n : ℕ} (H : Fin n → Set (Ambient d))
    (S : Set (Fin n)) : Set (Ambient d) :=
  {x | ∀ i ∈ S, x ∈ H i}

abbrev IntersectionLattice {d n : ℕ} (H : Fin n → Set (Ambient d)) :=
  {X : Set (Ambient d) // X.Nonempty ∧ ∃ S : Set (Fin n), X = intersection H S}

def complement {d n : ℕ} (H : Fin n → Set (Ambient d)) : Set (Ambient d) :=
  {x | ∀ i, x ∉ H i}

theorem main :
    ∀ {d n : ℕ} (a : Time → Fin n → Ambient d) (b : Time → Fin n → ℂ),
      Continuous a → Continuous b →
      (∀ t i, a t i ≠ 0) →
      (∀ t, Function.Injective (fun i => hyperplane (a t i) (b t i))) →
      (∀ s t, Nonempty
        ((IntersectionLattice (fun i => hyperplane (a s i) (b s i)))ᵒᵈ ≃o
          (IntersectionLattice (fun i => hyperplane (a t i) (b t i)))ᵒᵈ)) →
      ∀ t₁ t₂ : Time, Nonempty
        (ContinuousMap.HomotopyEquiv
          (complement (fun i => hyperplane (a t₁ i) (b t₁ i)))
          (complement (fun i => hyperplane (a t₂ i) (b t₂ i)))) := by
  sorry

end OMA.S_mo_206289
