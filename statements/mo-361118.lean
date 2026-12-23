import Mathlib

/-!
# An analogue of real-valued measurability for higher powersets

Source: https://mathoverflow.net/questions/361118 by zeb. We use
the version allowing regular inputs and a null ideal analogue.

A sufficient property X is that in an inner model with the same
bounded subsets of the regular uncountable cardinal k, there is a
uniform normal k-complete theta-successor-saturated ideal on k, with
a normal filter extending the dual and preserving positivity of its
measurable positive sets. Here theta is infinite below k
with successor strictly below k, and all smaller powers of two
are below k. Require also that every sequence of fewer than k old
subsets of k belongs to the inner model. The proof file discusses
relative consistency for a single instance and for all regular inputs.

We prove the two requested implications for the following explicit
fragment of the ideal hypotheses. The formulation uses a field of
measurable sets so it also works for a partial measure. The hypotheses
on the field are automatic for the full power set. They express
the availability of lists of short cofinal sequences and of distinct
branches through small trees. In an inner model with all bounded
subsets the lists can be chosen there and all branches are absolute.

K represents the initial ordinal of k. A regular cut is an infinite
initial ordinal equal to its cofinality. The argument generalizes
Prikry, see Jech, Set Theory, Corollary 22.5 and Theorem 22.2.
As in the question, the consistency discussion is metamathematical.
No existence of large cardinals or generic extensions is asserted.
-/

namespace OMA.S_mo_361118

open Cardinal Set

def regularCut {K : Type} [LinearOrder K] (i : K) : Prop :=
  ℵ₀ ≤ #(Iio i) ∧ ∀ j < i, #(Iio j) < Order.cof (Iio i)

def branches {L : Type} [LinearOrder L] (T : L → Set (Set L)) : Set (Set L) :=
  {b | ∀ i, b ∩ Iio i ∈ T i}

/-- F is the dual filter. Null means that the complement belongs to F. -/
structure Core (K : Type) [LinearOrder K] where
  theta : Cardinal
  inf : ℵ₀ ≤ theta
  small : theta < #K
  previous : ∀ μ < theta, 2 ^ μ < #K
  regular : Order.cof K = #K
  initial : ∀ i : K, #(Iio i) < #K
  F : Filter K
  proper : F.NeBot
  tail : ∀ i : K, {j | i < j} ∈ F
  club : ∀ s, IsClub s → s ∈ F
  complete : ∀ {J : Type}, #J < #K → ∀ s : J → Set K,
    (∀ i, s i ∈ F) → {k | ∀ i, k ∈ s i} ∈ F
  diagonal : ∀ s : K → Set K, (∀ i, s i ∈ F) →
    {k | ∀ i < k, k ∈ s i} ∈ F
  A : Set (Set K)
  compl : ∀ s ∈ A, sᶜ ∈ A
  intersections : ∀ {J : Type}, #J < #K → ∀ s : J → Set K,
    (∀ i, s i ∈ A) → {k | ∀ i, k ∈ s i} ∈ A
  saturated : ∀ {J : Type} (s : J → Set K), (∀ i, s i ∈ A) →
    (∀ i, (s i)ᶜ ∉ F) → Pairwise (fun i j => Disjoint (s i) (s j)) → #J ≤ theta

structure Data (K : Type) [LinearOrder K] extends Core K where
  columns : ∃ t : K → K → K, (∀ j a, {i | t i j = a} ∈ A) ∧
    ∀ i d : K, d < i → Order.cof (Iio i) ≤ #(Iio d) →
      ∀ a < i, ∃ j < d, a ≤ t i j ∧ t i j < i
  lists : ∀ {L : Type} [LinearOrder L] [WellFoundedLT L], #L < #K →
    ∀ T : L → Set (Set L), (∀ i, #(T i) < #K) → #K ≤ #(branches T) →
      ∃ b : K ↪ branches T, ∀ j, {k | j ∈ (b k).val} ∈ A

theorem main :
    ∀ (K : Type) [LinearOrder K] [WellFoundedLT K] [NoMaxOrder K],
      (∀ c : Core K, c.A = Set.univ → ∃ d : Data K, d.toCore = c) ∧
      (Nonempty (Data K) →
      (ℵ₀ < #K ∧ Order.cof K = #K ∧ IsStationary {i : K | regularCut i}) ∧
      ∀ μ ν : Cardinal, 2 ^ μ = #K → μ ≤ ν → ν < #K → 2 ^ ν = #K) := by
  sorry

end OMA.S_mo_361118
