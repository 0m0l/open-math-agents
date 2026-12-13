import Mathlib

/-!
# A nonpointed simple integral multiplicity-one fusion ring of Frobenius type

Source: https://mathoverflow.net/questions/243917

We state the existence question using structure constants in the distinguished
basis. A pointed simple fusion ring is the group ring of a cyclic group of
prime order, so the exception in the question is expressed by requiring
some Frobenius–Perron dimension greater than one.
-/

namespace OMA.S_mo_243917

/-- Fusion rules with the identity, unique duals, associativity, and reciprocity
from the source. The involution and identity structure constant are explicit. -/
def FusionRules {r : ℕ} (unit : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  Function.Involutive dual ∧
  (∀ i j, N unit i j = (if i = j then 1 else 0) ∧
    N i unit j = (if i = j then 1 else 0)) ∧
  (∀ i j, N i j unit = (if dual i = j then 1 else 0)) ∧
  (∀ i j k t, (∑ s, N i j s * N s k t) = ∑ s, N j k s * N i s t) ∧
  (∀ i j k, N i j k = N (dual i) k j ∧ N i j k = N k (dual j) i) ∧
  (∀ i j k, N i j k ≤ 1)

/-- A fusion subring corresponds to a subset of the distinguished basis
containing the unit and closed under duals and all constituents of products. -/
def SimpleRules {r : ℕ} (unit : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) : Prop :=
  1 < r ∧ ∀ S : Set (Fin r), unit ∈ S →
    (∀ i ∈ S, dual i ∈ S) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, 0 < N i j k → k ∈ S) →
    S = {unit} ∨ S = Set.univ

/-- The positive integral dimension character, with Frobenius divisibility. -/
def FrobeniusDimensions {r : ℕ} (unit : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ) : Prop :=
  d unit = 1 ∧
  (∀ i, 0 < d i ∧ d (dual i) = d i ∧ d i ∣ ∑ k, (d k) ^ 2) ∧
  (∀ i j, d i * d j = ∑ k, N i j k * d k)

theorem main : ∃ (r : ℕ) (unit : Fin r) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → ℕ) (d : Fin r → ℕ),
      FusionRules unit dual N ∧ SimpleRules unit dual N ∧
      FrobeniusDimensions unit dual N d ∧ ∃ i, 1 < d i := by
  sorry

end OMA.S_mo_243917
