import FormalConjectures.ErdosProblems.«827»

/-!
# Erdős 827: `n 5 ≤ 37`, split at the two geometric counting bounds

Martínez and Roldán-Pensado [MaRo15, Theorem 1.2] prove `n 5 ≤ 37`. Write `X` for 37 points in
general position and call a 5-subset `Y` *bad* when two distinct of its ten circumradii coincide.
Two distinct triples inside a 5-set meet in one or two points, so a bad `Y` has a witness of one of
two shapes:

* the two triangles share exactly one vertex `a`; the two opposite pairs then lie in one class of
  pairs having a common circumradius with `a`;
* the two triangles share exactly one edge `{a, b}`.

The two hypotheses below are the counting bounds for the two shapes, and `main` is the finite
combinatorial assembly: a witness exists for every bad 5-set, the two families cover all of them,
and their bounds add to `407925 + 21978 = 429903`, strictly below `C(37, 5) = 435897`. So not
every 5-subset can be bad.

The shared-edge bound is where the published counting loses its grip: the two equal-radius
triangles are mirror images across the shared edge, so the two reflected points are equidistant
from both endpoints of that edge. Fixing the reflected pair leaves at most one candidate edge
(no three points are collinear), which makes this family `C(37,2) * 33` rather than quadratic in
the edge count.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3

open Finset EuclideanGeometry
open scoped Classical

/-- Shared-vertex shape: the 5-subsets of a 37-point general position set that carry a pair of
equal-radius triples meeting in exactly one point. Bounded by `sum C(m(a,r),2)` over the
circumradius classes at a vertex, using `m(a,r) ≤ 36` and `sum_r m(a,r) ≤ C(36,2) = 630`, hence
`37 * (35/2) * 630 = 407925`. -/
def H1 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ((X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 1 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card ≤ 407925

/-- Shared-edge shape: the 5-subsets of a 37-point general position set that carry a pair of
equal-radius triples meeting in exactly one edge. Each such 5-set contains a 4-set `{a, b, c, d}`
in which `a` and `b` are both equidistant from `c` and `d`; for fixed `{c, d}` at most one such
pair `{a, b}` exists, and the fifth point is free, giving `C(37,2) * 33 = 21978`. -/
def H2 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ((X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card ≤ 21978

theorem main : H1 → H2 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  intro h1 h2
  refine Erdos827.n_le ?_
  intro X hX hGP
  by_contra hcon
  have hcon' : ∀ Y : Finset ℝ², Y ⊆ X → Y.card = 5 →
      ¬ Erdos827.HasDistinctCircumradii Y := by
    intro Y hYX hY5 hY
    exact hcon ⟨Y, hYX, hY5, hY⟩
  set badA : Finset (Finset ℝ²) := (X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 1 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r) with badA_def
  set badB : Finset (Finset ℝ²) := (X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r) with badB_def
  have hA : badA.card ≤ 407925 := h1 X hX hGP
  have hB : badB.card ≤ 21978 := h2 X hX hGP
  -- every bad 5-subset falls in one of the two families
  have hsub : X.powersetCard 5 ⊆ badA ∪ badB := by
    intro Y hY
    rw [Finset.mem_powersetCard] at hY
    obtain ⟨hYX, hY5⟩ := hY
    have hbad := hcon' Y hYX hY5
    simp only [Erdos827.HasDistinctCircumradii] at hbad
    push_neg at hbad
    obtain ⟨T, hTY, T', hT'Y, hT3, hT'3, hne, r, hrT, hrT'⟩ := hbad
    have hmem5 : Y ∈ X.powersetCard 5 := by
      rw [Finset.mem_powersetCard]
      exact ⟨hYX, hY5⟩
    have hTP : T ∈ Y.powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      exact ⟨hTY, hT3⟩
    have hT'P : T' ∈ Y.powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      exact ⟨hT'Y, hT'3⟩
    -- the two triples meet in one or two points
    have hunion : (T ∪ T').card ≤ 5 := by
      have hsub' : T ∪ T' ⊆ Y := Finset.union_subset hTY hT'Y
      calc (T ∪ T').card ≤ Y.card := Finset.card_le_card hsub'
        _ = 5 := hY5
    have hsum : (T ∪ T').card + (T ∩ T').card = 6 := by
      have := Finset.card_union_add_card_inter T T'
      rw [hT3, hT'3] at this
      omega
    have hpos : 1 ≤ (T ∩ T').card := by omega
    have hlt : (T ∩ T').card < 3 := by
      rcases Nat.lt_or_ge (T ∩ T').card 3 with h | h
      · exact h
      · exfalso
        apply hne
        have hsub'' : T ⊆ T' := by
          rw [← Finset.inter_eq_left]
          exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact Finset.eq_of_subset_of_card_le hsub'' (by omega)
    rw [Finset.mem_union]
    rcases Nat.lt_or_ge (T ∩ T').card 2 with h | h
    · left
      rw [badA_def, Finset.mem_filter]
      exact ⟨hmem5, ⟨T, hTP, T', hT'P, hne, by omega, r, hrT, hrT'⟩⟩
    · right
      rw [badB_def, Finset.mem_filter]
      exact ⟨hmem5, ⟨T, hTP, T', hT'P, hne, by omega, r, hrT, hrT'⟩⟩
  -- the arithmetic
  have hle := Finset.card_le_card hsub
  have hcard5 : (X.powersetCard 5).card = 435897 := by
    rw [Finset.card_powersetCard 5 X, hX]
    decide
  rw [hcard5] at hle
  have hun := Finset.card_union_le badA badB
  omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3
