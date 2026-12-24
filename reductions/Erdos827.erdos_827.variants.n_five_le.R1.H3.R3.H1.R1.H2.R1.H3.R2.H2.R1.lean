import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2
-- Credit: @dennisjtaylor

/-! # Erdős 827, the poor case: isolated bowties against five-sets with a bad four-set

Let `X` be 37 points in general position. Call a four-set *bad* when two of its faces lie on
circles of one radius (`¬ HasDistinctCircumradii`), and a five-set *clean* when it contains no
bad four-set. A *bowtie* is an ordered pair of triangles of `X` meeting in exactly one point and
lying on circles of a common radius `r`; it is *isolated* when no other triangle inside the
five points of the pair lies on a circle of radius `r`.

* The first hypothesis (vertex-sharing coincidences): if `X` is poor (every subset of a
  rectangular conic with no two points symmetric about its centre has at most 12 points, the
  hypothesis of the step), there are at most 290000 isolated bowties.
* The second hypothesis (edge-sharing coincidences): if `X` is poor, at most 290000 of the
  435897 five-sets contain a bad four-set.

Both bounds are far from the known configurations (the largest values found in poor sets are
5700 and 67837), and neither closes the step alone with the bounds proved so far: the first
would need a bound below `2 (435897 - 329670) = 212454`, since five-sets with a bad four-set
are only known to number at most `25 D + 46620 ≤ 329670`; the second would need one below
`435897 - 379287 = 56610`, since bowties are only known to number at most
`198135 + 16 P ≤ 379287` (the fan bound).

The theorem is a counting argument with no geometry. Suppose no five points have distinct
circumradii. A clean five-set `Y` then has two triangles `T ≠ T'` of a common radius `r`. They
cannot share two points (their union would be a bad four-set inside `Y`), so they share exactly
one point and `T ∪ T' = Y`; and any other triangle of `Y` meets `T` or `T'` in two points, so it
is not on a circle of radius `r`. Hence `(T, T')` and `(T', T)` are isolated bowties with union
`Y`, and different clean five-sets give different bowties: `2 · #clean ≤ 290000`. Then
`#clean ≤ 145000` and the five-sets with a bad four-set number at least `435897 - 145000 =
290897 > 290000`. -/

namespace OMA.PoorBowtie827
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Two distinct triangles of `Q` on circles of one radius make `Q` bad. -/
lemma not_distinct_of_pair {Q W T : Finset ℝ²} {r : ℝ} (hW : W ⊆ Q) (hT : T ⊆ Q)
    (hW3 : W.card = 3) (hT3 : T.card = 3) (hne : W ≠ T)
    (hWr : OnCircleOfRadius W r) (hTr : OnCircleOfRadius T r) : ¬ HasDistinctCircumradii Q :=
  fun h => h W hW T hT hW3 hT3 hne r hWr hTr

/-- Two distinct three-sets share at most two points. -/
lemma inter_le_two {W T : Finset ℝ²} (hW3 : W.card = 3) (hT3 : T.card = 3) (hne : W ≠ T) :
    (W ∩ T).card ≤ 2 := by
  by_contra h
  push Not at h
  have h1 : W ∩ T = W := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : W ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (h1.symm.trans h2)

/-- In a clean five-set with no distinct circumradii, an equal-radius pair of triangles is an
isolated bowtie whose union is the five-set. -/
lemma bowtie_of_clean {Y : Finset ℝ²} (hY : Y.card = 5)
    (clean : ¬ ∃ Q ⊆ Y, Q.card = 4 ∧ ¬ HasDistinctCircumradii Q)
    (nr : ¬ HasDistinctCircumradii Y) :
    ∃ T T' : Finset ℝ², T ⊆ Y ∧ T' ⊆ Y ∧ T.card = 3 ∧ T'.card = 3 ∧ T ∪ T' = Y ∧
      (T ∩ T').card = 1 ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius T' r ∧
        ∀ W ∈ (T ∪ T').powersetCard 3, W ≠ T → W ≠ T' → ¬ OnCircleOfRadius W r := by
  unfold HasDistinctCircumradii at nr
  push Not at nr
  obtain ⟨T, hT, T', hT', hT3, hT'3, hne, r, hTr, hT'r⟩ := nr
  -- two triangles of `Y` of radius `r` sharing two points would give a bad four-set
  have nobad : ∀ W ⊆ Y, ∀ V ⊆ Y, W.card = 3 → V.card = 3 → W ≠ V → (W ∩ V).card = 2 →
      OnCircleOfRadius W r → OnCircleOfRadius V r → False := by
    intro W hW V hV hW3 hV3 hWV hi hWr hVr
    have hu := card_union_add_card_inter W V
    exact clean ⟨W ∪ V, union_subset hW hV, by omega,
      not_distinct_of_pair subset_union_left subset_union_right hW3 hV3 hWV hWr hVr⟩
  have hu := card_union_add_card_inter T T'
  have hle : (T ∪ T').card ≤ 5 := hY ▸ card_le_card (union_subset hT hT')
  have hi2 := inter_le_two hT3 hT'3 hne
  have hi1 : (T ∩ T').card = 1 := by
    by_contra h
    exact nobad T hT T' hT' hT3 hT'3 hne (by omega) hTr hT'r
  have hunion : T ∪ T' = Y := eq_of_subset_of_card_le (union_subset hT hT') (by omega)
  refine ⟨T, T', hT, hT', hT3, hT'3, hunion, hi1, r, hTr, hT'r, ?_⟩
  intro W hW hWT hWT' hWr
  obtain ⟨hWsub, hW3⟩ := mem_powersetCard.mp hW
  have hWY : W ⊆ Y := hunion ▸ hWsub
  have split : 3 ≤ (W ∩ T).card + (W ∩ T').card := by
    have e : W ∩ T ∪ W ∩ T' = W := by
      rw [← inter_union_distrib_left]; exact inter_eq_left.mpr hWsub
    have := card_union_add_card_inter (W ∩ T) (W ∩ T')
    rw [e, hW3] at this
    omega
  have a1 := inter_le_two hW3 hT3 hWT
  have a2 := inter_le_two hW3 hT'3 hWT'
  rcases Nat.lt_or_ge (W ∩ T).card 2 with h | h
  · exact nobad W hWY T' hT' hW3 hT'3 hWT' (by omega) hWr hT'r
  · exact nobad W hWY T hT hW3 hT3 hWT (by omega) hWr hTr

end OMA.PoorBowtie827

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Isolated bowties: a poor set of 37 points in general position has at most 290000 ordered
pairs of triangles meeting in exactly one point, on circles of a common radius `r`, such that no
other triangle of their five points lies on a circle of radius `r`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (x.1 ∩ x.2).card = 1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r ∧
      ∀ W ∈ (x.1 ∪ x.2).powersetCard 3, W ≠ x.1 → W ≠ x.2 → ¬ OnCircleOfRadius W r)).card ≤
    290000

/-- Five-sets with a bad four-set: in a poor set of 37 points in general position, at most
290000 five-sets contain four points two of whose faces lie on circles of one radius. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  ((X.powersetCard 5).filter (fun Y => ∃ Q ⊆ Y, Q.card = 4 ∧ ¬ HasDistinctCircumradii Q)).card ≤
    290000

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2 := by
  intro bow five X size gp poor _ _ _ _ _
  by_contra none
  have hb := bow X size gp poor
  have hf := five X size gp poor
  set N := (X.powersetCard 5).filter
    (fun Y => ∃ Q ⊆ Y, Q.card = 4 ∧ ¬ HasDistinctCircumradii Q) with hN
  set C := (X.powersetCard 5).filter
    (fun Y => ¬ ∃ Q ⊆ Y, Q.card = 4 ∧ ¬ HasDistinctCircumradii Q) with hC
  set Bw := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (x.1 ∩ x.2).card = 1 ∧
    ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r ∧
      ∀ W ∈ (x.1 ∪ x.2).powersetCard 3, W ≠ x.1 → W ≠ x.2 → ¬ OnCircleOfRadius W r) with hBw
  have parts : N.card + C.card = 435897 := by
    rw [hN, hC, card_filter_add_card_filter_not, card_powersetCard, size]
    decide
  have pick : ∀ Y ∈ C, ∃ T T' : Finset ℝ², T ⊆ Y ∧ T' ⊆ Y ∧ T.card = 3 ∧ T'.card = 3 ∧
      T ∪ T' = Y ∧ (T ∩ T').card = 1 ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius T' r ∧
        ∀ W ∈ (T ∪ T').powersetCard 3, W ≠ T → W ≠ T' → ¬ OnCircleOfRadius W r := by
    intro Y hY
    obtain ⟨hY5, cl⟩ := mem_filter.mp hY
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY5
    exact OMA.PoorBowtie827.bowtie_of_clean Y5 cl (fun h => none ⟨Y, YX, Y5, h⟩)
  choose! p q hpq using pick
  have sub5 : ∀ Y ∈ C, Y ⊆ X := fun Y hY => (mem_powersetCard.mp (mem_filter.mp hY).1).1
  have m1 : ∀ Y ∈ C, (p Y, q Y) ∈ Bw := by
    intro Y hY
    obtain ⟨hT, hT', hT3, hT'3, -, hi, r, hTr, hT'r, iso⟩ := hpq Y hY
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT.trans (sub5 Y hY), hT3⟩,
      mem_powersetCard.mpr ⟨hT'.trans (sub5 Y hY), hT'3⟩⟩, hi, r, hTr, hT'r, iso⟩
  have m2 : ∀ Y ∈ C, (q Y, p Y) ∈ Bw := by
    intro Y hY
    obtain ⟨hT, hT', hT3, hT'3, -, hi, r, hTr, hT'r, iso⟩ := hpq Y hY
    have hi' : (q Y ∩ p Y).card = 1 := by rw [inter_comm]; exact hi
    have iso' : ∀ W ∈ (q Y ∪ p Y).powersetCard 3, W ≠ q Y → W ≠ p Y →
        ¬ OnCircleOfRadius W r := by
      intro W hW h1 h2
      rw [union_comm] at hW
      exact iso W hW h2 h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT'.trans (sub5 Y hY), hT'3⟩,
      mem_powersetCard.mpr ⟨hT.trans (sub5 Y hY), hT3⟩⟩, hi', r, hT'r, hTr, iso'⟩
  have i1 : Set.InjOn (fun Y => (p Y, q Y)) C := by
    intro Y hY Y' hY' e
    simp only [Prod.mk.injEq] at e
    rw [← (hpq Y hY).2.2.2.2.1, ← (hpq Y' hY').2.2.2.2.1, e.1, e.2]
  have i2 : Set.InjOn (fun Y => (q Y, p Y)) C := by
    intro Y hY Y' hY' e
    simp only [Prod.mk.injEq] at e
    rw [← (hpq Y hY).2.2.2.2.1, ← (hpq Y' hY').2.2.2.2.1, e.1, e.2]
  have dj : Disjoint (C.image (fun Y => (p Y, q Y))) (C.image (fun Y => (q Y, p Y))) := by
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx1
    obtain ⟨Y', hY', e⟩ := mem_image.mp hx2
    simp only [Prod.mk.injEq] at e
    have hYY : Y' = Y := by
      rw [← (hpq Y hY).2.2.2.2.1, ← (hpq Y' hY').2.2.2.2.1, e.1, e.2, union_comm]
    have e1 := e.1
    rw [hYY] at e1
    have hi := (hpq Y hY).2.2.2.2.2.1
    have h3 := (hpq Y hY).2.2.1
    rw [e1, inter_self] at hi
    omega
  have sub : C.image (fun Y => (p Y, q Y)) ∪ C.image (fun Y => (q Y, p Y)) ⊆ Bw := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨Y, hY, rfl⟩ := mem_image.mp h
      exact m1 Y hY
    · obtain ⟨Y, hY, rfl⟩ := mem_image.mp h
      exact m2 Y hY
  have key := card_le_card sub
  rw [card_union_of_disjoint dj, card_image_of_injOn i1, card_image_of_injOn i2] at key
  omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R1
