import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R3.H2`

Heavy second-projection extraction: line-injectivity bounds every second-coordinate fiber
by `S.card ≤ n`, so filtering `S` to vertices of second-coordinate degree `≥ (η / 2) * n`
retains at least `(η / 2) * n^2` triples and hence at least `(η / 2) * n` heavy vertices.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3.H2 := by
  intro η hη n S hSn T hT_inj hT_card
  let S2 : Finset ℝ² := S.filter (fun p => (η / 2) * (n : ℝ) ≤ ((T.filter (fun t => (t.2.1 : ℝ²) = p)).card : ℝ))
  have hS2_sub : S2 ⊆ S := filter_subset _ _
  have hdeg_le : ∀ p : ℝ², (T.filter (fun t => (t.2.1 : ℝ²) = p)).card ≤ S.card := by
    intro p
    let Fp := T.filter (fun t => (t.2.1 : ℝ²) = p)
    have hinj : (Fp : Set (S × S × S)).InjOn (fun t => (t.1 : ℝ²)) := by
      intro t₁ ht₁ t₂ ht₂ h1eq
      have h1 := mem_filter.mp ht₁
      have h2 := mem_filter.mp ht₂
      apply hT_inj h1.1 h2.1
      dsimp only at h1eq ⊢
      rw [h1.2, h2.2, h1eq]
    have himg : Fp.image (fun t => (t.1 : ℝ²)) ⊆ S := by
      intro q hq
      rcases mem_image.mp hq with ⟨t, _, rfl⟩
      exact t.1.2
    calc Fp.card = (Fp.image (fun t => (t.1 : ℝ²))).card := (card_image_of_injOn hinj).symm
      _ ≤ S.card := card_le_card himg
  have hpart_sum : ∀ A : Finset ℝ², A ⊆ S →
      (T.filter (fun t => (t.2.1 : ℝ²) ∈ A)).card = ∑ p ∈ A, (T.filter (fun t => (t.2.1 : ℝ²) = p)).card := by
    intro A _
    have := Finset.card_eq_sum_card_fiberwise (s := T.filter (fun t => (t.2.1 : ℝ²) ∈ A))
      (t := A) (f := fun t => (t.2.1 : ℝ²)) (fun t ht => (mem_filter.mp ht).2)
    rw [this]
    refine sum_congr rfl fun p hp => ?_
    congr 1
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, rfl⟩; exact ⟨ht, rfl⟩
    · rintro ⟨ht, rfl⟩; exact ⟨⟨ht, hp⟩, rfl⟩
  have hT_eq_sum : T.card = ∑ p ∈ S, (T.filter (fun t => (t.2.1 : ℝ²) = p)).card := by
    have hAll : T.filter (fun t => (t.2.1 : ℝ²) ∈ S) = T := by
      ext t; simp
    conv_lhs => rw [← hAll]
    exact hpart_sum S Subset.rfl
  have hT_heavy : (η / 2) * (n : ℝ) ^ 2 ≤ ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S2)).card : ℝ) := by
    have hsplit : T.card = (T.filter (fun t => (t.2.1 : ℝ²) ∈ S2)).card +
        (T.filter (fun t => (t.2.1 : ℝ²) ∈ S \ S2)).card := by
      rw [hT_eq_sum, hpart_sum S2 hS2_sub, hpart_sum (S \ S2) sdiff_subset,
          ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS2_sub]
    have hlight : ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S \ S2)).card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
      rw [hpart_sum (S \ S2) sdiff_subset, Nat.cast_sum]
      calc ∑ p ∈ S \ S2, ((T.filter (fun t => (t.2.1 : ℝ²) = p)).card : ℝ)
          ≤ ∑ _p ∈ S \ S2, (η / 2) * (n : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp_not : p ∉ S2 := (mem_sdiff.mp hp).2
            have hpS : p ∈ S := (mem_sdiff.mp hp).1
            by_contra hgt
            push Not at hgt
            exact hp_not (mem_filter.mpr ⟨hpS, le_of_lt hgt⟩)
        _ = ((S \ S2).card : ℝ) * ((η / 2) * (n : ℝ)) := by simp
        _ ≤ (n : ℝ) * ((η / 2) * (n : ℝ)) := by
            have hle : ((S \ S2).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast le_trans (card_le_card sdiff_subset) hSn
            have hnn : 0 ≤ (η / 2) * (n : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right hle hnn
        _ = (η / 2) * (n : ℝ) ^ 2 := by ring
    have hspR : (T.card : ℝ) = ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S2)).card : ℝ) +
        ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S \ S2)).card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hS2_ge : (η / 2) * (n : ℝ) ≤ (S2.card : ℝ) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hub : ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S2)).card : ℝ) ≤ (S2.card : ℝ) * (n : ℝ) := by
        rw [hpart_sum S2 hS2_sub, Nat.cast_sum]
        calc ∑ p ∈ S2, ((T.filter (fun t => (t.2.1 : ℝ²) = p)).card : ℝ)
            ≤ ∑ _p ∈ S2, (n : ℝ) := by
              refine sum_le_sum fun p _ => ?_
              exact_mod_cast le_trans (hdeg_le p) hSn
          _ = (S2.card : ℝ) * (n : ℝ) := by simp
      nlinarith
  refine ⟨S2, hS2_sub, hS2_ge, hT_heavy, fun p hp => (mem_filter.mp hp).2⟩
