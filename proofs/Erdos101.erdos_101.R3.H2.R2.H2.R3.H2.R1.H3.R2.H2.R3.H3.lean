import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3
import Mathlib

/-! Peeling: repeatedly delete a point lying on fewer than `c |V|` of the remaining lines, together
with those lines. Each deletion costs fewer than `c |V|` lines and there are at most `|V|`
deletions; a surviving line misses every deleted point, so it keeps its four points. -/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

lemma peel_mem (W : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²) (hp : p ∉ L)
    (h : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩ := h
  have hpa : a ≠ p := fun e => hp (e ▸ left_mem_affineSpan_pair ℝ a b)
  have hpb : b ≠ p := fun e => hp (e ▸ right_mem_affineSpan_pair ℝ a b)
  have hset : ((affineSpan ℝ {a, b} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²)
      = ((affineSpan ℝ {a, b} : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (W : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => hp (e ▸ h1)⟩
  refine ⟨⟨a, by simp [hpa, ha], b, by simp [hpb, hb], hab, rfl⟩, ?_⟩
  rw [hset]; exact hc

lemma peel_aux (c : ℝ) (hc : 0 < c) (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) :
    ∀ n : ℕ, ∀ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)), V'.card = n →
      V' ⊆ V → G' ⊆ G → (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) →
      (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) * ((V.card : ℝ) - (V'.card : ℝ)) →
      ∃ (V'' : Finset ℝ²) (G'' : Finset (AffineSubspace ℝ ℝ²)),
        V'' ⊆ V ∧ G'' ⊆ G ∧
        (G.card : ℝ) - (G''.card : ℝ) ≤ c * (V.card : ℝ) ^ 2 ∧
        (∀ L ∈ G'', L ∈ linesWithPointsFor 4 (V'' : Set ℝ²)) ∧
        (∀ p ∈ V'', c * (V.card : ℝ) ≤ ((G''.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V' G' hn hV hG hL hloss
    have hle : (V'.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hV
    by_cases hall : ∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)
    · refine ⟨V', G', hV, hG, ?_, hL, hall⟩
      have : 0 ≤ c * (V.card : ℝ) * (V'.card : ℝ) := by positivity
      nlinarith
    · push Not at hall
      obtain ⟨p, hp, hlt⟩ := hall
      have hcardp : (V'.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hn]
      have hpos : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr ⟨p, hp⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := G') (fun L => p ∈ L)
      refine ih (n - 1) (by omega) (V'.erase p) (G'.filter (fun L => p ∉ L)) hcardp
        ((Finset.erase_subset _ _).trans hV) ((Finset.filter_subset _ _).trans hG) ?_ ?_
      · intro L hLm
        obtain ⟨hLG, hpL⟩ := Finset.mem_filter.mp hLm
        exact peel_mem V' p L hpL (hL L hLG)
      · have h1 : ((G'.filter (fun L => p ∈ L)).card : ℝ) + ((G'.filter (fun L => p ∉ L)).card : ℝ)
            = (G'.card : ℝ) := by exact_mod_cast hsplit
        have h2 : ((V'.erase p).card : ℝ) = (V'.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hp]; push_cast [Nat.cast_sub (Finset.card_pos.mpr ⟨p, hp⟩)]; ring
        rw [h2]
        nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3.H3 := by
  intro c hc V G hG
  exact peel_aux c hc V G V.card V G rfl (Finset.Subset.refl _) (Finset.Subset.refl _) hG
    (by have : 0 ≤ c * (V.card : ℝ) * ((V.card : ℝ) - V.card) := by simp
        linarith)
