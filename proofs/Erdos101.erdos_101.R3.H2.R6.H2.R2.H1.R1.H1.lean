import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic

-- Adapted from merged Apache-2.0 proofs/Erdos101.erdos_101.R3.H2.R6.H2.R2.H1.lean

namespace OMA.R3H2R6H2R2H1Local

open SimpleGraph Finset Finpartition
open scoped BigOperators Classical

private abbrev isK4Tuple {V : Type} (G : SimpleGraph V) (t : V × V × V × V) : Prop :=
  G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2 ∧
  G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.1 t.2.2.2 ∧ G.Adj t.2.2.1 t.2.2.2

private theorem interedge_degree_sum {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
  · simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.2
    intro x ha hb
    obtain ⟨y, _, ey⟩ := mem_map.1 ha
    obtain ⟨z, _, ez⟩ := mem_map.1 hb
    exact hab (congrArg Prod.fst (ey.trans ez.symm))

private theorem interedge_density {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ((G.interedges A B).card : ℝ) =
      (G.edgeDensity A B : ℝ) * ((A.card : ℝ) * B.card) := by
  rw [G.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, div_mul_cancel₀ _ (by positivity)]

private theorem few_bad_vertices_sub {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B A' B' : Finset V}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hB'ne : B'.Nonempty)
    {ρ d : ℝ} (hρ : 0 < ρ)
    (hB'sz : (B.card : ℝ) * ρ ≤ (B'.card : ℝ))
    (hU : G.IsUniform ρ A B) (hd : d ≤ (G.edgeDensity A B : ℝ)) :
    ((A'.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < (d - ρ) * B'.card)).card : ℝ)
      ≤ ρ * A.card := by
  let c := (d - ρ) * B'.card
  let D := A'.filter (fun a => ((B'.filter (G.Adj a)).card : ℝ) < c)
  change (D.card : ℝ) ≤ ρ * A.card
  by_contra! h
  have hnD : D.Nonempty := card_pos.1 (by
    exact_mod_cast ((mul_nonneg hρ.le (Nat.cast_nonneg _)).trans_lt h))
  have hu := hU ((filter_subset _ _).trans hA') hB'
    (by simpa [mul_comm] using h.le) hB'sz
  have hlow : d - ρ < (G.edgeDensity D B' : ℝ) := by
    linarith only [(abs_lt.1 hu).1, hd]
  have hsum : ((G.interedges D B').card : ℝ) ≤ (D.card : ℝ) * c := by
    rw [interedge_degree_sum, Nat.cast_sum]
    calc
      _ ≤ ∑ _a ∈ D, c := sum_le_sum (fun a ha => (mem_filter.1 ha).2.le)
      _ = _ := by simp
  have hpos : 0 < (D.card : ℝ) * B'.card := by positivity
  rw [interedge_density G hnD hB'ne] at hsum
  have hhigh : (G.edgeDensity D B' : ℝ) ≤ d - ρ := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ (D.card : ℝ) * c := hsum
      _ = _ := by dsimp only [c]; ring
  exact hlow.not_ge hhigh

private theorem k4_counting {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ U₁ U₂ U₃ : Finset V}
    (_h0 : U₀.Nonempty) (h1 : U₁.Nonempty) (h2 : U₂.Nonempty) (h3 : U₃.Nonempty)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hu01 : G.IsUniform (d ^ 2 / 16) U₀ U₁)
    (hu02 : G.IsUniform (d ^ 2 / 16) U₀ U₂)
    (hu03 : G.IsUniform (d ^ 2 / 16) U₀ U₃)
    (hu12 : G.IsUniform (d ^ 2 / 16) U₁ U₂)
    (hu13 : G.IsUniform (d ^ 2 / 16) U₁ U₃)
    (hu23 : G.IsUniform (d ^ 2 / 16) U₂ U₃)
    (hd01 : d ≤ (G.edgeDensity U₀ U₁ : ℝ))
    (hd02 : d ≤ (G.edgeDensity U₀ U₂ : ℝ))
    (hd03 : d ≤ (G.edgeDensity U₀ U₃ : ℝ))
    (hd12 : d ≤ (G.edgeDensity U₁ U₂ : ℝ))
    (hd13 : d ≤ (G.edgeDensity U₁ U₃ : ℝ))
    (hd23 : d ≤ (G.edgeDensity U₂ U₃ : ℝ)) :
    (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card ≤
      (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
        (isK4Tuple G)).card : ℝ) := by
  classical
  let ρ : ℝ := d ^ 2 / 16
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρd : ρ ≤ d / 16 := by dsimp [ρ]; nlinarith only [hd0, hd1]
  have hρ1 : ρ ≤ 1 := by linarith only [hρd, hd1]
  have hdρ : d / 2 ≤ d - ρ := by linarith only [hρd, hd0]
  have hd3ρ : d / 2 ≤ d - 3 * ρ := by linarith only [hρd, hd0]
  have h13ρ : (1 / 2 : ℝ) ≤ 1 - 3 * ρ := by linarith only [hρd, hd1]
  have hρ_le_dρ : ρ ≤ d - ρ := by linarith only [hρd, hd0]
  have hsqρ : ρ ≤ (d - ρ) ^ 2 := by
    have h1 : (d / 2) ^ 2 ≤ (d - ρ) ^ 2 := by nlinarith only [hd0, hdρ]
    have h2 : ρ ≤ (d / 2) ^ 2 := by dsimp [ρ]; nlinarith only [hd0]
    linarith only [h1, h2]
  let Good0 := U₀.filter (fun v0 =>
    (d - ρ) * U₁.card ≤ ((U₁.filter (G.Adj v0)).card : ℝ) ∧
    (d - ρ) * U₂.card ≤ ((U₂.filter (G.Adj v0)).card : ℝ) ∧
    (d - ρ) * U₃.card ≤ ((U₃.filter (G.Adj v0)).card : ℝ))
  have hGood0_card : (1 / 2 : ℝ) * U₀.card ≤ Good0.card := by
    let B1 := U₀.filter (fun v0 => ((U₁.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₁.card)
    let B2 := U₀.filter (fun v0 => ((U₂.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₂.card)
    let B3 := U₀.filter (fun v0 => ((U₃.filter (G.Adj v0)).card : ℝ) < (d - ρ) * U₃.card)
    have hcov : U₀ ⊆ Good0 ∪ B1 ∪ B2 ∪ B3 := by
      intro v0 hv0
      by_cases h_1 : (d - ρ) * U₁.card ≤ ((U₁.filter (G.Adj v0)).card : ℝ)
      · by_cases h_2 : (d - ρ) * U₂.card ≤ ((U₂.filter (G.Adj v0)).card : ℝ)
        · by_cases h_3 : (d - ρ) * U₃.card ≤ ((U₃.filter (G.Adj v0)).card : ℝ)
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.2 ⟨hv0, h_1, h_2, h_3⟩)))
          · exact mem_union_right _ (mem_filter.2 ⟨hv0, lt_of_not_ge h_3⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv0, lt_of_not_ge h_2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨hv0, lt_of_not_ge h_1⟩)))
    have hnat : U₀.card ≤ Good0.card + B1.card + B2.card + B3.card := by
      calc U₀.card ≤ (Good0 ∪ B1 ∪ B2 ∪ B3).card := card_le_card hcov
        _ ≤ (Good0 ∪ B1 ∪ B2).card + B3.card := card_union_le _ _
        _ ≤ (Good0 ∪ B1).card + B2.card + B3.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ Good0.card + B1.card + B2.card + B3.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    have hreal : (U₀.card : ℝ) ≤ Good0.card + B1.card + B2.card + B3.card := by
      exact_mod_cast hnat
    have hb1 : (B1.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h1 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu01 hd01
    have hb2 : (B2.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h2 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu02 hd02
    have hb3 : (B3.card : ℝ) ≤ ρ * U₀.card :=
      few_bad_vertices_sub G Subset.rfl Subset.rfl h3 hρ0
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hρ1) hu03 hd03
    have hmul0 : (1 / 2 : ℝ) * U₀.card ≤ (1 - 3 * ρ) * U₀.card :=
      mul_le_mul_of_nonneg_right h13ρ (Nat.cast_nonneg _)
    linarith only [hreal, hb1, hb2, hb3, hmul0]
  let A1 (v0 : V) := U₁.filter (G.Adj v0)
  let A2 (v0 : V) := U₂.filter (G.Adj v0)
  let A3 (v0 : V) := U₃.filter (G.Adj v0)
  let Good1 (v0 : V) := (A1 v0).filter (fun v1 =>
    (d - ρ) * (A2 v0).card ≤ (((A2 v0).filter (G.Adj v1)).card : ℝ) ∧
    (d - ρ) * (A3 v0).card ≤ (((A3 v0).filter (G.Adj v1)).card : ℝ))
  have hGood1_card : ∀ v0 ∈ Good0, (d / 2) * U₁.card ≤ ((Good1 v0).card : ℝ) := by
    intro v0 hv0
    obtain ⟨_, hA1, hA2, hA3⟩ := mem_filter.1 hv0
    have hA2ne : (A2 v0).Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (d - ρ) * U₂.card := by
        have h2' : (0 : ℝ) < U₂.card := by exact_mod_cast h2.card_pos
        exact mul_pos (by linarith only [hd0, hdρ]) h2'
      exact_mod_cast hpos.trans_le hA2)
    have hA3ne : (A3 v0).Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (d - ρ) * U₃.card := by
        have h3' : (0 : ℝ) < U₃.card := by exact_mod_cast h3.card_pos
        exact mul_pos (by linarith only [hd0, hdρ]) h3'
      exact_mod_cast hpos.trans_le hA3)
    let C2 := (A1 v0).filter (fun v1 =>
      (((A2 v0).filter (G.Adj v1)).card : ℝ) < (d - ρ) * (A2 v0).card)
    let C3 := (A1 v0).filter (fun v1 =>
      (((A3 v0).filter (G.Adj v1)).card : ℝ) < (d - ρ) * (A3 v0).card)
    have hcov : A1 v0 ⊆ Good1 v0 ∪ C2 ∪ C3 := by
      intro v1 hv1
      by_cases h_2 : (d - ρ) * (A2 v0).card ≤ (((A2 v0).filter (G.Adj v1)).card : ℝ)
      · by_cases h_3 : (d - ρ) * (A3 v0).card ≤ (((A3 v0).filter (G.Adj v1)).card : ℝ)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv1, h_2, h_3⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hv1, lt_of_not_ge h_3⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv1, lt_of_not_ge h_2⟩))
    have hnat : (A1 v0).card ≤ (Good1 v0).card + C2.card + C3.card := by
      calc (A1 v0).card ≤ (Good1 v0 ∪ C2 ∪ C3).card := card_le_card hcov
        _ ≤ (Good1 v0 ∪ C2).card + C3.card := card_union_le _ _
        _ ≤ (Good1 v0).card + C2.card + C3.card := Nat.add_le_add_right (card_union_le _ _) _
    have hreal : ((A1 v0).card : ℝ) ≤ (Good1 v0).card + C2.card + C3.card := by
      exact_mod_cast hnat
    have hA2sz : (U₂.card : ℝ) * ρ ≤ ((A2 v0).card : ℝ) :=
      calc (U₂.card : ℝ) * ρ = ρ * U₂.card := by ring
        _ ≤ (d - ρ) * U₂.card := mul_le_mul_of_nonneg_right hρ_le_dρ (Nat.cast_nonneg _)
        _ ≤ _ := hA2
    have hA3sz : (U₃.card : ℝ) * ρ ≤ ((A3 v0).card : ℝ) :=
      calc (U₃.card : ℝ) * ρ = ρ * U₃.card := by ring
        _ ≤ (d - ρ) * U₃.card := mul_le_mul_of_nonneg_right hρ_le_dρ (Nat.cast_nonneg _)
        _ ≤ _ := hA3
    have hc2 : (C2.card : ℝ) ≤ ρ * U₁.card :=
      few_bad_vertices_sub G (filter_subset _ _) (filter_subset _ _) hA2ne hρ0 hA2sz hu12 hd12
    have hc3 : (C3.card : ℝ) ≤ ρ * U₁.card :=
      few_bad_vertices_sub G (filter_subset _ _) (filter_subset _ _) hA3ne hρ0 hA3sz hu13 hd13
    have hmul1 : (d / 2) * U₁.card ≤ (d - 3 * ρ) * U₁.card :=
      mul_le_mul_of_nonneg_right hd3ρ (Nat.cast_nonneg _)
    linarith only [hreal, hA1, hc2, hc3, hmul1]
  have hB23_card : ∀ v0 ∈ Good0, ∀ v1 ∈ Good1 v0,
      (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card ≤
        ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) := by
    intro v0 hv0 v1 hv1
    obtain ⟨_, _, hA2, hA3⟩ := mem_filter.1 hv0
    obtain ⟨_, hB2, hB3⟩ := mem_filter.1 hv1
    let B2 := (A2 v0).filter (G.Adj v1)
    let B3 := (A3 v0).filter (G.Adj v1)
    have hB2_low : (d - ρ) ^ 2 * U₂.card ≤ (B2.card : ℝ) := by
      calc (d - ρ) ^ 2 * U₂.card = (d - ρ) * ((d - ρ) * U₂.card) := by ring
        _ ≤ (d - ρ) * (A2 v0).card := mul_le_mul_of_nonneg_left hA2 (by linarith only [hd0, hdρ])
        _ ≤ (B2.card : ℝ) := hB2
    have hB3_low : (d - ρ) ^ 2 * U₃.card ≤ (B3.card : ℝ) := by
      calc (d - ρ) ^ 2 * U₃.card = (d - ρ) * ((d - ρ) * U₃.card) := by ring
        _ ≤ (d - ρ) * (A3 v0).card := mul_le_mul_of_nonneg_left hA3 (by linarith only [hd0, hdρ])
        _ ≤ (B3.card : ℝ) := hB3
    have hB2_sz : (U₂.card : ℝ) * ρ ≤ (B2.card : ℝ) := by
      calc (U₂.card : ℝ) * ρ = ρ * U₂.card := by ring
        _ ≤ (d - ρ) ^ 2 * U₂.card := mul_le_mul_of_nonneg_right hsqρ (Nat.cast_nonneg _)
        _ ≤ (B2.card : ℝ) := hB2_low
    have hB3_sz : (U₃.card : ℝ) * ρ ≤ (B3.card : ℝ) := by
      calc (U₃.card : ℝ) * ρ = ρ * U₃.card := by ring
        _ ≤ (d - ρ) ^ 2 * U₃.card := mul_le_mul_of_nonneg_right hsqρ (Nat.cast_nonneg _)
        _ ≤ (B3.card : ℝ) := hB3_low
    have hB2ne : B2.Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (U₂.card : ℝ) * ρ := by
        have : (0 : ℝ) < U₂.card := by exact_mod_cast h2.card_pos
        positivity
      exact_mod_cast hpos.trans_le hB2_sz)
    have hB3ne : B3.Nonempty := card_pos.1 (by
      have hpos : (0 : ℝ) < (U₃.card : ℝ) * ρ := by
        have : (0 : ℝ) < U₃.card := by exact_mod_cast h3.card_pos
        positivity
      exact_mod_cast hpos.trans_le hB3_sz)
    have hu := hu23 ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _)) hB2_sz hB3_sz
    have hdens : d / 2 ≤ (G.edgeDensity B2 B3 : ℝ) := by
      have hu' : |(G.edgeDensity B2 B3 : ℝ) - (G.edgeDensity U₂ U₃ : ℝ)| < ρ := hu
      linarith only [(abs_lt.1 hu').1, hd23, hdρ]
    have hsq_half : (d / 2) ^ 2 ≤ (d - ρ) ^ 2 := by nlinarith only [hd0, hdρ]
    have hB2_d : (d / 2) ^ 2 * U₂.card ≤ (B2.card : ℝ) :=
      calc (d / 2) ^ 2 * U₂.card ≤ (d - ρ) ^ 2 * U₂.card :=
            mul_le_mul_of_nonneg_right hsq_half (Nat.cast_nonneg _)
        _ ≤ (B2.card : ℝ) := hB2_low
    have hB3_d : (d / 2) ^ 2 * U₃.card ≤ (B3.card : ℝ) :=
      calc (d / 2) ^ 2 * U₃.card ≤ (d - ρ) ^ 2 * U₃.card :=
            mul_le_mul_of_nonneg_right hsq_half (Nat.cast_nonneg _)
        _ ≤ (B3.card : ℝ) := hB3_low
    rw [interedge_density G hB2ne hB3ne]
    have hmul : ((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ)) ≤
        (B2.card : ℝ) * B3.card :=
      mul_le_mul hB2_d hB3_d (by positivity) (by positivity)
    have hstep : (d / 2) * (((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ))) ≤
        (G.edgeDensity B2 B3 : ℝ) * ((B2.card : ℝ) * B3.card) :=
      mul_le_mul hdens hmul (by positivity) (by linarith only [hd0, hdens])
    calc (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card
        = (d / 2) * (((d / 2) ^ 2 * (U₂.card : ℝ)) * ((d / 2) ^ 2 * (U₃.card : ℝ))) := by ring
      _ ≤ _ := hstep
  let S : Finset (V × V × V × V) := Good0.biUnion (fun v0 =>
    (Good1 v0).biUnion (fun v1 =>
      (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).image
        (fun p => (v0, v1, p.1, p.2))))
  have hS_sub : S ⊆ (univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
      (isK4Tuple G) := by
    intro t ht
    obtain ⟨v0, _, ht1⟩ := mem_biUnion.1 ht
    obtain ⟨v1, hv1, ht2⟩ := mem_biUnion.1 ht1
    obtain ⟨⟨v2, v3⟩, hp, rfl⟩ := mem_image.1 ht2
    have hv1' := mem_filter.1 (mem_filter.1 hv1).1
    obtain ⟨hv2, hv3, h23⟩ := (G.mem_interedges_iff).1 hp
    have hv2' := mem_filter.1 hv2
    have hv2'' := mem_filter.1 hv2'.1
    have hv3' := mem_filter.1 hv3
    have hv3'' := mem_filter.1 hv3'.1
    refine mem_filter.2 ⟨by simp, ?_⟩
    exact ⟨hv1'.2, hv2''.2, hv3''.2, hv2'.2, hv3'.2, h23⟩
  have hS_card : S.card = ∑ v0 ∈ Good0, ∑ v1 ∈ Good1 v0,
      (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card := by
    rw [card_biUnion]
    · apply sum_congr rfl
      intro v0 _
      rw [card_biUnion]
      · apply sum_congr rfl
        intro v1 _
        apply card_image_of_injective
        intro p q hpq
        exact Prod.ext (congrArg (fun x => x.2.2.1) hpq) (congrArg (fun x => x.2.2.2) hpq)
      · intro a _ b _ hab
        refine Finset.disjoint_left.2 ?_
        intro t ha hb
        obtain ⟨_, _, rfl⟩ := mem_image.1 ha
        obtain ⟨_, _, hEq⟩ := mem_image.1 hb
        exact hab (congrArg (fun x => x.2.1) hEq).symm
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 ?_
      intro t ha hb
      obtain ⟨_, _, ha'⟩ := mem_biUnion.1 ha
      obtain ⟨_, _, rfl⟩ := mem_image.1 ha'
      obtain ⟨_, _, hb'⟩ := mem_biUnion.1 hb
      obtain ⟨_, _, hEq⟩ := mem_image.1 hb'
      exact hab (congrArg Prod.fst hEq).symm
  have hle : (S.card : ℝ) ≤
      (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
        (isK4Tuple G)).card : ℝ) := by
    exact_mod_cast card_le_card hS_sub
  have hS_low : (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card ≤ (S.card : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    have hinner : ∀ v0 ∈ Good0,
        ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) ≤
          ∑ v1 ∈ Good1 v0,
            ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) := by
      intro v0 hv0
      calc
        ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)
            ≤ ((Good1 v0).card : ℝ) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) :=
              mul_le_mul_of_nonneg_right (hGood1_card v0 hv0) (by positivity)
        _ = ∑ _v1 ∈ Good1 v0, (d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card := by simp
        _ ≤ ∑ v1 ∈ Good1 v0,
              ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) :=
              sum_le_sum (fun v1 hv1 => hB23_card v0 hv0 v1 hv1)
    have houter : ((1 / 2 : ℝ) * U₀.card) *
        (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) ≤
        ∑ v0 ∈ Good0, ((∑ v1 ∈ Good1 v0,
          (G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℕ) : ℝ) := by
      calc
        ((1 / 2 : ℝ) * U₀.card) *
            (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card))
            ≤ (Good0.card : ℝ) *
                (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) :=
              mul_le_mul_of_nonneg_right hGood0_card (by positivity)
        _ = ∑ _v0 ∈ Good0,
              ((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card) := by simp
        _ ≤ ∑ v0 ∈ Good0, ∑ v1 ∈ Good1 v0,
              ((G.interedges ((A2 v0).filter (G.Adj v1)) ((A3 v0).filter (G.Adj v1))).card : ℝ) :=
              sum_le_sum hinner
        _ = _ := by
          apply sum_congr rfl
          intro v0 _
          rw [Nat.cast_sum]
    calc (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card
        = ((1 / 2 : ℝ) * U₀.card) *
            (((d / 2) * U₁.card) * ((d ^ 5 / 32) * (U₂.card : ℝ) * U₃.card)) := by ring
      _ ≤ _ := houter
  exact hS_low.trans hle

private theorem k4_removal (γ : ℝ) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        ∀ (F : Finset (Finset V)),
          (∀ T ∈ F, G.IsNClique 4 T) →
          (∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → Disjoint T₁.offDiag T₂.offDiag) →
          γ * (Fintype.card V : ℝ) ^ 2 ≤ F.card →
          η * (Fintype.card V : ℝ) ^ 4 ≤
            (((univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (V × V × V × V)).filter
              (isK4Tuple G)).card : ℝ) := by
  let d : ℝ := min (γ / 10) 1
  have hd0 : 0 < d := lt_min (by positivity) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdγ : d ≤ γ / 10 := min_le_left _ _
  let ρ : ℝ := d ^ 2 / 16
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρd : ρ ≤ d / 16 := by dsimp [ρ]; nlinarith
  let l : ℕ := ⌈4 / d⌉₊
  have hl : 4 / d ≤ (l : ℝ) := Nat.le_ceil _
  let M : ℕ := SzemerediRegularity.bound ρ l
  let η : ℝ := d ^ 6 / (2048 * ((M : ℝ) + 1) ^ 4)
  refine ⟨η, by dsimp [η]; positivity, max l (max 1 (2 * M)), ?_⟩
  intro V _ _ G _ hN F hFcl hFdisj hFcard
  classical
  let n : ℕ := Fintype.card V
  have hln : l ≤ n := (le_max_left _ _).trans hN
  have h1n : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have h2Mn : 2 * M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hneV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have huniv_ne : (univ : Finset V).Nonempty := univ_nonempty
  obtain ⟨P, hequi, hPl, hPM, hunif⟩ := szemeredi_regularity G hρ0 hln
  let k : ℕ := P.parts.card
  have hlarge : 4 / d ≤ (k : ℝ) := hl.trans (by exact_mod_cast hPl)
  have hk0 : 0 < k := by
    have hpos : (0 : ℝ) < k := (div_pos (by norm_num : (0 : ℝ) < 4) hd0).trans_le hlarge
    exact_mod_cast hpos
  have hkM : k ≤ M := hPM
  let I := (P.nonUniforms G ρ).biUnion (fun (A, B) => A ×ˢ B)
  let J := P.parts.biUnion offDiag
  let L := (P.sparsePairs G d).biUnion (fun (A, B) => G.interedges A B)
  let Bad := I ∪ J ∪ L
  have hI : (I.card : ℝ) ≤ 4 * ρ * (n : ℝ) ^ 2 := by
    simpa [I, n] using (hequi.sum_nonUniforms_lt huniv_ne hρ0 hunif).le
  have hJ : (J.card : ℝ) ≤ d / 2 * (n : ℝ) ^ 2 := by
    simpa [J, n] using hequi.card_biUnion_offDiag_le hd0 hlarge
  have hL : (L.card : ℝ) ≤ 4 * d * (n : ℝ) ^ 2 := by
    simpa [L, n] using hequi.card_interedges_sparsePairs_le (G := G) hd0.le
  have hBad_card : (Bad.card : ℝ) < (F.card : ℝ) := by
    have hnat : Bad.card ≤ I.card + J.card + L.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hreal : (Bad.card : ℝ) ≤ I.card + J.card + L.card := by exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hcoeff : 4 * ρ + d / 2 + 4 * d < γ := by linarith
    have hlt : (4 * ρ + d / 2 + 4 * d) * (n : ℝ) ^ 2 < γ * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hcoeff hn_pos
    have hF' : γ * (n : ℝ) ^ 2 ≤ F.card := hFcard
    linarith
  have hexT : ∃ T ∈ F, Disjoint T.offDiag Bad := by
    by_contra hno
    push Not at hno
    have hex_bad : ∀ T ∈ F, ∃ e, e ∈ T.offDiag ∧ e ∈ Bad := fun T hT =>
      Finset.not_disjoint_iff.1 (hno T hT)
    let vdef : V := Classical.arbitrary V
    let pick : Finset V → V × V := fun T =>
      if h : ∃ e, e ∈ T.offDiag ∧ e ∈ Bad then Classical.choose h else (vdef, vdef)
    have hF_le_Bad : F.card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn pick
      · intro T hT
        have h := hex_bad T hT
        simp only [pick, dif_pos h]
        exact (Classical.choose_spec h).2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := hex_bad T₁ hT₁
        have h2 := hex_bad T₂ hT₂
        have hm1 : pick T₁ ∈ T₁.offDiag := by
          simp only [pick, dif_pos h1]
          exact (Classical.choose_spec h1).1
        have hm2 : pick T₂ ∈ T₂.offDiag := by
          simp only [pick, dif_pos h2]
          exact (Classical.choose_spec h2).1
        by_contra hne
        exact Finset.disjoint_left.1 (hFdisj T₁ hT₁ T₂ hT₂ hne) hm1 (heq ▸ hm2)
    have : (F.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast hF_le_Bad
    linarith
  obtain ⟨T, hTF, hTdisj⟩ := hexT
  have hTcl : G.IsNClique 4 T := hFcl T hTF
  have hT4 : T.card = 4 := hTcl.card_eq
  obtain ⟨v₀, hv₀⟩ := card_pos.1 (by omega : 0 < T.card)
  let T1 := T.erase v₀
  have hT1 : T1.card = 3 := by rw [card_erase_of_mem hv₀, hT4]
  obtain ⟨v₁, hv₁'⟩ := card_pos.1 (by omega : 0 < T1.card)
  have hv₁ : v₁ ∈ T := mem_of_mem_erase hv₁'
  have h01 : v₀ ≠ v₁ := (ne_of_mem_erase hv₁').symm
  let T2 := T1.erase v₁
  have hT2 : T2.card = 2 := by rw [card_erase_of_mem hv₁', hT1]
  obtain ⟨v₂, hv₂''⟩ := card_pos.1 (by omega : 0 < T2.card)
  have hv₂' : v₂ ∈ T1 := mem_of_mem_erase hv₂''
  have hv₂ : v₂ ∈ T := mem_of_mem_erase hv₂'
  have h12 : v₁ ≠ v₂ := (ne_of_mem_erase hv₂'').symm
  have h02 : v₀ ≠ v₂ := (ne_of_mem_erase hv₂').symm
  let T3 := T2.erase v₂
  have hT3 : T3.card = 1 := by rw [card_erase_of_mem hv₂'', hT2]
  obtain ⟨v₃, hv₃'''⟩ := card_pos.1 (by omega : 0 < T3.card)
  have hv₃'' : v₃ ∈ T2 := mem_of_mem_erase hv₃'''
  have hv₃' : v₃ ∈ T1 := mem_of_mem_erase hv₃''
  have hv₃ : v₃ ∈ T := mem_of_mem_erase hv₃'
  have h23 : v₂ ≠ v₃ := (ne_of_mem_erase hv₃''').symm
  have h13 : v₁ ≠ v₃ := (ne_of_mem_erase hv₃'').symm
  have h03 : v₀ ≠ v₃ := (ne_of_mem_erase hv₃').symm
  have find_part : ∀ v : V, ∃ U ∈ P.parts, v ∈ U := by
    intro v
    have hv : v ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; simp
    exact mem_biUnion.1 hv
  obtain ⟨U₀, hU₀, hv₀U⟩ := find_part v₀
  obtain ⟨U₁, hU₁, hv₁U⟩ := find_part v₁
  obtain ⟨U₂, hU₂, hv₂U⟩ := find_part v₂
  obtain ⟨U₃, hU₃, hv₃U⟩ := find_part v₃
  have good_pair : ∀ {x y : V} {Ux Uy : Finset V},
      x ∈ T → y ∈ T → x ≠ y → Ux ∈ P.parts → Uy ∈ P.parts → x ∈ Ux → y ∈ Uy →
      G.IsUniform ρ Ux Uy ∧ d ≤ (G.edgeDensity Ux Uy : ℝ) := by
    intro x y Ux Uy hxT hyT hxy hUx hUy hxU hyU
    have hadj : G.Adj x y := hTcl.1 hxT hyT hxy
    have hnotBad : (x, y) ∉ Bad :=
      Finset.disjoint_left.1 hTdisj (mem_offDiag.2 ⟨hxT, hyT, hxy⟩)
    have hnotI : (x, y) ∉ I := fun h => hnotBad (mem_union_left _ (mem_union_left _ h))
    have hnotJ : (x, y) ∉ J := fun h => hnotBad (mem_union_left _ (mem_union_right _ h))
    have hnotL : (x, y) ∉ L := fun h => hnotBad (mem_union_right _ h)
    have hUne : Ux ≠ Uy := by
      intro heq
      subst heq
      exact hnotJ (mem_biUnion.2 ⟨Ux, hUx, mem_offDiag.2 ⟨hxU, hyU, hxy⟩⟩)
    have hunif_xy : G.IsUniform ρ Ux Uy := by
      by_contra hnu
      exact hnotI (mem_biUnion.2 ⟨(Ux, Uy),
        (P.mk_mem_nonUniforms G).2 ⟨hUx, hUy, hUne, hnu⟩,
        mem_product.2 ⟨hxU, hyU⟩⟩)
    have hdens_xy : d ≤ (G.edgeDensity Ux Uy : ℝ) := by
      by_contra hlt
      exact hnotL (mem_biUnion.2 ⟨(Ux, Uy),
        (P.mk_mem_sparsePairs G Ux Uy d).2 ⟨hUx, hUy, hUne, lt_of_not_ge hlt⟩,
        (G.mem_interedges_iff).2 ⟨hxU, hyU, hadj⟩⟩)
    exact ⟨hunif_xy, hdens_xy⟩
  obtain ⟨hu01, hd01⟩ := good_pair hv₀ hv₁ h01 hU₀ hU₁ hv₀U hv₁U
  obtain ⟨hu02, hd02⟩ := good_pair hv₀ hv₂ h02 hU₀ hU₂ hv₀U hv₂U
  obtain ⟨hu03, hd03⟩ := good_pair hv₀ hv₃ h03 hU₀ hU₃ hv₀U hv₃U
  obtain ⟨hu12, hd12⟩ := good_pair hv₁ hv₂ h12 hU₁ hU₂ hv₁U hv₂U
  obtain ⟨hu13, hd13⟩ := good_pair hv₁ hv₃ h13 hU₁ hU₃ hv₁U hv₃U
  obtain ⟨hu23, hd23⟩ := good_pair hv₂ hv₃ h23 hU₂ hU₃ hv₂U hv₃U
  have hpart_lb : ∀ U ∈ P.parts, (n : ℝ) / (2 * ((M : ℝ) + 1)) ≤ (U.card : ℝ) := by
    intro U hU
    have hdiv : n ≤ 2 * k * (n / k) := by
      have hrem := Nat.mod_lt n hk0
      have hf := Nat.mod_add_div n k
      have hkn : k ≤ n := by omega
      have hnk : k ≤ k * (n / k) := by
        simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk0).2 hkn)
      rw [Nat.mul_assoc, two_mul]
      omega
    have ha : n / k ≤ U.card := by
      simpa [n, k] using hequi.average_le_card_part hU
    have hle1 : n ≤ 2 * k * U.card := hdiv.trans (Nat.mul_le_mul_left _ ha)
    have hle2 : (n : ℝ) ≤ 2 * ((M : ℝ) + 1) * (U.card : ℝ) := by
      have h1' : (n : ℝ) ≤ 2 * (k : ℝ) * (U.card : ℝ) := by exact_mod_cast hle1
      have hkM' : (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (hkM.trans (Nat.le_succ M))
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))).2 (by linarith)
  have hcnt := k4_counting G
    (P.nonempty_of_mem_parts hU₀) (P.nonempty_of_mem_parts hU₁)
    (P.nonempty_of_mem_parts hU₂) (P.nonempty_of_mem_parts hU₃)
    hd0 hd1 hu01 hu02 hu03 hu12 hu13 hu23 hd01 hd02 hd03 hd12 hd13 hd23
  have hb0 := hpart_lb U₀ hU₀
  have hb1 := hpart_lb U₁ hU₁
  have hb2 := hpart_lb U₂ hU₂
  have hb3 := hpart_lb U₃ hU₃
  have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hprod : ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 ≤
      (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card := by
    have h01' : ((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ≤
        (U₀.card : ℝ) * U₁.card := mul_le_mul hb0 hb1 (by positivity) (by positivity)
    have h23' : ((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ≤
        (U₂.card : ℝ) * U₃.card := mul_le_mul hb2 hb3 (by positivity) (by positivity)
    have h0123 := mul_le_mul h01' h23' (by positivity) (by positivity)
    linarith [show ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 =
      (((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1)))) *
      (((n : ℝ) / (2 * ((M : ℝ) + 1))) * ((n : ℝ) / (2 * ((M : ℝ) + 1)))) by ring,
      show ((U₀.card : ℝ) * U₁.card) * ((U₂.card : ℝ) * U₃.card) =
        (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card by ring]
  have hmul : η * (n : ℝ) ^ 4 ≤
      (d ^ 6 / 128) * (U₀.card : ℝ) * U₁.card * U₂.card * U₃.card := by
    have hstep : (d ^ 6 / 128) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 ≤
        (d ^ 6 / 128) * ((U₀.card : ℝ) * U₁.card * U₂.card * U₃.card) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have heq : η * (n : ℝ) ^ 4 = (d ^ 6 / 128) * ((n : ℝ) / (2 * ((M : ℝ) + 1))) ^ 4 := by
      dsimp only [η]
      field_simp
      ring
    linarith [heq, hstep]
  exact hmul.trans hcnt

end OMA.R3H2R6H2R2H1Local

open EuclideanGeometry Finset SimpleGraph
open scoped Classical
open OMA.R3H2R6H2R2H1Local

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1.H1 := by
  classical
  intro s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨η, hη, N₀, hk4⟩ := k4_removal (1 / (s : ℝ)) (by positivity)
  let d : ℕ := max 1 ⌈256 / η⌉₊
  refine ⟨d, N₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro T hN0 _hcap R hdense Q
  have hRfin : R.Finite := by
    apply ((T ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])).finite_toSet.subset
    intro L hL
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hL.1
    exact Finset.mem_coe.2 (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)
  let A : Finset (AffineSubspace ℝ ℝ²) := hRfin.toFinset
  have hA_coe : (↑A : Set (AffineSubspace ℝ ℝ²)) = R := hRfin.coe_toFinset
  have hA_mem : ∀ {L}, L ∈ A ↔ L ∈ R := fun {L} => by rw [← Finset.mem_coe, hA_coe]
  have hA_card_eq : A.card = R.ncard := (Set.ncard_eq_toFinset_card R hRfin).symm
  have hAcard : (1 / (s : ℝ)) * (T.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hnat : T.card ^ 2 ≤ s * A.card := hA_card_eq.symm ▸ hdense
    have hreal : (T.card : ℝ) ^ 2 ≤ (s : ℝ) * (A.card : ℝ) := by exact_mod_cast hnat
    rw [one_div, inv_mul_le_iff₀ hs_pos]
    exact hreal
  have hcard4 : ∀ L ∈ A, (T.filter (fun z => z ∈ L)).card = 4 := by
    intro L hL
    have eq : (↑(T.filter (fun x => x ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact (hA_mem.1 hL).2
  have hline_eq : ∀ {x y : ℝ²} {L : AffineSubspace ℝ ℝ²},
      x ≠ y → L ∈ A → x ∈ L → y ∈ L → line[ℝ, x, y] = L := by
    intro x y L hxy hL hxL hyL
    obtain ⟨a, _, b, _, _, rfl⟩ := (hA_mem.1 hL).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
  have huniq : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
      x ∈ L → y ∈ L → x ∈ M → y ∈ M → L = M := by
    intro x _ y _ hxy L hL M hM hxL hyL hxM hyM
    exact (hline_eq hxy hL hxL hyL).symm.trans (hline_eq hxy hM hxM hyM)
  let Gr : SimpleGraph ↥T :=
    { Adj := fun x y => x ≠ y ∧ ∃ L ∈ A, x.1 ∈ L ∧ y.1 ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hx, hy⟩ => ⟨hne.symm, L, hL, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let block (L : AffineSubspace ℝ ℝ²) : Finset ↥T := univ.filter (fun x : ↥T => x.1 ∈ L)
  have hblock_card : ∀ L ∈ A, (block L).card = 4 := by
    intro L hL
    have himg : (block L).image Subtype.val = T.filter (fun z => z ∈ L) := by
      ext z
      simp [block, and_comm]
    rw [← card_image_of_injective (block L) Subtype.val_injective, himg]
    exact hcard4 L hL
  have hblock_disj : ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      Disjoint (block L₁).offDiag (block L₂).offDiag := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.2 ?_
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨hx1, hy1, hxy⟩ := mem_offDiag.1 h1
    obtain ⟨hx2, hy2, _⟩ := mem_offDiag.1 h2
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact hne (huniq x.1 x.2 y.1 y.2 hxy' L₁ hL₁ L₂ hL₂
      (mem_filter.1 hx1).2 (mem_filter.1 hy1).2
      (mem_filter.1 hx2).2 (mem_filter.1 hy2).2)
  have hblock_inj : Set.InjOn block (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    by_contra hne
    have hcard := hblock_card L₁ hL₁
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (block L₁).card)
    have hcard' : ((block L₁).erase x).card = 3 := by rw [card_erase_of_mem hx, hcard]
    obtain ⟨y, hy'⟩ := card_pos.1 (by omega : 0 < ((block L₁).erase x).card)
    have hxy : x ≠ y := (ne_of_mem_erase hy').symm
    have hmem : (x, y) ∈ (block L₁).offDiag := mem_offDiag.2 ⟨hx, mem_of_mem_erase hy', hxy⟩
    exact Finset.disjoint_left.1 (hblock_disj L₁ hL₁ L₂ hL₂ hne) hmem (heq ▸ hmem)
  let Fcl : Finset (Finset ↥T) := A.image block
  have hFcl : ∀ C ∈ Fcl, Gr.IsNClique 4 C := by
    intro C hC
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hC
    refine ⟨?_, hblock_card L hL⟩
    intro x hx y hy hxy
    exact ⟨hxy, L, hL, (mem_filter.1 hx).2, (mem_filter.1 hy).2⟩
  have hFdisj : ∀ C₁ ∈ Fcl, ∀ C₂ ∈ Fcl, C₁ ≠ C₂ → Disjoint C₁.offDiag C₂.offDiag := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨L₁, hL₁, rfl⟩ := mem_image.1 hC₁
    obtain ⟨L₂, hL₂, rfl⟩ := mem_image.1 hC₂
    exact hblock_disj L₁ hL₁ L₂ hL₂ (fun h => hne (h ▸ rfl))
  have hFcard : (1 / (s : ℝ)) * (Fintype.card ↥T : ℝ) ^ 2 ≤ Fcl.card := by
    rw [Fintype.card_coe, card_image_of_injOn hblock_inj]
    exact hAcard
  have hk4_all := hk4 ↥T Gr (by rwa [Fintype.card_coe]) Fcl hFcl hFdisj hFcard
  rw [Fintype.card_coe] at hk4_all
  let K4 := (univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (↥T × ↥T × ↥T × ↥T)).filter (isK4Tuple Gr)
  let tuples := fun C : Finset ℝ² => C ×ˢ C ×ˢ C ×ˢ C
  have memQ (C : Finset ℝ²) : C ∈ Q ↔ (C ⊆ T ∧ C.card = 4) ∧
      ∀ p ∈ C, ∀ q ∈ C, p ≠ q → line[ℝ, p, q] ∈ R := by
    simp only [Q, mem_filter, mem_powersetCard]
  have hcount : K4.card ≤ (Q.biUnion tuples).card := by
    apply Finset.card_le_card_of_injOn
      (fun t => (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val))
    · rintro ⟨a, b, c, e⟩ ht
      obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := (mem_filter.mp ht).2
      have adj {x y : ↥T} (h : Gr.Adj x y) : line[ℝ, x.val, y.val] ∈ R := by
        obtain ⟨hne, L, hL, hx, hy⟩ := h
        rw [hline_eq (fun h => hne (Subtype.ext h)) hL hx hy]
        exact hA_mem.mp hL
      have ne {x y : ↥T} (h : Gr.Adj x y) : x.val ≠ y.val := fun he => h.1 (Subtype.ext he)
      let C : Finset ℝ² := {a.val, b.val, c.val, e.val}
      refine mem_biUnion.mpr ⟨C, (memQ C).mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro z hz
        simp only [C, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact a.property
        · exact b.property
        · exact c.property
        · exact e.property
      · simp [C, ne hab, ne hac, ne hae, ne hbc, ne hbe, ne hce]
      · intro p hp q hq hpq
        simp only [C, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
          first | exact (hpq rfl).elim
                | exact adj hab | exact adj hac | exact adj hae
                | exact adj hbc | exact adj hbe | exact adj hce
                | exact adj (SimpleGraph.Adj.symm hab) | exact adj (SimpleGraph.Adj.symm hac) | exact adj (SimpleGraph.Adj.symm hae)
                | exact adj (SimpleGraph.Adj.symm hbc) | exact adj (SimpleGraph.Adj.symm hbe) | exact adj (SimpleGraph.Adj.symm hce)
      · simp [tuples, C]
    · intro x _ y _ h
      exact Prod.ext (Subtype.ext (congrArg (fun p => p.1) h))
        (Prod.ext (Subtype.ext (congrArg (fun p => p.2.1) h))
          (Prod.ext (Subtype.ext (congrArg (fun p => p.2.2.1) h))
            (Subtype.ext (congrArg (fun p => p.2.2.2) h))))
  have hbound : K4.card ≤ 256 * Q.card := calc
    _ ≤ (Q.biUnion tuples).card := hcount
    _ ≤ ∑ C ∈ Q, (tuples C).card := card_biUnion_le
    _ = ∑ _C ∈ Q, 256 := by
      apply sum_congr rfl
      intro C hC
      have hc : C.card = 4 := ((memQ C).mp hC).1.2
      simp [tuples, card_product, hc]
    _ = 256 * Q.card := by simp [Nat.mul_comm]
  have hreal : η * (T.card : ℝ) ^ 4 ≤ 256 * (Q.card : ℝ) :=
    hk4_all.trans (by exact_mod_cast hbound)
  have hd : 256 / η ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈256 / η⌉₊)
  have : (T.card : ℝ) ^ 4 ≤ (d : ℝ) * (Q.card : ℝ) := calc
    _ ≤ (256 / η) * (Q.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη, mul_comm]
      exact hreal
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  exact_mod_cast this
