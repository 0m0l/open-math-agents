import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic

-- Source: open-math-agents/proofs/Erdos101.erdos_101.R7.H2.R3.H2.R2.H1.lean
open SimpleGraph Finset Finpartition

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H2 := by
  classical
  intro ρ hρ
  obtain ⟨η, hη, N₀, hk4⟩ := k4_removal (ρ / 16) (by positivity)
  refine ⟨η, hη, N₀, ?_⟩
  intro α V P hNV hPcard hpV huniq
  let U := ↥V × Fin 4
  let G : SimpleGraph U :=
    { Adj := fun x y => x.2 ≠ y.2 ∧ ∃ p ∈ P, p x.2 = x.1.1 ∧ p y.2 = y.1.1
      symm := ⟨fun _ _ ⟨hne, p, hp, hx, hy⟩ => ⟨hne.symm, p, hp, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let block (q : ↥P) : Finset U :=
    (univ : Finset (Fin 4)).image (fun i => (⟨q.1 i, hpV q.1 q.2 i⟩, i))
  have hblock_card : ∀ q : ↥P, (block q).card = 4 := by
    intro q
    rw [card_image_of_injective _ (fun i j h => congrArg Prod.snd h), card_univ, Fintype.card_fin]
  have hblock_inj : Function.Injective block := by
    intro q₁ q₂ heq
    apply Subtype.ext
    funext i
    have hmem : (⟨q₁.1 i, hpV q₁.1 q₁.2 i⟩, i) ∈ block q₂ := by
      rw [← heq]
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := mem_image.1 hmem
    have hji : j = i := congrArg Prod.snd hj
    subst hji
    exact (congrArg (fun x : U => x.1.1) hj).symm
  let B : Finset (Finset U) := P.attach.image block
  have hB_cl : ∀ T ∈ B, G.IsNClique 4 T := by
    intro T hT
    obtain ⟨q, _, rfl⟩ := mem_image.1 hT
    refine ⟨?_, hblock_card q⟩
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    have hij : i ≠ j := fun h => hxy (by subst h; rfl)
    exact ⟨hij, q.1, q.2, rfl, rfl⟩
  have hB_disj : ∀ T₁ ∈ B, ∀ T₂ ∈ B, T₁ ≠ T₂ → Disjoint T₁.offDiag T₂.offDiag := by
    intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨q₁, _, rfl⟩ := mem_image.1 hT₁
    obtain ⟨q₂, _, rfl⟩ := mem_image.1 hT₂
    refine Finset.disjoint_left.2 ?_
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨hx1, hy1, hxy⟩ := mem_offDiag.1 h1
    obtain ⟨hx2, hy2, _⟩ := mem_offDiag.1 h2
    obtain ⟨ix, _, hix⟩ := mem_image.1 hx1
    obtain ⟨iy, _, hiy⟩ := mem_image.1 hy1
    obtain ⟨jx, _, hjx⟩ := mem_image.1 hx2
    obtain ⟨jy, _, hjy⟩ := mem_image.1 hy2
    have hix' : ix = x.2 := congrArg Prod.snd hix
    have hiy' : iy = y.2 := congrArg Prod.snd hiy
    have hjx' : jx = x.2 := congrArg Prod.snd hjx
    have hjy' : jy = y.2 := congrArg Prod.snd hjy
    subst hix' hiy' hjx' hjy'
    have hpx1 : q₁.1 x.2 = x.1.1 := congrArg (fun z : U => z.1.1) hix
    have hpy1 : q₁.1 y.2 = y.1.1 := congrArg (fun z : U => z.1.1) hiy
    have hpx2 : q₂.1 x.2 = x.1.1 := congrArg (fun z : U => z.1.1) hjx
    have hpy2 : q₂.1 y.2 = y.1.1 := congrArg (fun z : U => z.1.1) hjy
    have hx2y2 : x.2 ≠ y.2 := by
      intro heq
      apply hxy
      apply Prod.ext
      · apply Subtype.ext
        calc x.1.1 = q₁.1 x.2 := hpx1.symm
          _ = q₁.1 y.2 := congrArg q₁.1 heq
          _ = y.1.1 := hpy1
      · exact heq
    have hqeq : q₁.1 = q₂.1 := by
      rcases lt_or_gt_of_ne hx2y2 with hlt | hgt
      · exact huniq q₁.1 q₁.2 q₂.1 q₂.2 x.2 y.2 hlt (hpx1.trans hpx2.symm) (hpy1.trans hpy2.symm)
      · exact huniq q₁.1 q₁.2 q₂.1 q₂.2 y.2 x.2 hgt (hpy1.trans hpy2.symm) (hpx1.trans hpx2.symm)
    exact hne (congrArg block (Subtype.ext hqeq))
  have hcardU : Fintype.card U = 4 * V.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  have hNU : N₀ ≤ Fintype.card U := by
    rw [hcardU]
    omega
  have hB_card : B.card = P.card := by
    rw [card_image_of_injective _ hblock_inj, card_attach]
  have hB_dens : (ρ / 16) * (Fintype.card U : ℝ) ^ 2 ≤ B.card := by
    rw [hcardU, hB_card]
    push_cast
    linarith
  have hk4_res := hk4 U G hNU B hB_cl hB_disj hB_dens
  let K4 := (univ ×ˢ univ ×ˢ univ ×ˢ univ : Finset (U × U × U × U)).filter (isK4Tuple G)
  let getCoord (t : U × U × U × U) (i : Fin 4) : U :=
    if t.1.2 = i then t.1
    else if t.2.1.2 = i then t.2.1
    else if t.2.2.1.2 = i then t.2.2.1
    else t.2.2.2
  let π (t : U × U × U × U) : Fin 4 → α := fun i => (getCoord t i).1.1
  let F : Finset (Fin 4 → α) := K4.image π
  have ht_coords : ∀ t ∈ K4,
      t.1.2 ≠ t.2.1.2 ∧ t.1.2 ≠ t.2.2.1.2 ∧ t.1.2 ≠ t.2.2.2.2 ∧
      t.2.1.2 ≠ t.2.2.1.2 ∧ t.2.1.2 ≠ t.2.2.2.2 ∧ t.2.2.1.2 ≠ t.2.2.2.2 := by
    intro t ht
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := (mem_filter.1 ht).2
    exact ⟨h12.1, h13.1, h14.1, h23.1, h24.1, h34.1⟩
  have ht_surj : ∀ t ∈ K4, ∀ i : Fin 4,
      t.1.2 = i ∨ t.2.1.2 = i ∨ t.2.2.1.2 = i ∨ t.2.2.2.2 = i := by
    intro t ht i
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ht_coords t ht
    let S : Finset (Fin 4) := {t.1.2, t.2.1.2, t.2.2.1.2, t.2.2.2.2}
    have hS4 : S.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h34]
      · simp [h23, h24]
      · simp [h12, h13, h14]
    have hSuniv : S = univ := Finset.eq_univ_of_card S (by rw [hS4, Fintype.card_fin])
    have hi : i ∈ S := hSuniv ▸ mem_univ i
    simpa [S, eq_comm] using hi
  have hget_mem : ∀ t ∈ K4, ∀ i : Fin 4,
      (getCoord t i).2 = i ∧
      (getCoord t i = t.1 ∨ getCoord t i = t.2.1 ∨
       getCoord t i = t.2.2.1 ∨ getCoord t i = t.2.2.2) := by
    intro t ht i
    dsimp [getCoord]
    by_cases h1 : t.1.2 = i
    · simp [h1]
    · by_cases h2 : t.2.1.2 = i
      · simp [h1, h2]
      · by_cases h3 : t.2.2.1.2 = i
        · simp [h1, h2, h3]
        · have h4 : t.2.2.2.2 = i := by
            rcases ht_surj t ht i with h | h | h | h
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact h
          simp [h1, h2, h3, h4]
  have hget_adj : ∀ t ∈ K4, ∀ i j : Fin 4, i ≠ j → G.Adj (getCoord t i) (getCoord t j) := by
    intro t ht i j hij
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := (mem_filter.1 ht).2
    obtain ⟨hi2, hi_mem⟩ := hget_mem t ht i
    obtain ⟨hj2, hj_mem⟩ := hget_mem t ht j
    rcases hi_mem with hi | hi | hi | hi <;> rcases hj_mem with hj | hj | hj | hj
    · exact (hij (hi2.symm.trans (congrArg Prod.snd (hi.trans hj.symm) |>.trans hj2))).elim
    · rw [hi, hj]; exact h12
    · rw [hi, hj]; exact h13
    · rw [hi, hj]; exact h14
    · rw [hi, hj]; exact h12.symm
    · exact (hij (hi2.symm.trans (congrArg Prod.snd (hi.trans hj.symm) |>.trans hj2))).elim
    · rw [hi, hj]; exact h23
    · rw [hi, hj]; exact h24
    · rw [hi, hj]; exact h13.symm
    · rw [hi, hj]; exact h23.symm
    · exact (hij (hi2.symm.trans (congrArg Prod.snd (hi.trans hj.symm) |>.trans hj2))).elim
    · rw [hi, hj]; exact h34
    · rw [hi, hj]; exact h14.symm
    · rw [hi, hj]; exact h24.symm
    · rw [hi, hj]; exact h34.symm
    · exact (hij (hi2.symm.trans (congrArg Prod.snd (hi.trans hj.symm) |>.trans hj2))).elim
  refine ⟨F, ?_, ?_⟩
  · have hK4_le : K4.card ≤ (F ×ˢ (univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4))).card := by
      apply Finset.card_le_card_of_injOn (fun t => (π t, (t.1.2, t.2.1.2, t.2.2.1.2, t.2.2.2.2)))
      · intro t ht
        exact mem_product.2 ⟨mem_image.2 ⟨t, ht, rfl⟩, mem_univ _⟩
      · intro t ht s hs heq
        have hπ : π t = π s := congrArg Prod.fst heq
        have hc : (t.1.2, t.2.1.2, t.2.2.1.2, t.2.2.2.2) =
            (s.1.2, s.2.1.2, s.2.2.1.2, s.2.2.2.2) := congrArg Prod.snd heq
        have hc1 : t.1.2 = s.1.2 := congrArg Prod.fst hc
        have hc2 : t.2.1.2 = s.2.1.2 := congrArg (fun x => x.2.1) hc
        have hc3 : t.2.2.1.2 = s.2.2.1.2 := congrArg (fun x => x.2.2.1) hc
        have hc4 : t.2.2.2.2 = s.2.2.2.2 := congrArg (fun x => x.2.2.2) hc
        obtain ⟨ht12, ht13, ht14, ht23, ht24, ht34⟩ := ht_coords t ht
        obtain ⟨hs12, hs13, hs14, hs23, hs24, hs34⟩ := ht_coords s hs
        have h1 : t.1 = s.1 := by
          apply Prod.ext _ hc1
          apply Subtype.ext
          have hv := congrFun hπ t.1.2
          have hvt : π t t.1.2 = t.1.1.1 := by dsimp [π, getCoord]; simp
          have hvs : π s t.1.2 = s.1.1.1 := by dsimp [π, getCoord]; simp [hc1]
          exact hvt.symm.trans (hv.trans hvs)
        have h2 : t.2.1 = s.2.1 := by
          apply Prod.ext _ hc2
          apply Subtype.ext
          have hv := congrFun hπ t.2.1.2
          have hvt : π t t.2.1.2 = t.2.1.1.1 := by dsimp [π, getCoord]; simp [ht12]
          have hvs : π s t.2.1.2 = s.2.1.1.1 := by dsimp [π, getCoord]; simp [hc2, hs12]
          exact hvt.symm.trans (hv.trans hvs)
        have h3 : t.2.2.1 = s.2.2.1 := by
          apply Prod.ext _ hc3
          apply Subtype.ext
          have hv := congrFun hπ t.2.2.1.2
          have hvt : π t t.2.2.1.2 = t.2.2.1.1.1 := by dsimp [π, getCoord]; simp [ht13, ht23]
          have hvs : π s t.2.2.1.2 = s.2.2.1.1.1 := by dsimp [π, getCoord]; simp [hc3, hs13, hs23]
          exact hvt.symm.trans (hv.trans hvs)
        have h4 : t.2.2.2 = s.2.2.2 := by
          apply Prod.ext _ hc4
          apply Subtype.ext
          have hv := congrFun hπ t.2.2.2.2
          have hvt : π t t.2.2.2.2 = t.2.2.2.1.1 := by dsimp [π, getCoord]; simp [ht14, ht24, ht34]
          have hvs : π s t.2.2.2.2 = s.2.2.2.1.1 := by
            dsimp [π, getCoord]; simp [hc4, hs14, hs24, hs34]
          exact hvt.symm.trans (hv.trans hvs)
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have hK4_real : (K4.card : ℝ) ≤ (F.card : ℝ) * 256 := by
      have hcard_prod : (F ×ˢ (univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4))).card =
          F.card * 256 := by
        simp [card_product, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hK4_le.trans_eq hcard_prod
    have hU_pow : (Fintype.card U : ℝ) ^ 4 = 256 * (V.card : ℝ) ^ 4 := by
      rw [hcardU]
      push_cast
      ring
    rw [hU_pow] at hk4_res
    linarith
  · intro f hf i j hij
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
    have hadj := hget_adj t ht i j hij.ne
    obtain ⟨_, p, hpP, hpi, hpj⟩ := hadj
    obtain ⟨hi2, _⟩ := hget_mem t ht i
    obtain ⟨hj2, _⟩ := hget_mem t ht j
    rw [hi2] at hpi
    rw [hj2] at hpj
    exact ⟨p, hpP, hpi.symm, hpj.symm⟩
