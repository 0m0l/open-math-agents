import OMAReductions.R_Erdos588_erdos_588_R3_H2_R1

/-!
# Proof of Erdos588.erdos_588.R3.H2.R1.H1

Every `k`-point line `L ∈ linesWithPointsFor k (T : Set ℝ²)` has `k ≥ 4` points in `T`.
If at least `3` of them lie outside `U`, then `L = line[ℝ, a, b]` for distinct `a, b ∈ G`;
otherwise at least `2` of them lie in `U`, giving distinct `a, b ∈ U` with `line[ℝ, a, b] = L`.
Thus every `k`-point line belongs to the union of the `2`-point joins of `G` and of `U`,
whose cardinalities are bounded by `G.card.choose 2` and `U.card.choose 2`.
-/

open EuclideanGeometry OMA.R_Erdos588_erdos_588_R3_H2_R1
open scoped Classical

private lemma line_eq_of_mem_mem {p q a b : ℝ²} (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] :=
    affineSpan_le.mpr (Set.pair_subset ha hb)
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha with ⟨t1, rfl⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb with ⟨t2, rfl⟩
  have ht : t2 - t1 ≠ 0 := by
    intro h0
    have heq : t1 = t2 := by linarith
    exact hab (by rw [heq])
  apply le_antisymm hle
  refine affineSpan_le.mpr (Set.pair_subset ?_ ?_)
  · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-t1 / (t2 - t1), ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    have h1 : (1 - -t1 / (t2 - t1)) * (1 - t1) + (-t1 / (t2 - t1)) * (1 - t2) = 1 := by
      field_simp [ht]; ring
    have h2 : (1 - -t1 / (t2 - t1)) * t1 + (-t1 / (t2 - t1)) * t2 = 0 := by
      field_simp [ht]; ring
    calc (1 - -t1 / (t2 - t1)) • ((1 - t1) • p + t1 • q) +
          (-t1 / (t2 - t1)) • ((1 - t2) • p + t2 • q)
        = ((1 - -t1 / (t2 - t1)) * (1 - t1) + (-t1 / (t2 - t1)) * (1 - t2)) • p +
          ((1 - -t1 / (t2 - t1)) * t1 + (-t1 / (t2 - t1)) * t2) • q := by module
      _ = (1 : ℝ) • p + (0 : ℝ) • q := by rw [h1, h2]
      _ = p := by simp
  · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(1 - t1) / (t2 - t1), ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    have h1 : (1 - (1 - t1) / (t2 - t1)) * (1 - t1) + ((1 - t1) / (t2 - t1)) * (1 - t2) = 0 := by
      field_simp [ht]; ring
    have h2 : (1 - (1 - t1) / (t2 - t1)) * t1 + ((1 - t1) / (t2 - t1)) * t2 = 1 := by
      field_simp [ht]; ring
    calc (1 - (1 - t1) / (t2 - t1)) • ((1 - t1) • p + t1 • q) +
          ((1 - t1) / (t2 - t1)) • ((1 - t2) • p + t2 • q)
        = ((1 - (1 - t1) / (t2 - t1)) * (1 - t1) + ((1 - t1) / (t2 - t1)) * (1 - t2)) • p +
          ((1 - (1 - t1) / (t2 - t1)) * t1 + ((1 - t1) / (t2 - t1)) * t2) • q := by module
      _ = (0 : ℝ) • p + (1 : ℝ) • q := by rw [h1, h2]
      _ = q := by simp

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R3_H2_R1.H1 := by
  intro k hk T G U hclean
  let JG : Finset (AffineSubspace ℝ ℝ²) :=
    (G.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  let JU : Finset (AffineSubspace ℝ ℝ²) :=
    (U.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
  have hsub : linesWithPointsFor k (T : Set ℝ²) ⊆ ((JG ∪ JU : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    apply Finset.mem_coe.mpr
    by_cases h3 : 3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card
    · obtain ⟨a, ha, b, hb, hne, hab⟩ := hclean L hL h3
      exact Finset.mem_union_left JU (join_mem ha hb hne hab)
    · have hcardL : (T.filter fun p => p ∈ L).card = k := four_card hL
      have hsplit : ((T.filter fun p => p ∈ L).filter (fun p => p ∈ U)).card +
          ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card =
          (T.filter fun p => p ∈ L).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        · exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hU2 : 2 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∈ U)).card := by omega
      obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T.filter fun p => p ∈ L).filter (fun p => p ∈ U)).card)
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have haL : a ∈ L := (Finset.mem_filter.mp ha'.1).2
      have hbL : b ∈ L := (Finset.mem_filter.mp hb'.1).2
      obtain ⟨p, _, q, _, _, rfl⟩ := hL.1
      have hline : line[ℝ, a, b] = line[ℝ, p, q] := line_eq_of_mem_mem hne haL hbL
      exact Finset.mem_union_right JG (join_mem ha'.2 hb'.2 hne hline)
  calc (linesWithPointsFor k (T : Set ℝ²)).ncard
      ≤ ((JG ∪ JU : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (JG ∪ JU).finite_toSet
    _ = (JG ∪ JU).card := Set.ncard_coe_finset _
    _ ≤ JG.card + JU.card := Finset.card_union_le JG JU
    _ ≤ G.card.choose 2 + U.card.choose 2 := Nat.add_le_add (joins_card G) (joins_card U)
