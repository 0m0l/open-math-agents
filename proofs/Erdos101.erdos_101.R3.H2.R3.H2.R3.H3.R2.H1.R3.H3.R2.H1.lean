import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2

/-! Each line determined by two anchors contains at most two non-anchor points.
The four anchors at each member of a maximal disjoint family consequently cover
at most eight times the number of anchors per member. -/

open EuclideanGeometry Finset
open scoped Classical

private theorem outside_pair_bound (T B A : Finset ℝ²)
    (hcol : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T) (hAT : A ⊆ T \ B)
    {b d : ℝ²} (hb : b ∈ B) (hd : d ∈ B) (hbd : b ≠ d) :
    (A.filter (fun p => p ∈ line[ℝ, b, d])).card ≤ 2 := by
  classical
  let P := A.filter (fun p => p ∈ line[ℝ, b, d])
  have outside : ∀ {p}, p ∈ P → p ∉ B :=
    fun hp => (Finset.mem_sdiff.mp (hAT (Finset.mem_filter.mp hp).1)).2
  have hdP : d ∉ P := fun h => outside h hd
  have hbP : b ∉ insert d P := by simp [hbd, show b ∉ P from fun h => outside h hb]
  change P.card ≤ 2
  by_contra! hh
  have hbig : 5 ≤ (insert b (insert d P)).card := by
    rw [Finset.card_insert_of_notMem hbP, Finset.card_insert_of_notMem hdP]
    omega
  obtain ⟨F, hF, h5⟩ := Finset.exists_subset_card_eq hbig
  have hFT : (F : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro p hp
    rcases Finset.mem_insert.mp (hF hp) with rfl | hp'
    · exact hBT hb
    rcases Finset.mem_insert.mp hp' with rfl | hp''
    · exact hBT hd
    exact (Finset.mem_sdiff.mp (hAT (Finset.mem_filter.mp hp'').1)).1
  apply hcol F hFT F.finite_toSet (by simpa using h5)
  have hL : Collinear ℝ (line[ℝ, b, d] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ b d)]
    refine ⟨d -ᵥ b, fun z hz => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  apply hL.subset
  intro p hp
  rcases Finset.mem_insert.mp (hF hp) with rfl | hp'
  · exact left_mem_affineSpan_pair ℝ _ _
  rcases Finset.mem_insert.mp hp' with rfl | hp''
  · exact right_mem_affineSpan_pair ℝ _ _
  exact (Finset.mem_filter.mp hp'').2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 := by
  classical
  intro T B A W hcol hBT hAT hW
  let hits (b : ℝ²) := A.filter fun p => b ∈ W p
  have hit_bound (b : ℝ²) (hb : b ∈ B) : (hits b).card ≤ 2 * B.card := by
    let row (d : ℝ²) : Finset ℝ² := if d = b then ∅ else A.filter fun p => p ∈ line[ℝ, b, d]
    have cover : hits b ⊆ B.biUnion row := by
      intro p hp
      obtain ⟨hpA, hbp⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, d, hd, hdb, hpl⟩ := (hW p hpA).2 b hbp
      exact Finset.mem_biUnion.mpr ⟨d, hd, by simpa [row, hdb] using Finset.mem_filter.mpr ⟨hpA, hpl⟩⟩
    have small (d : ℝ²) (hd : d ∈ B) : (row d).card ≤ 2 := by
      by_cases hdb : d = b
      · simp [row, hdb]
      · simpa [row, hdb] using outside_pair_bound T B A hcol hBT hAT hb hd (Ne.symm hdb)
    exact (Finset.card_le_card cover).trans (by simpa [Nat.mul_comm] using Finset.card_biUnion_le_card_mul B row 2 small)
  let good (Q : Finset ℝ²) := ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)
  let fam := A.powerset.filter good
  have hnon : fam.Nonempty := ⟨∅, by simp [fam, good]⟩
  obtain ⟨Q, hQ, maximal⟩ := fam.exists_max_image Finset.card hnon
  obtain ⟨hQA', hgood⟩ := Finset.mem_filter.mp hQ
  have hQA : Q ⊆ A := Finset.mem_powerset.mp hQA'
  refine ⟨Q, hQA, hgood, ?_⟩
  let touching (q : ℝ²) := (W q).biUnion hits
  have covers : A ⊆ Q.biUnion touching := by
    intro p hp
    by_contra hnot
    have sep (q : ℝ²) (hq : q ∈ Q) : Disjoint (W q) (W p) := by
      apply Finset.disjoint_left.mpr
      intro b hbq hbp
      exact hnot (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨b, hbq, Finset.mem_filter.mpr ⟨hp, hbp⟩⟩⟩)
    have hpout : p ∉ Q := by
      intro hpQ
      have hne : (W p).Nonempty := Finset.card_pos.mp (by rw [(hW p hp).1]; decide)
      obtain ⟨b, hb⟩ := hne
      exact Finset.disjoint_left.mp (sep p hpQ) hb hb
    have hnew : good (insert p Q) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hup | huQ
      · subst u
        rcases Finset.mem_insert.mp hv with hvp | hvQ
        · exact (huv hvp.symm).elim
        · exact (sep v hvQ).symm
      · rcases Finset.mem_insert.mp hv with hvp | hvQ
        · subst v
          exact sep u huQ
        · exact hgood u huQ v hvQ huv
    have hmem : insert p Q ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hQA), hnew⟩
    have := maximal (insert p Q) hmem
    rw [Finset.card_insert_of_notMem hpout] at this
    omega
  have cap (q : ℝ²) (hq : q ∈ Q) : (touching q).card ≤ 8 * B.card := by
    have h := Finset.card_biUnion_le_card_mul (W q) hits (2 * B.card)
      (fun b hb => hit_bound b ((hW q (hQA hq)).2 b hb).1)
    rw [(hW q (hQA hq)).1] at h
    change ((W q).biUnion hits).card ≤ 8 * B.card
    omega
  calc
    A.card ≤ (Q.biUnion touching).card := Finset.card_le_card covers
    _ ≤ Q.card * (8 * B.card) := Finset.card_biUnion_le_card_mul Q touching _ cap
    _ = 8 * B.card * Q.card := Nat.mul_comm _ _
