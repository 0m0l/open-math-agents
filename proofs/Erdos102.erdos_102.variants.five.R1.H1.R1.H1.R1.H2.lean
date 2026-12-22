import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1

-- Step Erdos102.erdos_102.variants.five.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos102.erdos_102.variants.five.R1.H1.R1.H1.R1
-- Credit: @damred
-- H2 := ∀ P : Finset ℝ²,     (∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn P L < 5) →     0 < P.card → 12 * Erdos102.richLineCount P < P.card ^ 2

-- Proof: an ordered pair of distinct points of P lies on at most one line, and a line with at
-- least four points of P carries at least 4 * 3 = 12 such pairs. So 12 times the number of rich
-- lines is at most |P| * |P| - |P| < |P| ^ 2 (the bound holds without the "< 5" hypothesis).

namespace OMA.P_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1_H2

open EuclideanGeometry

/-- A line through two distinct points is the line they span. -/
theorem span_eq {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) {x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ L) (hy : y ∈ L) : line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_pair_le_of_mem_of_mem hx hy
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [hL, direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  · exact ⟨x, left_mem_affineSpan_pair ℝ x y⟩

/-- Two distinct points lie on at most one line. -/
theorem line_unique {L L' : AffineSubspace ℝ ℝ²} (hL : IsLine L) (hL' : IsLine L') {x y : ℝ²}
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) (hx' : x ∈ L') (hy' : y ∈ L') : L = L' :=
  (span_eq hL hxy hx hy).symm.trans (span_eq hL' hxy hx' hy')

open scoped Classical in
theorem rich_bound (P : Finset ℝ²) (hP : 0 < P.card) :
    12 * Erdos102.richLineCount P < P.card ^ 2 := by
  unfold Erdos102.richLineCount
  set S := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn P L} with hS
  have hlt : P.card * P.card - P.card < P.card ^ 2 := by
    rw [sq]; exact Nat.sub_lt (Nat.mul_pos hP hP) hP
  rcases S.finite_or_infinite with hfin | hinf
  · rw [Set.ncard_eq_toFinset_card S hfin]
    set T := hfin.toFinset with hT
    have memS : ∀ L ∈ T, L ∈ S := fun L hL => (Set.Finite.mem_toFinset hfin).mp hL
    let t : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (P.filter (· ∈ L)).offDiag
    have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint t := by
      intro L hL L' hL' hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [t, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
      exact hne (line_unique (memS L hL).1 (memS L' hL').1 h1.2.2 h1.1.2 h1.2.1.2 h2.1.2 h2.2.1.2)
    have hsub : T.biUnion t ⊆ P.offDiag := by
      intro z hz
      simp only [Finset.mem_biUnion, t, Finset.mem_offDiag, Finset.mem_filter] at hz
      obtain ⟨L, -, h⟩ := hz
      exact Finset.mem_offDiag.mpr ⟨h.1.1, h.2.1.1, h.2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at hcard
    have hlow : ∀ L ∈ T, 12 ≤ (t L).card := by
      intro L hL
      have h4 : 4 ≤ (P.filter (· ∈ L)).card := (memS L hL).2
      simp only [t, Finset.offDiag_card]
      have := Nat.mul_le_mul_right (P.filter (· ∈ L)).card h4
      omega
    have hsum : T.card * 12 ≤ ∑ L ∈ T, (t L).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hlow
    omega
  · rw [hinf.ncard, mul_zero]
    exact pow_pos hP 2

end OMA.P_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1.H2 :=
  fun P _ hP => OMA.P_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1_H2.rich_bound P hP
