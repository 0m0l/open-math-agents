import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

private lemma card_filter_mem_line_le_four (T : Finset ℝ²) (hNC : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push_neg at hgt
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hgt
  have hU_sub_T : (U : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hx))).1
  have hU_col : Collinear ℝ (U : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, a -ᵥ b, fun p hp => ?_⟩
    have hpL : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hp))).2
    have hmem : p -ᵥ a ∈ (line[ℝ, a, b]).direction :=
      AffineSubspace.vsub_mem_direction hpL (left_mem_affineSpan_pair ℝ a b)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, by rw [hr, vsub_vadd]⟩
  have hU_ncard : (U : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hUcard
  exact hNC (U : Set ℝ²) hU_sub_T (Finset.finite_toSet U) hU_ncard hU_col

private lemma line_eq_of_mem_pair {x y p q : ℝ²} (hxy : x ≠ y) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, x, y] := by
    rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hdir_le : (line[ℝ, p, q]).direction ≤ (line[ℝ, x, y]).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  have hfin2 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  have hdir_eq : (line[ℝ, p, q]).direction = (line[ℝ, x, y]).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  apply le_antisymm hle
  intro z hz
  have hz_dir : z -ᵥ p ∈ (line[ℝ, p, q]).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hz hp
  have hz_mem := AffineSubspace.vadd_mem_of_mem_direction hz_dir (left_mem_affineSpan_pair ℝ p q)
  simpa [vsub_vadd] using hz_mem

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro T B A K hNC hA
  let deg : ℝ² → ℕ := fun p => (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card
  let S := T.filter (fun p => K ≤ deg p)
  have hKS : K * S.card ≤ 4 * B.card ^ 2 := by
    have h1 : K * S.card ≤ ∑ p ∈ S, deg p := by
      calc
        K * S.card = ∑ _p ∈ S, K := by simp [mul_comm]
        _ ≤ ∑ p ∈ S, deg p := Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
    have h2 : ∑ p ∈ S, deg p ≤ ∑ p ∈ T, deg p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    have h3 : ∑ p ∈ T, deg p = ∑ ab ∈ B.offDiag, (T.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card := by
      simp only [deg, Finset.card_filter]
      rw [Finset.sum_comm]
    have h4 : ∑ ab ∈ B.offDiag, (T.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤ 4 * B.offDiag.card := by
      calc
        ∑ ab ∈ B.offDiag, (T.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card
            ≤ ∑ _ab ∈ B.offDiag, 4 := Finset.sum_le_sum (fun ab _ => card_filter_mem_line_le_four T hNC ab.1 ab.2)
        _ = 4 * B.offDiag.card := by simp [mul_comm]
    have h5 : B.offDiag.card ≤ B.card ^ 2 := by
      have hsub : B.offDiag ⊆ B ×ˢ B := fun ab hab =>
        Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hab).1, (Finset.mem_offDiag.mp hab).2.1⟩
      calc
        B.offDiag.card ≤ (B ×ˢ B).card := Finset.card_le_card hsub
        _ = B.card ^ 2 := by rw [Finset.card_product, sq]
    calc
      K * S.card ≤ ∑ p ∈ T, deg p := h1.trans h2
      _ ≤ 4 * B.offDiag.card := h3 ▸ h4
      _ ≤ 4 * B.card ^ 2 := Nat.mul_le_mul_left 4 h5
  have hAp : ∀ p ∈ T, (A.filter (fun L => p ∈ L)).card ≤ T.card := by
    intro p hp
    have hsub : A.filter (fun L => p ∈ L) ⊆ T.image (fun q => line[ℝ, p, q]) := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hL4 := hA L hLA
      rcases hL4 with ⟨⟨x, _, y, _, hxy, rfl⟩, hcard4⟩
      have hfin : ((line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²)).Finite :=
        (Finset.finite_toSet T).subset Set.inter_subset_right
      have hcard_eq : (T.filter (fun q => q ∈ line[ℝ, x, y])).card = 4 := by
        have hcoe : ((T.filter (fun q => q ∈ line[ℝ, x, y]) : Finset ℝ²) : Set ℝ²) =
            (line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²) := by
          ext q
          simp [and_comm]
        rw [← Set.ncard_coe_finset, hcoe]
        exact hcard4
      have hne_other : ((T.filter (fun q => q ∈ line[ℝ, x, y])).erase p).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), hcard_eq]
        omega
      obtain ⟨q, hq⟩ := hne_other
      obtain ⟨hqp, hqLT⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hqLT
      exact Finset.mem_image.mpr ⟨q, hqT, line_eq_of_mem_pair hxy hqp.symm hpL hqL⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hE_sub : A.filter (fun L => ∃ p ∈ T, p ∈ L ∧ K ≤ deg p) ⊆
      S.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLA, p, hpT, hpL, hKp⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpT, hKp⟩, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
  have hE_card : (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧ K ≤ deg p)).card ≤ S.card * T.card := by
    calc
      (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧ K ≤ deg p)).card
          ≤ (S.biUnion (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hE_sub
      _ ≤ ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, T.card := Finset.sum_le_sum (fun p hp => hAp p (Finset.mem_filter.mp hp).1)
      _ = S.card * T.card := by simp
  calc
    K * (A.filter (fun L => ∃ p ∈ T, p ∈ L ∧ K ≤ deg p)).card
        ≤ K * (S.card * T.card) := Nat.mul_le_mul_left K hE_card
    _ = (K * S.card) * T.card := by ring
    _ ≤ (4 * B.card ^ 2) * T.card := Nat.mul_le_mul_right T.card hKS
