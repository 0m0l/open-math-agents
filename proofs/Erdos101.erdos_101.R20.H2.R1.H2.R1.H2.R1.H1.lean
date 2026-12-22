import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1

-- Credit: @longvvy

/-! Two-center pencil extraction by double counting four-point-line neighbors. -/

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R20_H2_R1 (four_lines_finite four_points)
open OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1 (card_neighbors_eq_three_mul_deg)

/-- Count common neighbors by their two distinct centers, then apply Cauchy–Schwarz. -/
private lemma common_neighbors {α : Type*} (S H : Finset α) (E : α → α → Prop)
    [decE : DecidableRel E] (η : ℝ) (hN : 1 < η ^ 4 * S.card) (hsub : H ⊆ S)
    (hmass : 3 * η ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ b ∈ H, ((S.filter (E b)).card : ℝ)) :
    ∃ p ∈ H.offDiag, 4 * η ^ 4 * S.card + 4 ≤
      ((S.filter fun x => E p.1 x ∧ E p.2 x).card : ℝ) := by
  let D (x : α) := H.filter fun b => E b x
  let C (p : α × α) := S.filter fun x => E p.1 x ∧ E p.2 x
  have hsum : ∑ b ∈ H, (S.filter (E b)).card = ∑ x ∈ S, (D x).card := by
    simp only [D, card_filter]
    exact sum_comm
  have hpairs : ∑ p ∈ H.offDiag, (C p).card = ∑ x ∈ S, (D x).offDiag.card := by
    simp only [C, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]
    congr 1
    ext ⟨u, v⟩
    simp only [D, mem_offDiag, mem_filter]
    tauto
  have hdeg : 3 * η ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ((D x).card : ℝ) := by
    simpa only [← Nat.cast_sum, hsum] using hmass
  have hcs : (3 * η ^ 2 * (S.card : ℝ) ^ 2) ^ 2 ≤
      S.card * ∑ x ∈ S, ((D x).card : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) hdeg 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ((D x).card : ℝ))
  by_contra! hsmall
  have hoff : (H.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h := card_le_card hsub
    exact_mod_cast (show H.offDiag.card ≤ S.card ^ 2 by
      rw [offDiag_card, sq]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul h h))
  have hbound : ∑ x ∈ S, ((D x).card : ℝ) ^ 2 ≤
      (S.card : ℝ) ^ 2 * (4 * η ^ 4 * S.card + 4) + (S.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ x ∈ S, (((D x).offDiag.card : ℝ) + S.card) := by
        refine sum_le_sum fun x _ => ?_
        have hd := (card_le_card (filter_subset (fun b => E b x) H)).trans (card_le_card hsub)
        change (D x).card ≤ S.card at hd
        exact_mod_cast (show (D x).card ^ 2 ≤ (D x).offDiag.card + S.card by
          rw [offDiag_card, sq]; omega)
      _ = (∑ p ∈ H.offDiag, ((C p).card : ℝ)) + (S.card : ℝ) ^ 2 := by
        rw [sum_add_distrib, ← Nat.cast_sum, ← hpairs, Nat.cast_sum, sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
        refine add_le_add_left ((sum_le_sum (fun p hp => (hsmall p hp).le)).trans ?_) _
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hoff (by positivity)
  have hn : (0 : ℝ) < S.card := pos_of_mul_pos_right (by linarith : 0 < η ^ 4 * S.card)
    (by positivity)
  linarith only [hcs.trans (mul_le_mul_of_nonneg_left hbound hn.le),
    mul_lt_mul_of_pos_right hN (pow_pos hn 3)]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1_H2_R1.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η ^ 4)
  refine ⟨4 * η ^ 4, by positivity, N, ?_⟩
  intro S H hn _ hsub hH hlines
  have hlarge : 1 < η ^ 4 * S.card := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hN.trans_le (by exact_mod_cast hn))
  let B := (four_lines_finite S).toFinset
  have hB (L) : L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := Set.Finite.mem_toFinset _
  let E (b x : ℝ²) := x ≠ b ∧ line[ℝ, b, x] ∈ B
  have hmass : 3 * η ^ 2 * (S.card : ℝ) ^ 2 ≤ ∑ b ∈ H, ((S.filter (E b)).card : ℝ) := by
    calc
      _ = η * S.card * (3 * (η * S.card)) := by ring
      _ ≤ H.card * (3 * (η * S.card)) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = ∑ _b ∈ H, 3 * (η * S.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun b hb => ?_
        have he : {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L} =
            ↑(B.filter fun L => b ∈ L) := by ext L; simp [hB]
        have h := hlines b hb
        rw [he, Set.ncard_coe_finset] at h
        dsimp only [E]
        rw [card_neighbors_eq_three_mul_deg hB (hsub hb), Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨⟨u, v⟩, hp, hc⟩ :=
    common_neighbors S H E (decE := fun b x =>
      inferInstanceAs (Decidable (x ≠ b ∧ line[ℝ, b, x] ∈ B))) η hlarge hsub hmass
  obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hp
  let C := S.filter fun x => E u x ∧ E v x
  let P (x : ℝ²) := line[ℝ, u, x] ≠ line[ℝ, v, x]
  -- If the two lines coincide, they are the unique line through u and v.
  have hbad : (C.filter fun x => ¬ P x).card ≤ 4 := by
    have he (x) (hx : x ∈ C.filter fun x => ¬ P x) : line[ℝ, u, v] = line[ℝ, u, x] := by
      have heq : line[ℝ, u, x] = line[ℝ, v, x] := not_not.mp (mem_filter.mp hx).2
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..)
        (by rw [heq]; exact left_mem_affineSpan_pair ..) huv
    by_cases h : (C.filter fun x => ¬ P x).Nonempty
    · obtain ⟨x, hx⟩ := h
      have hL : line[ℝ, u, v] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
        rw [he x hx]
        exact (hB _).mp (mem_filter.mp (mem_filter.mp hx).1).2.1.2
      rw [← four_points hL]
      refine card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, ?_⟩
      rw [he y hy]
      exact right_mem_affineSpan_pair ..
    · simp [not_nonempty_iff_eq_empty.mp h]
  refine ⟨u, hu, v, hv, huv, C.filter P, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · change 4 * η ^ 4 * S.card + 4 ≤ (C.card : ℝ) at hc
    have hsplit := card_filter_add_card_filter_not (s := C) P
    have hs : ((C.filter P).card : ℝ) + (C.filter fun x => ¬ P x).card = C.card := by
      exact_mod_cast hsplit
    have hbad' : ((C.filter fun x => ¬ P x).card : ℝ) ≤ 4 := by exact_mod_cast hbad
    linarith only [hc, hs, hbad']
  · intro x hx
    obtain ⟨hxC, hP⟩ := mem_filter.mp hx
    obtain ⟨_, ⟨hxu, hux⟩, hxv, hvx⟩ := mem_filter.mp hxC
    exact ⟨hxu, hxv, (hB _).mp hux, (hB _).mp hvx, hP⟩
