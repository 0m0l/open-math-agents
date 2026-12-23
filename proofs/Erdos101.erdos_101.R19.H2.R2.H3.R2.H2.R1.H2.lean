import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1

-- Credit: @longvvy

private lemma sq_sum_le_card_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [← Finset.mul_sum]
    ring
  linarith

open scoped Classical in
private lemma sum_col_eq_card {α : Type*} (T : Finset α) (E : Finset (α × α)) (hE : E ⊆ T ×ˢ T) :
    ∑ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card = E.card := by
  have hE_eq : (T ×ˢ T).filter (· ∈ E) = E := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE]
  calc ∑ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card
      = ∑ z ∈ T, ∑ x ∈ T, (if (x, z) ∈ E then 1 else 0) :=
          Finset.sum_congr rfl fun z _ => Finset.card_filter _ T
    _ = ∑ x ∈ T, ∑ z ∈ T, (if (x, z) ∈ E then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ T ×ˢ T, (if e ∈ E then 1 else 0) :=
          (Finset.sum_product T T (fun e => if e ∈ E then 1 else 0)).symm
    _ = ((T ×ˢ T).filter (· ∈ E)).card := (Finset.card_filter (· ∈ E) (T ×ˢ T)).symm
    _ = E.card := by rw [hE_eq]

open scoped Classical in
private lemma sum_col_sq_eq_sum_common {α : Type*} (T : Finset α) (E : Finset (α × α)) :
    ∑ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card ^ 2 =
      ∑ p ∈ T ×ˢ T, (T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card := by
  have hsq : ∀ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card ^ 2 =
      ∑ p ∈ T ×ˢ T, (if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0) := by
    intro z _
    calc (T.filter (fun x => (x, z) ∈ E)).card ^ 2
        = (∑ x ∈ T, if (x, z) ∈ E then 1 else 0) *
            (∑ y ∈ T, if (y, z) ∈ E then 1 else 0) := by
              rw [sq, Finset.card_filter]
      _ = ∑ x ∈ T, ∑ y ∈ T,
            (if (x, z) ∈ E then 1 else 0) * (if (y, z) ∈ E then 1 else 0) :=
              Finset.sum_mul_sum _ _ _ _
      _ = ∑ x ∈ T, ∑ y ∈ T, (if (x, z) ∈ E ∧ (y, z) ∈ E then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : (x, z) ∈ E <;> by_cases h2 : (y, z) ∈ E <;> simp [h1, h2]
      _ = ∑ p ∈ T ×ˢ T, (if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0) :=
            (Finset.sum_product T T (fun p => if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0)).symm
  calc ∑ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card ^ 2
      = ∑ z ∈ T, ∑ p ∈ T ×ˢ T, (if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0) :=
          Finset.sum_congr rfl hsq
    _ = ∑ p ∈ T ×ˢ T, ∑ z ∈ T, (if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ p ∈ T ×ˢ T, (T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card :=
          Finset.sum_congr rfl fun p _ => (Finset.card_filter _ T).symm

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H2 := by
  intro T E hE δ hδ hE_lb
  by_cases hT0 : T.card = 0
  · simp [hT0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
  have hsum1 : ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) = (E.card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    convert sum_col_eq_card T E hE
  have hsum2 : ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) ^ 2 =
      ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) := by
    have hnat : ∑ z ∈ T, (T.filter (fun x => (x, z) ∈ E)).card ^ 2 =
        ∑ p ∈ T ×ˢ T, (T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card := by
      convert sum_col_sq_eq_sum_common T E
    simpa [Nat.cast_sum, Nat.cast_pow] using congrArg (fun k : ℕ => (k : ℝ)) hnat
  have hmid' : (T.card : ℝ) * (δ ^ 2 * (T.card : ℝ) ^ 3) ≤
      (T.card : ℝ) * ∑ p ∈ T ×ˢ T,
        ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) := by
    calc (T.card : ℝ) * (δ ^ 2 * (T.card : ℝ) ^ 3)
        = (δ * (T.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hE_lb 2
      _ = (∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ)) ^ 2 := by rw [hsum1]
      _ ≤ (T.card : ℝ) * ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) ^ 2 :=
            sq_sum_le_card_sum_sq T _
      _ = (T.card : ℝ) * ∑ p ∈ T ×ˢ T,
            ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) := by rw [hsum2]
  have hmid : δ ^ 2 * (T.card : ℝ) ^ 3 ≤
      ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) :=
    le_of_mul_le_mul_left hmid' hTpos
  have hfin : (T.card : ℝ) ^ 2 * (δ ^ 4 * (T.card : ℝ) ^ 4) ≤
      (T.card : ℝ) ^ 2 * ∑ p ∈ T ×ˢ T,
        ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 := by
    calc (T.card : ℝ) ^ 2 * (δ ^ 4 * (T.card : ℝ) ^ 4)
        = (δ ^ 2 * (T.card : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ (∑ p ∈ T ×ˢ T,
            ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmid 2
      _ ≤ ((T ×ˢ T).card : ℝ) * ∑ p ∈ T ×ˢ T,
            ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 :=
            sq_sum_le_card_sum_sq (T ×ˢ T) _
      _ = (T.card : ℝ) ^ 2 * ∑ p ∈ T ×ˢ T,
            ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 := by
            rw [Finset.card_product, Nat.cast_mul, sq]
  exact le_of_mul_le_mul_left hfin (sq_pos_of_pos hTpos)
