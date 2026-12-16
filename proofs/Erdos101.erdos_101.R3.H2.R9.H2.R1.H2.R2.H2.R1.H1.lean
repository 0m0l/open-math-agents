import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1

-- Credit: @longvvy

private lemma sq_sum_le_card_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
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

private lemma nat_sq_sum_le_card_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  rw [← @Nat.cast_le ℝ]
  push_cast
  exact sq_sum_le_card_sum_sq_real s (fun i => (f i : ℝ))

open EuclideanGeometry
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1.H1 := by
  intro n s k U' A' _hnc hA' hUn hnU hdeg
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let V : ℝ² → Finset ℝ² := fun p => U'.filter (fun q => p ≠ q ∧ ∃ L ∈ A', p ∈ L ∧ q ∈ L)
  have line_eq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ A' →
      ∀ {p q : ℝ²}, p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨⟨a, _, b, _, _, he⟩, _⟩ := hA' L hL
    rw [← he]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (by rw [he]; exact hp) (by rw [he]; exact hq) hpq
  have hdeg_le : ∀ p ∈ U', (A'.filter (fun L => p ∈ L)).card ≤ (V p).card := by
    intro p hpU
    have hex : ∀ L ∈ A'.filter (fun L => p ∈ L),
        ∃ q ∈ V p, q ∈ L := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨_, hncard⟩ := hA' L hLA
      have e : ((L : Set ℝ²) ∩ (U' : Set ℝ²)) = ((U'.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) := by
        ext x
        simp [and_comm]
      rw [e, Set.ncard_coe_finset] at hncard
      have hpF : p ∈ U'.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpU, hpL⟩
      have hpos : 0 < ((U'.filter (fun q => q ∈ L)).erase p).card := by
        rw [Finset.card_erase_of_mem hpF, hncard]
        decide
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hqF
      exact ⟨q, Finset.mem_filter.mpr ⟨hqU, hqp.symm, L, hLA, hpL, hqL⟩, hqL⟩
    let φ : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if hL : L ∈ A'.filter (fun L => p ∈ L) then Classical.choose (hex L hL) else 0
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro L hL
      have hL' : L ∈ A'.filter (fun L => p ∈ L) := Finset.mem_coe.mp hL
      simp only [φ, dif_pos hL']
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex L hL')).1
    · intro L₁ h1 L₂ h2 heq
      have h1' : L₁ ∈ A'.filter (fun L => p ∈ L) := Finset.mem_coe.mp h1
      have h2' : L₂ ∈ A'.filter (fun L => p ∈ L) := Finset.mem_coe.mp h2
      simp only [φ, dif_pos h1', dif_pos h2'] at heq
      obtain ⟨hq1V, hq1L⟩ := Classical.choose_spec (hex L₁ h1')
      obtain ⟨_, hq2L⟩ := Classical.choose_spec (hex L₂ h2')
      have hqp : p ≠ Classical.choose (hex L₁ h1') := (Finset.mem_filter.mp hq1V).2.1
      have hL1A := (Finset.mem_filter.mp h1').1
      have hpL1 := (Finset.mem_filter.mp h1').2
      have hL2A := (Finset.mem_filter.mp h2').1
      have hpL2 := (Finset.mem_filter.mp h2').2
      have e1 := line_eq hL1A hpL1 hq1L hqp
      have e2 := line_eq hL2A hpL2 (heq ▸ hq2L) hqp
      exact e1.symm.trans e2
  have hS1_lb : n ^ 2 ≤ (4 * s * k) * (∑ p ∈ U', (V p).card) := by
    have hsum_deg : U'.card * n ≤ (4 * s) * (∑ p ∈ U', (V p).card) := by
      calc U'.card * n
          = ∑ _p ∈ U', n := (Finset.sum_const_nat fun _ _ => rfl).symm
        _ ≤ ∑ p ∈ U', (4 * s) * (A'.filter (fun L => p ∈ L)).card :=
              Finset.sum_le_sum fun p hp => hdeg p hp
        _ ≤ ∑ p ∈ U', (4 * s) * (V p).card :=
              Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (hdeg_le p hp)
        _ = (4 * s) * ∑ p ∈ U', (V p).card := (Finset.mul_sum _ _ _).symm
    calc n ^ 2 = n * n := sq n
      _ ≤ (k * U'.card) * n := Nat.mul_le_mul_right n hnU
      _ = k * (U'.card * n) := by ring
      _ ≤ k * ((4 * s) * ∑ p ∈ U', (V p).card) := Nat.mul_le_mul_left k hsum_deg
      _ = (4 * s * k) * ∑ p ∈ U', (V p).card := by ring
  have hV_symm : ∀ {p r : ℝ²}, p ∈ U' → r ∈ U' → (r ∈ V p ↔ p ∈ V r) := by
    intro p r hp hr
    simp only [V, Finset.mem_filter, hp, hr, true_and]
    constructor
    · rintro ⟨hne, L, hL, hpL, hrL⟩
      exact ⟨hne.symm, L, hL, hrL, hpL⟩
    · rintro ⟨hne, L, hL, hrL, hpL⟩
      exact ⟨hne.symm, L, hL, hpL, hrL⟩
  have hsum_sq : ∑ p ∈ U', (V p).card ^ 2 = ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card := by
    have hL : ∀ r ∈ U', (V r).card ^ 2 =
        ∑ p ∈ U', ∑ q ∈ U', (if p ∈ V r ∧ q ∈ V r then 1 else 0) := by
      intro r _
      have hsub : V r ⊆ U' := Finset.filter_subset _ _
      have hcard : (V r).card = ∑ x ∈ U', (if x ∈ V r then 1 else 0) := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      calc (V r).card ^ 2
          = (∑ p ∈ U', if p ∈ V r then 1 else 0) * (∑ q ∈ U', if q ∈ V r then 1 else 0) := by
              rw [sq, hcard]
        _ = ∑ p ∈ U', ∑ q ∈ U', (if p ∈ V r then 1 else 0) * (if q ∈ V r then 1 else 0) :=
              Finset.sum_mul_sum _ _ _ _
        _ = ∑ p ∈ U', ∑ q ∈ U', (if p ∈ V r ∧ q ∈ V r then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              by_cases h1 : p ∈ V r <;> by_cases h2 : q ∈ V r <;> simp [h1, h2]
    have hR : ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card =
        ∑ r ∈ U', ∑ p ∈ U', ∑ q ∈ U', (if p ∈ V r ∧ q ∈ V r then 1 else 0) := by
      have h1 : ∀ p ∈ U', ∀ q ∈ U', (V p ∩ V q).card =
          ∑ r ∈ U', (if r ∈ V p ∧ r ∈ V q then 1 else 0) := by
        intro p _ q _
        have hsub : V p ∩ V q ⊆ U' := (Finset.inter_subset_left).trans (Finset.filter_subset _ _)
        rw [← Finset.card_filter,
          show U'.filter (fun r => r ∈ V p ∧ r ∈ V q) = V p ∩ V q from by
            ext r; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_iff_right_of_imp fun h => hsub (Finset.mem_inter.mpr h)]
      calc ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card
          = ∑ p ∈ U', ∑ q ∈ U', ∑ r ∈ U', (if r ∈ V p ∧ r ∈ V q then 1 else 0) :=
              Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq
        _ = ∑ p ∈ U', ∑ r ∈ U', ∑ q ∈ U', (if r ∈ V p ∧ r ∈ V q then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ U', ∑ p ∈ U', ∑ q ∈ U', (if r ∈ V p ∧ r ∈ V q then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ r ∈ U', ∑ p ∈ U', ∑ q ∈ U', (if p ∈ V r ∧ q ∈ V r then 1 else 0) := by
              refine Finset.sum_congr rfl fun r hr =>
                Finset.sum_congr rfl fun p hp =>
                Finset.sum_congr rfl fun q hq => ?_
              simp only [hV_symm hp hr, hV_symm hq hr]
    rw [Finset.sum_congr rfl hL, hR]
  let S1 := ∑ p ∈ U', (V p).card
  let S2 := ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card
  let S3 := ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card ^ 2
  have hcs1 : S1 ^ 2 ≤ n * S2 := by
    calc S1 ^ 2 ≤ U'.card * ∑ p ∈ U', (V p).card ^ 2 := nat_sq_sum_le_card_sum_sq U' _
      _ = U'.card * S2 := by rw [hsum_sq]
      _ ≤ n * S2 := Nat.mul_le_mul_right S2 hUn
  have hcs2 : S2 ^ 2 ≤ n ^ 2 * S3 := by
    have hS2_prod : S2 = ∑ x ∈ U' ×ˢ U', (V x.1 ∩ V x.2).card :=
      (Finset.sum_product' U' U' (fun p q => (V p ∩ V q).card)).symm
    have hS3_prod : S3 = ∑ x ∈ U' ×ˢ U', (V x.1 ∩ V x.2).card ^ 2 :=
      (Finset.sum_product' U' U' (fun p q => (V p ∩ V q).card ^ 2)).symm
    calc S2 ^ 2
        = (∑ x ∈ U' ×ˢ U', (V x.1 ∩ V x.2).card) ^ 2 := by rw [hS2_prod]
      _ ≤ (U' ×ˢ U').card * ∑ x ∈ U' ×ˢ U', (V x.1 ∩ V x.2).card ^ 2 :=
            nat_sq_sum_le_card_sum_sq (U' ×ˢ U') _
      _ = U'.card ^ 2 * S3 := by rw [Finset.card_product, ← sq, ← hS3_prod]
      _ ≤ n ^ 2 * S3 := Nat.mul_le_mul_right S3 (Nat.pow_le_pow_left hUn 2)
  have hfin : n ^ 4 * n ^ 4 ≤ n ^ 4 * ((4 * s * k) ^ 4 * S3) := by
    calc n ^ 4 * n ^ 4
        = (n ^ 2) ^ 4 := by ring
      _ ≤ ((4 * s * k) * S1) ^ 4 := Nat.pow_le_pow_left hS1_lb 4
      _ = (4 * s * k) ^ 4 * (S1 ^ 2) ^ 2 := by ring
      _ ≤ (4 * s * k) ^ 4 * (n * S2) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcs1 2)
      _ = (4 * s * k) ^ 4 * n ^ 2 * S2 ^ 2 := by ring
      _ ≤ (4 * s * k) ^ 4 * n ^ 2 * (n ^ 2 * S3) := Nat.mul_le_mul_left _ hcs2
      _ = n ^ 4 * ((4 * s * k) ^ 4 * S3) := by ring
  exact Nat.le_of_mul_le_mul_left hfin (pow_pos hnpos 4)
