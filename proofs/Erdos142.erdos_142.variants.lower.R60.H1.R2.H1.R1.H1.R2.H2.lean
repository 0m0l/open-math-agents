import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  intro N hN A
  set B : ZMod (4 * N + 1) → Finset ℕ := fun x =>
    (Finset.range N).filter (fun b => x + (b : ZMod (4 * N + 1)) ∈ A)
  have hsum : ∑ x : ZMod (4 * N + 1), (B x).card = N * A.card := by
    simp only [B, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.range N,
        ∑ x : ZMod (4 * N + 1), (if x + (b : ZMod (4 * N + 1)) ∈ A then 1 else 0) = A.card := by
      intro b _
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun x _ => x + (b : ZMod (4 * N + 1))) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact add_right_cancel heq
      · intro y hy
        exact ⟨y - (b : ZMod (4 * N + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          by ring⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hex : ∃ x : ZMod (4 * N + 1), A.card ≤ 5 * (B x).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ x : ZMod (4 * N + 1), 5 * (B x).card <
        ∑ _x : ZMod (4 * N + 1), A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt
    have h45 : 4 * N + 1 ≤ 5 * N := by omega
    have hle : (4 * N + 1) * A.card ≤ 5 * N * A.card := Nat.mul_le_mul_right A.card h45
    linarith
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, B x, Finset.filter_subset _ _, hx, fun b hb => (Finset.mem_filter.mp hb).2⟩
