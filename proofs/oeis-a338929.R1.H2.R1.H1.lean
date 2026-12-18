import OMAReductions.R_oeis_a338929_R1_H2_R1

-- Credit: @vavo
private lemma avoidRoot {p : ℕ} [Fact p.Prime] (b x : ZMod p)
    (h : x ≠ -1 / b) : b * x + 1 ≠ 0 := by
  intro e
  have hb : b ≠ 0 := by
    intro hz
    simp [hz] at e
  exact h ((eq_div_iff hb).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left e))

theorem OMA.solution : OMA.R_oeis_a338929_R1_H2_R1.H1 := by
  intro d a _ ha p hp
  by_cases small : p ≤ 4
  · have cases : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    by_contra! bad
    have h := bad 1
    have g := bad 2
    simp only [hp.dvd_mul] at h g
    rcases cases with rfl | rfl <;> rcases ha with rfl | rfl <;> omega
  let _ : Fact p.Prime := ⟨hp⟩
  let r : ZMod p → ZMod p := fun b => -1 / (b * d)
  let s : Finset (ZMod p) := {0, r 12, r 6, r a}
  have hs : s.card ≤ 4 := by
    unfold s
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (ZMod p)).card by
      rw [Finset.card_univ, ZMod.card]; omega)
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc (12 : ZMod p), ← mul_assoc (6 : ZMod p),
    ← mul_assoc (a : ZMod p)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx.1 (avoidRoot _ x hx.2.1))
    (avoidRoot _ x hx.2.2.1)) (avoidRoot _ x hx.2.2.2)
