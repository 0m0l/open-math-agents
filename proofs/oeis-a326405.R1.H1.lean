import OMAReductions.R_oeis_a326405_R1

open OMA.S_oeis_a326405

lemma a326405_T_succ (d : ℕ) : (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1) := by
  have h : (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

lemma a326405_T_par (d : ℕ) :
    ((d % 4 = 1 ∨ d % 4 = 2) ∧ d * (d + 1) / 2 % 2 = 1) ∨
    ((d % 4 = 0 ∨ d % 4 = 3) ∧ d * (d + 1) / 2 % 2 = 0) := by
  induction d with
  | zero => simp
  | succ k ih => rw [a326405_T_succ]; omega

lemma a326405_T_ge (d : ℕ) : d ≤ d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ k ih => rw [a326405_T_succ]; omega

lemma a326405_small (r c : ℕ) (hr : r ≤ 1) (hc : c ≤ 2) :
    ((Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter
      (fun p => p ≠ (r, c) ∧ (val p.1 p.2).Prime)).card ≤ 4 := by
  interval_cases r <;> interval_cases c <;> decide

set_option maxHeartbeats 2000000 in
lemma a326405_key (r c : ℕ) :
    ((Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter
      (fun p => p ≠ (r, c) ∧ (val p.1 p.2).Prime)).card ≤ 4 := by
  by_cases hs : r ≤ 1 ∧ c ≤ 2
  · exact a326405_small r c hs.1 hs.2
  · let g : ℕ × ℕ → ℕ := fun p =>
      if p.1 < r then (if p.2 = c then 2 else 0)
      else if r < p.1 then (if p.2 = c then 3 else 1)
      else (if p.2 < c then 2 else 3)
    have hodd : ∀ p ∈ ((Finset.Icc (r - 1) (r + 1) ×ˢ Finset.Icc (c - 1) (c + 1)).filter
        (fun p => p ≠ (r, c) ∧ (val p.1 p.2).Prime)),
        r - 1 ≤ p.1 ∧ p.1 ≤ r + 1 ∧ c - 1 ≤ p.2 ∧ p.2 ≤ c + 1 ∧ (p.1 ≠ r ∨ p.2 ≠ c) ∧
        (p.1 + p.2) * (p.1 + p.2 + 1) / 2 % 2 = p.1 % 2 := by
      rintro ⟨x, y⟩ hp
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hne, hpr⟩ := hp
      have hpar := a326405_T_par (x + y)
      have hge := a326405_T_ge (x + y)
      rcases hpr.eq_two_or_odd with h | h <;> simp only [val] at h <;>
        refine ⟨h1, h2, h3, h4, by omega, ?_⟩ <;> omega
    calc _ ≤ (Finset.range 4).card := by
          apply Finset.card_le_card_of_injOn g
          · intro p hp
            simp only [Finset.coe_range, Set.mem_Iio, g]
            split_ifs <;> omega
          · rintro ⟨x1, y1⟩ hp ⟨x2, y2⟩ hq hpq
            have hp' := hodd _ hp
            have hq' := hodd _ hq
            have pp := a326405_T_par (x1 + y1)
            have pq := a326405_T_par (x2 + y2)
            dsimp only at hp' hq'
            simp only [g, Prod.mk.injEq] at hpq ⊢
            clear_value g
            clear hodd hp hq hs
            split_ifs at hpq <;> omega
      _ = 4 := by simp

theorem OMA.solution : OMA.R_oeis_a326405_R1.H1 := by
  intro n _
  unfold a
  split_ifs
  · norm_num
  · have := a326405_key (row n) (col n)
    omega
