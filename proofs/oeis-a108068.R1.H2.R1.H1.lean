import OMAReductions.R_oeis_a108068_R1_H2_R1

-- Step oeis-a108068.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a108068.R1.H2.R1
-- Credit: @YevhenDiachenko0
-- Split the ordered pairs (i, j) with i! * j! = n into interior pairs (both ≥ 2), at most two
-- per unordered pair (p ↦ p or p.swap), and boundary pairs (one coordinate ≤ 1): those force n
-- to be a factorial k!, and lie in {(0,k), (1,k), (k,0), (k,1)} (n ≥ 2) or in range 2 × range 2 (n = 1).

namespace OMA.F1A108068
open OMA.S_oeis_a108068 Finset

theorem fact_eq_of_small {x y n : ℕ} (hx : x < 2) (h : Nat.factorial x * Nat.factorial y = n) :
    Nat.factorial y = n := by
  have : Nat.factorial x = 1 := Nat.factorial_eq_one.mpr (by omega)
  rw [this, one_mul] at h; exact h

theorem H1_holds : OMA.R_oeis_a108068_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a108068_R1_H2_R1.H1
  intro n
  set T := Finset.range (n + 1) ×ˢ Finset.range (n + 1) with hT
  set U := T.filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.factorial p.1 * Nat.factorial p.2 = n)
    with hU
  set Sx := T.filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n) with hS
  have ha : a n = Sx.card := rfl
  rw [ha, ← Finset.card_filter_add_card_filter_not (s := Sx) (p := fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)]
  -- interior part
  have h1 : (Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).card ≤ 2 * U.card := by
    have hsub : Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2) ⊆ U ∪ U.image Prod.swap := by
      intro p hp
      simp only [hS, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hp
      rcases le_or_gt p.1 p.2 with hle | hlt
      · apply Finset.mem_union_left
        simp only [hU, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨h1, h2⟩, h4, hle, h3⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [hU, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.fst_swap,
          Prod.snd_swap]
        exact ⟨⟨h2, h1⟩, h5, hlt.le, by rw [mul_comm]; exact h3⟩
    calc (Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).card ≤ (U ∪ U.image Prod.swap).card :=
          Finset.card_le_card hsub
      _ ≤ U.card + (U.image Prod.swap).card := Finset.card_union_le U (U.image Prod.swap)
      _ ≤ U.card + U.card := Nat.add_le_add_left (Finset.card_image_le (s := U) (f := Prod.swap)) _
      _ = 2 * U.card := by ring
  -- boundary part
  have h2 : (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card ≤
      if ∃ k : ℕ, Nat.factorial k = n then 4 else 0 := by
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      by_cases hn1 : n = 1
      · subst hn1
        calc (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card ≤ T.card := by
              apply Finset.card_le_card
              intro p hp
              simp only [hS, Finset.mem_filter] at hp
              exact hp.1.1
          _ = 4 := by simp [hT]
      · have hn2 : 2 ≤ n := by
          have := Nat.factorial_pos k; omega
        have hk2 : 1 < k := by
          by_contra hle
          have : Nat.factorial k = 1 := Nat.factorial_eq_one.mpr (by omega)
          omega
        calc (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card
            ≤ ({(0, k), (1, k), (k, 0), (k, 1)} : Finset (ℕ × ℕ)).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [hS, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
              obtain ⟨⟨_, h3⟩, h4⟩ := hp
              simp only [Finset.mem_insert, Finset.mem_singleton]
              obtain ⟨x, y⟩ := p
              simp only at h3 h4 ⊢
              by_cases hx : x < 2
              · have hy : Nat.factorial y = Nat.factorial k := by
                  rw [fact_eq_of_small hx h3, hk]
                have hy2 : 1 < y := by
                  by_contra hle
                  have : Nat.factorial y = 1 := Nat.factorial_eq_one.mpr (by omega)
                  omega
                have := (Nat.factorial_inj hy2).mp hy
                subst this
                interval_cases x <;> simp
              · have hy : y < 2 := by omega
                have hx' : Nat.factorial x = Nat.factorial k := by
                  rw [mul_comm] at h3
                  rw [fact_eq_of_small hy h3, hk]
                have hx2 : 1 < x := by omega
                have := (Nat.factorial_inj hx2).mp hx'
                subst this
                interval_cases y <;> simp
          _ ≤ 4 := Finset.card_le_four
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hbd
      simp only [hS, Finset.mem_filter] at hp
      apply hk
      by_cases hx : p.1 < 2
      · exact ⟨p.2, fact_eq_of_small hx hp.2⟩
      · have hy : p.2 < 2 := by omega
        refine ⟨p.1, fact_eq_of_small hy ?_⟩
        rw [mul_comm]; exact hp.2
  omega

end OMA.F1A108068

theorem OMA.solution : OMA.R_oeis_a108068_R1_H2_R1.H1 := OMA.F1A108068.H1_holds
