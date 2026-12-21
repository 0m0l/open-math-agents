import OMAReductions.R_oeis_a401617_R1

open OMA.S_oeis_a401617

-- Each low zero after a carry used to be the largest digit.
private theorem carryPrefix {b : ℕ} (hb : 2 ≤ b) (k n : ℕ)
    (h : (List.replicate k 0).IsPrefix (Nat.digits b (n + 1))) :
    (List.replicate k (b - 1)).IsPrefix (Nat.digits b n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.digits_def' hb (Nat.succ_pos n), List.cons_prefix_cons] at h
    have hz := h.1.symm
    have hn : n ≠ 0 := by
      intro he
      rw [he, Nat.mod_eq_of_lt (show 0 + 1 < b by omega)] at hz
      contradiction
    have hm : n % b = b - 1 := by
      cases b with
      | zero => omega
      | succ a => exact Nat.succ_mod_succ_eq_zero_iff.mp hz
    rw [List.replicate_succ, Nat.digits_def' hb (Nat.pos_of_ne_zero hn), List.cons_prefix_cons]
    exact ⟨hm.symm, ih _ (by rw [← Nat.succ_div_of_mod_eq_zero hz]; exact h.2)⟩

theorem OMA.solution : OMA.R_oeis_a401617_R1.H2 := by
  intro n k hk h
  obtain ⟨b, d, hb, hd⟩ := h
  suffices ∃ e, (List.replicate k e).IsInfix (Nat.digits b n) by
    obtain ⟨e, he⟩ := this
    exact ⟨b, e, hb, he⟩
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    have hn : 0 < n := by
      by_contra! he
      have hl := hd.length_le
      rw [show n = 0 by omega, Nat.digits_of_lt b 1 (by decide) hb,
        List.length_replicate, List.length_singleton] at hl
      omega
    rw [Nat.digits_def' hb (Nat.succ_pos n), List.infix_cons_iff] at hd
    by_cases hz : (n + 1) % b = 0
    · rcases hd with hp | ht
      · have hd0 : d = 0 := by
          rw [List.replicate_succ, List.cons_prefix_cons] at hp
          exact hp.1.trans hz
        subst d
        rw [← Nat.digits_def' hb (Nat.succ_pos n)] at hp
        have hc := carryPrefix hb (k + 1) n hp
        rw [List.replicate_succ] at hc
        exact ⟨b - 1, (List.infix_cons (List.infix_refl _)).trans hc.isInfix⟩
      · rw [Nat.succ_div_of_mod_eq_zero hz] at ht
        obtain ⟨e, hr⟩ := ih (n / b) (Nat.div_lt_self hn hb) d ht
        -- Keep the base fixed while moving the run back up one digit.
        exact ⟨e, by rw [Nat.digits_def' hb hn]; exact List.infix_cons hr⟩
    · rw [Nat.succ_div_of_mod_ne_zero hz] at hd
      refine ⟨d, ?_⟩
      rw [Nat.digits_def' hb hn]
      apply List.infix_cons
      rcases hd with hp | ht
      · rw [List.replicate_succ, List.cons_prefix_cons] at hp
        exact hp.2.isInfix
      · rw [List.replicate_succ] at ht
        exact (List.infix_cons (List.infix_refl _)).trans ht
