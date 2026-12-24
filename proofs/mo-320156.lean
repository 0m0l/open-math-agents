import OMAStatements.S_mo_320156

open OMA.S_mo_320156

theorem OMA.solution : type_of% @OMA.S_mo_320156.main := by
  have half (n : ℕ) (x : ℤ) (h : (2 : ℤ)^(n+1) ∣ 2*x) : (2 : ℤ)^n ∣ x := by
    rw [pow_succ', mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    let r := a 1 % 2
    have par (n : ℕ) : (2 : ℤ) ∣ a (n+1) - r := by
      induction n with
      | zero =>
        refine ⟨a 1 / 2, ?_⟩
        change a 1 - a 1 % 2 = 2 * (a 1 / 2)
        omega
      | succ n ih =>
        have h := dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero n)) (ha (n+1))
        obtain ⟨u, hu⟩ := h
        obtain ⟨v, hv⟩ := ih
        exact ⟨u+v, by omega⟩
    choose z hz using par
    refine ⟨r, by unfold r; omega, z, ?_, ?_⟩
    · intro n
      apply half
      rw [mul_sub, ← hz, ← hz, sub_sub_sub_cancel_right]
      exact ha (n+1)
    · intro n
      rw [← hz, sub_sub_sub_cancel_right]
      obtain ⟨u, hu⟩ := ha n
      exact ⟨-u, by rw [mul_neg, ← hu, neg_sub]⟩
  · rintro a b z ⟨ht, hz⟩
    have h := hz 1
    rw [pow_one] at h
    obtain ⟨u, hu⟩ := h
    change b - a - 2 * z 1 = 2 * u at hu
    obtain ⟨k,hk⟩ : ∃ k : ℤ, b = a + 2*k := by
      exact ⟨u + z 1, by omega⟩
    refine ⟨k, ⟨hk, ?_⟩, fun l hl => by have := hl.1; omega⟩
    intro n
    have d := hz (n+1)
    rw [hk, add_sub_cancel_left, ← mul_sub] at d
    obtain ⟨v, hv⟩ := ht n
    obtain ⟨w, hw⟩ := half n _ d
    exact ⟨-(w+v), by rw [mul_neg, mul_add, ← hw, ← hv]; ring⟩
  · rintro a b k rfl
    exact ⟨fun n => by simp, fun n => by simp⟩
