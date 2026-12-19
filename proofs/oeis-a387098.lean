import OMAStatements.S_oeis_a387098

/-! Two adjacent rows hold 2k kings with distinct column pairs, so n = 4k - 1. A king in column 1 then
leaves columns 0..1 of its two rows to itself, and the other 2k - 1 kings need 2k - 1 more pairs. -/

open OMA.S_oeis_a387098 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a387098.main := by
  refine ⟨by decide, fun n k h1 h4 hne => ?_⟩
  rw [T, card_eq_zero, filter_eq_empty_iff]
  rintro K - ⟨hna, hrow, hcol⟩
  have key : ∀ a, a + 1 < n → ∀ (f : ℕ → ℕ) m, (∀ r c : Fin n, (r.1 = a ∨ r.1 = a + 1) → K r c → f c < m) →
      (∀ r c r' c' : Fin n, (r.1 = a ∨ r.1 = a + 1) → (r'.1 = a ∨ r'.1 = a + 1) → K r c → K r' c' →
        f c = f c' → c.1 ≤ c' + 1 ∧ c'.1 ≤ c + 1) → 2 * k ≤ m := by
    intro a ha f m hm hf
    have := card_le_card_of_injOn (s := univ.filter fun p : Bool × Fin n =>
      K (if p.1 then ⟨a, by omega⟩ else ⟨a + 1, ha⟩) p.2) (t := range m) (fun p => f p.2) ?_ ?_
    · simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool] at this hrow
      simp [hrow] at this; omega
    · rintro ⟨_ | _, c⟩ h <;> simp at h ⊢ <;> exact hm _ c (by simp) h
    · rintro ⟨x, c⟩ hp ⟨y, d⟩ hq e
      by_contra hne
      cases x <;> cases y <;> simp [Fin.ext_iff] at hp hq e hne <;> have := hf _ c _ d (by simp) (by simp) hp hq e <;>
        exact hna _ _ _ _ hp hq (by simp [Fin.ext_iff] <;> omega) (by simp; omega)
  rcases (by omega : n = 1 ∨ 1 < n) with rfl | hn
  · have := hrow 0 ▸ card_le_univ (univ.filter fun j => K 0 j = true)
    simp at this hne; omega
  have h0 := key 0 (by omega) (· / 2) ((n + 1) / 2) (fun r c _ _ => by omega) fun _ c _ c' _ _ _ _ e => by omega
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (univ.filter fun i => K i ⟨1, by omega⟩).card by rw [hcol]; omega)
  simp at hr
  have fin : ∀ a, a + 1 < n → ((r : ℕ) = a ∨ (r : ℕ) = a + 1) → False := fun a ha hra => by
    have z : ∀ r' c : Fin n, ((r' : ℕ) = a ∨ (r' : ℕ) = a + 1) → K r' c → (c : ℕ) ≠ 0 := fun r' c h k0 c0 =>
      hna _ _ _ _ k0 hr (by simp [Fin.ext_iff]; omega) (by simp; omega)
    have := key a ha (fun c => (c - 1) / 2) (2 * k - 1) (fun _ c _ _ => by omega) fun r1 c r2 c' h1 h2 k1 k2 e => by
      have := z _ _ h1 k1; have := z _ _ h2 k2; omega
    omega
  rcases (by omega : (r : ℕ) + 1 < n ∨ (r : ℕ) + 1 = n) with h | h
  · exact fin r h (.inl rfl)
  · exact fin (r - 1) (by omega) (.inr (by omega))
