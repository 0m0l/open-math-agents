import OMAStatements.S_arxiv_2312_12779

open OMA.S_arxiv_2312_12779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  have hmem : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), p ∈ incidences N ↔
      ((0 ≤ p.1.1 ∧ p.1.1 < N) ∧ (0 ≤ p.1.2 ∧ p.1.2 < ((N ^ 2 : ℕ) : ℤ))) ∧
      ((0 ≤ p.2.1 ∧ p.2.1 < N) ∧ (0 ≤ p.2.2 ∧ p.2.2 < ((N ^ 2 : ℕ) : ℤ))) ∧
      p.2.2 - p.1.2 = (p.2.1 - p.1.1) ^ 2 := by
    intro p
    simp [incidences, grid, Finset.mem_product, Finset.mem_Ico, and_assoc]
  have hup : (incidences N).card ≤ N ^ 4 := by
    have h : (incidences N).card ≤
        (Finset.Ico (0:ℤ) (N:ℤ) ×ˢ Finset.Ico (0:ℤ) ((N ^ 2 : ℕ) : ℤ) ×ˢ Finset.Ico (0:ℤ) (N:ℤ)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.1, p.1.2, p.2.1))
      · intro p hp
        have hp' := (hmem p).mp hp
        simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Set.mem_Ico]
        omega
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hq h
        have hp' := (hmem _).mp hp
        have hq' := (hmem _).mp hq
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only at hp' hq'
        have : d = d' := by linarith [hp'.2.2, hq'.2.2]
        subst this; rfl
    refine h.trans (le_of_eq ?_)
    simp only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
    ring
  have hlow : N ^ 4 ≤ 8 * (incidences N).card := by
    set p := (N + 1) / 2 with hp
    set q := N / 2 + 1 with hq
    set r := N ^ 2 - (N / 2) ^ 2 with hr
    have h : (Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r).card ≤ (incidences N).card := by
      apply Finset.card_le_card_of_injOn (fun t => (((t.1 : ℤ), (t.2.2 : ℤ)), ((t.1 : ℤ) + t.2.1, (t.2.2 : ℤ) + (t.2.1 : ℤ) ^ 2)))
      · rintro ⟨a, k, b⟩ ht
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ht
        obtain ⟨ha, hk, hb⟩ := ht
        have hk2 : k ^ 2 ≤ (N / 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hN2 : (N / 2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (Nat.div_le_self _ _) 2
        have hbk : b + k ^ 2 < N ^ 2 := by omega
        have hbk' : (b : ℤ) + (k : ℤ) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by exact_mod_cast hbk
        have hb' : (b : ℤ) < ((N ^ 2 : ℕ) : ℤ) := by omega
        simp only [Finset.mem_coe, hmem]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hb'⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by positivity, hbk'⟩⟩, by ring⟩
      · rintro ⟨a, k, b⟩ _ ⟨a', k', b'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
        have e1 : a = a' := by exact_mod_cast h1
        have e2 : b = b' := by exact_mod_cast h2
        have e3 : k = k' := by omega
        subst e1 e2 e3; rfl
    have hc : (Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r).card = p * (q * r) := by
      simp [Finset.card_product]
    have h1 : N ≤ 2 * p := by omega
    have h2 : N ≤ 2 * q := by omega
    have h3 : 3 * N ^ 2 ≤ 4 * r := by
      have h5 : (2 * (N / 2)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h6 : (2 * (N / 2)) ^ 2 = 4 * (N / 2) ^ 2 := by ring
      have hN2 : (N / 2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (Nat.div_le_self _ _) 2
      omega
    have h7 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    nlinarith [h7, h, hc]
  exact ⟨hlow, hup⟩
