import OMAStatements.S_mo_247875

open OMA.S_mo_247875 in
theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  refine ⟨⟨⟨(0, 1), by simp, rfl⟩, fun a ha => ⟨(0, 1), by simp, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [times, ha]
  · intro i j
    simp only [structureCoeff, s]
    rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
    · have e1 : (2*a+1) % 2 = 1 := by omega
      have e2 : (2*b+1) % 2 = 1 := by omega
      have e3 : (2*a) % 2 = 0 := by omega
      have e4 : (2*b) % 2 = 0 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : (2*a+1) % 2 = 1 := by omega
      have e2 : (2*b+1+1) % 2 = 0 := by omega
      have e3 : (2*a) % 2 = 0 := by omega
      have e4 : (2*b+1) % 2 = 1 := by omega
      have e5 : (2*a+1+(2*b+1+1)) % 2 = 1 := by omega
      simp [e1, e2, e3, e4, e5]
    · have e1 : (2*a+1+1) % 2 = 0 := by omega
      have e2 : (2*b+1) % 2 = 1 := by omega
      have e3 : (2*a+1) % 2 = 1 := by omega
      have e4 : (2*b) % 2 = 0 := by omega
      have e5 : (2*a+1+1+(2*b+1)) % 2 = 1 := by omega
      simp [e1, e2, e3, e4, e5]
    · have e1 : (2*a+1+1) % 2 = 0 := by omega
      have e2 : (2*b+1+1) % 2 = 0 := by omega
      have e3 : (2*a+1) % 2 = 1 := by omega
      have e4 : (2*b+1) % 2 = 1 := by omega
      have e5 : (2*a+1+1+(2*b+1+1)) % 2 = 0 := by omega
      have d1 : (2*a+1+1+(2*b+1+1)) / 2 = (2*a+1+1)/2 + (2*b+1+1)/2 := by omega
      simp [e1, e2, e3, e4, e5, d1]
  · intro n a b
    simp only [diff, times, Prod.mk.injEq]
    constructor <;> ring
  · intro n a
    simp [diff]
  · intro n a
    have hs : ∀ m : ℕ, 0 < m → s m ≠ 0 := by
      intro m hm
      simp only [s]
      split_ifs with h
      · have : 0 < m / 2 := by omega
        exact_mod_cast this.ne'
      · norm_num
    constructor
    · intro h
      refine ⟨((s (n+1))⁻¹ * a.2, 0), ?_⟩
      have h1 : a.1 = 0 := by
        split_ifs at h with hn
        · exact h
        · simp only [diff, Prod.ext_iff] at h
          have := h.2
          simpa [hs n (by omega)] using this
      simp only [diff]
      ext
      · simp [h1]
      · simp only
        field_simp [hs (n+1) (by omega)]
    · rintro ⟨b, rfl⟩
      split_ifs <;> simp [diff]
  · intro p t
    constructor
    · intro h
      by_contra hne
      push_neg at hne
      obtain ⟨h1, h2, ht⟩ := hne
      rcases Nat.lt_or_ge p 3 with hp | hp
      · interval_cases p
        · have := h 0 0
          simp [structureCoeff] at this
          apply ht
          linarith
        · exact h1 rfl
        · exact h2 rfl
      · rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
          have := h 2 (2*m+2)
          simp only [structureCoeff] at this
          split_ifs at this <;> first | omega | (apply ht; linarith)
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have := h 1 (2*m+2)
          simp only [structureCoeff] at this
          split_ifs at this <;> first | omega | (apply ht; linarith)
    · rintro (rfl | rfl | rfl)
      · intro i j
        simp only [structureCoeff]
        split_ifs <;> first | omega | simp
      · intro i j
        simp only [structureCoeff]
        split_ifs <;> first | omega | simp
      · intro i j
        simp
  · intro p t a
    simp [evalAt, diff]
