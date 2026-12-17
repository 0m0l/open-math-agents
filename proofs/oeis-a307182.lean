import OMAStatements.S_oeis_a307182

open OMA.S_oeis_a307182

theorem OMA.solution : type_of% @OMA.S_oeis_a307182.main := by
  intro n _
  have h (x y : ℤ) : x = 2*y → x/32 = y/16 := by omega
  have g (x y : ℤ) : x = 32*y → x/32 = y := by omega
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [a, Z, pow_succ, pow_mul] <;>
    simp only [show (2*(k:ℤ)-2)/2 = k-1 ∧ (2*(k:ℤ)-2-1)/2 = k-2 ∧ (2*(k:ℤ)-1)/2 = k-1 ∧ (2*(k:ℤ)+1-2)/2 = k-1 ∧ (2*(k:ℤ)+1-2-1)/2 = k-1 ∧ (2*(k:ℤ)+1)/2 = k by omega] <;>
    exact ⟨h _ _ (by ring), g _ _ (by ring)⟩
