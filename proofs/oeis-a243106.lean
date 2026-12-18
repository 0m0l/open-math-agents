import OMAStatements.S_oeis_a243106

open OMA.S_oeis_a243106

theorem OMA.solution : type_of% @OMA.S_oeis_a243106.main := by
  intro b n _ s H
  let G k := ∀ d ∈ b.digits k, AllowedDigit b d
  have p {k} (g : G k) r (h : AllowedDigit b r) : G (r + b * k) := by
    by_cases z : r + b * k = 0
    · simp [G, z]
    simp_all [G, b.digits_add (by omega) r k (by grind [AllowedDigit]) (by grind)]
  simp [AllowedDigit] at p
  have ⟨m, h, g, _⟩ : ∃ m, (signedSum b n s).natAbs = m * b ∧ G m ∧ G (m - 1) := by
    induction n generalizing s with
    | zero =>
      use 0
      simp [signedSum, G]
    | succ n h =>
      have ⟨m, h, g, l⟩ := h (s <| · + 1) fun i _ => H _ (by omega)
      rw [show signedSum b (n + 1) s = (signedSum b n (s <| · + 1) + s 0) * b by
        simp [signedSum, Finset.sum_range_succ', add_mul, Finset.sum_mul, pow_succ, mul_assoc], Int.natAbs_mul]
      refine ⟨_, rfl, ?_⟩
      have := p g
      have := p l
      clear p
      clear_value G
      cases m <;> grind
  simpa [h, mul_comm] using (p g).1
