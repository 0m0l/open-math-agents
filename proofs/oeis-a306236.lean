import OMAStatements.S_oeis_a306236

open OMA.S_oeis_a306236

-- p = 2: parity case split plus ring_nf and omega; odd p: cast the AP identity to ZMod p,
-- so 2 = (j/m)^2 is a square and exists_sq_eq_two_iff gives p mod 8 = 1 or 7.
theorem OMA.solution : type_of% @OMA.S_oeis_a306236.main := fun k hk h => by
  obtain ⟨-, j, -, e⟩ : a306236 k ∈ _ := Nat.sInf_mem ⟨5 * k, by omega, 7 * k, by omega, by ring⟩
  generalize a306236 k = m at *
  refine ⟨hk, ?_⟩
  rintro p hp ⟨c, rfl⟩
  have hm : ¬ p ∣ m := hp.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_mul_right h)
  obtain rfl | hp2 := eq_or_ne p 2
  · rcases j.even_or_odd' with ⟨s, rfl | rfl⟩ <;> rcases m.even_or_odd' with ⟨t, rfl | rfl⟩ <;> ring_nf at e <;> omega
  have := Fact.mk hp
  have : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  apply_fun ((↑) : ℕ → ZMod p) at e
  simp at e
  refine (ZMod.exists_sq_eq_two_iff hp2).1 ⟨j / m, ?_⟩
  field_simp
  exact e.symm
