import OMAStatements.S_oeis_a321611

/-!
Disproof of the conjecture in OEIS A321611 at n = 12, where a(12) = 0 (the entry itself notes
that positivity fails for n = 12). The number 12^4 + j^4 is composite for every j = 1, ..., 12,
so no permutation tau of {1,...,12} can have 12^4 + tau(12)^4 prime.
-/

-- a 12 = m^2 > 0 gives a permutation tau in the filter; check tau 11 against all 12 values.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321611.main) := fun h => by
  have ⟨m, hm, he⟩ := h 12 (by simp)
  have ⟨τ, hτ⟩ := Finset.card_pos.1 (he ▸ pow_pos hm _)
  simp at hτ
  have := hτ 11
  generalize τ 11 = j at this
  fin_cases j <;> norm_num at *
