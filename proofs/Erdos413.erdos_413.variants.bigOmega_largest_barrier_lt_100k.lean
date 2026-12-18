import FormalConjectures.ErdosProblems.«413»

/-! Below the last sixteen candidates, the elementary bound 2^Ω(m) ≤ m suffices.
For each later candidate an explicit violation lies among the preceding sixteen numbers. -/

open scoped ArithmeticFunction.Omega

theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k := by
  simp only [Erdos413.IsBarrier, ← Nat.cast_add, Nat.cast_le]
  refine ⟨⟨by decide, fun m hm => ?_⟩, ?_⟩
  · by_cases lo : m < 99824
    · obtain rfl | h := Nat.eq_zero_or_pos m
      · simp
      have bound := List.pow_card_le_prod m.primeFactorsList 2
        (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
      rw [Nat.prod_primeFactorsList h.ne'] at bound
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (bound.trans_lt (show m < 2 ^ 17 by omega))
      change m + m.primeFactorsList.length ≤ 99840
      omega
    · have cert : ∀ i : Fin 16, 99824 + i.val + Ω (99824 + i.val) ≤ 99840 := by decide +kernel
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lo)
      exact cert ⟨j, by omega⟩
  · rintro n ⟨hn, hb⟩
    by_contra! h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 99841 ≤ n by omega)
    have cert : ∀ j : Fin 159, ∃ i : Fin 16, let m := 99840 + j.val - i.val
      99841 + j.val < m + Ω m := by decide +kernel
    obtain ⟨i, hi⟩ := cert ⟨j, by omega⟩
    dsimp at hi
    exact (not_le.mpr hi) (hb _ (by omega))
