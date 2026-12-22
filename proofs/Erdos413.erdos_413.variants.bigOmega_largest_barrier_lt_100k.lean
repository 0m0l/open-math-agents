import FormalConjectures.ErdosProblems.«413»

-- Uses the elementary prime-factor bound and finite search of the upstream proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k.lean
open scoped ArithmeticFunction.Omega

theorem OMA.solution : type_of% @Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k := by
  simp only [Erdos413.IsBarrier, ← Nat.cast_add, Nat.cast_le]
  refine ⟨⟨by decide, fun m hm => ?_⟩, ?_⟩
  · by_cases h : 99824 ≤ m
    · interval_cases m <;> decide +kernel
    · obtain rfl | hp := Nat.eq_zero_or_pos m
      · simp
      have b := List.pow_card_le_prod m.primeFactorsList 2
        (fun p ep => (Nat.prime_of_mem_primeFactorsList ep).two_le)
      rw [Nat.prod_primeFactorsList hp.ne'] at b
      have hlt : Ω m < 17 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (b.trans_lt (by omega))
      omega
  · rintro n ⟨hn, hb⟩
    by_contra! h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 99841 ≤ n by omega)
    have cert : ∀ j : Fin 159, ∃ i : Fin 16, let m := 99840 + j.val - i.val
      99841 + j.val < m + Ω m := by decide +kernel
    obtain ⟨i, hi⟩ := cert ⟨j, by omega⟩
    dsimp at hi
    exact (not_le.mpr hi) (hb _ (by omega))
