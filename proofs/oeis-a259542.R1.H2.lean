import OMAReductions.R_oeis_a259542_R1

-- Step oeis-a259542.R1.H2: hypothesis H2 of reduction oeis-a259542.R1
-- Credit: @YevhenDiachenko0
-- H2 := Set.InjOn a (Set.Ici 1)

/-!
No term repeats. The candidate set of the greedy rule is never empty (it contains
`k * k + s + 1` for `k = last + s + 1`, where `s` is the sum of the prefix), so each new term is
the `sInf` of a nonempty set and avoids the current prefix. Prefixes grow by appending, so an
earlier term lies in every later prefix and cannot equal a later term.
-/

section

open OMA.S_oeis_a259542

/-- A new term avoids the prefix before it. -/
theorem a259542_fresh (n : ℕ) : a (n + 2) ∉ pre n := by
  simp [a, pre]
  generalize pre n = p, (pre n).getLast?.getD 0 = L
  exact (@Nat.sInf_mem {m | 0 < m ∧ m ∉ p ∧ ∃ k, L + m = k * (k + 1)} ⟨(L + p.sum + 1) ^ 2 + p.sum + 1,
    by omega, mt List.le_sum_of_mem (by omega), L + p.sum + 1, by ring⟩).2.1

/-- Earlier terms stay in later prefixes. -/
theorem a259542_mem (u k : ℕ) : a (u + 1) ∈ pre (u + k) := by
  induction k <;> cases u <;> simp_all [a, pre]

/-- Equal terms: the later index is not larger. -/
theorem a259542_le {i j : ℕ} (hi : 1 ≤ i) (h : a i = a j) : j ≤ i := by
  by_contra! l
  rcases i with _ | u
  · omega
  obtain ⟨k, rfl⟩ : ∃ k, j = u + k + 2 := ⟨j - u - 2, by omega⟩
  exact a259542_fresh _ (h ▸ a259542_mem u k)

end

theorem OMA.solution : OMA.R_oeis_a259542_R1.H2 := fun _ hi _ hj h =>
  le_antisymm (a259542_le hj h.symm) (a259542_le hi h)
