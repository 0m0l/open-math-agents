import OMAStatements.S_mo_183138

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hp ha n
  have hn : (0 : ℝ) < n + 1 := by positivity
  apply (le_div_iff₀ hn).2
  calc
    s n * ((n : ℝ) + 1) = ∑ _k ∈ Finset.range (n+1), s n := by
      simp [mul_comm, Nat.cast_add]
    _ ≤ ∑ k ∈ Finset.range (n+1), s k :=
      Finset.sum_le_sum fun k hk => ha (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk)
    _ ≤ ∑' k, s k := hs.sum_le_tsum _ (fun k _ => hp k)
