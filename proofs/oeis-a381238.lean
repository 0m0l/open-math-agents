import OMAStatements.S_oeis_a381238

open OMA.S_oeis_a381238
private theorem z (n : ℕ) : b n = 0 ∨ 1 ≤ b n := by
  cases n with
  | zero => simp [b]
  | succ n =>
    by_cases hz : Real.cos (b n) = 0
    · simp [b, hz]
    · exact .inr ((one_le_div₀ (sq_pos_of_ne_zero hz)).2 (Real.cos_sq_le_one _))
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a381238.main) := fun H => by
  obtain ⟨n, hn⟩ := H 0
  have hz : b n = 0 := (z n).resolve_right fun h => by
    have : (1 : ℤ) ≤ a n := Int.le_floor.2 (by exact_mod_cast h)
    omega
  have hper : Function.Periodic b (n + 1) := fun k => by
    induction k with
    | zero => simp [b, hz]
    | succ k ih =>
      rw [show k + 1 + (n + 1) = k + (n + 1) + 1 by omega]
      exact congrArg (1 / Real.cos · ^ 2) ih
  obtain ⟨j, hj⟩ := H ((Finset.range (n + 1)).sup (fun i => (a i).toNat) + 1)
  have := Finset.le_sup (f := fun i => (a i).toNat) (Finset.mem_range.2 (Nat.mod_lt j (by omega : n + 1 > 0)))
  rw [show a (j % (n + 1)) = a j from congrArg Int.floor (hper.map_mod_nat j), hj] at this
  omega

