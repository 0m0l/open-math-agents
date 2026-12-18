import OMAReductions.R_oeis_a244041_R1

-- Credit: @AuroraDysis
namespace A244041Length

private abbrev step (x : ℕ) := 3 * (x / 4)

private def digitsRead (n k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => step^[i] n ≠ 0).card

-- A nonzero state costs at most a factor of four in x + 1. Zero stays zero.
private theorem orbit_bound (n k : ℕ) :
    n + 1 ≤ 4 ^ digitsRead n k * (step^[k] n + 1) := by
  induction k with
  | zero => simp [digitsRead]
  | succ k ih =>
    by_cases hz : step^[k] n = 0
    · simpa [digitsRead, Finset.range_add_one, Finset.filter_insert,
        Function.iterate_succ_apply', hz, step] using ih
    · have hcount : digitsRead n (k + 1) = digitsRead n k + 1 := by
        simp [digitsRead, Finset.range_add_one, Finset.filter_insert, hz]
      have hstep : ∀ x : ℕ, x + 1 ≤ 4 * (step x + 1) := fun x => by
        unfold step
        omega
      rw [hcount, pow_succ, Function.iterate_succ_apply', Nat.mul_assoc]
      exact ih.trans (Nat.mul_le_mul_left _ (hstep _))

theorem log_le_digits (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ Real.log 4 * digitsRead n n := by
  have h := orbit_bound n n
  rw [show step^[n] n = 0 from OMA.R_oeis_a244041_R1.iter_self n] at h
  have hn' : n ≤ 4 ^ digitsRead n n := by simpa using (Nat.le_succ n).trans h
  have hreal : (n : ℝ) ≤ (4 : ℝ) ^ digitsRead n n := by exact_mod_cast hn'
  simpa [Real.log_pow, mul_comm] using Real.log_le_log (by exact_mod_cast hn) hreal

end A244041Length

theorem OMA.solution : OMA.R_oeis_a244041_R1.H1 := by
  refine ⟨Real.log 4, Filter.eventually_atTop.2 ⟨1, ?_⟩⟩
  intro n hn
  exact A244041Length.log_le_digits n hn
