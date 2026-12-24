import OMAStatements.S_oeis_a210374

open Finset OMA.S_oeis_a210374 PowerSeries

abbrev P (m : ℕ) := piAntidiag (univ (α := Fin 4)) m

theorem X1 m : #(P m) = (m+3).choose m := by
  simpa [finsuppAntidiag, add_comm] using card_finsuppAntidiag_nat_eq_choose (s := univ (α := Fin 4)) m

theorem Q n : #{f ∈ P (n+2) | ∀ i, f i ≤ n} = a n ∧ ∀ i, #{f ∈ P (n+2) | n < f i} = 4 := by
  refine ⟨card_nbij' (fun f => (f 0, f 1, f 2, f 3)) (fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]) ?_ ?_ ?_ ?_,
    fun i => (card_nbij' (· - Pi.single i (n+1)) (· + Pi.single i (n+1)) ?_ ?_ ?_ ?_).trans (X1 1)⟩ <;>
    intro x <;> (try fin_cases i) <;> simp [funext_iff, Fin.forall_fin_succ, Fin.sum_univ_four] <;> omega

theorem closed n (hn : 0 < n) : (a n : ℚ) = (-36 + 47 * n + 12 * n ^ 2 + n ^ 3) / 6 := by
  have e : ∀ f ∈ P (n+2), 1 = (if ∀ i, f i ≤ n then 1 else 0) + ∑ i, if n < f i then 1 else 0 := fun f => by
    simp [Fin.forall_fin_succ, Fin.sum_univ_four, -sum_boole]
    split_ifs <;> omega
  have h := X1 (n+2)
  rw [card_eq_sum_ones, sum_congr rfl e, sum_add_distrib, sum_comm] at h
  simp only [← card_filter, Q] at h
  qify at h
  simp [Nat.cast_add_choose, Nat.factorial_succ] at h
  field_simp at h
  linear_combination h / 6

theorem OMA.solution : type_of% @OMA.S_oeis_a210374.main := by
  refine ⟨?_, closed, fun n hn => ?_⟩
  · ext (_|_|_|_|_|k) <;> simp (disch := omega) [← map_ofNat C, pow_succ, mul_sub, ← mul_assoc, coeff_C, closed, show a 0 = 0 by decide] <;> ring
  · qify
    simp (disch := omega) [closed, Nat.cast_sub]
    ring
