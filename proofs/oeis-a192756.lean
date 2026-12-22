import OMAStatements.S_oeis_a192756

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + 5*n+5)

open Polynomial OMA OMA.S_oeis_a192756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192756.main := by
  have A (n : ℕ) : a n = (u n).1 := by
    have ⟨s, hs⟩ : ∃ s, p n = C (u n).1 * X + C (u n).2 + (X^2-X-1)*s := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).1, by simp [p, u, hs]; ring⟩
    rw [a, reduce,
      (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast, coeff_C]
  have K (n : ℕ) : (u n).1 = 10*Nat.fib (n+1) + 6*Nat.fib n - 5*n - 10 ∧
      (u n).2 = 6*Nat.fib (n+1) + 4*Nat.fib n - 5 := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      simp [u, Nat.fib_add_two] at *
      constructor <;> linarith
  have Q (n : ℕ) : A001924 n + n + 3 = Nat.fib (n+4) := by
    induction n with
    | zero => simp [A001924, Nat.fib]
    | succ n ih =>
      have := Nat.fib_succ_eq_succ_sum (n+2)
      rw [A001924, Finset.sum_range_succ, ← A001924, Nat.fib_add_two]
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
  have Z (k : ℕ) : (A166863 (k+1) : ℤ) = 6*Nat.fib (k+1) + 4*Nat.fib k - 5 ∧
      (A166863 (k+2) : ℤ) = 6*Nat.fib (k+2) + 4*Nat.fib (k+1) - 5 := by
    induction k with
    | zero => simp [A166863]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp [A166863, Nat.fib_add_two] at *
      linarith
  refine ⟨?_, fun n hn => ?_, fun n => ?_⟩
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have q0 := Q k
    have q1 := Q (k+1)
    have q2 := Q (k+2)
    zify at q0 q1 q2
    rw [A, (K _).1]
    simp [Nat.fib_add_two] at *
    linarith
  · induction n with
    | zero => simp [A, u]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, A, A, (K _).1, (K _).1, (Z _).1]
      simp [Nat.fib_add_two]
      ring
