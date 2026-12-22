import OMAStatements.S_oeis_a000966
import Mathlib

/-!
# A000966: the generating function of the skipped trailing-zero counts is not rational

If `A * Q = P`, then `B = (1 - X) ^ 2 * A` satisfies `Q * B = (1 - X) ^ 2 * P`, so the
coefficients of `B` (second differences of `a`) obey a linear recurrence with the
coefficients of `Q` from some index on.  Just below `5 ^ J` the count of trailing zeros
jumps by `J`, so `a` contains arbitrarily long runs of consecutive numbers arbitrarily far
out, where the second differences vanish.  Solving the recurrence through the lowest nonzero
coefficient of `Q` forces them to vanish from there on, so every large number is skipped;
but the trailing-zero count of `(5 ^ (a k))!` is at least `a k` and is attained.
-/

open OMA.S_oeis_a000966 Finset PowerSeries

namespace OMA.A000966Proof

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem tz_succ (n : ℕ) : trailingZeros (n + 1) = padicValNat 5 (n + 1) + trailingZeros n :=
  padicValNat.mul n.succ_ne_zero n.factorial_ne_zero

theorem tz_mono : Monotone trailingZeros :=
  monotone_nat_of_le_succ fun n => by rw [tz_succ]; omega

theorem tz_pow (j : ℕ) : trailingZeros (5 ^ j) = j + trailingZeros (5 ^ j - 1) := by
  have := tz_succ (5 ^ j - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), padicValNat.prime_pow] at this

/-- Below `5 ^ (j + 1)` there is a run of `j` skipped counts, all at least `j`. -/
theorem gap (j : ℕ) : ∃ m, j ≤ m ∧ ∀ i < j, IsSkippedZeroCount (m + i) := by
  obtain ⟨n0, e⟩ : ∃ n0, 5 ^ (j + 1) = n0 + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  have h0 : padicValNat 5 (n0 + 1) = j + 1 := by rw [← e, padicValNat.prime_pow]
  have h1 := tz_succ n0
  have h2 := tz_mono (show 5 ^ j ≤ n0 by rw [pow_succ] at e; have := Nat.one_le_pow j 5 (by norm_num); omega)
  refine ⟨trailingZeros n0 + 1, by have := tz_pow j; omega, fun i hi n hn => ?_⟩
  rcases le_or_gt n n0 with h | h
  · have := tz_mono h; omega
  · have := tz_mono (show n0 + 1 ≤ n from h); omega

theorem inf : (setOf IsSkippedZeroCount).Infinite :=
  Set.infinite_of_forall_exists_gt fun x => by
    obtain ⟨m, h1, h2⟩ := gap (x + 1); exact ⟨m, h2 0 (by omega), by omega⟩

open scoped Classical in
theorem window (N L : ℕ) : ∃ k, N ≤ k ∧ ∀ i ≤ L, a (k + i) = a k + i := by
  obtain ⟨m, h1, h2⟩ := gap (L + 1 + a N)
  have hc : ∀ i ≤ L, a (Nat.count IsSkippedZeroCount m + i) = m + i := fun i hi => by
    rw [← Nat.nth_count (h2 i (by omega)), Nat.count_add, Nat.count_of_forall fun x hx => h2 x (by omega)]; rfl
  refine ⟨_, ?_, fun i hi => by rw [hc i hi, ← add_zero (Nat.count _ m), hc 0 (by omega)]; simp⟩
  rw [← Nat.count_nth_of_infinite inf N]
  exact Nat.count_monotone _ (by unfold a at h1; omega)

theorem rec_zero (P Q : Polynomial ℚ) (hQ : Q ≠ 0) (F : ℚ⟦X⟧) (h : Q * F = P) (M : ℕ)
    (hM : P.natDegree < M) (hw : ∀ m, M ≤ m → m < M + Q.natDegree → coeff m F = 0) :
    ∀ m ≥ M, coeff m F = 0 := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro hm
  by_cases h' : m < M + Q.natDegree
  · exact hw m hm h'
  have := congrArg (coeff (m + Q.natTrailingDegree)) h
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sum_eq_single Q.natTrailingDegree] at this
  · simpa [hQ] using this
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h2 | h2
    · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h2]
    by_cases h3 : Q.natDegree < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h3]
    · simp [ih (m + Q.natTrailingDegree - i) (by omega) (by omega)]
  · simp

end OMA.A000966Proof

open OMA.A000966Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a000966.main := by
  rintro ⟨P, Q, hQ, h⟩
  set A := PowerSeries.mk fun k => (a k : ℚ)
  have hc (m : ℕ) : coeff (m + 2) ((1 - X) ^ 2 * A) = (a (m + 2) : ℚ) - 2 * a (m + 1) + a m := by
    simp [A, sq, sub_mul, mul_sub, mul_assoc]; ring
  obtain ⟨k, hk, hw⟩ := window ((1 - Polynomial.X) ^ 2 * P).natDegree (Q.natDegree + 2)
  have hz := rec_zero ((1 - Polynomial.X) ^ 2 * P) Q hQ ((1 - X) ^ 2 * A)
    (by rw [Polynomial.coe_mul, ← h]; push_cast; ring) (k + 2) (by omega) fun m h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [add_right_comm, hc, add_assoc, add_assoc, hw (i + 2) (by omega), hw (i + 1) (by omega), hw i (by omega)]
    push_cast; ring
  have hn : ∀ i, a (k + i) = a k + i ∧ a (k + i + 1) = a k + i + 1 := fun i => by
    induction i with
    | zero => exact ⟨rfl, hw 1 (by omega)⟩
    | succ i ih =>
      have := hz (k + i + 2) (by omega)
      rw [hc, ih.1, ih.2] at this
      push_cast at this
      exact ⟨ih.2, by exact_mod_cast (by linarith : (a (k + i + 2) : ℚ) = a k + (i + 1) + 1)⟩
  have h5 := tz_pow (a k)
  have h6 := (hn (trailingZeros (5 ^ a k) - a k)).1
  have h7 := Nat.nth_mem_of_infinite inf (k + (trailingZeros (5 ^ a k) - a k)) (5 ^ a k)
  simp only [a] at *
  omega
