import OMAStatements.S_oeis_a053735

-- Problem: A053735: Sum of digits of (n written in base 3).
-- Upstream: formal-conjectures statements/oeis-a053735.lean:0 (declaration OMA.S_oeis_a053735.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: a(n) = n % 3 + a(n / 3), hence by induction on m: a(3^m + j) = 1 + a(j) for j < 3^m
-- (adding 3^m to a number below 3^m puts one new digit 1 in front). The row starts are
-- 1 + 2 + 6 + ... + 2*3^(k-1) = 3^k. For the convergence take K = n + 1.

namespace FS5A053735

open OMA.S_oeis_a053735

theorem s (n : ℕ) : a n = n % 3 + a (n / 3) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · unfold a
    rw [Nat.digits_def' (by norm_num : 1 < 3) h, List.sum_cons]

theorem t (m : ℕ) : ∀ j : ℕ, j < 3 ^ m → a (3 ^ m + j) = 1 + a j := by
  induction m with
  | zero =>
    simp only [pow_zero]
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [a]
  | succ m ih =>
    intro j hj
    rw [pow_succ] at hj ⊢
    have h := s (3 ^ m * 3 + j)
    rw [show (3 ^ m * 3 + j) % 3 = j % 3 by omega,
      show (3 ^ m * 3 + j) / 3 = 3 ^ m + j / 3 by omega,
      ih (j / 3) (by omega)] at h
    have := s j
    omega

theorem r (k : ℕ) : rowStart (k + 1) = 3 ^ k := by
  induction k with
  | zero => simp [rowStart, Finset.sum_range_succ]; rfl
  | succ k ih =>
    unfold rowStart at ih ⊢
    rw [Finset.sum_range_succ, ih]
    show 3 ^ k + 2 * 3 ^ k = 3 ^ (k + 1)
    ring

end FS5A053735

open OMA.S_oeis_a053735 FS5A053735 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053735.main := by
  refine ⟨by simp [T, rowStart, a], fun k => ⟨rfl, fun i _ => by simp [T, r]⟩,
    fun n _ => ⟨n + 1, fun r hr => ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h : n < 3 ^ k := (Nat.lt_pow_self (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨show n - 1 < 2 * 3 ^ k by omega, ?_⟩
  unfold T A173523
  rw [r]
  exact t k (n - 1) (by omega)

