import OMAStatements.S_oeis_a053735

-- Problem: A053735: Sum of digits of (n written in base 3).
-- Upstream: formal-conjectures statements/oeis-a053735.lean:0 (declaration OMA.S_oeis_a053735.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: pad the base-three digits with zeroes, then append one: a(3^m + j) = 1 + a(j) for j < 3^m
-- (adding 3^m to a number below 3^m puts one new digit 1 in front). The row starts are
-- 1 + 2 + 6 + ... + 2*3^(k-1) = 3^k. For the convergence take K = n + 1.

namespace FS5A053735

open OMA.S_oeis_a053735

theorem t (m j : ℕ) (hj : j < 3 ^ m) : a (3 ^ m + j) = 1 + a j := by
  have e := Nat.digits_append_zeroes_append_digits (b := 3) (n := j) (m := 1)
    (k := m - (Nat.digits 3 j).length) (by decide) (by decide)
  rw [Nat.add_sub_of_le ((Nat.digits_length_le_iff (b := 3) (k := m) (by decide) j).2 hj), mul_one, add_comm j] at e
  unfold a
  rw [← e]
  simp [add_comm]

theorem r (k : ℕ) : rowStart (k + 1) = 3 ^ k := by
  induction k with
  | zero => simp [rowStart]; rfl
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

