import OMAStatements.S_oeis_a102395

-- Problem: A102395, every term is in A078008.
-- Credit: @vavo. The residue-class recurrences follow the proof by @ShoQo.

open OMA.S_oeis_a102395

namespace OMA_A102395_Proof

/-- Lucas's theorem for p = 2, one binary digit at a time. -/
lemma lucas2 (n k : ℕ) :
    n.choose k % 2 = (n % 2).choose (k % 2) * (n / 2).choose (k / 2) % 2 :=
  @Choose.choose_modEq_choose_mod_mul_choose_div_nat n k 2 ⟨Nat.prime_two⟩

lemma c_ee (n j : ℕ) : (2 * n).choose (2 * j) % 2 = n.choose j % 2 := by
  rw [lucas2, show 2 * n % 2 = 0 by omega, show 2 * j % 2 = 0 by omega,
    show 2 * n / 2 = n by omega, show 2 * j / 2 = j by omega]; simp

lemma c_eo (n j : ℕ) : (2 * n).choose (2 * j + 1) % 2 = 0 := by
  rw [lucas2, show 2 * n % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega]; simp

lemma c_oe (n j : ℕ) : (2 * n + 1).choose (2 * j) % 2 = n.choose j % 2 := by
  rw [lucas2, show (2 * n + 1) % 2 = 1 by omega, show 2 * j % 2 = 0 by omega,
    show (2 * n + 1) / 2 = n by omega, show 2 * j / 2 = j by omega]; simp

lemma c_oo (n j : ℕ) : (2 * n + 1).choose (2 * j + 1) % 2 = n.choose j % 2 := by
  rw [lucas2, show (2 * n + 1) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega, show (2 * j + 1) / 2 = j by omega]; simp

/-- The residue-class sums b_r(n). -/
def B (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if (n + k) % 3 = r then n.choose k % 2 else 0

lemma sum_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma B_even (r n : ℕ) (hr : r < 3) : B r (2 * n) = B (2 * r % 3) n := by
  unfold B
  rw [Finset.sum_range_succ, sum_two_mul, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [c_ee, c_eo]; split_ifs <;> omega
  · rw [c_ee]; split_ifs <;> omega

lemma B_odd (r n : ℕ) (hr : r < 3) :
    B r (2 * n + 1) = B ((2 * r + 1) % 3) n + B ((2 * r + 2) % 3) n := by
  unfold B
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sum_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c_oe, c_oo]; split_ifs <;> omega

-- Track two consecutive terms of A078008 through the binary recursion.
lemma triple (n : ℕ) : ∃ s, B 0 n = A078008 s ∧ B 1 n = B 2 n ∧
    B 1 n + B 2 n = A078008 (s + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [B, A078008]⟩
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨s, h0, h1, h2⟩ := ih m (by omega)
      have e0 := B_even 0 m (by decide)
      have e1 := B_even 1 m (by decide)
      have e2 := B_even 2 m (by decide)
      norm_num at e0 e1 e2
      exact ⟨s, by omega, by omega, by omega⟩
    · obtain ⟨s, h0, h1, h2⟩ := ih m (by omega)
      have e0 := B_odd 0 m (by decide)
      have e1 := B_odd 1 m (by decide)
      have e2 := B_odd 2 m (by decide)
      norm_num at e0 e1 e2
      have hs : A078008 (s + 1 + 1) = A078008 (s + 1) + 2 * A078008 s := rfl
      exact ⟨s + 1, by omega, by omega, by omega⟩

end OMA_A102395_Proof

open OMA_A102395_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a102395.main := by
  intro n
  obtain ⟨s, hs, _, _⟩ := triple n
  exact ⟨s, hs⟩
