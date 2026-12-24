import OMAStatements.S_mse_4520132

/-!
# Pure-Nat equivalence and n <= 2 witness table for mse-4520132

For any natural numbers k, m, N:
  floor (Real.sqrt^[m] (N : ℝ)) = k  <->  k ^ (2 ^ m) <= N  and  N < (k + 1) ^ (2 ^ m).

This eliminates Real.sqrt and Nat.floor completely from the problem, reducing
mse-4520132 to pure natural-number inequalities on iterated factorials of 4.
Using this equivalence, we prove inline every target reachable from n <= 2
(namely k in {1, 2, 4, 5, 24, 30, 942}) and split the remaining positive integers
at k = 100 into H1 (finite range k <= 100) and H2 (asymptotic tail 100 < k).
-/

namespace OMA.R_mse_4520132_R1

private lemma iter_sqrt_nonneg (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sqrt^[m] x := by
  induction m with
  | zero => exact hx
  | succ m _ =>
    rw [Function.iterate_succ_apply']
    exact Real.sqrt_nonneg _

private lemma le_iter_sqrt_iff (m : ℕ) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ≤ Real.sqrt^[m] x ↔ a ^ (2 ^ m) ≤ x := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Real.le_sqrt ha (iter_sqrt_nonneg m x hx),
      ih (a ^ 2) (sq_nonneg a), ← pow_mul, pow_succ']

private lemma iter_sqrt_lt_iff (m : ℕ) (b x : ℝ) (hb : 0 < b) :
    Real.sqrt^[m] x < b ↔ x < b ^ (2 ^ m) := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Real.sqrt_lt' hb,
      ih (b ^ 2) (sq_pos_of_pos hb), ← pow_mul, pow_succ']

theorem floor_iter_sqrt_eq_iff (m k N : ℕ) :
    ⌊Real.sqrt^[m] (N : ℝ)⌋₊ = k ↔ k ^ (2 ^ m) ≤ N ∧ N < (k + 1) ^ (2 ^ m) := by
  rw [Nat.floor_eq_iff (iter_sqrt_nonneg m (N : ℝ) (Nat.cast_nonneg N))]
  rw [le_iter_sqrt_iff m (k : ℝ) (N : ℝ) (Nat.cast_nonneg k) (Nat.cast_nonneg N)]
  rw [iter_sqrt_lt_iff m ((k : ℝ) + 1) (N : ℝ) (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma fact_0 : Nat.factorial^[0] 4 = 4 := rfl
private lemma fact_1 : Nat.factorial^[1] 4 = 24 := by decide
private lemma fact_2 : Nat.factorial^[2] 4 = 620448401733239439360000 := by decide

/-- Finite range in pure Nat: positive k <= 100 not already hit by n <= 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 100 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 5 → k ≠ 24 → k ≠ 30 →
    ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

/-- Asymptotic tail in pure Nat: 100 < k. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 < k →
    ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

theorem main : H1 → H2 → type_of% @OMA.S_mse_4520132.main := by
  intro h1 h2 k hk
  have lift : ∀ m n : ℕ,
      k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m) →
      ∃ m n : ℕ, ⌊Real.sqrt^[m] ((Nat.factorial^[n] 4 : ℕ) : ℝ)⌋₊ = k :=
    fun m n h => ⟨m, n, (floor_iter_sqrt_eq_iff m k (Nat.factorial^[n] 4)).mpr h⟩
  by_cases h_1 : k = 1
  · subst h_1; exact lift 2 0 (by rw [fact_0]; decide)
  by_cases h_2 : k = 2
  · subst h_2; exact lift 1 0 (by rw [fact_0]; decide)
  by_cases h_4 : k = 4
  · subst h_4; exact lift 0 0 (by rw [fact_0]; decide)
  by_cases h_5 : k = 5
  · subst h_5; exact lift 5 2 (by rw [fact_2]; decide)
  by_cases h_24 : k = 24
  · subst h_24; exact lift 0 1 (by rw [fact_1]; decide)
  by_cases h_30 : k = 30
  · subst h_30; exact lift 4 2 (by rw [fact_2]; decide)
  by_cases h_942 : k = 942
  · subst h_942; exact lift 3 2 (by rw [fact_2]; decide)
  rcases le_or_gt k 100 with hle | hgt
  · obtain ⟨m, n, h⟩ := h1 k hk hle h_1 h_2 h_4 h_5 h_24 h_30
    exact lift m n h
  · obtain ⟨m, n, h⟩ := h2 k hgt
    exact lift m n h

end OMA.R_mse_4520132_R1
