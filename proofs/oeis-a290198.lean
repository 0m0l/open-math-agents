import OMAStatements.S_oeis_a290198

/- Robert Price's Rule 721 sequence, conjectured formulas by David A. Corneth.
Statement #16857, original proof #24375, earlier shortening #47165.
We use the light-cone argument from the companion sequences A290196 and A290197.
Equality of two successive configurations propagates by determinism. -/

namespace Rule721

open OMA.S_oeis_a290198

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    state t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    rw [state, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      ih _ _ (by omega), ih _ _ (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> rfl

private theorem stationary : state 5 = state 4 := by
  funext x y
  by_cases h : 5 < x.natAbs + y.natAbs
  · rw [outside 5 x y h, outside 4 x y (by omega)]
    rfl
  have xl : -5 ≤ x := by omega
  have xu : x ≤ 5 := by omega
  have yl : -5 ≤ y := by omega
  have yu : y ≤ 5 := by omega
  interval_cases x <;> interval_cases y <;> rfl

private theorem step {s t : ℕ} (h : state s = state t) : state (s+1) = state (t+1) := by
  funext x y
  simp only [state, h]

private theorem stable (t : ℕ) : state (t+4) = state 4 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (step ih).trans stationary

private theorem diagonal (k : ℕ) : state 4 (k : ℤ) (k : ℤ) = decide (k ≠ 0) := by
  by_cases h : 2 < k
  · rw [outside 4 _ _ (by omega), decide_eq_true (by omega : k ≠ 0)]
    rfl
  interval_cases k <;> rfl

private theorem geom (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℤ) ^ (k + 1) = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end Rule721

open Rule721 OMA.S_oeis_a290198 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290198.main := by
  constructor
  · intro n hn
    interval_cases n <;> decide
  · intro n hn
    have hs : state n = state 4 := by
      simpa only [Nat.sub_add_cancel hn] using stable (n - 4)
    rw [a, Finset.sum_range_succ', ← geom]
    simp_rw [hs, diagonal]
    simp
