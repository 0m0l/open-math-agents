import OMAReductions.R_oeis_a214923_R1

-- Reduction oeis-a214923.R1.H2.R1 of step oeis-a214923.R1.H2
-- Credit: @MacChan1203

/-!
Sample only complete periods, at qT for T ≤ q < 3T. Pair the two adjacent
blocks with lag T in q. A signed mean estimate can exploit cancellation.
The separate increment estimate is invariant under a constant shift of D,
so the entire initial prefix drops out of it. The budget is of order
T cubed divided by m+1. Both estimates are open sufficient conditions.
-/

open Finset OMA.S_oeis_a214923

namespace OMA.R_oeis_a214923_R1_H2_R1

/-- Cofinal small signed sums over both blocks together. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    let b := m + 6
    let off := 2 * b + 1
    let T := 96 * 2 ^ m
    let D := fun q : ℕ =>
      (∑ k ∈ range (q * T), balance (Nat.fib (k + off) / 2 ^ b)) -
        (64 * (2 : ℤ) ^ m * (q : ℤ) - ∑ k ∈ range off, balance (Nat.fib k))
    (∑ i ∈ range T, (D (T + i) + D (2 * T + i))) ≤
      (T : ℤ) ^ 3 / ((m : ℤ) + 1)

/-- Eventually the total absolute increment exceeds the same budget. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let b := m + 6
    let off := 2 * b + 1
    let T := 96 * 2 ^ m
    let D := fun q : ℕ =>
      (∑ k ∈ range (q * T), balance (Nat.fib (k + off) / 2 ^ b)) -
        (64 * (2 : ℤ) ^ m * (q : ℤ) - ∑ k ∈ range off, balance (Nat.fib k))
    (T : ℤ) ^ 3 / ((m : ℤ) + 1) <
      ∑ i ∈ range T, |D (2 * T + i) - D (T + i)|

theorem paired (T : ℕ) (D : ℕ → ℤ)
    (h : (∑ i ∈ range T, (D (T + i) + D (2 * T + i))) <
      ∑ i ∈ range T, |D (2 * T + i) - D (T + i)|) :
    ∃ q : ℕ, T ≤ q ∧ q < 3 * T ∧ D q < 0 := by
  by_contra hn
  have pos (q : ℕ) (lo : T ≤ q) (hi : q < 3 * T) : 0 ≤ D q :=
    le_of_not_gt (fun hq => hn ⟨q, lo, hi, hq⟩)
  apply (not_le_of_gt h)
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hx := pos (T + i) (by omega) (by omega)
  have hy := pos (2 * T + i) (by omega) (by omega)
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a214923_R1.H2 := by
  intro small large N
  obtain ⟨M, hM⟩ := large
  obtain ⟨m, hm, hs⟩ := small (max N M)
  have hl := hM m (le_trans (le_max_right N M) hm)
  let b := m + 6
  let off := 2 * b + 1
  let T := 96 * 2 ^ m
  let D := fun q : ℕ =>
    (∑ k ∈ range (q * T), balance (Nat.fib (k + off) / 2 ^ b)) -
      (64 * (2 : ℤ) ^ m * (q : ℤ) - ∑ k ∈ range off, balance (Nat.fib k))
  obtain ⟨q, hq, _, hd⟩ := paired T D (lt_of_le_of_lt hs hl)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨m, q * T, le_trans (le_max_left N M) hm, ?_, ?_⟩
  · change T ^ 2 ≤ q * T
    rw [pow_two]
    exact Nat.mul_le_mul_right T hq
  · have hz : q * T % T = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left T q)
    have he : q * T / T = q := Nat.mul_div_cancel q ht
    dsimp only
    unfold T at hz he
    rw [hz, he, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact sub_neg.mp hd

end OMA.R_oeis_a214923_R1_H2_R1
