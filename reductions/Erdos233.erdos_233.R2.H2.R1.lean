import OMAReductions.R_Erdos233_erdos_233_R2

/-!
Count gaps exceeding each doubled multiple of the binary logarithm.
Cubic decay in this count leaves a summable geometric factor after squaring.
-/

namespace OMA.R_Erdos233_erdos_233_R2_H2_R1

open Finset

/-- Finite geometric summation with denominators cleared. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (B m : ℕ), (∀ k : ℕ, 2 ^ k * a k ≤ B) →
    ∑ k ∈ range m, a k ≤ 2 * B

/-- A cubic upper tail for the number of large gaps. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
    8 ^ k * ((range N).filter (fun n => 2 ^ k * Nat.log 2 N < primeGap n)).card ≤ C * N

theorem geometric : H1 := by
  intro a B m h
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have t := ih (fun k => 2 * a (k + 1)) (by
      intro k
      rw [← mul_assoc, ← pow_succ]
      exact h (k + 1))
    rw [← mul_sum] at t
    have u := h 0
    simp only [pow_zero, one_mul] at u
    rw [sum_range_succ']
    omega

private theorem cover (d L m : ℕ) (hd : d ≤ 2 ^ m * L) :
    d ^ 2 ≤ L ^ 2 + ∑ k ∈ range m,
      if 2 ^ k * L < d then 4 ^ (k + 1) * L ^ 2 else 0 := by
  induction m with
  | zero => simp at hd ⊢; exact Nat.pow_le_pow_left hd 2
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : 2 ^ m * L < d
    · rw [if_pos h]
      have t := Nat.pow_le_pow_left hd 2
      rw [mul_pow, ← pow_mul, mul_comm (m + 1), pow_mul] at t
      rw [show (2 : ℕ) ^ 2 = 4 by decide] at t
      omega
    · rw [if_neg h, add_zero]
      exact ih (le_of_not_gt h)

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_R2.H2 := by
  intro geom tail
  obtain ⟨C, N₀, ht⟩ := tail
  refine ⟨1 + 8 * C, max N₀ 2, ?_⟩
  intro N hN
  obtain ⟨hn, hn2⟩ := max_le_iff.mp hN
  let L := Nat.log 2 N
  have hl : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using hn2)
  let m := ∑ n ∈ range N, primeGap n
  let s := fun k : ℕ => (range N).filter (fun n => 2 ^ k * L < primeGap n)
  have bound := geom (fun k => 4 ^ k * (s k).card) (C * N) m (by
    intro k
    rw [← mul_assoc, ← mul_pow]
    exact ht N hn k)
  calc
    _ ≤ ∑ n ∈ range N, (L ^ 2 + ∑ k ∈ range m,
        if 2 ^ k * L < primeGap n then 4 ^ (k + 1) * L ^ 2 else 0) := by
      refine sum_le_sum fun n hn' => cover _ _ _ ?_
      have hm : primeGap n ≤ m := single_le_sum (f := primeGap) (fun _ _ => Nat.zero_le _) hn'
      exact hm.trans ((Nat.lt_two_pow_self (n := m)).le.trans (Nat.le_mul_of_pos_right _ hl))
    _ = N * L ^ 2 + (∑ k ∈ range m, 4 ^ k * (s k).card) * (4 * L ^ 2) := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_comm, sum_mul]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, pow_succ]
      dsimp [s]
      ring
    _ ≤ N * L ^ 2 + 2 * (C * N) * (4 * L ^ 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _
    _ = _ := by unfold L; ring

end OMA.R_Erdos233_erdos_233_R2_H2_R1
