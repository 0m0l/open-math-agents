import OMAStatements.S_oeis_a266844
import Mathlib

open OMA.S_oeis_a266844 PowerSeries

set_option maxHeartbeats 4000000 in
lemma state_iff : ∀ (t : ℕ) (i : ℤ), state t i = true ↔
    (-(t : ℤ) ≤ i ∧ i ≤ 0 ∧ (i % 2 = 0 ∨ i = -(t : ℤ))) := by
  intro t
  induction t with
  | zero => intro i; simp [state] <;> omega
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [state]
    cases h1 : state t (i - 1) <;> cases h2 : state t i <;> cases h3 : state t (i + 1) <;>
      simp [eca, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> push_cast <;> omega

lemma trunc (t : ℕ) : a t = ∑ k ∈ Finset.range (t + 1),
    if state t ((k : ℤ) - t) = true then 10 ^ (2 * t - k) else 0 := by
  unfold a
  exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => by
    simp only [Finset.mem_range] at hj hj'
    simp only [state_iff]
    rw [if_neg (by omega)]).symm

set_option maxHeartbeats 4000000 in
lemma step (n : ℕ) : a (n + 2) + (if n % 2 = 1 then 10 ^ (2 * n + 2) else 0) =
    100 * a n + 10 ^ (2 * n + 4) + (if n % 2 = 1 then 10 ^ (2 * n + 3) else 0) := by
  have hm : ∑ k ∈ Finset.range n, (if state (n + 2) (((3 + k : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = true then
      10 ^ (2 * (n + 2) - (3 + k)) else 0) = 100 * ∑ k ∈ Finset.range n,
      (if state n (((1 + k : ℕ) : ℤ) - n) = true then 10 ^ (2 * n - (1 + k)) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [state_iff]
    split_ifs <;> first | omega | (rw [show 2 * (n + 2) - (3 + k) = 2 * n - (1 + k) + 2 by omega, pow_add]; ring)
  rw [trunc (n + 2), trunc n, show n + 2 + 1 = 3 + n by ring, Finset.sum_range_add _ 3 n,
    show n + 1 = 1 + n by ring, Finset.sum_range_add _ 1 n, hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, state_iff, zero_add, Nat.add_zero, Nat.sub_zero,
    show 2 * (n + 2) - 1 = 2 * n + 3 by omega, show 2 * (n + 2) - 2 = 2 * n + 2 by omega]
  push_cast
  split_ifs <;> first | omega | ring

lemma sg (n : ℕ) : (-100 : ℤ) ^ n = if n % 2 = 0 then 100 ^ n else -100 ^ n := by
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_pow, Nat.even_iff.mp h]
  · simp [h.neg_pow, Nat.odd_iff.mp h]

lemma p100 (n : ℕ) : (100 : ℤ) ^ n = 10 ^ (2 * n) := by rw [pow_mul]; norm_num

def F (n : ℕ) : ℤ := 209 * 100 ^ n - 9 * (-100) ^ n - 2 * 10 ^ n

lemma aq (m : ℕ) : 198 * (a m : ℤ) = F m ∧ 198 * (a (m + 1) : ℤ) = F (m + 1) := by
  induction m with
  | zero => exact ⟨by decide +kernel, by decide +kernel⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show 198 * (a (m + 2) : ℤ) = F (m + 2)
    have h := congrArg (Nat.cast : ℕ → ℤ) (step m)
    push_cast at h
    simp only [F, sg, p100] at ih ⊢
    split_ifs at h ih ⊢ <;> first | omega | linear_combination 198 * h + 100 * ih.1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266844.main := by
  have v : a 0 = 1 ∧ a 1 = 110 ∧ a 2 = 10100 := by decide +kernel
  obtain ⟨v0, v1, v2⟩ := v
  have hr : ∀ k, (a (k + 3) : ℤ) = 10 * a (k + 2) + 10000 * a (k + 1) - 100000 * a k := fun k => by
    have f0 := (aq k).1
    have f1 := (aq (k + 1)).1
    have f2 := (aq (k + 2)).1
    have f3 := (aq (k + 3)).1
    simp only [F] at f0 f1 f2 f3
    have : 198 * ((a (k + 3) : ℤ) - (10 * a (k + 2) + 10000 * a (k + 1) - 100000 * a k)) = 0 := by
      linear_combination f3 - 10 * f2 - 10000 * f1 + 100000 * f0
    omega
  refine ⟨fun n => (aq n).1, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
    exact hr k
  · have e : ((1 - 10 * X) * (1 - 100 * X) * (1 + 100 * X) : PowerSeries ℤ) =
        1 - X ^ 1 * C 10 - X ^ 2 * C 10000 + X ^ 3 * C 100000 := by
      simp only [map_ofNat]; ring
    have f : (1 + 100 * X - 1000 * X ^ 2 : PowerSeries ℤ) = 1 + X ^ 1 * C 100 - X ^ 2 * C 1000 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, mul_one, map_add, map_sub, coeff_mul_C,
      coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_one]
    rcases n.lt_or_ge 3 with h | h
    · interval_cases n <;> simp [v0, v1, v2] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp (disch := omega) [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        show m + 3 - 3 = m by omega] <;> linarith [hr m]
