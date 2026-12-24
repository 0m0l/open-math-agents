import OMAStatements.S_oeis_a381228
import Mathlib

open OMA.S_oeis_a381228

theorem reach (m : ℕ) : ∀ j x, m ^ 2 ^ j ≤ x → x < (m + 1) ^ 2 ^ j →
    Relation.ReflTransGen step x m := by
  intro j
  induction j with
  | zero => intro x h1 h2; simp at h1 h2; obtain rfl : x = m := by omega
            rfl
  | succ j ih =>
    intro x h1 h2
    exact .head (.inl Real.nat_floor_real_sqrt_eq_nat_sqrt.symm)
      (ih _ (Nat.le_sqrt'.2 (by rwa [← pow_mul, ← pow_succ])) (Nat.sqrt_lt'.2 (by rwa [← pow_mul, ← pow_succ])))

theorem bern (m : ℕ) : ∀ n : ℕ, (m + n) * m ^ n ≤ m * (m + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc (m + (n + 1)) * m ^ (n + 1) = ((m + n + 1) * m) * m ^ n := by ring
      _ ≤ ((m + 1) * (m + n)) * m ^ n := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ (m + 1) * (m * (m + 1) ^ n) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ih
      _ = m * (m + 1) ^ (n + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a381228.main := by
  intro m hm
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    exact ⟨1, le_rfl, hm, .refl⟩
  set n := 2 * (2 ^ m) ^ 2
  have hN : 2 ^ (2 * m + 2) = 2 * n := by ring
  have hn : 2 * m ^ 2 ≤ n := by have := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2 (n := m); omega
  have key : (m + 2 * n) * m ^ (2 * n) ≤ (m + 1) ^ (2 * n) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m ^ 2 by positivity)
    calc m ^ 2 * ((m + 2 * n) * m ^ (2 * n)) ≤ (m + n) ^ 2 * m ^ (2 * n) := by
          rw [← mul_assoc]; gcongr; nlinarith [Nat.mul_le_mul_right n hn, Nat.mul_le_mul_left m hn]
      _ = ((m + n) * m ^ n) ^ 2 := by ring
      _ ≤ (m * (m + 1) ^ n) ^ 2 := Nat.pow_le_pow_left (bern m n) 2
      _ = _ := by ring
  have hbig : m ^ (2 * n) ≤ (m + 2 * n).factorial :=
    (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_mul_of_pos_left _ m.factorial_pos).trans
      Nat.factorial_mul_pow_le_factorial)
  have hex : ∃ k : ℕ, m ^ (2 * n) ≤ k.factorial := ⟨_, hbig⟩
  have h2 : 2 ≤ m ^ (2 * n) := h.trans (Nat.le_self_pow (by positivity) m)
  have hk := Nat.find_spec hex
  have hkle := Nat.find_min' hex hbig
  have hmin : ∀ i < Nat.find hex, ¬ m ^ (2 * n) ≤ i.factorial := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = k at hk hkle hmin
  rcases k with _ | k
  · simp at hk; omega
  refine ⟨k + 1, by omega, hm, reach m (2 * m + 2) _ (by rwa [hN]) ?_⟩
  rw [hN, Nat.factorial_succ]
  exact (Nat.mul_lt_mul_of_pos_left (not_le.1 (hmin k (by omega))) k.succ_pos).trans_le
    ((Nat.mul_le_mul_right _ hkle).trans key)
