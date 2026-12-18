import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1.H1 := by
  intro hgap n k hk hc
  have c0 := hc ⟨0, by omega⟩
  simp only [Nat.add_zero] at c0
  obtain ⟨hn1, hnp⟩ := c0
  have hn3 : 3 ≤ n := by
    by_contra h
    have : n = 2 := by omega
    exact hnp (this ▸ Nat.prime_two)
  have h3 : Nat.count Nat.Prime 3 = 1 := by simp [Nat.count_succ, Nat.prime_two]
  have hc1 : 1 ≤ Nat.count Nat.Prime n := h3 ▸ Nat.count_monotone _ hn3
  obtain ⟨j, hj⟩ : ∃ j, Nat.count Nat.Prime n = j + 1 := ⟨Nat.count Nat.Prime n - 1, by omega⟩
  have hlt : Nat.nth Nat.Prime j < n := Nat.nth_lt_of_lt_count (by omega)
  have hge : n ≤ Nat.nth Nat.Prime (j + 1) := hj ▸ Nat.le_nth_count Nat.infinite_setOfPred_prime n
  have hge2 : n + k ≤ Nat.nth Nat.Prime (j + 1) := by
    by_contra h
    have hi := hc ⟨Nat.nth Nat.Prime (j + 1) - n, by omega⟩
    simp only at hi
    rw [show n + (Nat.nth Nat.Prime (j + 1) - n) = Nat.nth Nat.Prime (j + 1) by omega] at hi
    exact hi.2 (Nat.prime_nth_prime (j + 1))
  have hg := hgap j (by omega)
  have e1 : k ^ 2 ≤ (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have e2 : Nat.log 2 (Nat.nth Nat.Prime j + 1) ^ 5 ≤ Nat.log 2 n ^ 5 :=
    Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) 5
  exact le_trans e1 (le_trans hg e2)
