import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
import Mathlib

namespace OMAFaddatGoorm

theorem rep3 (x : ℕ) : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  ring

theorem rep5 (x : ℕ) : Goormaghtigh.repunit x 5 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  ring

theorem key (y n : ℕ) (hy : 1 ≤ y) : Goormaghtigh.repunit y n * (y - 1) + 1 = y ^ n := by
  have h : ((Goormaghtigh.repunit y n : ℕ) : ℤ) * ((y : ℤ) - 1) = (y : ℤ) ^ n - 1 := by
    unfold Goormaghtigh.repunit
    push_cast
    exact geom_sum_mul _ _
  have h2 : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
  have h3 : ((Goormaghtigh.repunit y n * (y - 1) + 1 : ℕ) : ℤ) = ((y ^ n : ℕ) : ℤ) := by
    push_cast
    rw [h2, h]
    ring
  exact_mod_cast h3

theorem mono (y n : ℕ) (hn : 5 ≤ n) : Goormaghtigh.repunit y 5 ≤ Goormaghtigh.repunit y n := by
  unfold Goormaghtigh.repunit
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_range] at hi ⊢
  omega

end OMAFaddatGoorm

open OMAFaddatGoorm in
theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro hyp x y n hx hy hxy hn hodd heq
  have hn5 : 5 ≤ n := by
    by_contra h
    have : n = 3 := by obtain ⟨j, hj⟩ := hodd; omega
    subst this
    rw [rep3, rep3] at heq
    rcases lt_trichotomy x y with h1 | h1 | h1
    · have : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      omega
    · exact hxy h1
    · have : y ^ 2 < x ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      omega
  have hyx : y < x := by
    by_contra h
    push_neg at h
    have m1 := mono y n hn5
    rw [rep5] at m1
    rw [rep3] at heq
    have : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h 2
    have : 0 < y ^ 4 := by positivity
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 5 := by obtain ⟨j, hj⟩ := hodd; exact ⟨j - 2, by omega⟩
  have hk2 := key y n (by omega)
  rw [← heq, rep3, hk] at hk2
  rcases hyp x y k hy hyx hk2 with rfl | rfl
  · left; rw [rep3]; norm_num
  · right; rw [rep3]; norm_num
