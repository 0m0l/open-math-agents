import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R1
import Mathlib

namespace OMA.Collatz1024aux

/-- The accelerated Collatz map. -/
def Tc (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

theorem T_cong (M a b : ℕ) (h : a ≡ b [MOD 2 * M]) : Tc a ≡ Tc b [MOD M] := by
  have h2 : a ≡ b [MOD 2] := h.of_mul_right M
  unfold Nat.ModEq at h2
  by_cases ha : a % 2 = 0
  · have hb : b % 2 = 0 := by omega
    simp only [Tc, if_pos ha, if_pos hb]
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)]
    exact h
  · have hb : ¬ b % 2 = 0 := by omega
    simp only [Tc, if_neg ha, if_neg hb]
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
    rw [Nat.mul_div_cancel' (by omega : 2 ∣ 3 * a + 1),
      Nat.mul_div_cancel' (by omega : 2 ∣ 3 * b + 1)]
    exact (h.mul_left 3).add_right 1

theorem iter_cong : ∀ (i k a b : ℕ), a ≡ b [MOD 2 ^ (k + i)] →
    Tc^[i] a ≡ Tc^[i] b [MOD 2 ^ k] := by
  intro i
  induction i with
  | zero => intro k a b h; exact h
  | succ i ih =>
    intro k a b h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply T_cong
    rw [← pow_succ']
    exact h

theorem par (n i : ℕ) (hi : i < 10) : Tc^[i] n % 2 = Tc^[i] (n % 1024) % 2 := by
  have h0 : n ≡ n % 1024 [MOD 2 ^ (10 - i + i)] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact (Nat.mod_modEq n 1024).symm
  have h1 := iter_cong i (10 - i) n (n % 1024) h0
  exact Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h1

theorem key : ∀ r ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219, 263, 271, 287, 295, 315, 335, 347, 351, 367, 379, 391, 399, 423, 431, 443, 455, 475, 507, 519, 527, 551, 571, 575, 583, 591, 607, 635, 647, 655, 687, 699, 711, 731, 735, 775, 783, 807, 815, 827, 847, 863, 891, 903, 911, 923, 943, 955, 967, 975, 987, 999] : List ℕ), ∃ j, j < 11 ∧ (1 ≤ j ∧
    27 * ((Finset.range j).filter (fun i => Tc^[i] r % 2 = 1)).card ≤ 17 * j) := by
  decide +kernel

end OMA.Collatz1024aux

open OMA.Collatz1024aux in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro n hmem
  obtain ⟨j, hj, h1, h2⟩ := key (n % 1024) hmem
  refine ⟨j, h1, by omega, ?_⟩
  have e : (Finset.range j).filter
        (fun i => (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)
      = (Finset.range j).filter (fun i => Tc^[i] (n % 1024) % 2 = 1) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have h := par n i (by omega)
    show Tc^[i] n % 2 = 1 ↔ _
    rw [h]
  rw [e]
  exact h2
