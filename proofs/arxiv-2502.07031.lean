import OMAStatements.S_arxiv_2502_07031
import Mathlib

namespace P2502
open OMA.S_arxiv_2502_07031

def P (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, sylvester i

theorem P_succ (n : ℕ) : P (n + 1) = P n * sylvester n := Finset.prod_range_succ _ _

theorem syl_ge : ∀ n, 2 ≤ sylvester n
  | 0 => le_refl _
  | n + 1 => by
    have h := syl_ge n
    show 2 ≤ sylvester n * (sylvester n - 1) + 1
    have : 1 ≤ sylvester n - 1 := by omega
    nlinarith

theorem P_pos (n : ℕ) : 1 ≤ P n := by
  unfold P
  exact Finset.one_le_prod' (fun i _ => le_trans (by norm_num) (syl_ge i))

theorem syl_eq (n : ℕ) : sylvester n = P n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P_succ]
    show sylvester n * (sylvester n - 1) + 1 = P n * sylvester n + 1
    rw [ih, Nat.add_sub_cancel]
    ring

theorem dvd_P {i n : ℕ} (h : i < n) : sylvester i ∣ P n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

theorem sum_eq : ∀ n, ∑ i ∈ Finset.range n, P n / sylvester i = P n - 1
  | 0 => by simp [P]
  | n + 1 => by
    rw [Finset.sum_range_succ, P_succ]
    have hs : 0 < sylvester n := lt_of_lt_of_le (by norm_num) (syl_ge n)
    have h1 : ∀ i ∈ Finset.range n, P n * sylvester n / sylvester i =
        P n / sylvester i * sylvester n := by
      intro i hi
      obtain ⟨q, hq⟩ := dvd_P (Finset.mem_range.1 hi)
      have hsi : 0 < sylvester i := lt_of_lt_of_le (by norm_num) (syl_ge i)
      rw [hq, Nat.mul_div_cancel_left _ hsi, Nat.mul_assoc, Nat.mul_div_cancel_left _ hsi]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_eq n, Nat.mul_div_cancel _ hs, syl_eq n]
    have hp := P_pos n
    obtain ⟨q, hq⟩ : ∃ q, P n = q + 1 := ⟨P n - 1, by omega⟩
    rw [hq]
    simp only [Nat.add_sub_cancel]
    apply Nat.eq_sub_of_add_eq
    ring

end P2502

open OMA.S_arxiv_2502_07031 P2502 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  refine ⟨fun n hn => ?_, by decide, by decide, by decide, by decide⟩
  have hd2 : d2 n = P n := by unfold d2; rw [syl_eq n]; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd1 : d1 (m + 1) = 2 * P m := by
    unfold d1; rw [Nat.add_sub_cancel, syl_eq m]; omega
  refine ⟨fun i hi => hd2 ▸ dvd_P hi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd2]; exact sum_eq _
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, hd1]
    have h1 : ∀ i ∈ Finset.range m, w1 (m + 1) i = 2 * (P m / sylvester i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      unfold w1
      rw [if_pos (by omega), hd1, Nat.mul_div_assoc _ (dvd_P hi')]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_eq m]
    unfold w1
    rw [if_neg (by omega), if_neg (by omega)]
    have := P_pos m
    omega
  · intro i hi
    unfold w1
    split_ifs with h
    · exact Nat.div_dvd_of_dvd (by rw [hd1]; exact Dvd.dvd.mul_left (dvd_P (by omega)) 2)
    · exact one_dvd _
  · rw [Finset.sum_range_succ, hd2]
    have h1 : ∀ i ∈ Finset.range (m + 1), w2 (m + 1) i = P (m + 1) / sylvester i := by
      intro i hi
      unfold w2
      rw [if_pos (Finset.mem_range.1 hi), hd2]
    rw [Finset.sum_congr rfl h1, sum_eq]
    unfold w2
    rw [if_neg (by omega)]
    have := P_pos (m + 1)
    omega
  · intro i hi
    unfold w2
    split_ifs with h
    · exact Nat.div_dvd_of_dvd (hd2 ▸ dvd_P h)
    · exact one_dvd _
