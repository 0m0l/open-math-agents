import OMAReductions.R_oeis_a230546_R1_H2_R1
import Mathlib

/-
  Every n with 1001 < n ≤ 1151 satisfies the leftover claim H1 of oeis-a230546.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1151.
-/

namespace OMA.R_oeis_a230546_R1_H2_R1_H1_R1

private theorem exists_1002 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1002 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1001, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2004001 := by norm_num
  have hx : 2 * 1001 ^ 2 - 1 = 2004001 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1003 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1003 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨994, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1976071 := by norm_num
  have hx : 2 * 994 ^ 2 - 1 = 1976071 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1004 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1004 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1004, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2016031 := by norm_num
  have hx : 2 * 1004 ^ 2 - 1 = 2016031 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1005 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1005 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1004, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2016031 := by norm_num
  have hx : 2 * 1004 ^ 2 - 1 = 2016031 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1006 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1006 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨990, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1960199 := by norm_num
  have hx : 2 * 990 ^ 2 - 1 = 1960199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1007 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1007 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨958, 7, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1835527 := by norm_num
  have hx : 2 * 958 ^ 2 - 1 = 1835527 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1008 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1008 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1004, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2016031 := by norm_num
  have hx : 2 * 1004 ^ 2 - 1 = 2016031 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1009 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1009 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1009, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2036161 := by norm_num
  have hx : 2 * 1009 ^ 2 - 1 = 2036161 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1010 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1010 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1009, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2036161 := by norm_num
  have hx : 2 * 1009 ^ 2 - 1 = 2036161 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1011 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1011 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨962, 7, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1850887 := by norm_num
  have hx : 2 * 962 ^ 2 - 1 = 1850887 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1012 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1012 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨987, 5, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1948337 := by norm_num
  have hx : 2 * 987 ^ 2 - 1 = 1948337 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1013 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1013 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1009, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2036161 := by norm_num
  have hx : 2 * 1009 ^ 2 - 1 = 2036161 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1014 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1014 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨893, 11, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1594897 := by norm_num
  have hx : 2 * 893 ^ 2 - 1 = 1594897 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1015 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1015 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1015, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2060449 := by norm_num
  have hx : 2 * 1015 ^ 2 - 1 = 2060449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1016 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1016 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1016, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2064511 := by norm_num
  have hx : 2 * 1016 ^ 2 - 1 = 2064511 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1017 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1017 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1016, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2064511 := by norm_num
  have hx : 2 * 1016 ^ 2 - 1 = 2064511 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1018 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1018 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1018, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2072647 := by norm_num
  have hx : 2 * 1018 ^ 2 - 1 = 2072647 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1019 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1019 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1018, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2072647 := by norm_num
  have hx : 2 * 1018 ^ 2 - 1 = 2072647 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1020 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1020 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1016, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2064511 := by norm_num
  have hx : 2 * 1016 ^ 2 - 1 = 2064511 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1021 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1021 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨580, 21, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 672799 := by norm_num
  have hx : 2 * 580 ^ 2 - 1 = 672799 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1022 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1022 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1018, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2072647 := by norm_num
  have hx : 2 * 1018 ^ 2 - 1 = 2072647 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1023 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1023 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨987, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1948337 := by norm_num
  have hx : 2 * 987 ^ 2 - 1 = 1948337 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1024 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1024 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1015, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2060449 := by norm_num
  have hx : 2 * 1015 ^ 2 - 1 = 2060449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1025 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1025 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1025, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2101249 := by norm_num
  have hx : 2 * 1025 ^ 2 - 1 = 2101249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1026 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1026 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1025, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2101249 := by norm_num
  have hx : 2 * 1025 ^ 2 - 1 = 2101249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1027 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1027 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1018, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2072647 := by norm_num
  have hx : 2 * 1018 ^ 2 - 1 = 2072647 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1028 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1028 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1028, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2113567 := by norm_num
  have hx : 2 * 1028 ^ 2 - 1 = 2113567 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1029 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1029 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1028, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2113567 := by norm_num
  have hx : 2 * 1028 ^ 2 - 1 = 2113567 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1030 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1030 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨994, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1976071 := by norm_num
  have hx : 2 * 994 ^ 2 - 1 = 1976071 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1031 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1031 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1015, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2060449 := by norm_num
  have hx : 2 * 1015 ^ 2 - 1 = 2060449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1032 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1032 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1032, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2130047 := by norm_num
  have hx : 2 * 1032 ^ 2 - 1 = 2130047 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1033 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1033 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1032, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2130047 := by norm_num
  have hx : 2 * 1032 ^ 2 - 1 = 2130047 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1034 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1034 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1025, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2101249 := by norm_num
  have hx : 2 * 1025 ^ 2 - 1 = 2101249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1035 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1035 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1035, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2142449 := by norm_num
  have hx : 2 * 1035 ^ 2 - 1 = 2142449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1036 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1036 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1035, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2142449 := by norm_num
  have hx : 2 * 1035 ^ 2 - 1 = 2142449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1037 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1037 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1028, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2113567 := by norm_num
  have hx : 2 * 1028 ^ 2 - 1 = 2113567 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1038 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1038 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨869, 13, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1510321 := by norm_num
  have hx : 2 * 869 ^ 2 - 1 = 1510321 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1039 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1039 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1039, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2159041 := by norm_num
  have hx : 2 * 1039 ^ 2 - 1 = 2159041 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1040 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1040 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1039, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2159041 := by norm_num
  have hx : 2 * 1039 ^ 2 - 1 = 2159041 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1041 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1041 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1032, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2130047 := by norm_num
  have hx : 2 * 1032 ^ 2 - 1 = 2130047 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1042 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1042 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1042, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2171527 := by norm_num
  have hx : 2 * 1042 ^ 2 - 1 = 2171527 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1043 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1043 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1042, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2171527 := by norm_num
  have hx : 2 * 1042 ^ 2 - 1 = 2171527 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1044 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1044 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1035, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2142449 := by norm_num
  have hx : 2 * 1035 ^ 2 - 1 = 2142449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1045 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1045 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1009, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2036161 := by norm_num
  have hx : 2 * 1009 ^ 2 - 1 = 2036161 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1046 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1046 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1046, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2188231 := by norm_num
  have hx : 2 * 1046 ^ 2 - 1 = 2188231 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1047 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1047 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1047, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2192417 := by norm_num
  have hx : 2 * 1047 ^ 2 - 1 = 2192417 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1048 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1048 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1047, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2192417 := by norm_num
  have hx : 2 * 1047 ^ 2 - 1 = 2192417 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1049 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1049 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨608, 21, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 739327 := by norm_num
  have hx : 2 * 608 ^ 2 - 1 = 739327 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1050 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1050 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1046, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2188231 := by norm_num
  have hx : 2 * 1046 ^ 2 - 1 = 2188231 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1051 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1051 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1047, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2192417 := by norm_num
  have hx : 2 * 1047 ^ 2 - 1 = 2192417 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1052 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1052 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1016, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2064511 := by norm_num
  have hx : 2 * 1016 ^ 2 - 1 = 2064511 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1053 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1053 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1054 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1054 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1055 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1055 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1046, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2188231 := by norm_num
  have hx : 2 * 1046 ^ 2 - 1 = 2188231 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1056 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1056 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1047, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2192417 := by norm_num
  have hx : 2 * 1047 ^ 2 - 1 = 2192417 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1057 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1057 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1058 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1058 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1042, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2171527 := by norm_num
  have hx : 2 * 1042 ^ 2 - 1 = 2171527 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1059 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1059 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨959, 10, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1839361 := by norm_num
  have hx : 2 * 959 ^ 2 - 1 = 1839361 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1060 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1060 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1035, 5, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2142449 := by norm_num
  have hx : 2 * 1035 ^ 2 - 1 = 2142449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1061 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1061 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1025, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2101249 := by norm_num
  have hx : 2 * 1025 ^ 2 - 1 = 2101249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1062 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1062 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1063 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1063 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1063, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2259937 := by norm_num
  have hx : 2 * 1063 ^ 2 - 1 = 2259937 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1064 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1064 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1064, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2264191 := by norm_num
  have hx : 2 * 1064 ^ 2 - 1 = 2264191 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1065 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1065 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1066 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1066 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1067 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1067 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1063, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2259937 := by norm_num
  have hx : 2 * 1063 ^ 2 - 1 = 2259937 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1068 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1068 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1064, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2264191 := by norm_num
  have hx : 2 * 1064 ^ 2 - 1 = 2264191 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1069 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1069 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1070 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1070 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨970, 10, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1881799 := by norm_num
  have hx : 2 * 970 ^ 2 - 1 = 1881799 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1071 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1071 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1046, 5, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2188231 := by norm_num
  have hx : 2 * 1046 ^ 2 - 1 = 2188231 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1072 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1072 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1063, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2259937 := by norm_num
  have hx : 2 * 1063 ^ 2 - 1 = 2259937 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1073 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1073 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1064, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2264191 := by norm_num
  have hx : 2 * 1064 ^ 2 - 1 = 2264191 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1074 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1074 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1075 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1075 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1075, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2311249 := by norm_num
  have hx : 2 * 1075 ^ 2 - 1 = 2311249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1076 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1076 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1075, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2311249 := by norm_num
  have hx : 2 * 1075 ^ 2 - 1 = 2311249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1077 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1077 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1028, 7, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2113567 := by norm_num
  have hx : 2 * 1028 ^ 2 - 1 = 2113567 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1078 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1078 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 5, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1079 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1079 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1075, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2311249 := by norm_num
  have hx : 2 * 1075 ^ 2 - 1 = 2311249 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1080 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1080 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1064, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2264191 := by norm_num
  have hx : 2 * 1064 ^ 2 - 1 = 2264191 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1081 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1081 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1082 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1082 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1082, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2341447 := by norm_num
  have hx : 2 * 1082 ^ 2 - 1 = 2341447 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1083 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1083 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1082, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2341447 := by norm_num
  have hx : 2 * 1082 ^ 2 - 1 = 2341447 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1084 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1084 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1084, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2350111 := by norm_num
  have hx : 2 * 1084 ^ 2 - 1 = 2350111 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1085 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1085 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1084, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2350111 := by norm_num
  have hx : 2 * 1084 ^ 2 - 1 = 2350111 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1086 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1086 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1082, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2341447 := by norm_num
  have hx : 2 * 1082 ^ 2 - 1 = 2341447 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1087 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1087 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨987, 10, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1948337 := by norm_num
  have hx : 2 * 987 ^ 2 - 1 = 1948337 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1088 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1088 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1088, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2367487 := by norm_num
  have hx : 2 * 1088 ^ 2 - 1 = 2367487 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1089 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1089 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1088, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2367487 := by norm_num
  have hx : 2 * 1088 ^ 2 - 1 = 2367487 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1090 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1090 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 5, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1091 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1091 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1082, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2341447 := by norm_num
  have hx : 2 * 1082 ^ 2 - 1 = 2341447 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1092 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1092 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1088, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2367487 := by norm_num
  have hx : 2 * 1088 ^ 2 - 1 = 2367487 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1093 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1093 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1093, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2389297 := by norm_num
  have hx : 2 * 1093 ^ 2 - 1 = 2389297 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1094 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1094 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1093, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2389297 := by norm_num
  have hx : 2 * 1093 ^ 2 - 1 = 2389297 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1095 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1095 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1046, 7, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2188231 := by norm_num
  have hx : 2 * 1046 ^ 2 - 1 = 2188231 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1096 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1096 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1096, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2402431 := by norm_num
  have hx : 2 * 1096 ^ 2 - 1 = 2402431 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1097 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1097 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1096, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2402431 := by norm_num
  have hx : 2 * 1096 ^ 2 - 1 = 2402431 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1098 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1098 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1098, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2411207 := by norm_num
  have hx : 2 * 1098 ^ 2 - 1 = 2411207 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1099 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1099 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1098, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2411207 := by norm_num
  have hx : 2 * 1098 ^ 2 - 1 = 2411207 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1100 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1100 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1096, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2402431 := by norm_num
  have hx : 2 * 1096 ^ 2 - 1 = 2402431 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1101 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1101 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1065, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2268449 := by norm_num
  have hx : 2 * 1065 ^ 2 - 1 = 2268449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1102 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1102 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1098, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2411207 := by norm_num
  have hx : 2 * 1098 ^ 2 - 1 = 2411207 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1103 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1103 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1103, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2433217 := by norm_num
  have hx : 2 * 1103 ^ 2 - 1 = 2433217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1104 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1104 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1103, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2433217 := by norm_num
  have hx : 2 * 1103 ^ 2 - 1 = 2433217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1105 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1105 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1096, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2402431 := by norm_num
  have hx : 2 * 1096 ^ 2 - 1 = 2402431 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1106 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1106 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1106, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2446471 := by norm_num
  have hx : 2 * 1106 ^ 2 - 1 = 2446471 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1107 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1107 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1106, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2446471 := by norm_num
  have hx : 2 * 1106 ^ 2 - 1 = 2446471 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1108 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1108 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨987, 11, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 1948337 := by norm_num
  have hx : 2 * 987 ^ 2 - 1 = 1948337 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1109 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1109 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1109, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2459761 := by norm_num
  have hx : 2 * 1109 ^ 2 - 1 = 2459761 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1110 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1110 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1110, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2464199 := by norm_num
  have hx : 2 * 1110 ^ 2 - 1 = 2464199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1111 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1111 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1110, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2464199 := by norm_num
  have hx : 2 * 1110 ^ 2 - 1 = 2464199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1112 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1112 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1103, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2433217 := by norm_num
  have hx : 2 * 1103 ^ 2 - 1 = 2433217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1113 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1113 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1109, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2459761 := by norm_num
  have hx : 2 * 1109 ^ 2 - 1 = 2459761 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1114 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1114 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1110, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2464199 := by norm_num
  have hx : 2 * 1110 ^ 2 - 1 = 2464199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1115 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1115 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1106, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2446471 := by norm_num
  have hx : 2 * 1106 ^ 2 - 1 = 2446471 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1116 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1116 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1035, 9, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2142449 := by norm_num
  have hx : 2 * 1035 ^ 2 - 1 = 2142449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1117 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1117 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1053, 8, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2217617 := by norm_num
  have hx : 2 * 1053 ^ 2 - 1 = 2217617 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1118 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1118 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1109, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2459761 := by norm_num
  have hx : 2 * 1109 ^ 2 - 1 = 2459761 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1119 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1119 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1110, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2464199 := by norm_num
  have hx : 2 * 1110 ^ 2 - 1 = 2464199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1120 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1120 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1084, 6, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2350111 := by norm_num
  have hx : 2 * 1084 ^ 2 - 1 = 2350111 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1121 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1121 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1121, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2513281 := by norm_num
  have hx : 2 * 1121 ^ 2 - 1 = 2513281 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1122 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1122 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1121, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2513281 := by norm_num
  have hx : 2 * 1121 ^ 2 - 1 = 2513281 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1123 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1123 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1123, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2522257 := by norm_num
  have hx : 2 * 1123 ^ 2 - 1 = 2522257 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1124 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1124 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1123, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2522257 := by norm_num
  have hx : 2 * 1123 ^ 2 - 1 = 2522257 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1125 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1125 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1121, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2513281 := by norm_num
  have hx : 2 * 1121 ^ 2 - 1 = 2513281 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1126 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1126 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1126, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2535751 := by norm_num
  have hx : 2 * 1126 ^ 2 - 1 = 2535751 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1127 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1127 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1126, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2535751 := by norm_num
  have hx : 2 * 1126 ^ 2 - 1 = 2535751 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1128 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1128 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1128, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2544767 := by norm_num
  have hx : 2 * 1128 ^ 2 - 1 = 2544767 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1129 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1129 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1128, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2544767 := by norm_num
  have hx : 2 * 1128 ^ 2 - 1 = 2544767 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1130 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1130 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1126, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2535751 := by norm_num
  have hx : 2 * 1126 ^ 2 - 1 = 2535751 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1131 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1131 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1131, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2558321 := by norm_num
  have hx : 2 * 1131 ^ 2 - 1 = 2558321 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1132 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1132 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1131, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2558321 := by norm_num
  have hx : 2 * 1131 ^ 2 - 1 = 2558321 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1133 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1133 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1133, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2567377 := by norm_num
  have hx : 2 * 1133 ^ 2 - 1 = 2567377 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1134 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1134 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1134, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2571911 := by norm_num
  have hx : 2 * 1134 ^ 2 - 1 = 2571911 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1135 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1135 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1134, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2571911 := by norm_num
  have hx : 2 * 1134 ^ 2 - 1 = 2571911 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1136 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1136 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1015, 11, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2060449 := by norm_num
  have hx : 2 * 1015 ^ 2 - 1 = 2060449 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1137 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1137 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1133, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2567377 := by norm_num
  have hx : 2 * 1133 ^ 2 - 1 = 2567377 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1138 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1138 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1138, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2590087 := by norm_num
  have hx : 2 * 1138 ^ 2 - 1 = 2590087 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1139 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1139 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1138, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2590087 := by norm_num
  have hx : 2 * 1138 ^ 2 - 1 = 2590087 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1140 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1140 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1140, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2599199 := by norm_num
  have hx : 2 * 1140 ^ 2 - 1 = 2599199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1141 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1141 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1140, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2599199 := by norm_num
  have hx : 2 * 1140 ^ 2 - 1 = 2599199 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1142 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1142 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1138, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2590087 := by norm_num
  have hx : 2 * 1138 ^ 2 - 1 = 2590087 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1143 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1143 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1134, 3, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2571911 := by norm_num
  have hx : 2 * 1134 ^ 2 - 1 = 2571911 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1144 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1144 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1144, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2617471 := by norm_num
  have hx : 2 * 1144 ^ 2 - 1 = 2617471 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1145 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1145 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1145, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2622049 := by norm_num
  have hx : 2 * 1145 ^ 2 - 1 = 2622049 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1146 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1146 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1145, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2622049 := by norm_num
  have hx : 2 * 1145 ^ 2 - 1 = 2622049 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1147 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1147 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1147, 0, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2631217 := by norm_num
  have hx : 2 * 1147 ^ 2 - 1 = 2631217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1148 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1148 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1147, 1, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2631217 := by norm_num
  have hx : 2 * 1147 ^ 2 - 1 = 2631217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1149 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1149 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1145, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2622049 := by norm_num
  have hx : 2 * 1145 ^ 2 - 1 = 2622049 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1150 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1150 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1134, 4, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2571911 := by norm_num
  have hx : 2 * 1134 ^ 2 - 1 = 2571911 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_1151 :
    ∃ k t : ℕ, 2 ≤ k ∧ 1151 = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  refine ⟨1147, 2, by norm_num, by norm_num, ?_⟩
  intro d hd hdd hdvd
  have hpr : Nat.Prime 2631217 := by norm_num
  have hx : 2 * 1147 ^ 2 - 1 = 2631217 := by norm_num
  rw [hx] at hdd hdvd
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · omega
  · rw [h] at hdd; omega
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
  · exact exists_1101
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  interval_cases n
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) :
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1) := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022)
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042)
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062)
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082)
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102)
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122)
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142)
  exact exists_block_1142_1151 n h1142 hN

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 →
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n →
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230546_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230546_R1_H2_R1_H1_R1
