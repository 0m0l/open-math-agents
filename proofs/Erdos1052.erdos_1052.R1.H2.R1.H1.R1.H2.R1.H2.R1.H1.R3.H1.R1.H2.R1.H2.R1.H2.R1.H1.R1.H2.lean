import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/- References:
muhuuh, parent reduction for the three-prime sieve, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  rintro n h hu he hpar _ _ _ _ _ _ ⟨q, hq, hd⟩
  exfalso
  obtain ⟨hP, _, E⟩ := setup h hu
  rw [he] at E
  obtain ⟨nextPrime, fromPower, uniqueSupplier, _, _, noSquare, _, _⟩ := facts hP (hK5 4) E
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have hD : 2 ^ (2 * 7603) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
      tpd (mod_of_dvd_two_mod_four hd (by decide) hpar)
    have factor : 91237 ∣ 2 ^ (2 * 7603) + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
    have root := fromPower 91237 (by norm_num) (by decide) (by decide) (factor.trans hD)
    exact noSquare 7 (by norm_num) (by decide) (by decide) 91237 root (by decide)
  · have hD : 2 ^ (2 * 8147) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
      tpd (mod_of_dvd_two_mod_four hd (by decide) hpar)
    have factor : 684349 ∣ 2 ^ (2 * 8147) + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
    have root := fromPower 684349 (by norm_num) (by decide) (by decide) (factor.trans hD)
    have middle := nextPrime 13687 (by norm_num) (by decide) (by decide) 684349 root (by decide)
    have left := nextPrime 29 (by norm_num) (by decide) (by decide) 13687 middle (by decide)
    have right := nextPrime 59 (by norm_num) (by decide) (by decide) 13687 middle (by decide)
    exact (by decide : 29 ≠ 59) (uniqueSupplier 3 Nat.prime_three (by decide) (by decide)
      29 left 59 right (by decide) (by decide))
  · have hD : 2 ^ (2 * 8387) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
      tpd (mod_of_dvd_two_mod_four hd (by decide) hpar)
    have factor : 301933 ∣ 2 ^ (2 * 8387) + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
    have root := fromPower 301933 (by norm_num) (by decide) (by decide) (factor.trans hD)
    have middle := nextPrime 150967 (by norm_num) (by decide) (by decide) 301933 root (by decide)
    have left := nextPrime 113 (by norm_num) (by decide) (by decide) 150967 middle (by decide)
    have right := nextPrime 167 (by norm_num) (by decide) (by decide) 150967 middle (by decide)
    exact (by decide : 113 ≠ 167) (uniqueSupplier 3 Nat.prime_three (by decide) (by decide)
      113 left 167 right (by decide) (by decide))
