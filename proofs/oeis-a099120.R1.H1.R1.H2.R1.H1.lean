import OMAReductions.R_oeis_a099120_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a099120

theorem OMA.solution : OMA.R_oeis_a099120_R1_H1_R1_H2_R1.H1 := by
  intro k hk1 hk24 ⟨m, hm⟩ hnk hnk1 hex
  subst hm
  have hm1 : 1 ≤ m := by omega
  have hm11 : m ≤ 11 := by omega
  interval_cases m
  · exact False.elim (hnk (by norm_num))
  · exact False.elim (hnk1 (by norm_num))
  · exact False.elim (hnk1 (by norm_num))
  · obtain ⟨p, q, hp, hq, hp2, hq2, hpq_dvd, _⟩ := hex
    have hp_le : p ≤ 2 := by nlinarith [Nat.le_of_dvd (by norm_num) hp2]
    have hp_ge : 2 ≤ p := hp.two_le
    have hp_eq : p = 2 := by omega
    have hq_le : q ≤ 3 := by nlinarith [Nat.le_of_dvd (by norm_num) hq2]
    have hq_ge : 2 ≤ q := hq.two_le
    have hq_eq : q = 3 := by
      interval_cases q
      · norm_num at hq2
      · rfl
    rw [hp_eq, hq_eq] at hpq_dvd
    have h4_mem : 4 ∈ {x : ℕ | 1 ≤ x ∧ 8 ∣ x.factorial} := ⟨by norm_num, by decide⟩
    have hk_le4 : kempner (4 + 4) ≤ 4 := Nat.sInf_le h4_mem
    have hk_ge1 : 1 ≤ kempner (4 + 4) := (Nat.sInf_mem ⟨4, h4_mem⟩).1
    have h6_le : 6 ≤ kempner (4 + 4) := Nat.le_of_dvd (by omega) hpq_dvd
    omega
  · exact False.elim (hnk1 (by norm_num))
  · exact False.elim (hnk1 (by norm_num))
  · obtain ⟨_, q, _, hq, _, hq2, _, _⟩ := hex
    have hq_le : q ≤ 3 := by nlinarith [Nat.le_of_dvd (by norm_num) hq2]
    have hq_ge : 2 ≤ q := hq.two_le
    interval_cases q <;> norm_num at hq2
  · exact False.elim (hnk1 (by norm_num))
  · exact False.elim (hnk1 (by norm_num))
  · obtain ⟨_, q, _, hq, _, hq2, _, _⟩ := hex
    have hq_le : q ≤ 4 := by nlinarith [Nat.le_of_dvd (by norm_num) hq2]
    have hq_ge : 2 ≤ q := hq.two_le
    interval_cases q <;> (try norm_num at hq) <;> (try norm_num at hq2)
  · exact False.elim (hnk1 (by norm_num))
