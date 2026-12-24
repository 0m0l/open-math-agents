import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

private theorem hp_26553413 : Nat.Prime 26553413 := by norm_num
private theorem hp_27133781 : Nat.Prime 27133781 := by norm_num
private theorem hp_27384353 : Nat.Prime 27384353 := by norm_num
private theorem hp_27804629 : Nat.Prime 27804629 := by norm_num
private theorem hp_27888997 : Nat.Prime 27888997 := by norm_num
private theorem hp_28058213 : Nat.Prime 28058213 := by norm_num
private theorem hp_29084513 : Nat.Prime 29084513 := by norm_num
private theorem hp_29344673 : Nat.Prime 29344673 := by norm_num
private theorem hp_29604517 : Nat.Prime 29604517 := by norm_num
private theorem hp_29691617 : Nat.Prime 29691617 := by norm_num

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hp hm
  have hk1 : 644 ≤ n / 8 := by omega
  have hk2 : n / 8 ≤ 681 := by omega
  have hneq : n = 8 * (n / 8) + 1 := by omega
  rw [hneq] at hp ⊢
  set k := n / 8
  clear_value k
  interval_cases k
  · exact ⟨2, by omega, by omega, hp_26553413⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by omega, by omega, hp_27133781⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by omega, by omega, hp_27384353⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, by omega, by omega, hp_27804629⟩
  · exact ⟨6, by omega, by omega, hp_27888997⟩
  · norm_num at hp
  · exact ⟨2, by omega, by omega, hp_28058213⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by omega, by omega, hp_29084513⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨28, by omega, by omega, hp_29344673⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by omega, by omega, hp_29604517⟩
  · exact ⟨4, by omega, by omega, hp_29691617⟩
