import OMAReductions.R_mo_301581_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_301581_R1_H2_R1_H2_R1.H1 := by
  have cb0 : Nat.centralBinom 0 = 1 := by decide
  have cb1 : Nat.centralBinom 1 = 2 := by decide
  have cb2 : Nat.centralBinom 2 = 6 := by decide
  have cb3 : Nat.centralBinom 3 = 20 := by decide
  have cb4 : Nat.centralBinom 4 = 70 := by decide
  have cb5 : Nat.centralBinom 5 = 252 := by decide
  have cb6 : Nat.centralBinom 6 = 924 := by decide
  have cb7 : Nat.centralBinom 7 = 3432 := by decide
  intro n hgt hle _ _
  interval_cases n
  · exact ⟨12, 98, 0, 5, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨0, 100, 0, 0, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨1, 100, 0, 0, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨1, 100, 0, 1, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨1, 100, 1, 1, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨2, 100, 0, 0, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨2, 100, 0, 1, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨1, 100, 0, 2, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨23, 97, 0, 4, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨4, 81, 0, 7, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨3, 100, 0, 0, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨3, 100, 0, 1, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨34, 94, 0, 3, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨8, 95, 0, 6, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
  · exact ⟨21, 93, 0, 6, by simp only [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7]; norm_num⟩
