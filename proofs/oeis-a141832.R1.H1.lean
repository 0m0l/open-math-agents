import OMAReductions.R_oeis_a141832_R1
import Mathlib.Tactic

open OMA.S_oeis_a141832

private lemma part1 (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 50) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact ⟨1, by omega, by omega, by decide, by decide⟩
  · exact ⟨1, by omega, by omega, by decide, by decide⟩
  · exact ⟨1, by omega, by omega, by decide, by decide⟩
  · exact ⟨1, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨2, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨2, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨2, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨4, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨3, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨4, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨4, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨4, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨5, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨6, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨8, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨8, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩

private lemma part2 (n : ℕ) (h1 : 51 ≤ n) (h2 : n ≤ 100) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨9, by omega, by omega, by decide, by decide⟩
  · exact ⟨10, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨12, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨10, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨11, by omega, by omega, by decide, by decide⟩
  · exact ⟨12, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨12, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨15, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨13, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨14, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨14, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨15, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨16, by omega, by omega, by decide, by decide⟩
  · exact ⟨33, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨17, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩

private lemma part3 (n : ℕ) (h1 : 101 ≤ n) (h2 : n ≤ 150) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact ⟨18, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨18, by omega, by omega, by decide, by decide⟩
  · exact ⟨27, by omega, by omega, by decide, by decide⟩
  · exact ⟨22, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨19, by omega, by omega, by decide, by decide⟩
  · exact ⟨31, by omega, by omega, by decide, by decide⟩
  · exact ⟨21, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨22, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨20, by omega, by omega, by decide, by decide⟩
  · exact ⟨21, by omega, by omega, by decide, by decide⟩
  · exact ⟨22, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨21, by omega, by omega, by decide, by decide⟩
  · exact ⟨21, by omega, by omega, by decide, by decide⟩
  · exact ⟨22, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨55, by omega, by omega, by decide, by decide⟩
  · exact ⟨22, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨27, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨23, by omega, by omega, by decide, by decide⟩
  · exact ⟨26, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨24, by omega, by omega, by decide, by decide⟩
  · exact ⟨31, by omega, by omega, by decide, by decide⟩
  · exact ⟨24, by omega, by omega, by decide, by decide⟩
  · exact ⟨27, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨31, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨31, by omega, by omega, by decide, by decide⟩
  · exact ⟨26, by omega, by omega, by decide, by decide⟩
  · exact ⟨25, by omega, by omega, by decide, by decide⟩
  · exact ⟨41, by omega, by omega, by decide, by decide⟩
  · exact ⟨31, by omega, by omega, by decide, by decide⟩
  · exact ⟨26, by omega, by omega, by decide, by decide⟩
  · exact ⟨29, by omega, by omega, by decide, by decide⟩

theorem OMA.solution : OMA.R_oeis_a141832_R1.H1 := by
  intro n h2 h150
  if hc1 : n ≤ 50 then exact part1 n h2 hc1
  else if hc2 : n ≤ 100 then exact part2 n (by omega) hc2
  else exact part3 n (by omega) h150
