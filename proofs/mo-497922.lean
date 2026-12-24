import OMAStatements.S_mo_497922
import Mathlib

open OMA.S_mo_497922 in
theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨(1, 0), (1, 2), by simp [primitive], by simp [primitive], by simp [det], by simp [det], ?_⟩
  rintro a ⟨⟨hnn, h1, h2⟩, hne, hext⟩
  simp at h1 h2
  have e3 : a 1 = a 3 := by linarith
  have e2 : a 0 = a 2 := by linarith
  by_cases ha0 : a 0 = 0
  · left
    refine ⟨ha0, by linarith, ?_, ?_⟩
    · rcases (hnn 1).lt_or_eq with h | h
      · exact h
      · exfalso; apply hne; funext i; fin_cases i <;> simp <;> linarith
    · rcases (hnn 1).lt_or_eq with h | h
      · linarith
      · exfalso; apply hne; funext i; fin_cases i <;> simp <;> linarith
  · by_cases ha1 : a 1 = 0
    · right
      refine ⟨ha1, by linarith, lt_of_le_of_ne (hnn 0) (Ne.symm ha0), by linarith [lt_of_le_of_ne (hnn 0) (Ne.symm ha0)]⟩
    · exfalso
      let b : Edges := ![a 0, 0, a 0, 0]
      let c : Edges := ![0, a 1, 0, a 1]
      have hb : nef (1, 0) (1, 2) b := ⟨fun i => by fin_cases i <;> simp [b, hnn 0], by simp [b], by simp [b]⟩
      have hc : nef (1, 0) (1, 2) c := ⟨fun i => by fin_cases i <;> simp [c, hnn 1], by simp [c], by simp [c]⟩
      have hbc : b + c = a := by
        funext i; fin_cases i <;> simp [b, c] <;> linarith
      obtain ⟨t, -, ht⟩ := hext b c hb hc hbc
      have k1 := congrFun ht 1
      have k0 := congrFun ht 0
      simp [b] at k1 k0
      rcases k1 with k1 | k1
      · subst k1; simp at k0; exact ha0 k0
      · exact ha1 k1
