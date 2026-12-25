import OMAStatements.S_mo_341710
import Mathlib

open OMA.S_mo_341710

theorem OMA.solution : type_of% @OMA.S_mo_341710.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E a ht
    exact ⟨fun e => le_of_lt (ht e), fun e => by have := ht e; linarith,
      ⟨le_rfl, fun e => by have := ht e; linarith⟩⟩
  · intro E a cD ⟨hc, ha⟩
    exact ⟨le_of_eq hc, fun e => le_of_lt (ha e)⟩
  · intro E inD aXD aD aX htD hinv hout hsm
    have hplt : isPLT aXD 1 := by
      refine ⟨rfl, fun e => ?_⟩
      by_cases h : inD e
      · exact (hinv e h).mpr (by have := htD e; linarith)
      · rw [hout e h]; have := hsm e h; linarith
    exact ⟨hplt, le_of_eq hplt.1, fun e => le_of_lt (hplt.2 e)⟩
  · intro n m hn
    refine ⟨?_, by unfold blowupDisc; norm_num, by unfold blowupDisc; norm_num,
      by unfold blowupDisc; norm_num⟩
    intro hm; subst hm
    unfold blowupDisc
    have hnz : (2 : ℚ) ≤ n := by exact_mod_cast hn
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  · refine ⟨?_, by unfold cuspDisc; norm_num, ?_, by unfold cuspDisc; norm_num,
      by unfold cuspDisc; norm_num⟩
    · intro i; fin_cases i <;> unfold cuspDisc <;> norm_num
    · intro c hc
      constructor
      · intro h
        have h2 := h 2
        unfold cuspDisc at h2
        linarith
      · intro hle i
        fin_cases i <;> unfold cuspDisc <;> linarith
  · intro R _ x y1 x2 y3
    exact ⟨by ring, by ring, by ring, by ring⟩
