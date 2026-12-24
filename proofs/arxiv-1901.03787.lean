import OMAStatements.S_arxiv_1901_03787
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw
  simp only [OMA.S_arxiv_1901_03787.Admissible, OMA.S_arxiv_1901_03787.Above] at *
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Finsupp.mapRange_apply]
    exact min_le_left _ _
  · refine ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - w.1, ?_, ?_, ?_⟩
    · intro i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply]
      omega
    · ext i
      have := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply]
      omega
    · ext i
      have := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply]
      omega
  · rintro x hx ⟨mv, hmv, h1, h2⟩
    refine ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - x.1, ?_, ?_, ?_⟩
    · intro i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply]
      omega
    · ext i
      have := hw i
      have := hx i
      have := hmv i
      have e1 := congrArg (fun g => g i) h1
      have e2 := congrArg (fun g => g i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply] at e1 e2 ⊢
      omega
    · ext i
      have := hw i
      have := hx i
      have := hmv i
      have e1 := congrArg (fun g => g i) h1
      have e2 := congrArg (fun g => g i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply] at e1 e2 ⊢
      omega
