import OMAStatements.S_mo_446891
import Mathlib

open OMA.S_mo_446891

theorem OMA.solution : type_of% @OMA.S_mo_446891.main := by
  intro G _ _ σ hσ
  refine ⟨?_, fun x => ⟨(⟨x + σ x, ?_⟩, ⟨x - σ x, ?_⟩), ?_⟩, fun x hx => ?_, fun z => ?_, ⟨QuotientAddGroup.quotientKerEquivRange _⟩⟩
  · ext; simp [addition, AddSubgroup.mem_sup]
  · simp [fixed, hσ x, add_comm]
  · simp [antiFixed, hσ x]
  · simp [addition]
  · simp [fixed, antiFixed, sub_eq_zero] at hx; simpa [hx.1] using hx.2
  · simp [addition, add_eq_zero_iff_eq_neg]
