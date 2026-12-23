import OMAStatements.S_arxiv_2405_19090
import Mathlib

open OMA.S_arxiv_2405_19090 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b dimHalf eps hkh hd hb
  subst hb
  simp only [conformalWeight, unitarityThreshold, hd]
  fin_cases eps
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring
