import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1
import Mathlib

open Finset Arxiv.«2607.08366»

/-! Split at the least N in the window. -/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, 256 ≤ N → N < 504 → N = 256 → ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A → (1 : ZMod N) ∈ A → ¬ IsValidMod A
def H2 : Prop := ∀ N : ℕ, 256 ≤ N → N < 504 → N ≠ 256 → ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A → (1 : ZMod N) ∈ A → ¬ IsValidMod A
theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H1 := by
  intro hA hB N h256 h504
  by_cases h : N = 256
  · exact hA N h256 h504 h
  · exact hB N h256 h504 h
end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H1_R1
