import OMAStatements.S_arxiv_2512_03250
import Mathlib

namespace OMA_Helpers

open OMA.S_arxiv_2512_03250

lemma neg_sum_le (k : ℕ) (g b : Fin k → ℕ) (h : ∀ i : Fin k, b i = 0 → 1 ≤ g i) :
    -(∑ i : Fin k, (b i : ℤ)) ≤ ∑ i : Fin k, negChiComponent (g i) (b i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h i
  unfold negChiComponent
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_03250.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA_Helpers.neg_sum_le, ?_, ⟨0, 0, ?_⟩, ?_, ?_, ?_⟩
  · intros
    constructor <;> linarith
  · intros
    ring
  · intros
    constructor <;> linarith
  · intros
    linarith
  · intro k g b c1Sigma sigmaSq selflink tauXiBar h h1 h2
    have h3 := OMA_Helpers.neg_sum_le k g b h
    linarith
  · norm_num [OMA.S_arxiv_2512_03250.negChiComponent]
  · norm_num [OMA.S_arxiv_2512_03250.negChiComponent]
  · norm_num [OMA.S_arxiv_2512_03250.negChiComponent]
  · intro k g b tauXiBar h negChi' h'
    exact h.le.trans h'
