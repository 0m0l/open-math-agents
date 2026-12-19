import OMAStatements.S_arxiv_1809_01279
import Mathlib

open Polynomial OMA.S_arxiv_1809_01279

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w hw T T' π
  have hne : i ≠ j := by
    intro h; rw [h] at hij; omega
  have mul : ∀ m m' : Fin n → ℕ, weightPolynomial z m * weightPolynomial z m' =
      weightPolynomial z (fun k => m k + m' k) := by
    intro m m'
    simp only [weightPolynomial, ← Finset.prod_mul_distrib, ← pow_add]
  refine ⟨fun hs => ?_, fun hs => ⟨?_, ?_, ?_⟩⟩
  · funext a
    simp only [T', T]
    congr 1
    funext k
    simp [reflectedWeights, hs]
  · simp only [T', T, π, mul]
    congr 1
    funext k
    simp [reflectedWeights, hs]
  · simp only [T', T, π, mul]
    congr 1
    funext k
    simp only [reflectedWeights, if_neg hs, if_neg (Ne.symm hne), if_true]
    have := hw hs k
    unfold shift
    split_ifs <;> omega
  · intro a hai haj
    simp only [T', T]
    congr 1
    funext k
    simp only [reflectedWeights, if_neg hs, if_neg hai, if_neg haj]

