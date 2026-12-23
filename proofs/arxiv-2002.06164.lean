import OMAStatements.S_arxiv_2002_06164
import Mathlib

open OMA.S_arxiv_2002_06164

theorem OMA.key (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    aeColoopless (hat σ) + 1 = aeLoopless σ := by
  unfold aeColoopless aeLoopless hat
  rw [Finset.card_filter, Finset.card_filter]
  have h1 : (∑ i, if (σ * (finRotate (m+1))⁻¹) i < i then 1 else 0)
      = ∑ j, if σ j < finRotate (m+1) j then 1 else 0 := by
    rw [← Equiv.sum_comp (finRotate (m+1))]
    simp [Equiv.Perm.mul_apply]
  rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h2 : ∀ i : Fin m, (σ i.castSucc < finRotate (m+1) i.castSucc) ↔ σ i.castSucc ≤ i.castSucc := by
    intro i
    rw [Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
    omega
  simp only [h2, finRotate_last, Fin.le_last, if_true]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨OMA.key m, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    have := OMA.key m σ
    omega
  · intro σ _ τ _ h
    simpa [hat] using h
  · intro τ hτ
    simp only [Set.mem_setOf_eq] at hτ
    refine ⟨τ * finRotate (m+1), ?_, ?_⟩
    · have := OMA.key m (τ * finRotate (m+1))
      simp only [Set.mem_setOf_eq]
      simp only [hat, mul_inv_cancel_right] at this
      omega
    · simp [hat]
