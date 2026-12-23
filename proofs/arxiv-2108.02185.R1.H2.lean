import OMAReductions.R_arxiv_2108_02185_R1
import Mathlib
open MeasureTheory Finset OMA.S_arxiv_2108_02185

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1.H2 := by
  intro n e δ D hδ hD h0 ball U
  by_contra! hU
  let f := fun T : Finset (Fin n) => e T - (1+δ)*(T.card:ℝ)
  obtain ⟨S,_,best⟩ := exists_max_image univ f univ_nonempty
  have ps : 0 < f S := (sub_pos.mpr hU).trans_le (best U (mem_univ _))
  have ne : S.Nonempty := by
    by_contra! hem
    simp [hem,f,h0] at ps
  obtain ⟨r,large,balls⟩ := ball
  obtain ⟨B,hb,bd⟩ := balls S ne
  have growth (i : ℕ) (hi : i ≤ r) : (1+δ/D)^i ≤ ((B i).card:ℝ) := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact_mod_cast card_pos.mpr hb
    | succ i ih =>
      obtain ⟨sub,loss⟩ := bd i hi
      have mx := best (S \ B i) (mem_univ _)
      unfold f at mx
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at mx
      rw [pow_succ]
      apply le_trans (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi)) (by positivity))
      apply le_of_mul_le_mul_right _ hD
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ hD.ne']
      linarith only [mx,loss]
  have upper : (B r).card ≤ n := by simpa using card_le_univ (B r)
  exact (not_le_of_gt large) ((growth r le_rfl).trans (Nat.cast_le.mpr upper))
