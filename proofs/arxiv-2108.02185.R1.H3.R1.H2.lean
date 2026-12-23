import OMAReductions.R_arxiv_2108_02185_R1_H3_R1
import Mathlib
open MeasureTheory Finset OMA.S_arxiv_2108_02185

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1_H3_R1.H2 := by
  intro n d s f hd h
  have lt : #(univ : Finset (Fin s × Fin (d-1))) < (univ.image f).card * 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have eq : s*(d-1) + s = s*d := by
      rw [← Nat.mul_succ, show (d-1).succ = d by omega]
    have ge := Nat.mul_le_mul_left s hd
    omega
  obtain ⟨z,hz,hlt⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f := f) lt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have pos : 0 < #{j | f j = f x} :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact ⟨f x,by omega⟩
