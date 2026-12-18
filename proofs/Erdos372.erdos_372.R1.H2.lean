import OMAReductions.R_Erdos372_erdos_372_R1
import Mathlib
theorem OMA.solution : OMA.R_Erdos372_erdos_372_R1.H2 := by
  intro k
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨A, hc, hp, hd⟩ := ih
    have g (a) (h : a ∈ A) : a ∣ ∏ a ∈ A, a := Finset.dvd_prod_of_mem _ h
    have := Finset.prod_pos hp
    generalize ∏ a ∈ A, a = M at *
    refine ⟨insert M (A.image (· + M)), ?_, by simp [this], fun x hx y hy h => ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective _), hc]
      simpa using fun h => lt_irrefl 0 (hp 0 h)
    simp at hx hy
    rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
    · omega
    · simpa using g b hb
    · have := hp a ha; omega
    have := hd a ha b hb (by omega)
    rw [show b + M - (a + M) = b - a by omega]
    exact dvd_add this (this.trans (g a ha))
