import OMAReductions.R_Green31_green_31_variants_zmod_p_R2
import Mathlib

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R2.H2 := by
  intro p hp T hT
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ZMod p × ZMod p => x.1 - x.2)
      (T.offDiag : Set (ZMod p × ZMod p)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Finset.mem_coe, Finset.mem_offDiag] at hab hcd h
    rcases hT a hab.1 c hcd.1 d hcd.2.1 b hab.2.1 (by linear_combination h) with ⟨e1, e2⟩ | ⟨e1, _⟩
    · rw [e1, e2]
    · exact absurd e1 hab.2.2
  have hcard := Finset.card_le_card (s := T.offDiag.image fun x : ZMod p × ZMod p => x.1 - x.2)
    (t := (Finset.univ : Finset (ZMod p)).erase 0) fun z hz => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_offDiag] at hab
      simp [sub_eq_zero, hab.2.2]
  rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  have h4 : (T.card : ℝ) * T.card ≤ ((p - 1 : ℕ) : ℝ) + T.card := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp hcard
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h4
  have hsq : |(T.card : ℝ) - 1| ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith [le_abs_self ((T.card : ℝ) - 1)]
