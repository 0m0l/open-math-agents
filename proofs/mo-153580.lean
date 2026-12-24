import OMAStatements.S_mo_153580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153580.main := by
  intro Q A X _ _ _ ι K γ a Y Ygen mt H hYg hmt hconj
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with
      | h u =>
        obtain ⟨x, c⟩ := u
        obtain ⟨y, hy, hyx⟩ := hw
        obtain ⟨q, k, hk, hx, hc⟩ := Quotient.exact hyx
        refine Set.mem_iUnion.2 ⟨⟨k, hk⟩, y, hy, ?_⟩
        apply Quotient.sound
        refine ⟨q, 1, K.one_mem, hx, ?_⟩
        simp only at hc ⊢
        rw [hc]
        simp [mul_assoc]
    · intro hz
      obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
      refine ⟨Quotient.mk (OMA.S_mo_153580.uniformSetoid (X := X) ι
        (OMA.S_mo_153580.commonLevel K γ)) (y, a * k), ⟨y, hy, ?_⟩, rfl⟩
      apply Quotient.sound
      exact ⟨1, k, k.2, by simp, by simp⟩
  · intro k y hyg x b hp
    obtain ⟨q, l, hl, hx, hb⟩ := Quotient.exact hp
    simp only at hx hb
    refine ⟨q⁻¹, ⟨l⁻¹, K.inv_mem hl⟩, ?_, ?_, ?_⟩
    · rw [hx, ← mul_smul]; simp
    · rw [hb, map_inv]; group
    · have hxy : x = q⁻¹ • y := by rw [hx, ← mul_smul]; simp
      rw [hxy, hconj, hmt y hyg]
