import OMAStatements.S_mo_153580
import Mathlib

open OMA.S_mo_153580 in
theorem OMA.solution : type_of% @OMA.S_mo_153580.main := by
  intro Q A X _ _ _ ι K γ a Y Ygen mt H _ hgen hequiv
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with
      | h u =>
        obtain ⟨x, b⟩ := u
        obtain ⟨y, hy, hyx⟩ := hw
        have hr : uniformRel ι K (y, a) (x, b) := Quotient.exact (s := uniformSetoid ι K) hyx
        obtain ⟨q, k, hk, hx, hb⟩ := hr
        simp only at hx hb
        refine Set.mem_iUnion.2 ⟨⟨k, hk⟩, y, hy, ?_⟩
        show point ι K y (a * k * γ) = point ι K x (b * γ)
        exact Quotient.sound (s := uniformSetoid ι K) ⟨q, 1, K.one_mem, hx, by rw [hb]; group⟩
    · intro hz
      obtain ⟨⟨k, hk⟩, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
      refine ⟨Quotient.mk _ (y, a * k), ⟨y, hy, ?_⟩, rfl⟩
      show point ι K y a = point ι K y (a * k)
      exact Quotient.sound (s := uniformSetoid ι K) ⟨1, k, hk, by simp, by simp⟩
  · intro k y hy x b h
    have hr : uniformRel ι K (y, a * k * γ) (x, b) :=
      Quotient.exact (s := uniformSetoid ι K) h.symm
    obtain ⟨q, l, hl, hx, hb⟩ := hr
    simp only at hx hb
    refine ⟨q, ⟨l, hl⟩, hx, hb, ?_⟩
    rw [hx, hequiv, hgen y hy]
