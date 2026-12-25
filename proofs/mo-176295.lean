import OMAStatements.S_mo_176295
import Mathlib

open OMA.S_mo_176295

theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  intro E K _ t ht hf
  refine ⟨fun x a h => hf a (congrArg Prod.snd h), fun a => ⟨(false, a), rfl⟩,
    ?_, ⟨(0, 1), by simp, by simp [prodQuad]⟩, ?_⟩
  · rintro ⟨b, a⟩ ⟨c, d⟩
    cases b <;> cases c <;> simp [down, OMA.S_mo_176295.flip] <;> grind
  intro s h₂ hs
  have hm : ∀ x y : K × K, sheets s (prodQuad (s*s) x y) =
      ((sheets s x).1 * (sheets s y).1, (sheets s x).2 * (sheets s y).2) := by
    intro x y
    ext <;> simp [sheets, prodQuad] <;> ring
  let inv : K × K → K × K := fun y => ((y.1 + y.2) / 2, (y.1 - y.2) / (2*s))
  have hl : Function.LeftInverse inv (sheets s) := by
    intro x
    ext <;> simp [inv, sheets] <;> field_simp <;> ring
  refine ⟨hm, ?_, ?_⟩
  · intro y
    refine ⟨inv y, ?_, fun x hx => by rw [← hx, hl x]⟩
    ext <;> simp [inv, sheets] <;> field_simp <;> ring
  · intro x hx
    have h := hm x x
    rw [hx] at h
    have hz : (sheets s x).1 = 0 ∧ (sheets s x).2 = 0 := by
      simpa [sheets, eq_comm] using h.symm
    apply hl.injective
    exact Prod.ext (by simpa [sheets] using hz.1) (by simpa [sheets] using hz.2)
