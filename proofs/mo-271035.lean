import OMAStatements.S_mo_271035
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_271035

theorem OMA.solution : type_of% @OMA.S_mo_271035.main := by
  constructor
  · intro A _ L
    constructor
    · intro h B _ d hd φ hker
      have hL : φ L ≠ 0 := fun hz => h d hd (hker L hz)
      refine ⟨hL, ?_⟩
      intro hz
      apply hL
      rw [map_neg] at hz
      simpa using congrArg Neg.neg hz
    · intro h n hn
      exact (h A n hn (nsmulAddMonoidHom n) (fun _ hx => hx)).1
  · intro V₁ _ V₂ _ V₃ _ f g hf hex
    constructor
    · rintro ⟨h₁, h₃⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, hx⟩ := hex a (h₃.elim (g a) 0)
      obtain ⟨y, hy⟩ := hex b (h₃.elim (g b) 0)
      exact hx.symm.trans ((congrArg f (h₁.elim x y)).trans hy)
    · intro h₂
      exact ⟨fun a b => hf (h₂.elim (f a) (f b))⟩
