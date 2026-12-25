import OMAStatements.S_mo_271035
import Mathlib

-- Problem: mo-271035
-- Upstream: https://mathoverflow.net/questions/271035
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_271035.main := by
  constructor
  · intro A _ L
    constructor
    · intro h B _ d hd φ hk
      have hn : φ L ≠ 0 := fun e => h d hd (hk L e)
      exact ⟨hn, by simpa only [map_neg, neg_ne_zero] using hn⟩
    · intro h n hn
      let φ : A →+ A :=
        { toFun := fun x => n • x
          map_zero' := nsmul_zero n
          map_add' := fun x y => nsmul_add x y n }
      exact (h A n hn φ (fun _ e => e)).1
  · intro V₁ _ V₂ _ V₃ _ f g hf hg
    constructor
    · rintro ⟨h₁, h₃⟩
      have hz (x : V₂) : x = 0 := by
        obtain ⟨y, rfl⟩ := hg x (h₃.elim _ _)
        rw [h₁.elim y 0, map_zero]
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    · intro h₂
      exact ⟨fun _ _ => hf (h₂.elim _ _)⟩
