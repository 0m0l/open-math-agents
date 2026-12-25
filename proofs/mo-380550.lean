import OMAStatements.S_mo_380550

/-!
Source: https://mathoverflow.net/questions/380550
Credit: @Kay0k1

Split extension criterion at the level of functorial Brauer groups: given restriction and retraction homomorphisms composing to identity, restriction is injective and its image complements the reverse kernel. No construction of a Henselization retraction.
-/

open OMA.S_mo_380550

theorem OMA.solution : type_of% @OMA.S_mo_380550.main := by
  intro B C i j f g h
  refine ⟨Function.LeftInverse.injective h, ?_⟩
  intro y
  refine ⟨g y, ?_, ?_⟩
  · change g (y - f (g y)) = 0
    rw [map_sub, h, sub_self]
  · intro x hx
    change g (y - f x) = 0 at hx
    rw [map_sub, h, sub_eq_zero] at hx
    exact hx.symm
