import OMAStatements.S_mo_439747

/-!
Source: https://mathoverflow.net/questions/439747
Credit: @Kay0k1

Split inertia model with additive wild group and cyclic tame generator acting by T: the restriction of every abelian character kills T minus identity, and conversely every invariant character extends for a given semidirect product law. No identification of local field inertia.
-/

open OMA.S_mo_439747

theorem OMA.solution : type_of% @OMA.S_mo_439747.main := by
  intro W A _ _ T f z
  constructor
  · intro h
    refine ⟨fun x _ => f x, fun x => rfl, ?_⟩
    intro x y n m
    change f (x + T n y) = f x + f y
    rw [map_add, sub_eq_zero.mp (by rw [← map_sub]; exact h n y : f (T n y) - f y = 0)]
  · rintro ⟨F,e,h⟩ n x
    have a := h 0 x n 0

    have c := h (T n x) 0 0 n


    simp [z,e] at a c
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel (by rw [← c,a,add_comm] : f (T n x) + F 0 n = f x + F 0 n)
