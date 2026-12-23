import OMAStatements.S_mo_477774
import Mathlib
-- Credit: @pankajarm

namespace OMA.X477774

open OMA.S_mo_477774

lemma pb_ext {X Y : Type} {R S : ParBij X Y} (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
  obtain ⟨r, _, _⟩ := R
  obtain ⟨s, _, _⟩ := S
  have : r = s := funext fun x => funext fun y => propext (h x y)
  subst this
  rfl

lemma idem_rel {X Y Z : Type} (R : ParBij X Y) (S : ParBij X Z) (x x' : X) :
    (pbComp (pbComp R (pbDagger R)) (pbComp S (pbDagger S))).rel x x' ↔
      x = x' ∧ (∃ y, R.rel x y) ∧ ∃ z, S.rel x z := by
  constructor
  · rintro ⟨x'', ⟨y, h1, h2⟩, ⟨z, h3, h4⟩⟩
    have e1 : x = x'' := R.injective _ _ _ h1 h2
    have e2 : x'' = x' := S.injective _ _ _ h3 h4
    subst e1; subst e2
    exact ⟨rfl, ⟨y, h1⟩, ⟨z, h3⟩⟩
  · rintro ⟨rfl, ⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨x, ⟨y, hy, hy⟩, ⟨z, hz, hz⟩⟩

theorem sol : type_of% @OMA.S_mo_477774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R; apply pb_ext; intro x y
    constructor
    · rintro ⟨y', rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  · intro X Y R; apply pb_ext; intro x y
    constructor
    · rintro ⟨y', h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  · intro W X Y Z R S T; apply pb_ext; intro w z
    constructor
    · rintro ⟨y, ⟨x, h1, h2⟩, h3⟩; exact ⟨x, h1, y, h2, h3⟩
    · rintro ⟨x, h1, y, h2, h3⟩; exact ⟨y, ⟨x, h1, h2⟩, h3⟩
  · intro X Y R; apply pb_ext; intro x y; exact Iff.rfl
  · intro X; apply pb_ext; intro x y; exact eq_comm
  · intro X Y Z R S; apply pb_ext; intro z x
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h2, h1⟩
    · rintro ⟨y, h2, h1⟩; exact ⟨y, h1, h2⟩
  · intro X Y R; apply pb_ext; intro x y
    constructor
    · rintro ⟨x', ⟨y', h1, h2⟩, h3⟩
      have : y = y' := R.functional _ _ _ h3 h2
      subst this; exact h1
    · intro h; exact ⟨x, ⟨y, h, h⟩, h⟩
  · intro X Y Z R S; apply pb_ext; intro x x'
    rw [idem_rel, idem_rel]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩

end OMA.X477774

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := OMA.X477774.sol
