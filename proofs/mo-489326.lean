import OMAStatements.S_mo_489326
open CategoryTheory

-- Counterexample: identity vs constant-bottom functor on the preorder category Prop (no map True to False).
-- Converse: pick the unique maps into each G.obj x; aesop_cat handles naturality and uniqueness.
theorem OMA.solution : type_of% @OMA.S_mo_489326.main :=
  ⟨⟨_, _, _, _, 𝟭 Prop, (Functor.const _).obj ⊥, ⟨fun η => (η.app ⊤).le ⟨⟩⟩⟩, fun _ _ _ _ _ _ h =>
    have u x y := (h x y).some
    ⟨⟨⟨{app := fun _ => default}⟩, by aesop_cat⟩⟩⟩
