import OMAStatements.S_mo_421021

/-!
Source: https://mathoverflow.net/questions/421021
Credit: @Kay0k1

Discrete one-colour unary operads (monoids), linear trees through length two. Maps preserving the two edge faces, composition face and unit are exactly maps induced by a unique monoid homomorphism. This is a truncated full-faithfulness result, not an infinity-category equivalence.
-/

open CategoryTheory OMA.S_mo_421021

theorem OMA.solution : type_of% @OMA.S_mo_421021.main := by
  intro M N _ _ f g
  constructor
  · rintro ⟨hu, hl, hr, hm⟩
    let h : M →* N := { toFun := f, map_one' := hu, map_mul' := fun x y => by rw [hm x y, hl, hr] }
    refine ⟨h, ⟨fun _ => rfl, fun x y => Prod.ext (hl x y) (hr x y)⟩, ?_⟩
    intro k hk
    exact MonoidHom.ext (fun x => (hk.1 x).symm)
  · rintro ⟨h, ⟨hf,hg⟩, _⟩
    simp [hf,hg]
