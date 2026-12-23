import Mathlib

/-!
# Free monoid in the rank omega case: the formula I + X ⊗ (I + X ⊗ (I + ...)) can fail

Source: https://mathoverflow.net/questions/262993

The asker works in a complete and cocomplete monoidal category whose tensor product commutes with
filtered colimits in each variable, and asks about the countable construction of the free monoid on
an object `X` alluded to in the introduction of Lack's note on free monoids, namely
`I + X ⊗ (I + X ⊗ (I + X ⊗ (...)))`: the colimit of the countable chain

  `I → I + X ⊗ I → I + X ⊗ (I + X ⊗ I) → ...`

whose first map is the coproduct inclusion and whose later maps are `𝟙 + X ◁ (previous map)`.

Answer formalized here: under exactly these hypotheses the colimit of this chain is in general NOT
the free monoid on `X`; some extra hypothesis (such as the tensor product distributing over binary
coproducts) is needed. The statement below is the negation of the claim that, for every such
category and every `X`, the colimit `geomSeries X` of the chain carries a monoid structure and a
map `ι : X ⟶ geomSeries X` with the universal property of the free monoid on `X`.

(Witness used in the proof: the category of types with the cocartesian monoidal structure
`⊗ = ⨿`, `I = ⊥`. There every object is a monoid in exactly one way, so the free monoid on `X` is
`X` itself, while the chain above for `X = PUnit` has colimit a countably infinite set.)
-/

namespace OMA.S_mo_262993

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

/-- The truncations `I`, `I + X ⊗ I`, `I + X ⊗ (I + X ⊗ I)`, ... of `I + X ⊗ (I + X ⊗ (...))`. -/
noncomputable def stage {C : Type*} [Category C] [MonoidalCategory C] [HasBinaryCoproducts C]
    (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => 𝟙_ C ⨿ (X ⊗ stage X n)

/-- The connecting maps of the chain: the coproduct inclusion, then `𝟙 + X ◁ (previous map)`. -/
noncomputable def stageMap {C : Type*} [Category C] [MonoidalCategory C] [HasBinaryCoproducts C]
    (X : C) : (n : ℕ) → (stage X n ⟶ stage X (n + 1))
  | 0 => coprod.inl
  | n + 1 => coprod.map (𝟙 (𝟙_ C)) (X ◁ stageMap X n)

/-- The colimit `I + X ⊗ (I + X ⊗ (I + ...))` of the chain. -/
noncomputable def geomSeries {C : Type*} [Category C] [MonoidalCategory C] [HasBinaryCoproducts C]
    [HasColimitsOfShape ℕ C]
    (X : C) : C :=
  colimit (Functor.ofSequence (stageMap X))

/-- The formula `I + X ⊗ (I + X ⊗ (...))` does not compute free monoids in general, even in a
complete and cocomplete monoidal category whose tensor product preserves filtered colimits in each
variable. -/
theorem main : ¬ ∀ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] [HasLimits C]
    [HasColimits C],
    (∀ Y : C, PreservesFilteredColimits (tensorLeft Y)) →
    (∀ Y : C, PreservesFilteredColimits (tensorRight Y)) →
    ∀ X : C, ∃ (_ : MonObj (geomSeries X)) (ι : X ⟶ geomSeries X),
      ∀ (M : C) [MonObj M] (f : X ⟶ M), ∃! g : geomSeries X ⟶ M, IsMonHom g ∧ ι ≫ g = f := by
  sorry

end OMA.S_mo_262993
