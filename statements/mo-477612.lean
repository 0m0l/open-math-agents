import Mathlib.CategoryTheory.Adjunction.FullyFaithful

namespace OMA.S_mo_477612

open CategoryTheory

/-- Universal property of a commutative pullback square in a category `C`:
`top ≫ right = left ≫ bot` and every compatible pair of morphisms factors
uniquely through `P`. -/
def IsPullbackSquare {C : Type*} [Category C]
    {P A B Z : C} (top : P ⟶ A) (left : P ⟶ B) (right : A ⟶ Z) (bot : B ⟶ Z) : Prop :=
  top ≫ right = left ≫ bot ∧
    ∀ {W : C} (u : W ⟶ A) (v : W ⟶ B),
      u ≫ right = v ≫ bot →
      ∃! w : W ⟶ P, w ≫ top = u ∧ w ≫ left = v

/--
Comparison between derived pushforward-pullback and quasi-coherent
pushforward-pullback (`mo-477612`):

Let `iX : DqcX ⥤ DX` and `iY : DqcY ⥤ DY` be fully faithful inclusions of
quasi-coherent derived subcategories admitting derived coherators
`adjX : iX ⊣ QX` and `adjY : iY ⊣ QY`, and let `adjΔ : Lstar ⊣ Rpush` be a
pullback-pushforward adjunction whose pullback restricts via
`commL : iY ⋙ Lstar ≅ Lqc ⋙ iX`.

1. **Quasi-coherent pushforward adjunction (Hall-Rydh)**:
   `Rqc := iX ⋙ Rpush ⋙ QY` is right adjoint to `Lqc`.
2. **Coherator commutation criterion**:
   If there is a natural transformation `θ : Lstar ⋙ QX ⟶ QY ⋙ Lqc`
   compatible with the coherator counits, then for every `F : DqcX` such that
   `Lstar.obj (Rpush.obj (iX.obj F))` lies in `iX.essImage`, the comparison map
   `Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F)))` is an isomorphism.
3. **Preservation / qcqs criterion**:
   Whenever `Rpush.obj (iX.obj F)` lies in `iY.essImage`, both the coherator
   comparison map `adjY.counit.app (Rpush.obj (iX.obj F))` and its pullback
   `Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F)))` are isomorphisms.
4. **General negative answer (explicit counterexample)**:
   In general, `iX.essImage (Lstar.obj (Rpush.obj (iX.obj F)))` does not
   guarantee that `Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F)))` is an
   isomorphism.
5. **Relative diagonal base-change factorization and qcqs cancellation**:
   For a morphism `f : X ⟶ Y` over `S` with fiber products `X ×_S X`,
   `Y ×_S Y`, and `X ×_Y X`, the canonical morphism `ι : X ×_Y X ⟶ X ×_S X`
   is the pullback of `Δ_{Y/S}` along `f ×_S f` and satisfies
   `Δ_{X/Y} ≫ ι = Δ_{X/S}`; consequently, for any `qc, qs : MorphismProperty C`
   where `qs` is pullback-stable and `(qc, qs)` satisfies cancellation,
   `qs Δ_{Y/S}`, `qc Δ_{X/S}`, and `qs Δ_{X/Y}` imply `qc Δ_{X/Y} ∧ qs Δ_{X/Y}`.
-/
theorem main :
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX) (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY)
        [iX.Full] [iX.Faithful] (_ : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (_ : Lstar ⊣ Rpush)
        (Lqc : DqcY ⥤ DqcX) (_ : iY ⋙ Lstar ≅ Lqc ⋙ iX),
        Nonempty (Lqc ⊣ iX ⋙ Rpush ⋙ QY)) ∧
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) [iX.Full] [iX.Faithful] (adjX : iX ⊣ QX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY)
        (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX)
        (θ : Lstar ⋙ QX ⟶ QY ⋙ Lqc),
        (∀ M : DY,
          iX.map (θ.app M) ≫ commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M) =
            adjX.counit.app (Lstar.obj M)) →
        ∀ F : DqcX,
          iX.essImage (Lstar.obj (Rpush.obj (iX.obj F))) →
          IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) ∧
    (∀ {DX DqcX DY DqcY : Type*}
        [Category DX] [Category DqcX] [Category DY] [Category DqcY]
        (iX : DqcX ⥤ DX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY)
        (F : DqcX),
        iY.essImage (Rpush.obj (iX.obj F)) →
        IsIso (adjY.counit.app (Rpush.obj (iX.obj F))) ∧
          IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) ∧
    (∃ (DX DqcX DY DqcY : Type 1)
        (_ : Category.{0} DX) (_ : Category.{0} DqcX)
        (_ : Category.{0} DY) (_ : Category.{0} DqcY)
        (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) (_ : iX.Full) (_ : iX.Faithful) (_ : iX ⊣ QX)
        (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) (_ : iY.Full) (_ : iY.Faithful) (adjY : iY ⊣ QY)
        (Lstar : DY ⥤ DX) (Rpush : DX ⥤ DY) (_ : Lstar ⊣ Rpush)
        (Lqc : DqcY ⥤ DqcX) (_ : iY ⋙ Lstar ≅ Lqc ⋙ iX)
        (F : DqcX),
        iX.essImage (Lstar.obj (Rpush.obj (iX.obj F))) ∧
          ¬ IsIso (Lstar.map (adjY.counit.app (Rpush.obj (iX.obj F))))) ∧
    (∀ {C : Type*} [Category C]
        {X Y S XXS YYS XXY : C}
        (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⟶ Y)
        (πX₁ πX₂ : XXS ⟶ X) (πY₁ πY₂ : YYS ⟶ Y) (ρ₁ ρ₂ : XXY ⟶ X)
        (fxf : XXS ⟶ YYS) (ι : XXY ⟶ XXS) (q : XXY ⟶ Y)
        (ΔXS : X ⟶ XXS) (ΔYS : Y ⟶ YYS) (ΔXY : X ⟶ XXY)
        (qc qs : MorphismProperty C),
        IsPullbackSquare πX₁ πX₂ pX pX →
        IsPullbackSquare πY₁ πY₂ pY pY →
        IsPullbackSquare ρ₁ ρ₂ f f →
        fxf ≫ πY₁ = πX₁ ≫ f →
        fxf ≫ πY₂ = πX₂ ≫ f →
        ι ≫ πX₁ = ρ₁ →
        ι ≫ πX₂ = ρ₂ →
        q = ρ₁ ≫ f →
        ΔXS ≫ πX₁ = 𝟙 X →
        ΔXS ≫ πX₂ = 𝟙 X →
        ΔYS ≫ πY₁ = 𝟙 Y →
        ΔYS ≫ πY₂ = 𝟙 Y →
        ΔXY ≫ ρ₁ = 𝟙 X →
        ΔXY ≫ ρ₂ = 𝟙 X →
        (∀ {P A B Z : C} {top : P ⟶ A} {left : P ⟶ B} {right : A ⟶ Z} {bot : B ⟶ Z},
          IsPullbackSquare top left right bot → qs right → qs left) →
        (∀ {A B D : C} (u : A ⟶ B) (v : B ⟶ D), qc (u ≫ v) → qs v → qc u) →
        qs ΔYS → qc ΔXS → qs ΔXY →
        IsPullbackSquare q ι ΔYS fxf ∧ ΔXY ≫ ι = ΔXS ∧ qc ΔXY ∧ qs ΔXY) := by
  sorry

end OMA.S_mo_477612
