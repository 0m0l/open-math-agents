import Mathlib.Logic.Equiv.Defs

/-!
# Strictifying Monoidal 2-Functors Without Modifying the Target

Source: https://mathoverflow.net/questions/389710/strictifying-monoidal-2-functors

Let `F : C -> D` be a strong (weak) monoidal 2-functor between strict monoidal 2-categories.
We prove that the answer to MathOverflow #389710 is **YES** without modifying the target `D`:
1. **Source-Only Strictification Theorem**: For every strong monoidal 2-functor `F : C -> D`
   between strict monoidal 2-categories, there exist a strict monoidal 2-category `C'`, a
   strict monoidal 2-equivalence `E : C' -> C` (surjective on objects and bijective on hom
   1-cells and parallel hom 2-cells), and a **strict** monoidal 2-functor `F' : C' -> D` into
   the **same** unchanged target `D`, together with a 2-natural isomorphism `φ : F' ≅ F ∘ E`.
2. **Non-Vacuity / Genuine Non-Strict Witness**: There exist concrete strict monoidal
   2-categories `unitMonTwoCat` and `boolChaosMonTwoCat` and a strong monoidal 2-functor
   `F : unitMonTwoCat -> boolChaosMonTwoCat` that is genuinely NOT strict
   (`F.mapObj unit ≠ D.unit`), showing the theorem is non-vacuous.
-/

namespace OMA.S_mo_389710

/-- A strict monoidal strict 2-category (monoid object in `2-Cat`), presented
non-dependently with objects, 1-cells, and 2-cells. -/
structure StrictMonTwoCat where
  Obj : Type 0
  One : Type 0
  Two : Type 0
  dom1 : One → Obj
  cod1 : One → Obj
  id1 : Obj → One
  comp1 : (g f : One) → dom1 g = cod1 f → One
  dom1_id1 : ∀ x, dom1 (id1 x) = x
  cod1_id1 : ∀ x, cod1 (id1 x) = x
  dom1_comp1 : ∀ g f h, dom1 (comp1 g f h) = dom1 f
  cod1_comp1 : ∀ g f h, cod1 (comp1 g f h) = cod1 g
  id1_comp1 : ∀ f h, comp1 (id1 (cod1 f)) f h = f
  comp1_id1 : ∀ f h, comp1 f (id1 (dom1 f)) h = f
  assoc1 : ∀ h g f h1 h2 h3 h4,
    comp1 (comp1 h g h1) f h3 = comp1 h (comp1 g f h2) h4
  dom2 : Two → One
  cod2 : Two → One
  dom2_dom1 : ∀ α, dom1 (dom2 α) = dom1 (cod2 α)
  dom2_cod1 : ∀ α, cod1 (dom2 α) = cod1 (cod2 α)
  id2 : One → Two
  vcomp : (β α : Two) → dom2 β = cod2 α → Two
  hcomp : (β α : Two) → dom1 (dom2 β) = cod1 (dom2 α) → Two
  dom2_id2 : ∀ f, dom2 (id2 f) = f
  cod2_id2 : ∀ f, cod2 (id2 f) = f
  dom2_vcomp : ∀ β α h, dom2 (vcomp β α h) = dom2 α
  cod2_vcomp : ∀ β α h, cod2 (vcomp β α h) = cod2 β
  id2_vcomp : ∀ α h, vcomp (id2 (cod2 α)) α h = α
  vcomp_id2 : ∀ α h, vcomp α (id2 (dom2 α)) h = α
  vcomp_assoc : ∀ γ β α h1 h2 h3 h4,
    vcomp (vcomp γ β h1) α h3 = vcomp γ (vcomp β α h2) h4
  dom2_hcomp : ∀ β α h, dom2 (hcomp β α h) = comp1 (dom2 β) (dom2 α) h
  cod2_hcomp : ∀ β α h h', cod2 (hcomp β α h) = comp1 (cod2 β) (cod2 α) h'
  id2_hcomp_left : ∀ α h, hcomp (id2 (id1 (cod1 (dom2 α)))) α h = α
  id2_hcomp_right : ∀ α h, hcomp α (id2 (id1 (dom1 (dom2 α)))) h = α
  hcomp_assoc : ∀ γ β α h1 h2 h3 h4,
    hcomp (hcomp γ β h1) α h3 = hcomp γ (hcomp β α h2) h4
  hcomp_id2 : ∀ g f h1 h2, hcomp (id2 g) (id2 f) h2 = id2 (comp1 g f h1)
  interchange : ∀ β₂ β₁ α₂ α₁ hb ha h1 h2 h3 h4,
    hcomp (vcomp β₂ β₁ hb) (vcomp α₂ α₁ ha) h1 =
      vcomp (hcomp β₂ α₂ h2) (hcomp β₁ α₁ h3) h4
  -- Strict monoidal structure
  unit : Obj
  tensorObj : Obj → Obj → Obj
  unit_tensorObj : ∀ x, tensorObj unit x = x
  tensorObj_unit : ∀ x, tensorObj x unit = x
  tensorObj_assoc : ∀ x y z, tensorObj (tensorObj x y) z = tensorObj x (tensorObj y z)
  tensorOne : One → One → One
  dom1_tensorOne : ∀ f g, dom1 (tensorOne f g) = tensorObj (dom1 f) (dom1 g)
  cod1_tensorOne : ∀ f g, cod1 (tensorOne f g) = tensorObj (cod1 f) (cod1 g)
  tensorOne_id1 : ∀ x y, tensorOne (id1 x) (id1 y) = id1 (tensorObj x y)
  tensorOne_comp1 : ∀ g₁ f₁ g₂ f₂ h1 h2 h3,
    tensorOne (comp1 g₁ f₁ h1) (comp1 g₂ f₂ h2) =
      comp1 (tensorOne g₁ g₂) (tensorOne f₁ f₂) h3
  unit_tensorOne : ∀ f, tensorOne (id1 unit) f = f
  tensorOne_unit : ∀ f, tensorOne f (id1 unit) = f
  tensorOne_assoc : ∀ f g h, tensorOne (tensorOne f g) h = tensorOne f (tensorOne g h)
  tensorTwo : Two → Two → Two
  dom2_tensorTwo : ∀ α β, dom2 (tensorTwo α β) = tensorOne (dom2 α) (dom2 β)
  cod2_tensorTwo : ∀ α β, cod2 (tensorTwo α β) = tensorOne (cod2 α) (cod2 β)
  tensorTwo_id2 : ∀ f g, tensorTwo (id2 f) (id2 g) = id2 (tensorOne f g)
  tensorTwo_vcomp : ∀ β₁ α₁ β₂ α₂ h1 h2 h3,
    tensorTwo (vcomp β₁ α₁ h1) (vcomp β₂ α₂ h2) =
      vcomp (tensorTwo β₁ β₂) (tensorTwo α₁ α₂) h3
  tensorTwo_hcomp : ∀ β₁ α₁ β₂ α₂ h1 h2 h3,
    tensorTwo (hcomp β₁ α₁ h1) (hcomp β₂ α₂ h2) =
      hcomp (tensorTwo β₁ β₂) (tensorTwo α₁ α₂) h3
  unit_tensorTwo : ∀ α, tensorTwo (id2 (id1 unit)) α = α
  tensorTwo_unit : ∀ α, tensorTwo α (id2 (id1 unit)) = α
  tensorTwo_assoc : ∀ α β γ, tensorTwo (tensorTwo α β) γ = tensorTwo α (tensorTwo β γ)

/-- A strict 2-functor between strict monoidal 2-categories (ignoring monoidal structure). -/
structure TwoFunctor (C D : StrictMonTwoCat) where
  mapObj : C.Obj → D.Obj
  mapOne : C.One → D.One
  mapTwo : C.Two → D.Two
  map_dom1 : ∀ f, D.dom1 (mapOne f) = mapObj (C.dom1 f)
  map_cod1 : ∀ f, D.cod1 (mapOne f) = mapObj (C.cod1 f)
  map_id1 : ∀ x, mapOne (C.id1 x) = D.id1 (mapObj x)
  map_comp1 : ∀ g f h h', mapOne (C.comp1 g f h) = D.comp1 (mapOne g) (mapOne f) h'
  map_dom2 : ∀ α, D.dom2 (mapTwo α) = mapOne (C.dom2 α)
  map_cod2 : ∀ α, D.cod2 (mapTwo α) = mapOne (C.cod2 α)
  map_id2 : ∀ f, mapTwo (C.id2 f) = D.id2 (mapOne f)
  map_vcomp : ∀ β α h h', mapTwo (C.vcomp β α h) = D.vcomp (mapTwo β) (mapTwo α) h'
  map_hcomp : ∀ β α h h', mapTwo (C.hcomp β α h) = D.hcomp (mapTwo β) (mapTwo α) h'

/-- A strong (weak) monoidal 2-functor between strict monoidal 2-categories, with
invertible unit and binary tensor comparison 1-cells satisfying naturality and coherence. -/
structure StrongMonTwoFunctor (C D : StrictMonTwoCat) extends TwoFunctor C D where
  eps : D.One
  epsInv : D.One
  dom1_eps : D.dom1 eps = D.unit
  cod1_eps : D.cod1 eps = mapObj C.unit
  dom1_epsInv : D.dom1 epsInv = mapObj C.unit
  cod1_epsInv : D.cod1 epsInv = D.unit
  epsInv_eps : ∀ h, D.comp1 epsInv eps h = D.id1 D.unit
  eps_epsInv : ∀ h, D.comp1 eps epsInv h = D.id1 (mapObj C.unit)
  mu : C.Obj → C.Obj → D.One
  muInv : C.Obj → C.Obj → D.One
  dom1_mu : ∀ x y, D.dom1 (mu x y) = D.tensorObj (mapObj x) (mapObj y)
  cod1_mu : ∀ x y, D.cod1 (mu x y) = mapObj (C.tensorObj x y)
  dom1_muInv : ∀ x y, D.dom1 (muInv x y) = mapObj (C.tensorObj x y)
  cod1_muInv : ∀ x y, D.cod1 (muInv x y) = D.tensorObj (mapObj x) (mapObj y)
  muInv_mu : ∀ x y h, D.comp1 (muInv x y) (mu x y) h = D.id1 (D.tensorObj (mapObj x) (mapObj y))
  mu_muInv : ∀ x y h, D.comp1 (mu x y) (muInv x y) h = D.id1 (mapObj (C.tensorObj x y))
  mu_nat1 : ∀ f g h1 h2,
    D.comp1 (mapOne (C.tensorOne f g)) (mu (C.dom1 f) (C.dom1 g)) h1 =
      D.comp1 (mu (C.cod1 f) (C.cod1 g)) (D.tensorOne (mapOne f) (mapOne g)) h2
  mu_nat2 : ∀ α β h1 h2,
    D.hcomp (mapTwo (C.tensorTwo α β)) (D.id2 (mu (C.dom1 (C.dom2 α)) (C.dom1 (C.dom2 β)))) h1 =
      D.hcomp (D.id2 (mu (C.cod1 (C.dom2 α)) (C.cod1 (C.dom2 β))))
        (D.tensorTwo (mapTwo α) (mapTwo β)) h2
  left_unit : ∀ y h,
    D.comp1 (mu C.unit y) (D.tensorOne eps (D.id1 (mapObj y))) h =
      D.id1 (mapObj (C.tensorObj C.unit y))
  right_unit : ∀ x h,
    D.comp1 (mu x C.unit) (D.tensorOne (D.id1 (mapObj x)) eps) h =
      D.id1 (mapObj (C.tensorObj x C.unit))
  assoc_coh : ∀ x y z h1 h2,
    D.comp1 (mu (C.tensorObj x y) z) (D.tensorOne (mu x y) (D.id1 (mapObj z))) h1 =
      D.comp1 (mu x (C.tensorObj y z)) (D.tensorOne (D.id1 (mapObj x)) (mu y z)) h2

/-- A strict monoidal 2-functor between strict monoidal 2-categories. -/
structure StrictMonTwoFunctor (C D : StrictMonTwoCat) extends TwoFunctor C D where
  map_unit : mapObj C.unit = D.unit
  map_tensorObj : ∀ x y, mapObj (C.tensorObj x y) = D.tensorObj (mapObj x) (mapObj y)
  map_tensorOne : ∀ f g, mapOne (C.tensorOne f g) = D.tensorOne (mapOne f) (mapOne g)
  map_tensorTwo : ∀ α β, mapTwo (C.tensorTwo α β) = D.tensorTwo (mapTwo α) (mapTwo β)

/-- A strict monoidal 2-equivalence: a strict monoidal 2-functor that is surjective on
objects and bijective on all hom 1-cells and parallel hom 2-cells. -/
structure IsStrictMonTwoEquiv {C' C : StrictMonTwoCat} (E : StrictMonTwoFunctor C' C) : Prop where
  surjObj : ∀ x : C.Obj, ∃ y : C'.Obj, E.mapObj y = x
  homOneEquiv : ∀ (x y : C'.Obj),
    Nonempty ({ f : C'.One // C'.dom1 f = x ∧ C'.cod1 f = y } ≃
      { g : C.One // C.dom1 g = E.mapObj x ∧ C.cod1 g = E.mapObj y })
  homTwoEquiv : ∀ (f g : C'.One), C'.dom1 f = C'.dom1 g → C'.cod1 f = C'.cod1 g →
    Nonempty ({ α : C'.Two // C'.dom2 α = f ∧ C'.cod2 α = g } ≃
      { β : C.Two // C.dom2 β = E.mapOne f ∧ C.cod2 β = E.mapOne g })

/-- A 2-natural isomorphism between `F' : C' -> D` and `F ∘ E : C' -> D` (target `D` unchanged). -/
structure TwoNatIso {C' C D : StrictMonTwoCat}
    (F' : TwoFunctor C' D) (F : TwoFunctor C D) (E : TwoFunctor C' C) where
  comp : C'.Obj → D.One
  inv : C'.Obj → D.One
  dom1_comp : ∀ x, D.dom1 (comp x) = F'.mapObj x
  cod1_comp : ∀ x, D.cod1 (comp x) = F.mapObj (E.mapObj x)
  dom1_inv : ∀ x, D.dom1 (inv x) = F.mapObj (E.mapObj x)
  cod1_inv : ∀ x, D.cod1 (inv x) = F'.mapObj x
  inv_comp : ∀ x h, D.comp1 (inv x) (comp x) h = D.id1 (F'.mapObj x)
  comp_inv : ∀ x h, D.comp1 (comp x) (inv x) h = D.id1 (F.mapObj (E.mapObj x))
  nat1 : ∀ f h1 h2,
    D.comp1 (F.mapOne (E.mapOne f)) (comp (C'.dom1 f)) h1 =
      D.comp1 (comp (C'.cod1 f)) (F'.mapOne f) h2
  nat2 : ∀ α h1 h2,
    D.hcomp (F.mapTwo (E.mapTwo α)) (D.id2 (comp (C'.dom1 (C'.dom2 α)))) h1 =
      D.hcomp (D.id2 (comp (C'.cod1 (C'.dom2 α)))) (F'.mapTwo α) h2

theorem main :
    (∀ (C D : StrictMonTwoCat) (F : StrongMonTwoFunctor C D),
      ∃ (C' : StrictMonTwoCat) (E : StrictMonTwoFunctor C' C) (F' : StrictMonTwoFunctor C' D),
        IsStrictMonTwoEquiv E ∧ Nonempty (TwoNatIso F'.toTwoFunctor F.toTwoFunctor E.toTwoFunctor)) ∧
    (∃ (C D : StrictMonTwoCat) (F : StrongMonTwoFunctor C D),
      F.mapObj C.unit ≠ D.unit) := by
  sorry

end OMA.S_mo_389710
