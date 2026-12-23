/-
MathOverflow #97496: Monads and Comonads that interact.
Source: https://mathoverflow.net/questions/97496/monads-and-comonads-that-interact

We formalize four complementary constructive results answering MathOverflow #97496:
1. **Ambidextrous Adjunction → Frobenius Monad**: Every ambidextrous adjunction
   `L ⊣ R ⊣ L` between categories `C` and `D` canonically equips the composite
   endofunctor `R ∘ L` with a Frobenius monad structure (a monad `(η, μ)` and
   comonad `(ε, δ)` on the same endofunctor satisfying both Frobenius laws).
2. **Concrete Non-Identity Witness in `Rel`**: On the category `Rel` of sets and
   relations, `F(X) = Bool × X` carries a concrete non-identity Frobenius monad
   structure (witnessed by `F Unit = Bool` having two distinct elements `false ≠ true`).
3. **Frobenius Monad ≃ Frobenius Algebra in `End(C)`**: Exact constructive bijection
   between Frobenius monads on `C` and Frobenius algebra objects in the strict
   monoidal endofunctor category `End(C)`.
4. **Modal-Logic Interaction (Awodey §10.4)**: For any equivalence relation `R` on a
   set `W`, the possibility operator `◇_R` is a monad on `𝒫(W)`, the necessity
   operator `□_R` is a comonad on `𝒫(W)`, they form an adjunction `◇_R ⊣ □_R`,
   and they satisfy Frobenius reciprocity `◇_R (P ∧ □_R Q) ↔ ◇_R P ∧ □_R Q`.
-/

import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_97496

/-- A small category with objects in `Type` and morphisms in `Type`. -/
structure SmallCat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure CatFunctor.{u₁, u₂} (C : SmallCat.{u₁}) (D : SmallCat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors `F : C → D` followed by `G : D → E`. -/
def CatFunctor.comp.{u₁, u₂, u₃} {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {E : SmallCat.{u₃}} (F : CatFunctor C D) (G : CatFunctor D E) :
    CatFunctor C E where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- An adjunction `L ⊣ R` given by unit `η` and counit `ε` satisfying triangle laws. -/
structure Adjunction.{u₁, u₂} {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (L : CatFunctor C D) (R : CatFunctor D C) where
  unit : ∀ c, C.Hom c (R.obj (L.obj c))
  unit_nat : ∀ {c c'} (f : C.Hom c c'),
    C.comp f (unit c') = C.comp (unit c) (R.map (L.map f))
  counit : ∀ d, D.Hom (L.obj (R.obj d)) d
  counit_nat : ∀ {d d'} (g : D.Hom d d'),
    D.comp (L.map (R.map g)) (counit d') = D.comp (counit d) g
  triangle_left : ∀ c, D.comp (L.map (unit c)) (counit (L.obj c)) = D.id (L.obj c)
  triangle_right : ∀ d, C.comp (unit (R.obj d)) (R.map (counit d)) = C.id (R.obj d)

/-- A Frobenius monad on `C`: an endofunctor `F : C → C` equipped with both a monad
`(η, μ)` and a comonad `(ε, δ)` satisfying both Frobenius laws. -/
structure FrobeniusMonad.{u} (C : SmallCat.{u}) where
  F : CatFunctor C C
  η : ∀ x, C.Hom x (F.obj x)
  η_nat : ∀ {x y} (f : C.Hom x y), C.comp f (η y) = C.comp (η x) (F.map f)
  μ : ∀ x, C.Hom (F.obj (F.obj x)) (F.obj x)
  μ_nat : ∀ {x y} (f : C.Hom x y), C.comp (F.map (F.map f)) (μ y) = C.comp (μ x) (F.map f)
  μ_η_left : ∀ x, C.comp (η (F.obj x)) (μ x) = C.id (F.obj x)
  μ_η_right : ∀ x, C.comp (F.map (η x)) (μ x) = C.id (F.obj x)
  μ_assoc : ∀ x, C.comp (F.map (μ x)) (μ x) = C.comp (μ (F.obj x)) (μ x)
  ε : ∀ x, C.Hom (F.obj x) x
  ε_nat : ∀ {x y} (f : C.Hom x y), C.comp (F.map f) (ε y) = C.comp (ε x) f
  δ : ∀ x, C.Hom (F.obj x) (F.obj (F.obj x))
  δ_nat : ∀ {x y} (f : C.Hom x y), C.comp (F.map f) (δ y) = C.comp (δ x) (F.map (F.map f))
  δ_ε_left : ∀ x, C.comp (δ x) (ε (F.obj x)) = C.id (F.obj x)
  δ_ε_right : ∀ x, C.comp (δ x) (F.map (ε x)) = C.id (F.obj x)
  δ_coassoc : ∀ x, C.comp (δ x) (F.map (δ x)) = C.comp (δ x) (δ (F.obj x))
  frob_left : ∀ x, C.comp (F.map (δ x)) (μ (F.obj x)) = C.comp (μ x) (δ x)
  frob_right : ∀ x, C.comp (δ (F.obj x)) (F.map (μ x)) = C.comp (μ x) (δ x)

/-- Natural transformation between endofunctors on `C`. -/
structure EndNat.{u} {C : SmallCat.{u}} (F G : CatFunctor C C) where
  app : ∀ x, C.Hom (F.obj x) (G.obj x)
  nat : ∀ {x y} (f : C.Hom x y), C.comp (F.map f) (app y) = C.comp (app x) (G.map f)

/-- Identity endofunctor on `C`. -/
def idEndo.{u} (C : SmallCat.{u}) : CatFunctor C C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A Frobenius algebra object in the strict monoidal endofunctor category `End(C)`. -/
structure EndFrobeniusAlg.{u} (C : SmallCat.{u}) where
  carrier : CatFunctor C C
  unit : EndNat (idEndo C) carrier
  mul : EndNat (carrier.comp carrier) carrier
  counit : EndNat carrier (idEndo C)
  comul : EndNat carrier (carrier.comp carrier)
  mul_unit_left : ∀ x, C.comp (unit.app (carrier.obj x)) (mul.app x) = C.id (carrier.obj x)
  mul_unit_right : ∀ x, C.comp (carrier.map (unit.app x)) (mul.app x) = C.id (carrier.obj x)
  mul_assoc : ∀ x, C.comp (carrier.map (mul.app x)) (mul.app x) =
    C.comp (mul.app (carrier.obj x)) (mul.app x)
  comul_counit_left : ∀ x, C.comp (comul.app x) (counit.app (carrier.obj x)) =
    C.id (carrier.obj x)
  comul_counit_right : ∀ x, C.comp (comul.app x) (carrier.map (counit.app x)) =
    C.id (carrier.obj x)
  comul_coassoc : ∀ x, C.comp (comul.app x) (carrier.map (comul.app x)) =
    C.comp (comul.app x) (comul.app (carrier.obj x))
  frob_left : ∀ x, C.comp (carrier.map (comul.app x)) (mul.app (carrier.obj x)) =
    C.comp (mul.app x) (comul.app x)
  frob_right : ∀ x, C.comp (comul.app (carrier.obj x)) (carrier.map (mul.app x)) =
    C.comp (mul.app x) (comul.app x)

/-- The category `Rel` of small sets (`Type`) and binary relations. -/
def relCat : SmallCat.{1} where
  Obj := Type
  Hom A B := A → B → Prop
  id _ a b := a = b
  comp R S a c := ∃ b, R a b ∧ S b c
  id_comp R := by
    funext a b
    exact propext ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨a, rfl, h⟩⟩
  comp_id R := by
    funext a b
    exact propext ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨b, h, rfl⟩⟩
  assoc R S T := by
    funext a d
    exact propext
      ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, c, h2, h3⟩,
       fun ⟨b, h1, c, h2, h3⟩ => ⟨c, ⟨b, h1, h2⟩, h3⟩⟩

/-- Modal possibility operator `◇_R P w ↔ ∃ v, R w v ∧ P v`. -/
def modalDiamond {W : Type} (R : W → W → Prop) (P : W → Prop) : W → Prop :=
  fun w => ∃ v, R w v ∧ P v

/-- Modal necessity operator `□_R P w ↔ ∀ v, R w v → P v`. -/
def modalBox {W : Type} (R : W → W → Prop) (P : W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → P v

/-- Main theorem for MathOverflow #97496:
1. Every ambidextrous adjunction `L ⊣ R ⊣ L` induces a Frobenius monad on `C`
   whose underlying endofunctor is `L.comp R`.
2. On `relCat`, there exists a concrete non-identity Frobenius monad `M` whose
   underlying functor on `PUnit` has two distinct elements (`∃ x y : M.F.obj PUnit, x ≠ y`).
3. Exact constructive bijection `FrobeniusMonad C ≃ EndFrobeniusAlg C`.
4. For any equivalence relation `R` on `W`, `modalDiamond R` is a monad on `𝒫(W)`,
   `modalBox R` is a comonad on `𝒫(W)`, `modalDiamond R ⊣ modalBox R`, and they
   satisfy Frobenius reciprocity `◇_R (P ∧ □_R Q) ↔ ◇_R P ∧ □_R Q`. -/
theorem main :
    (∀ (C D : SmallCat.{0}) (L : CatFunctor C D) (R : CatFunctor D C),
      Adjunction L R → Adjunction R L →
      ∃ M : FrobeniusMonad C, M.F = L.comp R) ∧
    (∃ M : FrobeniusMonad relCat, ∃ x y : M.F.obj Unit, x ≠ y) ∧
    (∀ (C : SmallCat.{0}), Nonempty (FrobeniusMonad C ≃ EndFrobeniusAlg C)) ∧
    (∀ (W : Type) (R : W → W → Prop),
      (∀ w, R w w) → (∀ w v, R w v → R v w) → (∀ u v w, R u v → R v w → R u w) →
      (∀ P w, P w → modalDiamond R P w) ∧
      (∀ P w, modalDiamond R (modalDiamond R P) w → modalDiamond R P w) ∧
      (∀ P w, modalBox R P w → P w) ∧
      (∀ P w, modalBox R P w → modalBox R (modalBox R P) w) ∧
      (∀ P Q, (∀ w, modalDiamond R P w → Q w) ↔ (∀ w, P w → modalBox R Q w)) ∧
      (∀ P Q w, modalDiamond R (fun v => P v ∧ modalBox R Q v) w ↔
        modalDiamond R P w ∧ modalBox R Q w)) := by
  sorry

end OMA.S_mo_97496
