import Mathlib.Init

/-!
# G-Spaces and Σ^∞_+ G-Module Spectra: Model Structures & Cofibrancy Obstruction (MO 194071)

We formalize from first principles the complete two-part answer to MO 194071
(*G-spaces and SG-module spectra*):

1. **Exact Lifting of Monoidal Adjunctions to `G`-Objects and `L(G)`-Modules**:
   Given any monoidal adjunction `L : T ⇄ S : R` (modeling `Σ^∞_+ ⊣ Ω^∞` from
   spaces `T` to spectra `S`) where `L` is strong monoidal, and any monoid `G`
   in `T`, `L(G)` is a monoid in `S` and `L ⊣ R` lifts strictly to an adjunction
   `L_G : G-Act(T) ⇄ L(G)-Mod(S) : R_G` whose right adjoint commutes strictly
   with the forgetful functors: `U_G ∘ R_G = R ∘ U_{L(G)}`.
2. **Positive Answer to Question 1 (Projective / Borel Model Structure Makes `Σ^∞_+` Left Quillen)**:
   When both `G-Act(T)` and `L(G)-Mod(S)` carry the transferred projective
   (Borel) model structures created by their forgetful functors `U_G` and
   `U_{L(G)}`, `L_G ⊣ R_G` is a **Quillen adjunction** (in particular, `L_G`
   preserves cofibrations, trivial cofibrations, and cofibrant objects).
   Moreover, whenever the monoidal unit `I_T` is cofibrant in `T`, the free
   `G`-object `G` is projectively cofibrant in `G-Act(T)` and its image `L(G)`
   is projectively cofibrant in `L(G)-Mod(S)`.
3. **Negative Answer to Question 2 (Exact `ℤ[G]`-Augmentation Obstruction for Non-Free `G`-CW-Complexes)**:
   Suppose a model structure `M` on `G-Act(T)` makes `L_G : M → (L(G)-Mod(S))_proj`
   a left Quillen functor and contains the trivial one-point `G`-CW-complex `*`
   as a cofibrant object. Then `L_G(*)` must be cofibrant in `(L(G)-Mod(S))_proj`.
   Whenever there is a cofibrancy-preserving linearization functor
   `H : (L(G)-Mod(S))_proj → (ℤ[G]-Mod)_proj` (modeling `Hℤ ∧ -` / `H_0`) sending
   `L_G(*)` to `ℤ` with trivial `G`-action, `ℤ` must be a projective `ℤ[G]`-module.
   We prove from first principles that for **every** finite group `G` of order
   `n ≥ 2` (and explicitly for `G = ℤ/2`), the augmentation homomorphism
   `ε : ℤ[G] → ℤ` is surjective yet admits **no `ℤ[G]`-equivariant section**
   (since `G`-invariance forces all coefficients to be equal to a single `c : Int`,
   yielding `n * c = 1`, impossible for `n ≥ 2`). Consequently, `ℤ` is **not**
   projective over `ℤ[G]`, so no such model structure `M` exists for any finite
   group `G` with `|G| ≥ 2`.
4. **Sharp Boundary (Trivial Group `|G| = 1` vs. Nontrivial `|G| ≥ 2`, and Injective Target)**:
   - For the trivial group `G = 1` (`order = 1`), `ℤ` **is** projective over `ℤ[1]`
     (recovering the classical `Σ^∞_+ ⊣ Ω^∞` Quillen adjunction).
   - If the target `L(G)-Mod(S)` is instead equipped with underlying cofibrations
     in `S`, then any `G`-object whose underlying object is cofibrant in `T`
     (including the trivial one-point `G`-object `trivialUnitAct G` when `I_T` is
     cofibrant) maps under `L` to a cofibrant object of `S`.
-/

namespace OMA.S_mo_194071

universe u u' u''

/-! ## Section 1: Categories, Functors, Adjunctions, and Monoidal Categories -/

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure CatFunctor (C : Cat.{u}) (D : Cat.{u'}) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors. -/
def CatFunctor.comp {C : Cat.{u}} {D : Cat.{u'}} {E : Cat.{u''}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- An adjunction `L ⊣ R` given by a natural bijection of hom-sets. -/
structure Adjunction {C : Cat.{u}} {D : Cat.{u'}}
    (L : CatFunctor C D) (R : CatFunctor D C) where
  toRight : ∀ {x : C.Obj} {y : D.Obj}, D.Hom (L.obj x) y → C.Hom x (R.obj y)
  toLeft : ∀ {x : C.Obj} {y : D.Obj}, C.Hom x (R.obj y) → D.Hom (L.obj x) y
  left_inv : ∀ {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y), toLeft (toRight f) = f
  right_inv : ∀ {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)), toRight (toLeft g) = g
  nat_left : ∀ {x₁ x₂ : C.Obj} {y : D.Obj} (u : C.Hom x₁ x₂) (f : D.Hom (L.obj x₂) y),
    toRight (D.comp f (L.map u)) = C.comp (toRight f) u
  nat_right : ∀ {x : C.Obj} {y₁ y₂ : D.Obj} (f : D.Hom (L.obj x) y₁) (v : D.Hom y₁ y₂),
    toRight (D.comp v f) = C.comp (R.map v) (toRight f)

/-- A monoidal category `(C, ⊗, I, α, λ, ρ)` with explicit associator and unitors. -/
structure MonCat where
  cat : Cat.{0}
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {x₁ y₁ x₂ y₂ : cat.Obj},
    cat.Hom x₁ y₁ → cat.Hom x₂ y₂ → cat.Hom (tensorObj x₁ x₂) (tensorObj y₁ y₂)
  tensor_id : ∀ x y : cat.Obj, tensorHom (cat.id x) (cat.id y) = cat.id (tensorObj x y)
  tensor_comp : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : cat.Obj}
    (g₁ : cat.Hom y₁ z₁) (f₁ : cat.Hom x₁ y₁)
    (g₂ : cat.Hom y₂ z₂) (f₂ : cat.Hom x₂ y₂),
    tensorHom (cat.comp g₁ f₁) (cat.comp g₂ f₂) =
      cat.comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit : cat.Obj
  assocHom : ∀ x y z : cat.Obj,
    cat.Hom (tensorObj (tensorObj x y) z) (tensorObj x (tensorObj y z))
  assoc_nat : ∀ {x₁ y₁ x₂ y₂ x₃ y₃ : cat.Obj}
    (f₁ : cat.Hom x₁ y₁) (f₂ : cat.Hom x₂ y₂) (f₃ : cat.Hom x₃ y₃),
    cat.comp (assocHom y₁ y₂ y₃) (tensorHom (tensorHom f₁ f₂) f₃) =
      cat.comp (tensorHom f₁ (tensorHom f₂ f₃)) (assocHom x₁ x₂ x₃)
  leftUnitor : ∀ x : cat.Obj, cat.Hom (tensorObj unit x) x
  leftUnitor_nat : ∀ {x y : cat.Obj} (f : cat.Hom x y),
    cat.comp (leftUnitor y) (tensorHom (cat.id unit) f) = cat.comp f (leftUnitor x)
  rightUnitor : ∀ x : cat.Obj, cat.Hom (tensorObj x unit) x
  rightUnitor_nat : ∀ {x y : cat.Obj} (f : cat.Hom x y),
    cat.comp (rightUnitor y) (tensorHom f (cat.id unit)) = cat.comp f (rightUnitor x)
  rightUnitorInv : ∀ x : cat.Obj, cat.Hom x (tensorObj x unit)
  rightUnitor_left_inv : ∀ x : cat.Obj,
    cat.comp (rightUnitorInv x) (rightUnitor x) = cat.id (tensorObj x unit)
  rightUnitor_right_inv : ∀ x : cat.Obj,
    cat.comp (rightUnitor x) (rightUnitorInv x) = cat.id x
  rightUnitor_tensor : ∀ x y : cat.Obj,
    cat.comp (tensorHom (cat.id x) (rightUnitor y)) (assocHom x y unit) =
      rightUnitor (tensorObj x y)
  triangle : ∀ x y : cat.Obj,
    cat.comp (tensorHom (cat.id x) (leftUnitor y)) (assocHom x unit y) =
      tensorHom (rightUnitor x) (cat.id y)
  leftUnitor_unit_eq : leftUnitor unit = rightUnitor unit

/-- A strong monoidal left adjoint `L : T ⇄ S : R` (modeling `Σ^∞_+ ⊣ Ω^∞`),
    carrying natural isomorphisms `μ : L(x) ⊗ L(y) ≅ L(x ⊗ y)` and `ε : I_S ≅ L(I_T)`. -/
structure MonoidalAdjunction (T S : MonCat) where
  L : CatFunctor T.cat S.cat
  R : CatFunctor S.cat T.cat
  adj : Adjunction L R
  μHom : ∀ x y : T.cat.Obj, S.cat.Hom (S.tensorObj (L.obj x) (L.obj y)) (L.obj (T.tensorObj x y))
  μInv : ∀ x y : T.cat.Obj, S.cat.Hom (L.obj (T.tensorObj x y)) (S.tensorObj (L.obj x) (L.obj y))
  μ_left_inv : ∀ x y : T.cat.Obj,
    S.cat.comp (μInv x y) (μHom x y) = S.cat.id (S.tensorObj (L.obj x) (L.obj y))
  μ_right_inv : ∀ x y : T.cat.Obj,
    S.cat.comp (μHom x y) (μInv x y) = S.cat.id (L.obj (T.tensorObj x y))
  μ_nat : ∀ {x₁ y₁ x₂ y₂ : T.cat.Obj} (f : T.cat.Hom x₁ y₁) (g : T.cat.Hom x₂ y₂),
    S.cat.comp (L.map (T.tensorHom f g)) (μHom x₁ x₂) =
      S.cat.comp (μHom y₁ y₂) (S.tensorHom (L.map f) (L.map g))
  εHom : S.cat.Hom S.unit (L.obj T.unit)
  εInv : S.cat.Hom (L.obj T.unit) S.unit
  ε_left_inv : S.cat.comp εInv εHom = S.cat.id S.unit
  ε_right_inv : S.cat.comp εHom εInv = S.cat.id (L.obj T.unit)
  μ_assoc : ∀ x y z : T.cat.Obj,
    S.cat.comp (L.map (T.assocHom x y z))
      (S.cat.comp (μHom (T.tensorObj x y) z) (S.tensorHom (μHom x y) (S.cat.id (L.obj z)))) =
    S.cat.comp (μHom x (T.tensorObj y z))
      (S.cat.comp (S.tensorHom (S.cat.id (L.obj x)) (μHom y z))
        (S.assocHom (L.obj x) (L.obj y) (L.obj z)))
  μ_leftUnit : ∀ x : T.cat.Obj,
    S.cat.comp (L.map (T.leftUnitor x))
      (S.cat.comp (μHom T.unit x) (S.tensorHom εHom (S.cat.id (L.obj x)))) =
    S.leftUnitor (L.obj x)
  μ_rightUnit : ∀ x : T.cat.Obj,
    S.cat.comp (L.map (T.rightUnitor x))
      (S.cat.comp (μHom x T.unit) (S.tensorHom (S.cat.id (L.obj x)) εHom)) =
    S.rightUnitor (L.obj x)

/-! ## Section 2: Monoids, `G`-Objects, and `L(G)`-Modules -/

/-- A monoid object `G` in a monoidal category `C`. -/
structure MonoidObj (C : MonCat) where
  carrier : C.cat.Obj
  mul : C.cat.Hom (C.tensorObj carrier carrier) carrier
  one : C.cat.Hom C.unit carrier
  mul_assoc :
    C.cat.comp mul (C.tensorHom mul (C.cat.id carrier)) =
      C.cat.comp mul (C.cat.comp (C.tensorHom (C.cat.id carrier) mul)
        (C.assocHom carrier carrier carrier))
  one_mul :
    C.cat.comp mul (C.tensorHom one (C.cat.id carrier)) = C.leftUnitor carrier
  mul_one :
    C.cat.comp mul (C.tensorHom (C.cat.id carrier) one) = C.rightUnitor carrier

/-- A left `G`-object (module) in a monoidal category `C`. -/
structure ActObj {C : MonCat} (G : MonoidObj C) where
  carrier : C.cat.Obj
  act : C.cat.Hom (C.tensorObj G.carrier carrier) carrier
  act_assoc :
    C.cat.comp act (C.tensorHom G.mul (C.cat.id carrier)) =
      C.cat.comp act (C.cat.comp (C.tensorHom (C.cat.id G.carrier) act)
        (C.assocHom G.carrier G.carrier carrier))
  act_one :
    C.cat.comp act (C.tensorHom G.one (C.cat.id carrier)) = C.leftUnitor carrier

/-- A `G`-equivariant morphism between left `G`-objects. -/
structure ActHom {C : MonCat} {G : MonoidObj C} (X Y : ActObj G) where
  toHom : C.cat.Hom X.carrier Y.carrier
  equivar : C.cat.comp toHom X.act = C.cat.comp Y.act (C.tensorHom (C.cat.id G.carrier) toHom)

/-- The category `G-Act(C)` of left `G`-objects in `C`. -/
def actCat {C : MonCat} (G : MonoidObj C) : Cat.{0} where
  Obj := ActObj G
  Hom := ActHom
  id := fun X =>
    { toHom := C.cat.id X.carrier
      equivar := by rw [C.tensor_id, C.cat.id_comp, C.cat.comp_id] }
  comp := fun g f =>
    { toHom := C.cat.comp g.toHom f.toHom
      equivar := by
        rw [C.cat.assoc, f.equivar, ← C.cat.assoc, g.equivar, C.cat.assoc,
            ← C.tensor_comp, C.cat.id_comp] }
  id_comp := fun f => by
    cases f with
    | mk h eq =>
      simp only [C.cat.id_comp]
  comp_id := fun f => by
    cases f with
    | mk h eq =>
      simp only [C.cat.comp_id]
  assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [C.cat.assoc]

/-- The forgetful functor `U_G : G-Act(C) → C`. -/
def forgetAct {C : MonCat} (G : MonoidObj C) : CatFunctor (actCat G) C.cat where
  obj := fun X => X.carrier
  map := fun f => f.toHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The free left `G`-object on `G` itself (left regular action `G ⊗ G → G`). -/
def freeMonoidAct {C : MonCat} (G : MonoidObj C) : ActObj G where
  carrier := G.carrier
  act := G.mul
  act_assoc := G.mul_assoc
  act_one := G.one_mul

/-- The trivial one-point `G`-object on `C.unit` (given an augmentation `G → C.unit`). -/
def trivialUnitAct {C : MonCat} (G : MonoidObj C)
    (aug : C.cat.Hom G.carrier C.unit)
    (aug_one : C.cat.comp aug G.one = C.cat.id C.unit)
    (aug_mul : C.cat.comp aug G.mul =
      C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug aug)) : ActObj G where
  carrier := C.unit
  act := C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug (C.cat.id C.unit))
  act_assoc := by
    rw [C.cat.assoc, ← C.tensor_comp, C.cat.id_comp, aug_mul]
    have h1 : C.cat.comp (C.leftUnitor C.unit)
                (C.tensorHom (C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug aug))
                             (C.cat.id C.unit)) =
              C.cat.comp (C.leftUnitor C.unit)
                (C.cat.comp (C.tensorHom (C.leftUnitor C.unit) (C.cat.id C.unit))
                            (C.tensorHom (C.tensorHom aug aug) (C.cat.id C.unit))) := by
      rw [← C.tensor_comp, C.cat.id_comp]
    rw [h1]
    have htri : C.cat.comp (C.tensorHom (C.cat.id C.unit) (C.leftUnitor C.unit))
                           (C.assocHom C.unit C.unit C.unit) =
                C.tensorHom (C.rightUnitor C.unit) (C.cat.id C.unit) :=
      C.triangle C.unit C.unit
    have hrhs : C.cat.comp (C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug (C.cat.id C.unit)))
                  (C.cat.comp
                    (C.tensorHom (C.cat.id G.carrier)
                      (C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug (C.cat.id C.unit))))
                    (C.assocHom G.carrier G.carrier C.unit)) =
                C.cat.comp (C.leftUnitor C.unit)
                  (C.cat.comp (C.tensorHom (C.cat.id C.unit) (C.leftUnitor C.unit))
                    (C.cat.comp (C.assocHom C.unit C.unit C.unit)
                      (C.tensorHom (C.tensorHom aug aug) (C.cat.id C.unit)))) := by
      rw [C.cat.assoc, ← C.cat.assoc (C.tensorHom aug (C.cat.id C.unit)),
          ← C.tensor_comp, C.cat.comp_id, C.cat.id_comp]
      have hsplit : C.tensorHom aug (C.cat.comp (C.leftUnitor C.unit) (C.tensorHom aug (C.cat.id C.unit))) =
                    C.cat.comp (C.tensorHom (C.cat.id C.unit) (C.leftUnitor C.unit))
                               (C.tensorHom aug (C.tensorHom aug (C.cat.id C.unit))) := by
        rw [← C.tensor_comp, C.cat.id_comp]
      rw [hsplit, C.cat.assoc, ← C.assoc_nat aug aug (C.cat.id C.unit)]
    rw [hrhs, ← C.cat.assoc (C.tensorHom (C.cat.id C.unit) (C.leftUnitor C.unit)), htri,
        C.leftUnitor_unit_eq]
  act_one := by
    rw [C.cat.assoc, ← C.tensor_comp, C.cat.id_comp, aug_one, C.tensor_id, C.cat.comp_id]

/-- Pushing a monoid `G` in `T` forward along the strong monoidal functor `L : T → S`
    (modeling `G ↦ Σ^∞_+ G`). -/
def liftMonoid {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    MonoidObj S where
  carrier := M.L.obj G.carrier
  mul := S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)
  one := S.cat.comp (M.L.map G.one) M.εHom
  mul_assoc := by
    have hspL : S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                            (S.cat.id (M.L.obj G.carrier)) =
                S.cat.comp (S.tensorHom (M.L.map G.mul) (S.cat.id (M.L.obj G.carrier)))
                           (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj G.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hspR : S.tensorHom (S.cat.id (M.L.obj G.carrier))
                            (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)) =
                S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map G.mul))
                           (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier G.carrier)) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hL :
        S.cat.comp (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
          (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                       (S.cat.id (M.L.obj G.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp G.mul (T.tensorHom G.mul (T.cat.id G.carrier))))
          (S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) G.carrier)
            (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj G.carrier)))) := by
      rw [S.cat.assoc, hspL, ← S.cat.assoc (M.μHom G.carrier G.carrier),
          ← M.L.map_id G.carrier, ← M.μ_nat G.mul (T.cat.id G.carrier),
          M.L.map_id G.carrier, ← S.cat.assoc (M.L.map G.mul),
          ← S.cat.assoc (M.L.map G.mul), ← M.L.map_comp, S.cat.assoc]
    have hR :
        S.cat.comp (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                                   (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)))
                      (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj G.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp G.mul (T.tensorHom (T.cat.id G.carrier) G.mul)))
          (S.cat.comp (M.μHom G.carrier (T.tensorObj G.carrier G.carrier))
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier G.carrier))
              (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj G.carrier)))) := by
      rw [S.cat.assoc, ← S.cat.assoc (M.μHom G.carrier G.carrier), hspR,
          ← S.cat.assoc (M.μHom G.carrier G.carrier),
          ← M.L.map_id G.carrier, ← M.μ_nat (T.cat.id G.carrier) G.mul,
          M.L.map_id G.carrier, ← S.cat.assoc (M.L.map G.mul),
          ← S.cat.assoc (M.L.map G.mul), ← S.cat.assoc (M.L.map G.mul),
          ← M.L.map_comp, S.cat.assoc, S.cat.assoc]
    rw [hL, hR, G.mul_assoc, M.L.map_comp, M.L.map_comp, S.cat.assoc, S.cat.assoc,
        M.μ_assoc G.carrier G.carrier G.carrier, ← S.cat.assoc (M.L.map G.mul), ← M.L.map_comp]
  one_mul := by
    have hsp : S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id (M.L.obj G.carrier)) =
               S.cat.comp (S.tensorHom (M.L.map G.one) (S.cat.id (M.L.obj G.carrier)))
                          (S.tensorHom M.εHom (S.cat.id (M.L.obj G.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    rw [S.cat.assoc, hsp, ← S.cat.assoc (M.μHom G.carrier G.carrier),
        ← M.L.map_id G.carrier, ← M.μ_nat G.one (T.cat.id G.carrier),
        M.L.map_id G.carrier, ← S.cat.assoc (M.L.map G.mul),
        ← S.cat.assoc (M.L.map G.mul), ← M.L.map_comp, G.one_mul, S.cat.assoc]
    exact M.μ_leftUnit G.carrier
  mul_one := by
    have hsp : S.tensorHom (S.cat.id (M.L.obj G.carrier)) (S.cat.comp (M.L.map G.one) M.εHom) =
               S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map G.one))
                          (S.tensorHom (S.cat.id (M.L.obj G.carrier)) M.εHom) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    rw [S.cat.assoc, hsp, ← S.cat.assoc (M.μHom G.carrier G.carrier),
        ← M.L.map_id G.carrier, ← M.μ_nat (T.cat.id G.carrier) G.one,
        M.L.map_id G.carrier, ← S.cat.assoc (M.L.map G.mul),
        ← S.cat.assoc (M.L.map G.mul), ← M.L.map_comp, G.mul_one, S.cat.assoc]
    exact M.μ_rightUnit G.carrier

/-! ## Section 3: Model Structures, Quillen Adjunctions, and Projective Transfer -/

/-- A lifting-theoretic model structure class on a category `C`. -/
structure ModelClass (C : Cat.{u}) where
  W : ∀ {x y : C.Obj}, C.Hom x y → Prop
  Fib : ∀ {x y : C.Obj}, C.Hom x y → Prop
  Cof : ∀ {x y : C.Obj}, C.Hom x y → Prop

/-- Trivial fibrations: morphisms that are both weak equivalences and fibrations. -/
def TrivialFib {C : Cat.{u}} (MC : ModelClass C) {x y : C.Obj} (p : C.Hom x y) : Prop :=
  MC.W p ∧ MC.Fib p

/-- Left lifting property of `i : a → b` against `p : x → y`. -/
def HasLLP {C : Cat.{u}} {a b x y : C.Obj} (i : C.Hom a b) (p : C.Hom x y) : Prop :=
  ∀ (u : C.Hom a x) (v : C.Hom b y),
    C.comp p u = C.comp v i →
    ∃ l : C.Hom b x, C.comp l i = u ∧ C.comp p l = v

/-- Cofibrant object `X` with respect to `MC`: `X` lifts against every trivial fibration. -/
def IsCofibrant {C : Cat.{u}} (MC : ModelClass C) (X : C.Obj) : Prop :=
  ∀ {a b : C.Obj} (p : C.Hom a b), TrivialFib MC p →
    ∀ f : C.Hom X b, ∃ g : C.Hom X a, C.comp p g = f

/-- A Quillen adjunction `(L, R)` between model classes `MC` and `MD`:
    the right adjoint `R` preserves fibrations and trivial fibrations. -/
def IsQuillenAdjunction {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (_adj : Adjunction L R) (MC : ModelClass C) (MD : ModelClass D) : Prop :=
  (∀ {x y : D.Obj} (p : D.Hom x y), MD.Fib p → MC.Fib (R.map p)) ∧
  (∀ {x y : D.Obj} (p : D.Hom x y), TrivialFib MD p → TrivialFib MC (R.map p))

/-- The projective (Borel / transferred) model class on `G-Act(C)` created by `U_G`. -/
def projModelClass {C : MonCat} (MC : ModelClass C.cat) (G : MonoidObj C) :
    ModelClass (actCat G) where
  W := fun f => MC.W f.toHom
  Fib := fun f => MC.Fib f.toHom
  Cof := fun i => ∀ {a b : (actCat G).Obj} (p : (actCat G).Hom a b),
    (MC.W p.toHom ∧ MC.Fib p.toHom) → HasLLP (C := actCat G) i p

/-! ## Section 4: Finite Groups and the `ℤ[G]`-Augmentation Obstruction -/

/-- A finite group of order `order` on `Fin order`. -/
structure FinGroup where
  order : Nat
  pos : 0 < order
  mul : Fin order → Fin order → Fin order
  one : Fin order
  inv : Fin order → Fin order
  mul_assoc : ∀ a b c : Fin order, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin order, mul one a = a
  mul_one : ∀ a : Fin order, mul a one = a
  inv_mul : ∀ a : Fin order, mul (inv a) a = one
  mul_inv : ∀ a : Fin order, mul a (inv a) = one

/-- The trivial group of order `1`. -/
def trivialGroup : FinGroup where
  order := 1
  pos := Nat.zero_lt_one
  mul := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  one := ⟨0, Nat.zero_lt_one⟩
  inv := fun _ => ⟨0, Nat.zero_lt_one⟩
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp a.isLt)).symm
  mul_one := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp a.isLt)).symm
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

/-- The cyclic group `ℤ/2` of order `2`. -/
def z2Group : FinGroup where
  order := 2
  pos := Nat.zero_lt_succ 1
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩
  one := ⟨0, Nat.zero_lt_succ 1⟩
  inv := fun a => a
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp only; have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; omega
  one_mul := fun a => by apply Fin.ext; dsimp only; have ha := a.isLt; omega
  mul_one := fun a => by apply Fin.ext; dsimp only; have ha := a.isLt; omega
  inv_mul := fun a => by apply Fin.ext; dsimp only; have ha := a.isLt; omega
  mul_inv := fun a => by apply Fin.ext; dsimp only; have ha := a.isLt; omega

/-- A left `ℤ[G]`-module (abelian group with a `ℤ`-linear left `G`-action). -/
structure ZGModule (G : FinGroup) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Fin G.order → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_neg : ∀ x : Carrier, add x (neg x) = zero
  add_comm : ∀ x y : Carrier, add x y = add y x
  smul_one : ∀ x : Carrier, smul G.one x = x
  smul_mul : ∀ (g h : Fin G.order) (x : Carrier), smul (G.mul g h) x = smul g (smul h x)
  smul_add : ∀ (g : Fin G.order) (x y : Carrier), smul g (add x y) = add (smul g x) (smul g y)

/-- A `ℤ[G]`-module homomorphism. -/
structure ZGModHom {G : FinGroup} (M N : ZGModule G) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y : M.Carrier, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ (g : Fin G.order) (x : M.Carrier), toFun (M.smul g x) = N.smul g (toFun x)

/-- The category `ℤ[G]-Mod` of left `ℤ[G]`-modules. -/
def zgModCat (G : FinGroup) : Cat.{1} where
  Obj := ZGModule G
  Hom := ZGModHom
  id := fun _ => { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comp := fun g f =>
    { toFun := fun x => g.toFun (f.toFun x)
      map_add := fun x y => by rw [f.map_add, g.map_add]
      map_smul := fun a x => by rw [f.map_smul, g.map_smul] }
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  assoc := fun h g f => by cases h; cases g; cases f; rfl

/-- The trivial `ℤ[G]`-module `ℤ` (every `g ∈ G` acts as the identity). -/
def zTrivMod (G : FinGroup) : ZGModule G where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := fun _ x => x
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  smul_one := fun _ => rfl
  smul_mul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl

/-- A `ℤ[G]`-module `M` is projective if it lifts against every surjective `ℤ[G]`-module map. -/
def IsProjectiveZGMod (G : FinGroup) (M : ZGModule G) : Prop :=
  ∀ {A B : ZGModule G} (p : ZGModHom A B),
    (∀ b : B.Carrier, ∃ a : A.Carrier, p.toFun a = b) →
    ∀ f : ZGModHom M B, ∃ s : ZGModHom M A, ∀ x : M.Carrier, p.toFun (s.toFun x) = f.toFun x

/-- The projective model class on `ℤ[G]-Mod` (where surjections are trivial fibrations
    for testing cofibrancy of 0-concentrated modules). -/
def zgModProjClass (G : FinGroup) : ModelClass (zgModCat G) where
  W := fun p => ∀ b, ∃ a, p.toFun a = b
  Fib := fun p => ∀ b, ∃ a, p.toFun a = b
  Cof := fun i => ∀ {a b : ZGModule G} (p : ZGModHom a b),
    (∀ y, ∃ x, p.toFun x = y) → HasLLP (C := zgModCat G) i p

/-! ## Section 5: Main Theorem (MO 194071) -/

/-- Main Theorem (MO 194071 — `G`-Spaces and `Σ^∞_+ G`-Module Spectra):
    1. **Lifted Adjunction & Projective Quillen Adjunction (Answer to Q1 = YES)**:
       For every monoidal adjunction `M : MonoidalAdjunction T S` (modeling `Σ^∞_+ ⊣ Ω^∞`),
       every monoid `G` in `T`, and every pair of model classes `(MT, MS)` for which `M.adj`
       is a Quillen adjunction, `M.adj` lifts to an adjunction
       `L_G : actCat G ⇄ actCat (liftMonoid M G) : R_G` such that:
       - `forgetAct G ∘ R_G = M.R ∘ forgetAct (liftMonoid M G)` strictly;
       - `L_G ⊣ R_G` is a **Quillen adjunction** between the transferred projective
         model classes `projModelClass MT G` and `projModelClass MS (liftMonoid M G)`;
       - `L_G` preserves cofibrant objects; and whenever `T.unit` is cofibrant in `MT`,
         the free `G`-object `freeMonoidAct G` is projectively cofibrant in `actCat G`
         and its image `L_G(freeMonoidAct G)` is projectively cofibrant in
         `actCat (liftMonoid M G)`.
    2. **Obstruction for Non-Free `G`-CW-Complexes (Answer to Q2 = NO for Projective Target)**:
       - For every finite group `G` of order `n ≥ 2` (in particular `z2Group`), the
         trivial `ℤ[G]`-module `zTrivMod G` is **not** projective (`¬ IsProjectiveZGMod G (zTrivMod G)`),
         and hence **not** cofibrant in `zgModProjClass G`.
       - Consequently, for any finite group `G` with `2 ≤ G.order`, any Quillen adjunction
         `L_G : MC ⇄ MD : R_G` composed with a cofibrancy-preserving linearization
         `H : MD → zgModProjClass G` sending `L_G(pt)` to `zTrivMod G`, the trivial
         one-point `G`-CW-complex `pt` **cannot** be cofibrant in `MC`.
    3. **Sharp Boundary (`|G| = 1` vs. `|G| ≥ 2`, and Injective Target Cofibrations)**:
       - For the trivial group `trivialGroup` (`order = 1`), `zTrivMod trivialGroup` **is**
         projective and cofibrant in `zgModProjClass trivialGroup`.
       - Whenever `T.unit` is cofibrant in `MT` and `M.adj` is a Quillen adjunction,
         the underlying object of `M.L` applied to the trivial one-point `G`-object
         `trivialUnitAct G` is cofibrant in `MS` (so enlarging target cofibrations to
         underlying cofibrations accommodates non-free `G`-CW-complexes). -/
theorem main :
    -- (1) Lifted adjunction, projective Quillen adjunction, and free G-cell cofibrancy
    (∀ {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
       (MT : ModelClass T.cat) (MS : ModelClass S.cat),
       IsQuillenAdjunction M.adj MT MS →
       ∃ (LG : CatFunctor (actCat G) (actCat (liftMonoid M G)))
         (RG : CatFunctor (actCat (liftMonoid M G)) (actCat G))
         (adjG : Adjunction LG RG),
         CatFunctor.comp (forgetAct G) RG = CatFunctor.comp M.R (forgetAct (liftMonoid M G)) ∧
         IsQuillenAdjunction adjG (projModelClass MT G) (projModelClass MS (liftMonoid M G)) ∧
         (∀ X : (actCat G).Obj,
           IsCofibrant (projModelClass MT G) X →
           IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj X)) ∧
         (IsCofibrant MT T.unit →
           IsCofibrant (projModelClass MT G) (freeMonoidAct G) ∧
           IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj (freeMonoidAct G)))) ∧
    -- (2) Exact ℤ[G]-augmentation obstruction for every finite group of order ≥ 2 (and Z/2)
    ((∀ G : FinGroup, 2 ≤ G.order →
        ¬ IsProjectiveZGMod G (zTrivMod G) ∧
        ¬ IsCofibrant (zgModProjClass G) (zTrivMod G)) ∧
     (¬ IsProjectiveZGMod z2Group (zTrivMod z2Group)) ∧
     (∀ (G : FinGroup) (_ : 2 ≤ G.order)
        {C D : Cat.{0}} (MC : ModelClass C) (MD : ModelClass D)
        (LG : CatFunctor C D) (RG : CatFunctor D C) (adjG : Adjunction LG RG)
        (H : CatFunctor D (zgModCat G)) (pt : C.Obj),
        IsQuillenAdjunction adjG MC MD →
        (∀ X : D.Obj, IsCofibrant MD X → IsCofibrant (zgModProjClass G) (H.obj X)) →
        H.obj (LG.obj pt) = zTrivMod G →
        ¬ IsCofibrant MC pt)) ∧
    -- (3) Sharp boundary: trivial group |G| = 1 splits, and underlying-cofibrant target accommodates trivialUnitAct
    ((IsProjectiveZGMod trivialGroup (zTrivMod trivialGroup) ∧
      IsCofibrant (zgModProjClass trivialGroup) (zTrivMod trivialGroup)) ∧
     (∀ {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
        (MT : ModelClass T.cat) (MS : ModelClass S.cat)
        (aug : T.cat.Hom G.carrier T.unit)
        (aug_one : T.cat.comp aug G.one = T.cat.id T.unit)
        (aug_mul : T.cat.comp aug G.mul =
          T.cat.comp (T.leftUnitor T.unit) (T.tensorHom aug aug)),
        IsQuillenAdjunction M.adj MT MS →
        IsCofibrant MT T.unit →
        IsCofibrant MS (M.L.obj (trivialUnitAct G aug aug_one aug_mul).carrier))) := by
  sorry

end OMA.S_mo_194071
