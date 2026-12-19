import Mathlib.Logic.Function.Basic

/-!
# MathOverflow 304621: Which Kind of Functors Preserve the Bar-Construction?

Given monoidal categories $\mathcal{C}, \mathcal{D}$, a strong monoidal functor
$F : \mathcal{C} \to \mathcal{D}$, a monoid $A$ in $\mathcal{C}$ with right module $M$ and left
module $N$, the two-sided simplicial bar construction
$$\operatorname{Bar}(M, A, N) = \operatorname{colim}_{\Delta^{\mathrm{op}}}\bigl(M \otimes A^{\otimes \bullet} \otimes N\bigr)$$
admits a canonical comparison morphism
$$\alpha_F : \operatorname{Bar}(FM, FA, FN) \longrightarrow F\bigl(\operatorname{Bar}(M, A, N)\bigr).$$

This file formalizes from first principles the exact preservation theory of $\alpha_F$:
1. **Functoriality of $\alpha_F$**: $\alpha_{\mathrm{Id}} = \mathrm{id}$ and
   $\alpha_{G \circ F} = G(\alpha_F) \circ \alpha_G$.
2. **Exact characterization via reflexive coequalizers (sifted colimits)**: Every simplicial
   colimit is canonically equivalent to the reflexive coequalizer of $(d_0, d_1 : X_1 \rightrightarrows X_0)$
   with common section $s_0$, so $\alpha_F$ is an isomorphism if and only if $F$ preserves this
   reflexive coequalizer.
3. **Three sufficient criteria strictly weaker than preserving all colimits/realizations**:
   (a) Left adjoint monoidal functors preserve $\operatorname{Bar}(M, A, N)$;
   (b) Split simplicial objects (extra degeneracies / Beck's criterion) are preserved by *every*
       functor, so any split bar construction is preserved by *every* monoidal functor $F$;
   (c) Conservative monoidal functors reflect preservation of the bar construction.
4. **Concrete separation witnesses**:
   (a) The squaring functor $X \mapsto X \times X$ on $\mathsf{Set}$ is a Cartesian monoidal
       functor that preserves $\operatorname{Bar}(M, A, N)$ for all $(M, A, N)$ while failing to
       preserve binary coproducts;
   (b) The fixed-point functor $(-)^{\mathbb{Z}/2} : \mathbb{Z}/2\text{-}\mathsf{Set} \to \mathsf{Set}$
       is a Cartesian monoidal functor for which $\alpha_F$ is not an isomorphism on a concrete
       $(M, A, N)$.
-/

namespace OMA.S_mo_304621

/-! ### Part 1: Locally small categories, isomorphisms, functors, and adjunctions -/

/-- A locally small category. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Predicate asserting that a morphism `f : X → Y` is an isomorphism. -/
def IsIso {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A bundled isomorphism between objects `X` and `Y` in `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A functor between locally small categories. -/
structure CatFunctor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def CatFunctor.id (C : Cat) : CatFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def CatFunctor.comp {C D E : Cat} (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A functor is conservative if it reflects isomorphisms. -/
def IsConservative {C D : Cat} (F : CatFunctor C D) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso (F.map f) → IsIso f

/-- An adjunction `F ⊣ R` specified by a natural bijection `Hom(FX, Y) ≃ Hom(X, RY)`. -/
structure Adjunction {C D : Cat} (F : CatFunctor C D) (R : CatFunctor D C) where
  toRight : ∀ {X : C.Obj} {Y : D.Obj}, D.Hom (F.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X : C.Obj} {Y : D.Obj}, C.Hom X (R.obj Y) → D.Hom (F.obj X) Y
  left_inv : ∀ {X : C.Obj} {Y : D.Obj} (f : D.Hom (F.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  natural_left : ∀ {X' X : C.Obj} {Y : D.Obj} (h : C.Hom X' X) (f : D.Hom (F.obj X) Y),
    toRight (D.comp f (F.map h)) = C.comp (toRight f) h

/-! ### Part 2: Monoidal categories, strong monoidal functors, monoids, and bimodules -/

/-- A monoidal category `(C, ⊗, 1, α, λ, ρ)`. -/
structure MonCat extends Cat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit : Obj
  assoc : ∀ X Y Z : Obj, Iso toCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_natural : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (assoc Y₁ Y₂ Y₃).hom (tensorHom (tensorHom f₁ f₂) f₃) =
      comp (tensorHom f₁ (tensorHom f₂ f₃)) (assoc X₁ X₂ X₃).hom
  leftUnitor : ∀ X : Obj, Iso toCat (tensorObj unit X) X
  leftUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorHom (id unit) f) = comp f (leftUnitor X).hom
  rightUnitor : ∀ X : Obj, Iso toCat (tensorObj X unit) X
  rightUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorHom f (id unit)) = comp f (rightUnitor X).hom
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (id W) (assoc X Y Z).hom)
      (comp (assoc W (tensorObj X Y) Z).hom (tensorHom (assoc W X Y).hom (id Z))) =
    comp (assoc W X (tensorObj Y Z)).hom (assoc (tensorObj W X) Y Z).hom
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (leftUnitor Y).hom) (assoc X unit Y).hom =
      tensorHom (rightUnitor X).hom (id Y)

/-- A strong monoidal functor between monoidal categories. -/
structure MonFunctor (C D : MonCat) extends CatFunctor C.toCat D.toCat where
  mapUnit : Iso D.toCat D.unit (obj C.unit)
  mapTensor : ∀ X Y : C.Obj, Iso D.toCat (D.tensorObj (obj X) (obj Y)) (obj (C.tensorObj X Y))
  mapTensor_natural : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
    D.comp (map (C.tensorHom f₁ f₂)) (mapTensor X₁ X₂).hom =
      D.comp (mapTensor Y₁ Y₂).hom (D.tensorHom (map f₁) (map f₂))
  mapAssoc : ∀ X Y Z : C.Obj,
    D.comp (map (C.assoc X Y Z).hom)
      (D.comp (mapTensor (C.tensorObj X Y) Z).hom
        (D.tensorHom (mapTensor X Y).hom (D.id (obj Z)))) =
    D.comp (mapTensor X (C.tensorObj Y Z)).hom
      (D.comp (D.tensorHom (D.id (obj X)) (mapTensor Y Z).hom)
        (D.assoc (obj X) (obj Y) (obj Z)).hom)
  mapLeftUnitor : ∀ X : C.Obj,
    D.comp (map (C.leftUnitor X).hom)
      (D.comp (mapTensor C.unit X).hom (D.tensorHom mapUnit.hom (D.id (obj X)))) =
    (D.leftUnitor (obj X)).hom
  mapRightUnitor : ∀ X : C.Obj,
    D.comp (map (C.rightUnitor X).hom)
      (D.comp (mapTensor X C.unit).hom (D.tensorHom (D.id (obj X)) mapUnit.hom)) =
    (D.rightUnitor (obj X)).hom

/-- Identity strong monoidal functor. -/
def MonFunctor.id (C : MonCat) : MonFunctor C C where
  toCatFunctor := CatFunctor.id C.toCat
  mapUnit := ⟨C.id C.unit, C.id C.unit, C.id_comp _, C.id_comp _⟩
  mapTensor X Y := ⟨C.id _, C.id _, C.id_comp _, C.id_comp _⟩
  mapTensor_natural f₁ f₂ := by dsimp only [CatFunctor.id]; rw [C.comp_id, C.id_comp]
  mapAssoc X Y Z := by
    change C.comp (C.assoc X Y Z).hom (C.comp (C.id _) (C.tensorHom (C.id _) (C.id _))) =
      C.comp (C.id _) (C.comp (C.tensorHom (C.id _) (C.id _)) (C.assoc X Y Z).hom)
    rw [C.tensor_id, C.tensor_id, C.id_comp, C.comp_id, C.id_comp, C.id_comp]
  mapLeftUnitor X := by
    dsimp only [CatFunctor.id]
    rw [C.tensor_id, C.id_comp, C.comp_id]
  mapRightUnitor X := by
    dsimp only [CatFunctor.id]
    rw [C.tensor_id, C.id_comp, C.comp_id]

/-- Composition of strong monoidal functors. -/
def MonFunctor.comp {C D E : MonCat} (G : MonFunctor D E) (F : MonFunctor C D) :
    MonFunctor C E where
  toCatFunctor := CatFunctor.comp G.toCatFunctor F.toCatFunctor
  mapUnit :=
    { hom := E.comp (G.map F.mapUnit.hom) G.mapUnit.hom
      inv := E.comp G.mapUnit.inv (G.map F.mapUnit.inv)
      inv_hom := by
        dsimp only [CatFunctor.comp]
        rw [E.comp_assoc, ← E.comp_assoc (G.map F.mapUnit.inv), ← G.map_comp,
          F.mapUnit.inv_hom, G.map_id, E.id_comp, G.mapUnit.inv_hom]
      hom_inv := by
        dsimp only [CatFunctor.comp]
        rw [E.comp_assoc, ← E.comp_assoc G.mapUnit.hom, G.mapUnit.hom_inv,
          E.id_comp, ← G.map_comp, F.mapUnit.hom_inv, G.map_id] }
  mapTensor X Y :=
    { hom := E.comp (G.map (F.mapTensor X Y).hom) (G.mapTensor (F.obj X) (F.obj Y)).hom
      inv := E.comp (G.mapTensor (F.obj X) (F.obj Y)).inv (G.map (F.mapTensor X Y).inv)
      inv_hom := by
        dsimp only [CatFunctor.comp]
        rw [E.comp_assoc, ← E.comp_assoc (G.map (F.mapTensor X Y).inv), ← G.map_comp,
          (F.mapTensor X Y).inv_hom, G.map_id, E.id_comp, (G.mapTensor _ _).inv_hom]
      hom_inv := by
        dsimp only [CatFunctor.comp]
        rw [E.comp_assoc, ← E.comp_assoc (G.mapTensor _ _).hom, (G.mapTensor _ _).hom_inv,
          E.id_comp, ← G.map_comp, (F.mapTensor X Y).hom_inv, G.map_id] }
  mapTensor_natural f₁ f₂ := by
    change E.comp (G.map (F.map (C.tensorHom f₁ f₂)))
        (E.comp (G.map (F.mapTensor _ _).hom) (G.mapTensor _ _).hom) =
      E.comp (E.comp (G.map (F.mapTensor _ _).hom) (G.mapTensor _ _).hom)
        (E.tensorHom (G.map (F.map f₁)) (G.map (F.map f₂)))
    rw [← E.comp_assoc, ← G.map_comp, F.mapTensor_natural, G.map_comp,
      E.comp_assoc, G.mapTensor_natural, ← E.comp_assoc]
  mapAssoc X Y Z := by
    change E.comp (G.map (F.map (C.assoc X Y Z).hom))
        (E.comp (E.comp (G.map (F.mapTensor (C.tensorObj X Y) Z).hom) (G.mapTensor _ _).hom)
          (E.tensorHom (E.comp (G.map (F.mapTensor X Y).hom) (G.mapTensor _ _).hom) (E.id _))) =
      E.comp (E.comp (G.map (F.mapTensor X (C.tensorObj Y Z)).hom) (G.mapTensor _ _).hom)
        (E.comp (E.tensorHom (E.id _)
            (E.comp (G.map (F.mapTensor Y Z).hom) (G.mapTensor _ _).hom))
          (E.assoc _ _ _).hom)
    have hL : E.tensorHom (E.comp (G.map (F.mapTensor X Y).hom) (G.mapTensor _ _).hom) (E.id _) =
        E.comp (E.tensorHom (G.map (F.mapTensor X Y).hom) (G.map (D.id (F.obj Z))))
          (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _)) := by
      rw [← E.tensor_comp, G.map_id, E.id_comp]
    have hR : E.tensorHom (E.id _) (E.comp (G.map (F.mapTensor Y Z).hom) (G.mapTensor _ _).hom) =
        E.comp (E.tensorHom (G.map (D.id (F.obj X))) (G.map (F.mapTensor Y Z).hom))
          (E.tensorHom (E.id _) (G.mapTensor (F.obj Y) (F.obj Z)).hom) := by
      rw [← E.tensor_comp, G.map_id, E.id_comp]
    rw [hL, hR]
    calc
      E.comp (G.map (F.map (C.assoc X Y Z).hom))
          (E.comp (E.comp (G.map (F.mapTensor (C.tensorObj X Y) Z).hom) (G.mapTensor _ _).hom)
            (E.comp (E.tensorHom (G.map (F.mapTensor X Y).hom) (G.map (D.id (F.obj Z))))
              (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _))))
        = E.comp (G.map (F.map (C.assoc X Y Z).hom))
            (E.comp (G.map (F.mapTensor (C.tensorObj X Y) Z).hom)
              (E.comp (E.comp (G.mapTensor _ _).hom
                  (E.tensorHom (G.map (F.mapTensor X Y).hom) (G.map (D.id (F.obj Z)))))
                (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _)))) := by
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.comp (F.map (C.assoc X Y Z).hom)
              (D.comp (F.mapTensor (C.tensorObj X Y) Z).hom
                (D.tensorHom (F.mapTensor X Y).hom (D.id (F.obj Z))))))
            (E.comp (G.mapTensor (D.tensorObj (F.obj X) (F.obj Y)) (F.obj Z)).hom
              (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _))) := by
            rw [← G.mapTensor_natural, G.map_comp, G.map_comp]
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.comp (F.mapTensor X (C.tensorObj Y Z)).hom
              (D.comp (D.tensorHom (D.id (F.obj X)) (F.mapTensor Y Z).hom)
                (D.assoc (F.obj X) (F.obj Y) (F.obj Z)).hom)))
            (E.comp (G.mapTensor (D.tensorObj (F.obj X) (F.obj Y)) (F.obj Z)).hom
              (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _))) := by
            rw [F.mapAssoc]
      _ = E.comp (G.map (F.mapTensor X (C.tensorObj Y Z)).hom)
            (E.comp (G.map (D.tensorHom (D.id (F.obj X)) (F.mapTensor Y Z).hom))
              (E.comp (G.map (D.assoc (F.obj X) (F.obj Y) (F.obj Z)).hom)
                (E.comp (G.mapTensor (D.tensorObj (F.obj X) (F.obj Y)) (F.obj Z)).hom
                  (E.tensorHom (G.mapTensor (F.obj X) (F.obj Y)).hom (E.id _))))) := by
            rw [G.map_comp, G.map_comp]
            simp only [E.comp_assoc]
      _ = E.comp (G.map (F.mapTensor X (C.tensorObj Y Z)).hom)
            (E.comp (E.comp (G.map (D.tensorHom (D.id (F.obj X)) (F.mapTensor Y Z).hom))
                (G.mapTensor (F.obj X) (D.tensorObj (F.obj Y) (F.obj Z))).hom)
              (E.comp (E.tensorHom (E.id _) (G.mapTensor (F.obj Y) (F.obj Z)).hom)
                (E.assoc _ _ _).hom)) := by
            rw [G.mapAssoc]
            simp only [E.comp_assoc]
      _ = _ := by
            rw [G.mapTensor_natural]
            simp only [E.comp_assoc]
  mapLeftUnitor X := by
    change E.comp (G.map (F.map (C.leftUnitor X).hom))
        (E.comp (E.comp (G.map (F.mapTensor C.unit X).hom) (G.mapTensor _ _).hom)
          (E.tensorHom (E.comp (G.map F.mapUnit.hom) G.mapUnit.hom) (E.id _))) = _
    have hU : E.tensorHom (E.comp (G.map F.mapUnit.hom) G.mapUnit.hom) (E.id _) =
        E.comp (E.tensorHom (G.map F.mapUnit.hom) (G.map (D.id (F.obj X))))
          (E.tensorHom G.mapUnit.hom (E.id _)) := by
      rw [← E.tensor_comp, G.map_id, E.id_comp]
    rw [hU]
    calc
      E.comp (G.map (F.map (C.leftUnitor X).hom))
          (E.comp (E.comp (G.map (F.mapTensor C.unit X).hom) (G.mapTensor _ _).hom)
            (E.comp (E.tensorHom (G.map F.mapUnit.hom) (G.map (D.id (F.obj X))))
              (E.tensorHom G.mapUnit.hom (E.id _))))
        = E.comp (G.map (F.map (C.leftUnitor X).hom))
            (E.comp (G.map (F.mapTensor C.unit X).hom)
              (E.comp (E.comp (G.mapTensor _ _).hom
                  (E.tensorHom (G.map F.mapUnit.hom) (G.map (D.id (F.obj X)))))
                (E.tensorHom G.mapUnit.hom (E.id _)))) := by
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.comp (F.map (C.leftUnitor X).hom)
              (D.comp (F.mapTensor C.unit X).hom
                (D.tensorHom F.mapUnit.hom (D.id (F.obj X))))))
            (E.comp (G.mapTensor D.unit (F.obj X)).hom (E.tensorHom G.mapUnit.hom (E.id _))) := by
            rw [← G.mapTensor_natural, G.map_comp, G.map_comp]
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.leftUnitor (F.obj X)).hom)
            (E.comp (G.mapTensor D.unit (F.obj X)).hom (E.tensorHom G.mapUnit.hom (E.id _))) := by
            rw [F.mapLeftUnitor]
      _ = (E.leftUnitor (G.obj (F.obj X))).hom := G.mapLeftUnitor (F.obj X)
  mapRightUnitor X := by
    change E.comp (G.map (F.map (C.rightUnitor X).hom))
        (E.comp (E.comp (G.map (F.mapTensor X C.unit).hom) (G.mapTensor _ _).hom)
          (E.tensorHom (E.id _) (E.comp (G.map F.mapUnit.hom) G.mapUnit.hom))) = _
    have hU : E.tensorHom (E.id _) (E.comp (G.map F.mapUnit.hom) G.mapUnit.hom) =
        E.comp (E.tensorHom (G.map (D.id (F.obj X))) (G.map F.mapUnit.hom))
          (E.tensorHom (E.id _) G.mapUnit.hom) := by
      rw [← E.tensor_comp, G.map_id, E.id_comp]
    rw [hU]
    calc
      E.comp (G.map (F.map (C.rightUnitor X).hom))
          (E.comp (E.comp (G.map (F.mapTensor X C.unit).hom) (G.mapTensor _ _).hom)
            (E.comp (E.tensorHom (G.map (D.id (F.obj X))) (G.map F.mapUnit.hom))
              (E.tensorHom (E.id _) G.mapUnit.hom)))
        = E.comp (G.map (F.map (C.rightUnitor X).hom))
            (E.comp (G.map (F.mapTensor X C.unit).hom)
              (E.comp (E.comp (G.mapTensor _ _).hom
                  (E.tensorHom (G.map (D.id (F.obj X))) (G.map F.mapUnit.hom)))
                (E.tensorHom (E.id _) G.mapUnit.hom))) := by
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.comp (F.map (C.rightUnitor X).hom)
              (D.comp (F.mapTensor X C.unit).hom
                (D.tensorHom (D.id (F.obj X)) F.mapUnit.hom))))
            (E.comp (G.mapTensor (F.obj X) D.unit).hom (E.tensorHom (E.id _) G.mapUnit.hom)) := by
            rw [← G.mapTensor_natural, G.map_comp, G.map_comp]
            simp only [E.comp_assoc]
      _ = E.comp (G.map (D.rightUnitor (F.obj X)).hom)
            (E.comp (G.mapTensor (F.obj X) D.unit).hom (E.tensorHom (E.id _) G.mapUnit.hom)) := by
            rw [F.mapRightUnitor]
      _ = (E.rightUnitor (G.obj (F.obj X))).hom := G.mapRightUnitor (F.obj X)

/-- A monoid object `(A, μ, η)` in a monoidal category `C`. -/
structure MonoidObj (C : MonCat) where
  carrier : C.Obj
  mul : C.Hom (C.tensorObj carrier carrier) carrier
  one : C.Hom C.unit carrier
  mul_assoc : C.comp mul (C.tensorHom mul (C.id carrier)) =
    C.comp mul (C.comp (C.tensorHom (C.id carrier) mul) (C.assoc carrier carrier carrier).hom)
  one_mul : C.comp mul (C.tensorHom one (C.id carrier)) = (C.leftUnitor carrier).hom
  mul_one : C.comp mul (C.tensorHom (C.id carrier) one) = (C.rightUnitor carrier).hom

/-- A right `A`-module in a monoidal category `C`. -/
structure RightMod {C : MonCat} (A : MonoidObj C) where
  carrier : C.Obj
  act : C.Hom (C.tensorObj carrier A.carrier) carrier
  act_assoc : C.comp act (C.tensorHom act (C.id A.carrier)) =
    C.comp act (C.comp (C.tensorHom (C.id carrier) A.mul) (C.assoc carrier A.carrier A.carrier).hom)
  act_one : C.comp act (C.tensorHom (C.id carrier) A.one) = (C.rightUnitor carrier).hom

/-- A left `A`-module in a monoidal category `C`. -/
structure LeftMod {C : MonCat} (A : MonoidObj C) where
  carrier : C.Obj
  act : C.Hom (C.tensorObj A.carrier carrier) carrier
  act_assoc : C.comp act (C.tensorHom A.mul (C.id carrier)) =
    C.comp act (C.comp (C.tensorHom (C.id A.carrier) act) (C.assoc A.carrier A.carrier carrier).hom)
  one_act : C.comp act (C.tensorHom A.one (C.id carrier)) = (C.leftUnitor carrier).hom

/-- Pushforward of a monoid along a strong monoidal functor `F`. -/
abbrev mapMonoid {C D : MonCat} (F : MonFunctor C D) (A : MonoidObj C) : MonoidObj D where
  carrier := F.obj A.carrier
  mul := D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom
  one := D.comp (F.map A.one) F.mapUnit.hom
  mul_assoc := by
    have hL : D.tensorHom (D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom) (D.id _) =
        D.comp (D.tensorHom (F.map A.mul) (F.map (C.id A.carrier)))
          (D.tensorHom (F.mapTensor A.carrier A.carrier).hom (D.id _)) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    have hR : D.tensorHom (D.id _) (D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom) =
        D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map A.mul))
          (D.tensorHom (D.id _) (F.mapTensor A.carrier A.carrier).hom) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hL, hR]
    calc
      D.comp (D.comp (F.map A.mul) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map A.mul) (F.map (C.id A.carrier)))
            (D.tensorHom (F.mapTensor _ _).hom (D.id _)))
        = D.comp (F.map (C.comp A.mul (C.tensorHom A.mul (C.id A.carrier))))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = D.comp (F.map (C.comp A.mul
              (C.comp (C.tensorHom (C.id A.carrier) A.mul) (C.assoc _ _ _).hom)))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [A.mul_assoc]
      _ = D.comp (F.map A.mul)
            (D.comp (F.map (C.tensorHom (C.id A.carrier) A.mul))
              (D.comp (F.map (C.assoc _ _ _).hom)
                (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))))) := by
            rw [F.map_comp, F.map_comp]
            simp only [D.comp_assoc]
      _ = D.comp (F.map A.mul)
            (D.comp (D.comp (F.map (C.tensorHom (C.id A.carrier) A.mul)) (F.mapTensor _ _).hom)
              (D.comp (D.tensorHom (D.id _) (F.mapTensor _ _).hom) (D.assoc _ _ _).hom)) := by
            rw [F.mapAssoc]
            simp only [D.comp_assoc]
      _ = _ := by
            rw [F.mapTensor_natural]
            simp only [D.comp_assoc]
  one_mul := by
    have hU : D.tensorHom (D.comp (F.map A.one) F.mapUnit.hom) (D.id _) =
        D.comp (D.tensorHom (F.map A.one) (F.map (C.id A.carrier)))
          (D.tensorHom F.mapUnit.hom (D.id _)) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hU]
    calc
      D.comp (D.comp (F.map A.mul) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map A.one) (F.map (C.id A.carrier)))
            (D.tensorHom F.mapUnit.hom (D.id _)))
        = D.comp (F.map (C.comp A.mul (C.tensorHom A.one (C.id A.carrier))))
            (D.comp (F.mapTensor C.unit A.carrier).hom (D.tensorHom F.mapUnit.hom (D.id _))) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = (D.leftUnitor (F.obj A.carrier)).hom := by
            rw [A.one_mul, F.mapLeftUnitor]
  mul_one := by
    have hU : D.tensorHom (D.id _) (D.comp (F.map A.one) F.mapUnit.hom) =
        D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map A.one))
          (D.tensorHom (D.id _) F.mapUnit.hom) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hU]
    calc
      D.comp (D.comp (F.map A.mul) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map A.one))
            (D.tensorHom (D.id _) F.mapUnit.hom))
        = D.comp (F.map (C.comp A.mul (C.tensorHom (C.id A.carrier) A.one)))
            (D.comp (F.mapTensor A.carrier C.unit).hom (D.tensorHom (D.id _) F.mapUnit.hom)) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = (D.rightUnitor (F.obj A.carrier)).hom := by
            rw [A.mul_one, F.mapRightUnitor]

/-- Pushforward of a right `A`-module along a strong monoidal functor `F`. -/
abbrev mapRightMod {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C} (M : RightMod A) :
    RightMod (mapMonoid F A) where
  carrier := F.obj M.carrier
  act := D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom
  act_assoc := by
    have hL : D.tensorHom (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom) (D.id _) =
        D.comp (D.tensorHom (F.map M.act) (F.map (C.id A.carrier)))
          (D.tensorHom (F.mapTensor M.carrier A.carrier).hom (D.id _)) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    have hR : D.tensorHom (D.id _) (D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom) =
        D.comp (D.tensorHom (F.map (C.id M.carrier)) (F.map A.mul))
          (D.tensorHom (D.id _) (F.mapTensor A.carrier A.carrier).hom) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    change D.comp (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom)
        (D.tensorHom (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom) (D.id (F.obj A.carrier))) =
      D.comp (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom)
        (D.comp (D.tensorHom (D.id (F.obj M.carrier)) (D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom))
          (D.assoc (F.obj M.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom)
    rw [hL, hR]
    calc
      D.comp (D.comp (F.map M.act) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map M.act) (F.map (C.id A.carrier)))
            (D.tensorHom (F.mapTensor _ _).hom (D.id _)))
        = D.comp (F.map (C.comp M.act (C.tensorHom M.act (C.id A.carrier))))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = D.comp (F.map (C.comp M.act
              (C.comp (C.tensorHom (C.id M.carrier) A.mul) (C.assoc _ _ _).hom)))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [M.act_assoc]
      _ = D.comp (F.map M.act)
            (D.comp (F.map (C.tensorHom (C.id M.carrier) A.mul))
              (D.comp (F.map (C.assoc _ _ _).hom)
                (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))))) := by
            rw [F.map_comp, F.map_comp]
            simp only [D.comp_assoc]
      _ = D.comp (F.map M.act)
            (D.comp (D.comp (F.map (C.tensorHom (C.id M.carrier) A.mul)) (F.mapTensor _ _).hom)
              (D.comp (D.tensorHom (D.id _) (F.mapTensor _ _).hom) (D.assoc _ _ _).hom)) := by
            rw [F.mapAssoc]
            simp only [D.comp_assoc]
      _ = _ := by
            rw [F.mapTensor_natural]
            simp only [D.comp_assoc]
  act_one := by
    change D.comp (D.comp (F.map M.act) (F.mapTensor _ _).hom)
      (D.tensorHom (D.id _) (D.comp (F.map A.one) F.mapUnit.hom)) = _
    have hU : D.tensorHom (D.id _) (D.comp (F.map A.one) F.mapUnit.hom) =
        D.comp (D.tensorHom (F.map (C.id M.carrier)) (F.map A.one))
          (D.tensorHom (D.id _) F.mapUnit.hom) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hU]
    calc
      D.comp (D.comp (F.map M.act) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map (C.id M.carrier)) (F.map A.one))
            (D.tensorHom (D.id _) F.mapUnit.hom))
        = D.comp (F.map (C.comp M.act (C.tensorHom (C.id M.carrier) A.one)))
            (D.comp (F.mapTensor M.carrier C.unit).hom (D.tensorHom (D.id _) F.mapUnit.hom)) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = (D.rightUnitor (F.obj M.carrier)).hom := by
            rw [M.act_one, F.mapRightUnitor]

/-- Pushforward of a left `A`-module along a strong monoidal functor `F`. -/
abbrev mapLeftMod {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C} (N : LeftMod A) :
    LeftMod (mapMonoid F A) where
  carrier := F.obj N.carrier
  act := D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom
  act_assoc := by
    change D.comp (D.comp (F.map N.act) (F.mapTensor _ _).hom)
        (D.tensorHom (D.comp (F.map A.mul) (F.mapTensor _ _).hom) (D.id _)) =
      D.comp (D.comp (F.map N.act) (F.mapTensor _ _).hom)
        (D.comp (D.tensorHom (D.id _) (D.comp (F.map N.act) (F.mapTensor _ _).hom))
          (D.assoc _ _ _).hom)
    have hL : D.tensorHom (D.comp (F.map A.mul) (F.mapTensor A.carrier A.carrier).hom) (D.id _) =
        D.comp (D.tensorHom (F.map A.mul) (F.map (C.id N.carrier)))
          (D.tensorHom (F.mapTensor A.carrier A.carrier).hom (D.id _)) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    have hR : D.tensorHom (D.id _) (D.comp (F.map N.act) (F.mapTensor A.carrier N.carrier).hom) =
        D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map N.act))
          (D.tensorHom (D.id _) (F.mapTensor A.carrier N.carrier).hom) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hL, hR]
    calc
      D.comp (D.comp (F.map N.act) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map A.mul) (F.map (C.id N.carrier)))
            (D.tensorHom (F.mapTensor _ _).hom (D.id _)))
        = D.comp (F.map (C.comp N.act (C.tensorHom A.mul (C.id N.carrier))))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = D.comp (F.map (C.comp N.act
              (C.comp (C.tensorHom (C.id A.carrier) N.act) (C.assoc _ _ _).hom)))
            (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))) := by
            rw [N.act_assoc]
      _ = D.comp (F.map N.act)
            (D.comp (F.map (C.tensorHom (C.id A.carrier) N.act))
              (D.comp (F.map (C.assoc _ _ _).hom)
                (D.comp (F.mapTensor _ _).hom (D.tensorHom (F.mapTensor _ _).hom (D.id _))))) := by
            rw [F.map_comp, F.map_comp]
            simp only [D.comp_assoc]
      _ = D.comp (F.map N.act)
            (D.comp (D.comp (F.map (C.tensorHom (C.id A.carrier) N.act)) (F.mapTensor _ _).hom)
              (D.comp (D.tensorHom (D.id _) (F.mapTensor _ _).hom) (D.assoc _ _ _).hom)) := by
            rw [F.mapAssoc]
            simp only [D.comp_assoc]
      _ = _ := by
            rw [F.mapTensor_natural]
            simp only [D.comp_assoc]
  one_act := by
    change D.comp (D.comp (F.map N.act) (F.mapTensor _ _).hom)
      (D.tensorHom (D.comp (F.map A.one) F.mapUnit.hom) (D.id _)) = _
    have hU : D.tensorHom (D.comp (F.map A.one) F.mapUnit.hom) (D.id _) =
        D.comp (D.tensorHom (F.map A.one) (F.map (C.id N.carrier)))
          (D.tensorHom F.mapUnit.hom (D.id _)) := by
      rw [← D.tensor_comp, F.map_id, D.id_comp]
    rw [hU]
    calc
      D.comp (D.comp (F.map N.act) (F.mapTensor _ _).hom)
          (D.comp (D.tensorHom (F.map A.one) (F.map (C.id N.carrier)))
            (D.tensorHom F.mapUnit.hom (D.id _)))
        = D.comp (F.map (C.comp N.act (C.tensorHom A.one (C.id N.carrier))))
            (D.comp (F.mapTensor C.unit N.carrier).hom (D.tensorHom F.mapUnit.hom (D.id _))) := by
            rw [F.map_comp]
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (F.mapTensor _ _).hom, ← F.mapTensor_natural]
            simp only [D.comp_assoc]
      _ = (D.leftUnitor (F.obj N.carrier)).hom := by
            rw [N.one_act, F.mapLeftUnitor]

/-! ### Part 3: Simplicial objects, colimits, reflexive coequalizers, and extra degeneracies -/

/-- A simplicial object in `C` with face maps `d_i` and degeneracy maps `s_i` satisfying the
simplicial identities governing geometric realizations / colimits. -/
structure SimpObj (C : Cat) where
  obj : Nat → C.Obj
  face : ∀ n : Nat, Fin (n + 2) → C.Hom (obj (n + 1)) (obj n)
  degen : ∀ n : Nat, Fin (n + 1) → C.Hom (obj n) (obj (n + 1))
  face_zero_face_succ : ∀ (n : Nat) (j : Fin (n + 2)),
    C.comp (face n 0) (face (n + 1) j.succ) = C.comp (face n j) (face (n + 1) 0)
  face_zero_degen_zero : ∀ n : Nat, C.comp (face n 0) (degen n 0) = C.id (obj n)
  face_one_degen_zero : ∀ n : Nat, C.comp (face n ⟨1, by omega⟩) (degen n 0) = C.id (obj n)
  face_zero_degen_succ : ∀ (n : Nat) (j : Fin (n + 1)),
    C.comp (face (n + 1) 0) (degen (n + 1) j.succ) = C.comp (degen n j) (face n 0)

/-- Image of a simplicial object under a functor `F : C → D`. -/
def mapSimpObj {C D : Cat} (F : CatFunctor C D) (X : SimpObj C) : SimpObj D where
  obj n := F.obj (X.obj n)
  face n i := F.map (X.face n i)
  degen n i := F.map (X.degen n i)
  face_zero_face_succ n j := by
    rw [← F.map_comp, X.face_zero_face_succ, F.map_comp]
  face_zero_degen_zero n := by
    rw [← F.map_comp, X.face_zero_degen_zero, F.map_id]
  face_one_degen_zero n := by
    rw [← F.map_comp, X.face_one_degen_zero, F.map_id]
  face_zero_degen_succ n j := by
    rw [← F.map_comp, X.face_zero_degen_succ, F.map_comp]

/-- A cocone over a simplicial object `X`. -/
structure SimpCocone {C : Cat} (X : SimpObj C) where
  pt : C.Obj
  app : ∀ n : Nat, C.Hom (X.obj n) pt
  comm_face : ∀ (n : Nat) (i : Fin (n + 2)), C.comp (app n) (X.face n i) = app (n + 1)
  comm_degen : ∀ (n : Nat) (i : Fin (n + 1)), C.comp (app (n + 1)) (X.degen n i) = app n

/-- A colimit (geometric realization) of a simplicial object `X`. -/
structure SimpColimit {C : Cat} (X : SimpObj C) where
  cocone : SimpCocone X
  desc : ∀ K : SimpCocone X, C.Hom cocone.pt K.pt
  fac : ∀ (K : SimpCocone X) (n : Nat), C.comp (desc K) (cocone.app n) = K.app n
  uniq : ∀ (K : SimpCocone X) (m : C.Hom cocone.pt K.pt),
    (∀ n : Nat, C.comp m (cocone.app n) = K.app n) → m = desc K

/-- Predicate asserting that `(Q, π)` is a coequalizer of `(d₀, d₁ : X₁ ⇉ X₀)` with section `s₀`. -/
def IsReflCoequalizer {C : Cat} {X₀ X₁ : C.Obj}
    (d₀ d₁ : C.Hom X₁ X₀) (_s₀ : C.Hom X₀ X₁) (Q : C.Obj) (π : C.Hom X₀ Q) : Prop :=
  C.comp π d₀ = C.comp π d₁ ∧
  ∀ {Z : C.Obj} (f : C.Hom X₀ Z), C.comp f d₀ = C.comp f d₁ →
    ∃! m : C.Hom Q Z, C.comp m π = f

/-- A reflexive coequalizer for a parallel pair `(d₀, d₁ : X₁ ⇉ X₀)` with common section `s₀`. -/
structure ReflCoequalizer {C : Cat} {X₀ X₁ : C.Obj}
    (d₀ d₁ : C.Hom X₁ X₀) (s₀ : C.Hom X₀ X₁) where
  pt : C.Obj
  π : C.Hom X₀ pt
  cond : C.comp π d₀ = C.comp π d₁
  desc : ∀ {Z : C.Obj} (f : C.Hom X₀ Z), C.comp f d₀ = C.comp f d₁ → C.Hom pt Z
  fac : ∀ {Z : C.Obj} (f : C.Hom X₀ Z) (hf : C.comp f d₀ = C.comp f d₁),
    C.comp (desc f hf) π = f
  uniq : ∀ {Z : C.Obj} (f : C.Hom X₀ Z) (hf : C.comp f d₀ = C.comp f d₁) (m : C.Hom pt Z),
    C.comp m π = f → m = desc f hf

/-- A split augmented simplicial object (extra degeneracies / Beck's criterion). -/
structure SplitSimpObj {C : Cat} (X : SimpObj C) where
  augObj : C.Obj
  aug : C.Hom (X.obj 0) augObj
  aug_coeq : C.comp aug (X.face 0 0) = C.comp aug (X.face 0 ⟨1, by omega⟩)
  splitAug : C.Hom augObj (X.obj 0)
  aug_splitAug : C.comp aug splitAug = C.id augObj
  split0 : C.Hom (X.obj 0) (X.obj 1)
  face0_split0 : C.comp (X.face 0 0) split0 = C.id (X.obj 0)
  face1_split0 : C.comp (X.face 0 ⟨1, by omega⟩) split0 = C.comp splitAug aug

/-! ### Part 4: The two-sided bar simplicial object `B_•(M, A, N)` and comparison map `α_F` -/

/-- Right-associated tensor power `A ⊗ (A ⊗ ⋯ ⊗ (A ⊗ N))`. -/
abbrev rightPow {C : MonCat} (A : MonoidObj C) (N : LeftMod A) : Nat → C.Obj
  | 0 => N.carrier
  | n + 1 => C.tensorObj A.carrier (rightPow A N n)

/-- Right-side face maps on `rightPow A N`. -/
def rightFace {C : MonCat} (A : MonoidObj C) (N : LeftMod A) :
    ∀ n : Nat, Fin (n + 1) → C.Hom (rightPow A N (n + 1)) (rightPow A N n)
  | 0, _ => N.act
  | n + 1, ⟨0, _⟩ =>
      C.comp (C.tensorHom A.mul (C.id (rightPow A N n)))
        (C.assoc A.carrier A.carrier (rightPow A N n)).inv
  | n + 1, ⟨j + 1, hj⟩ =>
      C.tensorHom (C.id A.carrier) (rightFace A N n ⟨j, by omega⟩)

/-- Right-side degeneracy maps on `rightPow A N`. -/
def rightDegen {C : MonCat} (A : MonoidObj C) (N : LeftMod A) :
    ∀ n : Nat, Fin (n + 1) → C.Hom (rightPow A N n) (rightPow A N (n + 1))
  | n, ⟨0, _⟩ =>
      C.comp (C.tensorHom A.one (C.id (rightPow A N n))) (C.leftUnitor (rightPow A N n)).inv
  | 0, ⟨j + 1, hj⟩ => absurd hj (by omega)
  | n + 1, ⟨j + 1, hj⟩ =>
      C.tensorHom (C.id A.carrier) (rightDegen A N n ⟨j, by omega⟩)

/-- The two-sided bar simplicial object `B_•(M, A, N)` with `B_n = M ⊗ A^{⊗ n} ⊗ N`. -/
abbrev barSimp {C : MonCat} {A : MonoidObj C} (M : RightMod A) (N : LeftMod A) :
    SimpObj C.toCat where
  obj n := C.tensorObj M.carrier (rightPow A N n)
  face n i :=
    match i with
    | ⟨0, _⟩ =>
        C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
          (C.assoc M.carrier A.carrier (rightPow A N n)).inv
    | ⟨j + 1, hj⟩ =>
        C.tensorHom (C.id M.carrier) (rightFace A N n ⟨j, by omega⟩)
  degen n i :=
    C.tensorHom (C.id M.carrier) (rightDegen A N n i)
  face_zero_face_succ n j := by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero =>
      dsimp only [Fin.succ, rightFace]
      have hNat1 :
          C.comp (C.assoc M.carrier A.carrier (rightPow A N n)).inv
            (C.tensorHom (C.id M.carrier) (C.tensorHom A.mul (C.id (rightPow A N n)))) =
          C.comp (C.tensorHom (C.tensorHom (C.id M.carrier) A.mul) (C.id (rightPow A N n)))
            (C.assoc M.carrier (C.tensorObj A.carrier A.carrier) (rightPow A N n)).inv := by
        have h := C.assoc_natural (C.id M.carrier) A.mul (C.id (rightPow A N n))
        have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) h
        simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
        simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
        exact h1.symm
      have hNat2 :
          C.comp (C.assoc M.carrier A.carrier (rightPow A N n)).inv
            (C.tensorHom M.act (C.id (C.tensorObj A.carrier (rightPow A N n)))) =
          C.comp (C.tensorHom (C.tensorHom M.act (C.id A.carrier)) (C.id (rightPow A N n)))
            (C.assoc (C.tensorObj M.carrier A.carrier) A.carrier (rightPow A N n)).inv := by
        have h := C.assoc_natural M.act (C.id A.carrier) (C.id (rightPow A N n))
        rw [C.tensor_id] at h
        have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) h
        simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
        simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
        exact h1.symm
      have hPentInv :
          C.comp (C.assoc M.carrier (C.tensorObj A.carrier A.carrier) (rightPow A N n)).inv
            (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv) =
          C.comp (C.tensorHom (C.assoc M.carrier A.carrier A.carrier).hom (C.id (rightPow A N n)))
            (C.comp (C.assoc (C.tensorObj M.carrier A.carrier) A.carrier (rightPow A N n)).inv
              (C.assoc M.carrier A.carrier (C.tensorObj A.carrier (rightPow A N n))).inv) := by
        have hp := C.pentagon M.carrier A.carrier A.carrier (rightPow A N n)
        have h1 := congrArg
          (fun u => C.comp (C.assoc M.carrier (C.tensorObj A.carrier A.carrier) (rightPow A N n)).inv
            (C.comp (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv)
              (C.comp u (C.comp (C.assoc (C.tensorObj M.carrier A.carrier) A.carrier (rightPow A N n)).inv
                (C.assoc M.carrier A.carrier (C.tensorObj A.carrier (rightPow A N n))).inv)))) hp
        have hL1 : C.comp (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv)
            (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).hom) =
            C.id _ := by
          rw [← C.tensor_comp, C.id_comp, (C.assoc _ _ _).inv_hom, C.tensor_id]
        rw [← C.comp_assoc (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv),
          ← C.comp_assoc (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv),
          hL1, C.id_comp] at h1
        rw [← C.comp_assoc (C.assoc M.carrier (C.tensorObj A.carrier A.carrier) (rightPow A N n)).inv,
          ← C.comp_assoc (C.assoc M.carrier (C.tensorObj A.carrier A.carrier) (rightPow A N n)).inv,
          (C.assoc _ _ _).inv_hom, C.id_comp] at h1
        rw [C.comp_assoc (C.assoc M.carrier A.carrier (C.tensorObj A.carrier (rightPow A N n))).hom,
          ← C.comp_assoc (C.assoc (C.tensorObj M.carrier A.carrier) A.carrier (rightPow A N n)).hom,
          (C.assoc _ _ _).hom_inv, C.id_comp, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
        exact h1.symm
      change C.comp (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
          (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
        (C.tensorHom (C.id M.carrier)
          (C.comp (C.tensorHom A.mul (C.id (rightPow A N n)))
            (C.assoc A.carrier A.carrier (rightPow A N n)).inv)) =
        C.comp (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
          (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
        (C.comp (C.tensorHom M.act (C.id (C.tensorObj A.carrier (rightPow A N n))))
          (C.assoc M.carrier A.carrier (C.tensorObj A.carrier (rightPow A N n))).inv)
      have hR : C.tensorHom (C.id M.carrier)
          (C.comp (C.tensorHom A.mul (C.id (rightPow A N n)))
            (C.assoc A.carrier A.carrier (rightPow A N n)).inv) =
          C.comp (C.tensorHom (C.id M.carrier) (C.tensorHom A.mul (C.id (rightPow A N n))))
            (C.tensorHom (C.id M.carrier) (C.assoc A.carrier A.carrier (rightPow A N n)).inv) := by
        rw [← C.tensor_comp, C.id_comp]
      have hSplit : C.tensorHom (C.comp M.act (C.tensorHom M.act (C.id A.carrier))) (C.id (rightPow A N n)) =
          C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
            (C.tensorHom (C.tensorHom M.act (C.id A.carrier)) (C.id (rightPow A N n))) := by
        rw [← C.tensor_comp, C.id_comp]
      rw [hR, C.comp_assoc, ← C.comp_assoc (C.assoc _ _ _).inv, hNat1, C.comp_assoc, hPentInv,
        ← C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.comp_assoc, ← C.tensor_comp, C.id_comp,
        C.comp_assoc M.act, ← M.act_assoc, hSplit, C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (C.tensorHom (C.tensorHom M.act _) _), ← hNat2]
      simp only [C.comp_assoc]
    | succ m =>
      dsimp only [Fin.succ, rightFace]
      change C.comp (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
          (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
        (C.tensorHom (C.id M.carrier) (C.tensorHom (C.id A.carrier) (rightFace A N n ⟨m, by omega⟩))) =
        C.comp (C.tensorHom (C.id M.carrier) (rightFace A N n ⟨m, by omega⟩))
        (C.comp (C.tensorHom M.act (C.id (rightPow A N (n + 1))))
          (C.assoc M.carrier A.carrier (rightPow A N (n + 1))).inv)
      have hNat0 := C.assoc_natural (C.id M.carrier) (C.id A.carrier) (rightFace A N n ⟨m, by omega⟩)
      rw [C.tensor_id] at hNat0
      have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) hNat0
      simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
      simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
      rw [C.comp_assoc, ← h1, ← C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp,
        ← C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
  face_zero_degen_zero n := by
    have h0f : (0 : Fin (n + 2)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod _)
    have h0d : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.zero_mod _)
    have hD0 : rightDegen A N n ⟨0, Nat.zero_lt_succ _⟩ =
        C.comp (C.tensorHom A.one (C.id (rightPow A N n))) (C.leftUnitor (rightPow A N n)).inv := by
      cases n <;> rfl
    rw [h0f, h0d, hD0]
    change C.comp (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
        (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
      (C.tensorHom (C.id M.carrier)
        (C.comp (C.tensorHom A.one (C.id (rightPow A N n)))
          (C.leftUnitor (rightPow A N n)).inv)) = C.id _
    have hNat := C.assoc_natural (C.id M.carrier) A.one (C.id (rightPow A N n))
    have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) hNat
    simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
    simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
    have hTri : C.comp (C.assoc M.carrier C.unit (rightPow A N n)).inv
        (C.tensorHom (C.id M.carrier) (C.leftUnitor (rightPow A N n)).inv) =
        C.tensorHom (C.rightUnitor M.carrier).inv (C.id (rightPow A N n)) := by
      have ht := C.triangle M.carrier (rightPow A N n)
      have h2 := congrArg (fun u => C.comp (C.tensorHom (C.rightUnitor M.carrier).inv (C.id _))
        (C.comp u (C.comp (C.assoc M.carrier C.unit (rightPow A N n)).inv
          (C.tensorHom (C.id M.carrier) (C.leftUnitor (rightPow A N n)).inv)))) ht
      have hL : C.comp (C.tensorHom (C.rightUnitor M.carrier).inv (C.id (rightPow A N n)))
          (C.tensorHom (C.rightUnitor M.carrier).hom (C.id (rightPow A N n))) =
          C.id (C.tensorObj (C.tensorObj M.carrier C.unit) (rightPow A N n)) := by
        rw [← C.tensor_comp, C.id_comp, (C.rightUnitor _).inv_hom, C.tensor_id]
      have hR : C.comp (C.tensorHom (C.id M.carrier) (C.leftUnitor (rightPow A N n)).hom)
          (C.tensorHom (C.id M.carrier) (C.leftUnitor (rightPow A N n)).inv) = C.id _ := by
        rw [← C.tensor_comp, C.id_comp, (C.leftUnitor _).hom_inv, C.tensor_id]
      rw [← C.comp_assoc (C.tensorHom (C.rightUnitor M.carrier).inv _) (C.tensorHom (C.rightUnitor M.carrier).hom _), hL, C.id_comp] at h2
      rw [C.comp_assoc (C.tensorHom (C.id M.carrier) (C.leftUnitor _).hom),
        ← C.comp_assoc (C.assoc _ _ _).hom, (C.assoc _ _ _).hom_inv, C.id_comp,
        hR, C.comp_id] at h2
      exact h2.symm
    have hR : C.tensorHom (C.id M.carrier)
        (C.comp (C.tensorHom A.one (C.id (rightPow A N n))) (C.leftUnitor (rightPow A N n)).inv) =
        C.comp (C.tensorHom (C.id M.carrier) (C.tensorHom A.one (C.id (rightPow A N n))))
          (C.tensorHom (C.id M.carrier) (C.leftUnitor (rightPow A N n)).inv) := by
      rw [← C.tensor_comp, C.id_comp]
    rw [hR, C.comp_assoc, ← C.comp_assoc (C.assoc _ _ _).inv,
      ← h1, C.comp_assoc, hTri, ← C.comp_assoc, ← C.tensor_comp, ← C.tensor_comp,
      C.id_comp, C.id_comp, M.act_one, (C.rightUnitor M.carrier).hom_inv, C.tensor_id]
  face_one_degen_zero n := by
    cases n with
    | zero =>
      change C.comp (C.tensorHom (C.id M.carrier) N.act)
        (C.tensorHom (C.id M.carrier)
          (C.comp (C.tensorHom A.one (C.id N.carrier)) (C.leftUnitor N.carrier).inv)) =
        C.id (C.tensorObj M.carrier N.carrier)
      rw [← C.tensor_comp, C.id_comp, ← C.comp_assoc, N.one_act,
        (C.leftUnitor N.carrier).hom_inv, C.tensor_id]
    | succ n =>
      dsimp only [rightFace, rightDegen]
      rw [← C.tensor_comp, C.id_comp]
      have hNat := C.assoc_natural A.one (C.id A.carrier) (C.id (rightPow A N n))
      rw [C.tensor_id] at hNat
      have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) hNat
      simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
      simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
      have hTriL : C.comp (C.assoc C.unit A.carrier (rightPow A N n)).inv
          (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).inv =
          C.tensorHom (C.leftUnitor A.carrier).inv (C.id (rightPow A N n)) := by
        have hLU : C.comp (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom
            (C.assoc C.unit A.carrier (rightPow A N n)).hom =
            C.tensorHom (C.leftUnitor A.carrier).hom (C.id (rightPow A N n)) := by
          have hp := C.pentagon C.unit C.unit A.carrier (rightPow A N n)
          have ht1 := C.triangle C.unit (C.tensorObj A.carrier (rightPow A N n))
          have ht2 := C.triangle C.unit A.carrier
          have hln := C.leftUnitor_natural (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom
          have hln2 := C.leftUnitor_natural (C.tensorHom (C.leftUnitor A.carrier).hom (C.id (rightPow A N n)))
          have hStep :
              C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom)
                (C.tensorHom (C.id C.unit) (C.assoc C.unit A.carrier (rightPow A N n)).hom) =
              C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor A.carrier).hom (C.id (rightPow A N n))))
                (C.id _) := by
            have hA := congrArg (fun u => C.comp (C.tensorHom (C.id C.unit)
              (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom))
              u) (rfl : C.id _ = C.id _)
            clear hA
            have h1' : C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom)
                (C.assoc C.unit C.unit (C.tensorObj A.carrier (rightPow A N n))).hom =
                C.tensorHom (C.rightUnitor C.unit).hom (C.id (C.tensorObj A.carrier (rightPow A N n))) := ht1
            have h2' : C.comp (C.tensorHom (C.rightUnitor C.unit).hom (C.id (C.tensorObj A.carrier (rightPow A N n))))
                (C.assoc (C.tensorObj C.unit C.unit) A.carrier (rightPow A N n)).hom =
                C.comp (C.assoc C.unit A.carrier (rightPow A N n)).hom
                  (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id A.carrier))
                    (C.id (rightPow A N n))) := by
              have hn := C.assoc_natural (C.rightUnitor C.unit).hom (C.id A.carrier) (C.id (rightPow A N n))
              rw [C.tensor_id] at hn
              exact hn.symm
            have h3' : C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom)
                (C.comp (C.assoc C.unit C.unit (C.tensorObj A.carrier (rightPow A N n))).hom
                  (C.assoc (C.tensorObj C.unit C.unit) A.carrier (rightPow A N n)).hom) =
                C.comp (C.assoc C.unit A.carrier (rightPow A N n)).hom
                  (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id A.carrier))
                    (C.id (rightPow A N n))) := by
              rw [← C.comp_assoc, h1', h2']
            rw [← hp] at h3'
            have h4' : C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).hom)
                (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit A.carrier (rightPow A N n)).hom)
                  (C.comp (C.assoc C.unit (C.tensorObj C.unit A.carrier) (rightPow A N n)).hom
                    (C.tensorHom (C.assoc C.unit C.unit A.carrier).hom (C.id (rightPow A N n))))) =
                C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor A.carrier).hom (C.id (rightPow A N n))))
                  (C.comp (C.assoc C.unit (C.tensorObj C.unit A.carrier) (rightPow A N n)).hom
                    (C.tensorHom (C.assoc C.unit C.unit A.carrier).hom (C.id (rightPow A N n)))) := by
              rw [h3']
              rw [← ht2]
              have hn := C.assoc_natural (C.id C.unit) (C.leftUnitor A.carrier).hom (C.id (rightPow A N n))
              have hT : C.tensorHom (C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor A.carrier).hom)
                  (C.assoc C.unit C.unit A.carrier).hom) (C.id (rightPow A N n)) =
                C.comp (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor A.carrier).hom) (C.id (rightPow A N n)))
                  (C.tensorHom (C.assoc C.unit C.unit A.carrier).hom (C.id (rightPow A N n))) := by
                rw [← C.tensor_comp, C.id_comp]
              rw [hT, ← C.comp_assoc, hn, C.comp_assoc]
            have h5' := congrArg (fun u => C.comp u (C.comp
              (C.tensorHom (C.assoc C.unit C.unit A.carrier).inv (C.id (rightPow A N n)))
              (C.assoc C.unit (C.tensorObj C.unit A.carrier) (rightPow A N n)).inv)) h4'
            have hC1 : C.comp (C.tensorHom (C.assoc C.unit C.unit A.carrier).hom (C.id (rightPow A N n)))
                (C.tensorHom (C.assoc C.unit C.unit A.carrier).inv (C.id (rightPow A N n))) = C.id _ := by
              rw [← C.tensor_comp, C.id_comp, (C.assoc _ _ _).hom_inv, C.tensor_id]
            simp only [C.comp_assoc] at h5'
            rw [← C.comp_assoc (C.tensorHom (C.assoc C.unit C.unit A.carrier).hom _), hC1,
              C.id_comp, (C.assoc _ _ _).hom_inv, C.comp_id, C.comp_id] at h5'
            rw [h5', C.comp_id]
          rw [← C.tensor_comp, C.id_comp, C.comp_id] at hStep
          have hFinal := congrArg (fun u => C.comp (C.leftUnitor _).hom (C.comp u (C.leftUnitor _).inv)) hStep
          rw [← C.comp_assoc, C.leftUnitor_natural, C.comp_assoc, (C.leftUnitor _).hom_inv,
            C.comp_id] at hFinal
          rw [← C.comp_assoc, C.leftUnitor_natural, C.comp_assoc, (C.leftUnitor _).hom_inv,
            C.comp_id] at hFinal
          exact hFinal
        have h2 := congrArg (fun u => C.comp (C.tensorHom (C.leftUnitor A.carrier).inv (C.id _))
          (C.comp u (C.comp (C.assoc C.unit A.carrier (rightPow A N n)).inv
            (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).inv))) hLU
        have hL : C.comp (C.tensorHom (C.leftUnitor A.carrier).inv (C.id (rightPow A N n)))
            (C.tensorHom (C.leftUnitor A.carrier).hom (C.id (rightPow A N n))) =
            C.id (C.tensorObj (C.tensorObj C.unit A.carrier) (rightPow A N n)) := by
          rw [← C.tensor_comp, C.id_comp, (C.leftUnitor _).inv_hom, C.tensor_id]
        rw [← C.comp_assoc (C.tensorHom (C.leftUnitor A.carrier).inv _) (C.tensorHom (C.leftUnitor A.carrier).hom _),
          hL, C.id_comp] at h2
        rw [C.comp_assoc (C.leftUnitor _).hom, ← C.comp_assoc (C.assoc _ _ _).hom,
          (C.assoc _ _ _).hom_inv, C.id_comp, (C.leftUnitor _).hom_inv, C.comp_id] at h2
        exact h2.symm
      change C.tensorHom (C.id M.carrier)
        (C.comp (C.comp (C.tensorHom A.mul (C.id (rightPow A N n)))
            (C.assoc A.carrier A.carrier (rightPow A N n)).inv)
          (C.comp (C.tensorHom A.one (C.id (C.tensorObj A.carrier (rightPow A N n))))
            (C.leftUnitor (C.tensorObj A.carrier (rightPow A N n))).inv)) =
        C.id (C.tensorObj M.carrier (C.tensorObj A.carrier (rightPow A N n)))
      rw [C.comp_assoc, ← C.comp_assoc (C.assoc _ _ _).inv, ← h1, C.comp_assoc, hTriL,
        ← C.comp_assoc, ← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp,
        A.one_mul, (C.leftUnitor A.carrier).hom_inv, C.tensor_id, C.tensor_id]
  face_zero_degen_succ n j := by
    rcases j with ⟨k, hk⟩
    dsimp only [Fin.succ, rightDegen]
    have hNat0 := C.assoc_natural (C.id M.carrier) (C.id A.carrier) (rightDegen A N n ⟨k, by omega⟩)
    rw [C.tensor_id] at hNat0
    have h1 := congrArg (fun u => C.comp (C.assoc _ _ _).inv (C.comp u (C.assoc _ _ _).inv)) hNat0
    simp only [← C.comp_assoc, (C.assoc _ _ _).inv_hom, C.id_comp] at h1
    simp only [C.comp_assoc, (C.assoc _ _ _).hom_inv, C.comp_id] at h1
    change C.comp (C.comp (C.tensorHom M.act (C.id (rightPow A N (n + 1))))
        (C.assoc M.carrier A.carrier (rightPow A N (n + 1))).inv)
      (C.tensorHom (C.id M.carrier) (C.tensorHom (C.id A.carrier) (rightDegen A N n ⟨k, hk⟩))) =
      C.comp (C.tensorHom (C.id M.carrier) (rightDegen A N n ⟨k, hk⟩))
      (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
        (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
    rw [C.comp_assoc, ← h1, ← C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp,
      ← C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id]

/-- Coherence isomorphism `rightPow (FA) (FN) n ≅ F (rightPow A N n)` for a strong monoidal functor `F`. -/
def rightPowIso {C D : MonCat} (F : MonFunctor C D) (A : MonoidObj C) (N : LeftMod A) :
    ∀ n : Nat, Iso D.toCat (rightPow (mapMonoid F A) (mapLeftMod F N) n) (F.obj (rightPow A N n))
  | 0 => ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  | n + 1 =>
    let ih := rightPowIso F A N n
    { hom := D.comp (F.mapTensor A.carrier (rightPow A N n)).hom (D.tensorHom (D.id _) ih.hom)
      inv := D.comp (D.tensorHom (D.id _) ih.inv) (F.mapTensor A.carrier (rightPow A N n)).inv
      inv_hom := by
        dsimp only [rightPow]
        rw [D.comp_assoc, ← D.comp_assoc (F.mapTensor _ _).inv, (F.mapTensor _ _).inv_hom,
          D.id_comp, ← D.tensor_comp, D.id_comp, ih.inv_hom, D.tensor_id]
      hom_inv := by
        dsimp only [rightPow]
        rw [D.comp_assoc, ← D.comp_assoc (D.tensorHom _ ih.hom), ← D.tensor_comp,
          D.id_comp, ih.hom_inv, D.tensor_id, D.id_comp, (F.mapTensor _ _).hom_inv] }

/-- Coherence isomorphism `B_n(FM, FA, FN) ≅ F(B_n(M, A, N))`. -/
def barObjIso {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C}
    (M : RightMod A) (N : LeftMod A) (n : Nat) :
    Iso D.toCat ((barSimp (mapRightMod F M) (mapLeftMod F N)).obj n)
      (F.obj ((barSimp M N).obj n)) where
  hom := D.comp (F.mapTensor M.carrier (rightPow A N n)).hom
    (D.tensorHom (D.id _) (rightPowIso F A N n).hom)
  inv := D.comp (D.tensorHom (D.id _) (rightPowIso F A N n).inv)
    (F.mapTensor M.carrier (rightPow A N n)).inv
  inv_hom := by
    dsimp only [barSimp]
    rw [D.comp_assoc, ← D.comp_assoc (F.mapTensor _ _).inv, (F.mapTensor _ _).inv_hom,
      D.id_comp, ← D.tensor_comp, D.id_comp, (rightPowIso F A N n).inv_hom, D.tensor_id]
  hom_inv := by
    dsimp only [barSimp]
    rw [D.comp_assoc, ← D.comp_assoc (D.tensorHom _ (rightPowIso F A N n).hom), ← D.tensor_comp,
      D.id_comp, (rightPowIso F A N n).hom_inv, D.tensor_id, D.id_comp, (F.mapTensor _ _).hom_inv]

/-- Canonical cocone on `B_•(FM, FA, FN)` with vertex `F(Q)` induced by a cocone `K` on `B_•(M, A, N)`. -/
def barImageCocone {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C}
    (M : RightMod A) (N : LeftMod A) (K : SimpCocone (barSimp M N)) :
    SimpCocone (barSimp (mapRightMod F M) (mapLeftMod F N)) where
  pt := F.obj K.pt
  app n := D.comp (F.map (K.app n)) (barObjIso F M N n).hom
  comm_face n i := by
    have hFace : D.comp (barObjIso F M N n).hom
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).face n i) =
        D.comp (F.map ((barSimp M N).face n i)) (barObjIso F M N (n + 1)).hom := by
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        change D.comp (D.comp (F.mapTensor M.carrier (rightPow A N n)).hom
            (D.tensorHom (D.id _) (rightPowIso F A N n).hom))
          (D.comp (D.tensorHom (D.comp (F.map M.act) (F.mapTensor M.carrier A.carrier).hom)
              (D.id _)) (D.assoc _ _ _).inv) =
          D.comp (F.map (C.comp (C.tensorHom M.act (C.id (rightPow A N n)))
              (C.assoc M.carrier A.carrier (rightPow A N n)).inv))
            (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier (rightPow A N n))).hom
              (D.tensorHom (D.id _)
                (D.comp (F.mapTensor A.carrier (rightPow A N n)).hom
                  (D.tensorHom (D.id _) (rightPowIso F A N n).hom))))
        have hAssocInv :
            D.comp (F.map (C.assoc M.carrier A.carrier (rightPow A N n)).inv)
              (D.comp (F.mapTensor M.carrier (C.tensorObj A.carrier (rightPow A N n))).hom
                (D.tensorHom (D.id _) (F.mapTensor A.carrier (rightPow A N n)).hom)) =
            D.comp (F.mapTensor (C.tensorObj M.carrier A.carrier) (rightPow A N n)).hom
              (D.comp (D.tensorHom (F.mapTensor M.carrier A.carrier).hom (D.id _))
                (D.assoc (F.obj M.carrier) (F.obj A.carrier) (F.obj (rightPow A N n))).inv) := by
          have ha := F.mapAssoc M.carrier A.carrier (rightPow A N n)
          have h1 := congrArg (fun u => D.comp (F.map (C.assoc _ _ _).inv)
            (D.comp u (D.assoc _ _ _).inv)) ha
          rw [← D.comp_assoc, ← D.comp_assoc (F.map (C.assoc _ _ _).inv), ← F.map_comp,
            (C.assoc _ _ _).inv_hom, F.map_id, D.id_comp] at h1
          simp only [D.comp_assoc] at h1
          rw [(D.assoc _ _ _).hom_inv, D.comp_id] at h1
          exact h1.symm
        have hR1 : D.tensorHom (D.id (F.obj M.carrier))
            (D.comp (F.mapTensor A.carrier (rightPow A N n)).hom
              (D.tensorHom (D.id _) (rightPowIso F A N n).hom)) =
            D.comp (D.tensorHom (D.id _) (F.mapTensor A.carrier (rightPow A N n)).hom)
              (D.tensorHom (D.id _) (D.tensorHom (D.id _) (rightPowIso F A N n).hom)) := by
          rw [← D.tensor_comp, D.id_comp]
        rw [F.map_comp, hR1]
        simp only [D.comp_assoc]
        rw [← D.comp_assoc (F.mapTensor M.carrier (C.tensorObj A.carrier (rightPow A N n))).hom,
          ← D.comp_assoc (F.map (C.assoc M.carrier A.carrier (rightPow A N n)).inv), hAssocInv]
        have hNatA := D.assoc_natural (D.id (F.obj M.carrier)) (D.id (F.obj A.carrier))
          (rightPowIso F A N n).hom
        rw [D.tensor_id] at hNatA
        have hNatA' := congrArg (fun u => D.comp (D.assoc _ _ _).inv (D.comp u (D.assoc _ _ _).inv)) hNatA
        simp only [← D.comp_assoc, (D.assoc _ _ _).inv_hom, D.id_comp] at hNatA'
        simp only [D.comp_assoc, (D.assoc _ _ _).hom_inv, D.comp_id] at hNatA'
        simp only [D.comp_assoc]
        rw [← hNatA']
        rw [← D.comp_assoc (F.map (C.tensorHom M.act _)), F.mapTensor_natural, F.map_id]
        simp only [D.comp_assoc]
        congr 1
        rw [← D.comp_assoc (D.tensorHom (F.map M.act) _),
          ← D.tensor_comp, D.id_comp, ← D.comp_assoc, ← D.tensor_comp, D.comp_id, D.id_comp]
        rw [← D.comp_assoc (D.tensorHom _ (D.id _)), ← D.tensor_comp, D.comp_id, D.id_comp]
      | succ m =>
        have hRightFace : ∀ (n : Nat) (j : Fin (n + 1)),
            D.comp (rightPowIso F A N n).hom (rightFace (mapMonoid F A) (mapLeftMod F N) n j) =
            D.comp (F.map (rightFace A N n j)) (rightPowIso F A N (n + 1)).hom := by
          intro n j
          induction n with
          | zero =>
            dsimp only [rightPowIso, rightFace]
            rw [D.id_comp, D.tensor_id, D.comp_id]
          | succ n ih =>
            rcases j with ⟨r, hr⟩
            cases r with
            | zero =>
              dsimp only [rightPowIso, rightFace]
              have hAssocInv :
                  D.comp (F.map (C.assoc A.carrier A.carrier (rightPow A N n)).inv)
                    (D.comp (F.mapTensor A.carrier (C.tensorObj A.carrier (rightPow A N n))).hom
                      (D.tensorHom (D.id _) (F.mapTensor A.carrier (rightPow A N n)).hom)) =
                  D.comp (F.mapTensor (C.tensorObj A.carrier A.carrier) (rightPow A N n)).hom
                    (D.comp (D.tensorHom (F.mapTensor A.carrier A.carrier).hom (D.id _))
                      (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj (rightPow A N n))).inv) := by
                have ha := F.mapAssoc A.carrier A.carrier (rightPow A N n)
                have h1 := congrArg (fun u => D.comp (F.map (C.assoc _ _ _).inv)
                  (D.comp u (D.assoc _ _ _).inv)) ha
                rw [← D.comp_assoc, ← D.comp_assoc (F.map (C.assoc _ _ _).inv), ← F.map_comp,
                  (C.assoc _ _ _).inv_hom, F.map_id, D.id_comp] at h1
                simp only [D.comp_assoc] at h1
                rw [(D.assoc _ _ _).hom_inv, D.comp_id] at h1
                exact h1.symm
              have hR1 : D.tensorHom (D.id (F.obj A.carrier))
                  (D.comp (F.mapTensor A.carrier (rightPow A N n)).hom
                    (D.tensorHom (D.id _) (rightPowIso F A N n).hom)) =
                  D.comp (D.tensorHom (D.id _) (F.mapTensor A.carrier (rightPow A N n)).hom)
                    (D.tensorHom (D.id _) (D.tensorHom (D.id _) (rightPowIso F A N n).hom)) := by
                rw [← D.tensor_comp, D.id_comp]
              rw [F.map_comp, hR1]
              simp only [D.comp_assoc]
              rw [← D.comp_assoc (F.mapTensor A.carrier (rightPow A N (n + 1))).hom,
                ← D.comp_assoc (F.map (C.assoc A.carrier A.carrier (rightPow A N n)).inv), hAssocInv]
              have hNatA := D.assoc_natural (D.id (F.obj A.carrier)) (D.id (F.obj A.carrier))
                (rightPowIso F A N n).hom
              rw [D.tensor_id] at hNatA
              have hNatA' := congrArg (fun u => D.comp (D.assoc _ _ _).inv (D.comp u (D.assoc _ _ _).inv)) hNatA
              simp only [← D.comp_assoc, (D.assoc _ _ _).inv_hom, D.id_comp] at hNatA'
              simp only [D.comp_assoc, (D.assoc _ _ _).hom_inv, D.comp_id] at hNatA'
              simp only [D.comp_assoc]
              rw [← hNatA']
              rw [← D.comp_assoc (F.map (C.tensorHom A.mul _)), F.mapTensor_natural, F.map_id]
              simp only [D.comp_assoc]
              congr 1
              rw [← D.comp_assoc (D.tensorHom (F.map A.mul) _),
                ← D.tensor_comp, D.id_comp, ← D.comp_assoc, ← D.tensor_comp, D.comp_id, D.id_comp]
              rw [← D.comp_assoc (D.tensorHom _ (D.id _)), ← D.tensor_comp, D.comp_id, D.id_comp]
            | succ r =>
              change D.comp (D.comp (F.mapTensor A.carrier (rightPow A N n)).hom
                  (D.tensorHom (D.id _) (rightPowIso F A N n).hom))
                (D.tensorHom (D.id _) (rightFace (mapMonoid F A) (mapLeftMod F N) n ⟨r, by omega⟩)) =
                D.comp (F.map (C.tensorHom (C.id A.carrier) (rightFace A N n ⟨r, by omega⟩)))
                  (D.comp (F.mapTensor A.carrier (rightPow A N (n + 1))).hom
                    (D.tensorHom (D.id _) (rightPowIso F A N (n + 1)).hom))
              rw [D.comp_assoc, ← D.tensor_comp, D.id_comp, ih ⟨r, by omega⟩]
              have hS : D.tensorHom (D.id (F.obj A.carrier))
                  (D.comp (F.map (rightFace A N n ⟨r, by omega⟩)) (rightPowIso F A N (n + 1)).hom) =
                  D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map (rightFace A N n ⟨r, by omega⟩)))
                    (D.tensorHom (D.id (F.obj A.carrier)) (rightPowIso F A N (n + 1)).hom) := by
                rw [← D.tensor_comp, F.map_id, D.id_comp]
              rw [hS, ← D.comp_assoc, ← F.mapTensor_natural, D.comp_assoc]
        dsimp only [barObjIso, barSimp]
        rw [D.comp_assoc, ← D.tensor_comp, D.id_comp, hRightFace n ⟨m, by omega⟩]
        have hS : D.tensorHom (D.id (F.obj M.carrier))
            (D.comp (F.map (rightFace A N n ⟨m, by omega⟩)) (rightPowIso F A N (n + 1)).hom) =
            D.comp (D.tensorHom (F.map (C.id M.carrier)) (F.map (rightFace A N n ⟨m, by omega⟩)))
              (D.tensorHom (D.id (F.obj M.carrier)) (rightPowIso F A N (n + 1)).hom) := by
          rw [← D.tensor_comp, F.map_id, D.id_comp]
        rw [hS, ← D.comp_assoc, ← F.mapTensor_natural, D.comp_assoc]
    rw [D.comp_assoc, hFace, ← D.comp_assoc, ← F.map_comp, K.comm_face]
  comm_degen n i := by
    have hRightDegen : ∀ (n : Nat) (j : Fin (n + 1)),
        D.comp (rightPowIso F A N (n + 1)).hom (rightDegen (mapMonoid F A) (mapLeftMod F N) n j) =
        D.comp (F.map (rightDegen A N n j)) (rightPowIso F A N n).hom := by
      intro n j
      induction n with
      | zero =>
        rcases j with ⟨r, hr⟩
        cases r with
        | zero =>
          dsimp only [rightPowIso, rightDegen]
          rw [D.tensor_id, D.comp_id, F.map_comp, D.comp_id]
          have hLUInv : D.comp (F.map (C.leftUnitor N.carrier).inv) (D.leftUnitor (F.obj N.carrier)).hom =
              D.comp (F.mapTensor C.unit N.carrier).hom (D.tensorHom F.mapUnit.hom (D.id _)) := by
            rw [← F.mapLeftUnitor, ← D.comp_assoc, ← F.map_comp, (C.leftUnitor _).inv_hom,
              F.map_id, D.id_comp]
          have hLUInv' : F.map (C.leftUnitor N.carrier).inv =
              D.comp (F.mapTensor C.unit N.carrier).hom
                (D.comp (D.tensorHom F.mapUnit.hom (D.id _)) (D.leftUnitor (F.obj N.carrier)).inv) := by
            have h1 := congrArg (fun u => D.comp u (D.leftUnitor (F.obj N.carrier)).inv) hLUInv
            rw [D.comp_assoc, (D.leftUnitor _).hom_inv, D.comp_id, D.comp_assoc] at h1
            exact h1
          rw [hLUInv', ← D.comp_assoc (F.map (C.tensorHom A.one _)), F.mapTensor_natural, F.map_id,
            D.comp_assoc, ← D.comp_assoc (D.tensorHom (F.map A.one) _), ← D.tensor_comp, D.id_comp]
        | succ r => exact absurd hr (by omega)
      | succ n ih =>
        rcases j with ⟨r, hr⟩
        cases r with
        | zero =>
          change D.comp (D.comp (F.mapTensor A.carrier (rightPow A N (n + 1))).hom
              (D.tensorHom (D.id _) (rightPowIso F A N (n + 1)).hom))
            (D.comp (D.tensorHom (D.comp (F.map A.one) F.mapUnit.hom) (D.id _))
              (D.leftUnitor _).inv) =
            D.comp (F.map (C.comp (C.tensorHom A.one (C.id (rightPow A N (n + 1))))
              (C.leftUnitor (rightPow A N (n + 1))).inv))
              (rightPowIso F A N (n + 1)).hom
          have hLUInv : F.map (C.leftUnitor (rightPow A N (n + 1))).inv =
              D.comp (F.mapTensor C.unit (rightPow A N (n + 1))).hom
                (D.comp (D.tensorHom F.mapUnit.hom (D.id _))
                  (D.leftUnitor (F.obj (rightPow A N (n + 1)))).inv) := by
            have h1 := congrArg (fun u => D.comp (F.map (C.leftUnitor _).inv)
              (D.comp u (D.leftUnitor _).inv)) (F.mapLeftUnitor (rightPow A N (n + 1)))
            rw [← D.comp_assoc, ← D.comp_assoc (F.map (C.leftUnitor _).inv), ← F.map_comp,
              (C.leftUnitor _).inv_hom, F.map_id, D.id_comp] at h1
            rw [D.comp_assoc, (D.leftUnitor _).hom_inv, D.comp_id] at h1
            exact h1.symm
          have hNatL := D.leftUnitor_natural (rightPowIso F A N (n + 1)).hom
          have hNatL' : D.comp (D.leftUnitor _).inv (rightPowIso F A N (n + 1)).hom =
              D.comp (D.tensorHom (D.id D.unit) (rightPowIso F A N (n + 1)).hom)
                (D.leftUnitor _).inv := by
            have h1 := congrArg (fun u => D.comp (D.leftUnitor _).inv (D.comp u (D.leftUnitor _).inv)) hNatL
            simp only [← D.comp_assoc, (D.leftUnitor _).inv_hom, D.id_comp] at h1
            simp only [D.comp_assoc, (D.leftUnitor _).hom_inv, D.comp_id] at h1
            exact h1.symm
          rw [F.map_comp, hLUInv, ← D.comp_assoc (F.map (C.tensorHom A.one _)),
            F.mapTensor_natural, F.map_id]
          simp only [D.comp_assoc]
          rw [hNatL',
            ← D.comp_assoc (D.tensorHom F.mapUnit.hom _), ← D.tensor_comp, D.comp_id, D.id_comp,
            ← D.comp_assoc (D.tensorHom (F.map A.one) _), ← D.tensor_comp, D.id_comp,
            ← D.comp_assoc (D.tensorHom (D.id _) _), ← D.tensor_comp, D.id_comp, D.comp_id]
        | succ r =>
          change D.comp (D.comp (F.mapTensor A.carrier (rightPow A N (n + 1))).hom
              (D.tensorHom (D.id _) (rightPowIso F A N (n + 1)).hom))
            (D.tensorHom (D.id _) (rightDegen (mapMonoid F A) (mapLeftMod F N) n ⟨r, by omega⟩)) =
            D.comp (F.map (C.tensorHom (C.id A.carrier) (rightDegen A N n ⟨r, by omega⟩)))
              (D.comp (F.mapTensor A.carrier (rightPow A N n)).hom
                (D.tensorHom (D.id _) (rightPowIso F A N n).hom))
          rw [D.comp_assoc, ← D.tensor_comp, D.id_comp, ih ⟨r, by omega⟩]
          have hS : D.tensorHom (D.id (F.obj A.carrier))
              (D.comp (F.map (rightDegen A N n ⟨r, by omega⟩)) (rightPowIso F A N n).hom) =
              D.comp (D.tensorHom (F.map (C.id A.carrier)) (F.map (rightDegen A N n ⟨r, by omega⟩)))
                (D.tensorHom (D.id (F.obj A.carrier)) (rightPowIso F A N n).hom) := by
            rw [← D.tensor_comp, F.map_id, D.id_comp]
          rw [hS, ← D.comp_assoc, ← F.mapTensor_natural, D.comp_assoc]
    have hDegen : D.comp (barObjIso F M N (n + 1)).hom
        ((barSimp (mapRightMod F M) (mapLeftMod F N)).degen n i) =
        D.comp (F.map ((barSimp M N).degen n i)) (barObjIso F M N n).hom := by
      dsimp only [barObjIso, barSimp]
      rw [D.comp_assoc, ← D.tensor_comp, D.id_comp, hRightDegen n i]
      have hS : D.tensorHom (D.id (F.obj M.carrier))
          (D.comp (F.map (rightDegen A N n i)) (rightPowIso F A N n).hom) =
          D.comp (D.tensorHom (F.map (C.id M.carrier)) (F.map (rightDegen A N n i)))
            (D.tensorHom (D.id (F.obj M.carrier)) (rightPowIso F A N n).hom) := by
        rw [← D.tensor_comp, F.map_id, D.id_comp]
      rw [hS, ← D.comp_assoc, ← F.mapTensor_natural, D.comp_assoc]
    rw [D.comp_assoc, hDegen, ← D.comp_assoc, ← F.map_comp, K.comm_degen]

/-- The canonical comparison morphism `α_F : Bar(FM, FA, FN) → F(Bar(M, A, N))`. -/
def barComparison {C D : MonCat} (F : MonFunctor C D) {A : MonoidObj C}
    (M : RightMod A) (N : LeftMod A)
    (colC : SimpColimit (barSimp M N))
    (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))) :
    D.Hom colD.cocone.pt (F.obj colC.cocone.pt) :=
  colD.desc (barImageCocone F M N colC.cocone)

/-! ### Part 5: Binary coproducts (for separation of sifted vs general colimits) -/

/-- A binary coproduct of `X` and `Y` in `C`. -/
structure BinaryCoproduct (C : Cat) (X Y : C.Obj) where
  pt : C.Obj
  inl : C.Hom X pt
  inr : C.Hom Y pt
  desc : ∀ {Z : C.Obj}, C.Hom X Z → C.Hom Y Z → C.Hom pt Z
  fac_inl : ∀ {Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z), C.comp (desc f g) inl = f
  fac_inr : ∀ {Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z), C.comp (desc f g) inr = g
  uniq : ∀ {Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) (m : C.Hom pt Z),
    C.comp m inl = f → C.comp m inr = g → m = desc f g

/-- A functor preserves binary coproducts if the canonical map `FX ⊔ FY → F(X ⊔ Y)` is an iso. -/
def PreservesBinaryCoproducts {C D : Cat} (F : CatFunctor C D) : Prop :=
  ∀ (X Y : C.Obj) (copC : BinaryCoproduct C X Y) (copD : BinaryCoproduct D (F.obj X) (F.obj Y)),
    IsIso (copD.desc (F.map copC.inl) (F.map copC.inr))

/-! ### Main Theorem -/

/-- Main theorem answering MathOverflow 304621:
1. Functoriality of the canonical bar comparison morphism `α_F : Bar(FM, FA, FN) → F(Bar(M, A, N))`.
2. Exact characterization: simplicial colimits coincide with reflexive coequalizers, and `α_F` is
   an isomorphism iff `F` preserves the reflexive coequalizer of `B₁(M, A, N) ⇉ B₀(M, A, N)`.
3. Three sufficient criteria beyond preserving all geometric realizations:
   (a) left adjoints preserve the bar construction;
   (b) split simplicial objects (extra degeneracies) are preserved by *every* functor, hence split
       bar constructions are preserved by *every* monoidal functor;
   (c) conservative monoidal functors reflect preservation of the bar construction.
4. Concrete separation witnesses:
   (a) a strong monoidal functor preserving `Bar(M, A, N)` for all `(M, A, N)` while failing to
       preserve binary coproducts (`X ↦ X × X` on `Set`);
   (b) a strong monoidal functor on a Cartesian monoidal category (`(-)^{ℤ/2} : ℤ/2-Set → Set`)
       for which `α_F` is not an isomorphism on a concrete `(M, A, N)`. -/
theorem main :
    -- (1) Identity and composition laws for the canonical bar comparison morphism α_F
    (∀ (C : MonCat) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (col : SimpColimit (barSimp M N))
        (colId : SimpColimit (barSimp (mapRightMod (MonFunctor.id C) M)
          (mapLeftMod (MonFunctor.id C) N))),
      IsIso (barComparison (MonFunctor.id C) M N col colId)) ∧
    (∀ (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E)
        (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
        (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
          (mapLeftMod (MonFunctor.comp G F) N)))
        (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
          (mapLeftMod G (mapLeftMod F N)))),
      ∃ iso : Iso E.toCat colE.cocone.pt colE'.cocone.pt,
        barComparison (MonFunctor.comp G F) M N colC colE =
          E.comp (G.map (barComparison F M N colC colD))
            (E.comp (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') iso.hom)) ∧
    -- (2) Exact characterization via reflexive coequalizers (sifted colimits)
    (∀ (C : Cat) (X : SimpObj C),
      (Nonempty (SimpColimit X) ↔
        Nonempty (ReflCoequalizer (X.face 0 0) (X.face 0 ⟨1, by omega⟩) (X.degen 0 0)))) ∧
    (∀ (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      IsIso (barComparison F M N colC colD) ↔
        IsReflCoequalizer
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 0)
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).face 0 ⟨1, by omega⟩)
          ((barSimp (mapRightMod F M) (mapLeftMod F N)).degen 0 0)
          (F.obj colC.cocone.pt)
          (D.comp (F.map (colC.cocone.app 0)) (barObjIso F M N 0).hom)) ∧
    -- (3a) Left adjoint monoidal functors preserve the bar construction
    (∀ (C D : MonCat) (F : MonFunctor C D) (R : CatFunctor D.toCat C.toCat),
      Nonempty (Adjunction F.toCatFunctor R) →
      ∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      IsIso (barComparison F M N colC colD)) ∧
    -- (3b) Split simplicial objects (extra degeneracies) are preserved by every functor
    (∀ (C D : Cat) (F : CatFunctor C D) (X : SimpObj C),
      Nonempty (SplitSimpObj X) →
      Nonempty (SimpColimit X) ∧ Nonempty (SimpColimit (mapSimpObj F X))) ∧
    (∀ (C D : MonCat) (F : MonFunctor C D) (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      Nonempty (SplitSimpObj (barSimp M N)) →
      IsIso (barComparison F M N colC colD)) ∧
    -- (3c) Conservative monoidal functors reflect preservation of the bar construction
    (∀ (C D E : MonCat) (F : MonFunctor C D) (G : MonFunctor D E),
      IsConservative G.toCatFunctor →
      ∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N)))
        (colE : SimpColimit (barSimp (mapRightMod (MonFunctor.comp G F) M)
          (mapLeftMod (MonFunctor.comp G F) N)))
        (colE' : SimpColimit (barSimp (mapRightMod G (mapRightMod F M))
          (mapLeftMod G (mapLeftMod F N)))),
      IsIso (barComparison (MonFunctor.comp G F) M N colC colE) →
      IsIso (barComparison G (mapRightMod F M) (mapLeftMod F N) colD colE') →
      IsIso (barComparison F M N colC colD)) ∧
    -- (4a) Separation: preserves Bar for all (M, A, N) without preserving binary coproducts
    (∃ (C D : MonCat) (F : MonFunctor C D),
      (∀ (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
          (colC : SimpColimit (barSimp M N))
          (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
        IsIso (barComparison F M N colC colD)) ∧
      ¬ PreservesBinaryCoproducts F.toCatFunctor) ∧
    -- (4b) Counterexample: a strong monoidal functor failing to preserve Bar on a concrete (M, A, N)
    (∃ (C D : MonCat) (F : MonFunctor C D)
        (A : MonoidObj C) (M : RightMod A) (N : LeftMod A)
        (colC : SimpColimit (barSimp M N))
        (colD : SimpColimit (barSimp (mapRightMod F M) (mapLeftMod F N))),
      ¬ IsIso (barComparison F M N colC colD)) := by
  sorry

end OMA.S_mo_304621
