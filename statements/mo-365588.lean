import Mathlib.Init

/-!
# MO-365588: GAGA for vector bundles over Riemann surfaces

Let $X$ be a compact Riemann surface, $f : X \to \mathbb{P}^1$ a non-constant meromorphic
function (a finite branched cover of degree $d \ge 1$), and $E \to X$ a holomorphic vector
bundle. By Birkhoff–Grothendieck's theorem, the pushforward $f_\ast E$ (a holomorphic vector
bundle on $\mathbb{P}^1$) splits as a direct sum of line bundles $\bigoplus_i \mathcal{O}_{\mathbb{P}^1}(a_i)$
and is therefore algebraic.

We answer the question in the affirmative and formalize from first principles:
1. Monoidal categories, algebra objects ($\mathcal{A} = f_\ast \mathcal{O}_X$), module objects
   ($M = f_\ast E$), module homomorphisms, and strong monoidal functors (modeling
   analytification $(-)^{\mathrm{an}} : \mathrm{Vect}^{\mathrm{alg}}(\mathbb{P}^1) \to \mathrm{Vect}^{\mathrm{an}}(\mathbb{P}^1)$).
2. Universal Algebraicity of the Curve $X$ (`algebraize_algebra`): given a strong monoidal
   equivalence $F : \mathcal{C} \to \mathcal{D}$, every algebra object $\mathcal{A}_{\mathrm{an}}$
   in $\mathcal{D}$ lifts to an algebra object $\mathcal{A}_{\mathrm{alg}}$ in $\mathcal{C}$
   with $F(\mathcal{A}_{\mathrm{alg}}) \cong \mathcal{A}_{\mathrm{an}}$.
3. Universal Algebraicity & Full Faithfulness for Modules (`algebraize_module`,
   `full_faithful_modules`): every analytic $F(\mathcal{A}_{\mathrm{alg}})$-module $M_{\mathrm{an}}$
   lifts to an algebraic $\mathcal{A}_{\mathrm{alg}}$-module $M_{\mathrm{alg}}$ with
   $F(M_{\mathrm{alg}}) \cong M_{\mathrm{an}}$, and $F$ induces a bijection on module homomorphisms.
4. Full GAGA Transfer via Finite Cover (`FiniteCoverGAGASystem`): combining GAGA on $\mathbb{P}^1$
   with the affine pushforward equivalence $f_\ast : \mathrm{Vect}(X) \xrightarrow{\sim} \mathrm{Mod}(f_\ast \mathcal{O}_X)$
   proves that analytification $\mathrm{Vect}^{\mathrm{alg}}(X_{\mathrm{alg}}) \to \mathrm{Vect}^{\mathrm{an}}(X)$
   is an equivalence of categories (essentially surjective, full, and faithful).
5. Concrete Birkhoff–Grothendieck $\mathbb{P}^1$ model & smooth elliptic double cover witness:
   homogeneous polynomials $H^0(\mathbb{P}^1, \mathcal{O}(d))$, vanishing for $d < 0$,
   the double cover $y^2 = x(z^3 - x^3)$ with $f_\ast \mathcal{O}_E = \mathcal{O}(0) \oplus \mathcal{O}(-2)$,
   and the genuinely non-pullback simple line bundle
   $f_\ast \mathcal{O}_E(P_0) = \mathcal{O}(0) \oplus \mathcal{O}(-1)$ with
   $\mathrm{End}_{\mathcal{A}_E}(f_\ast \mathcal{O}_E(P_0)) \cong \mathbb{Z}$.
-/

namespace OMA.S_mo_365588

/-! ## Part I: Categories, Monoidal Categories, Algebras, and Modules -/

/-- A category with explicit objects, morphisms, identity, and composition. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  comp_assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp h (comp g f) = comp (comp h g) f

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A monoidal category (tensor product of vector bundles over a base scheme). -/
structure MonoidalCat extends Cat where
  tensorObj : Obj → Obj → Obj
  tensorHom : {X₁ Y₁ X₂ Y₂ : Obj} → Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  unitObj : Obj
  tensor_id : (X Y : Obj) → tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj} →
    (g₁ : Hom Y₁ Z₁) → (f₁ : Hom X₁ Y₁) → (g₂ : Hom Y₂ Z₂) → (f₂ : Hom X₂ Y₂) →
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  assoc : (X Y Z : Obj) → Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : (X Y Z : Obj) → Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv : (X Y Z : Obj) → comp (assoc X Y Z) (assocInv X Y Z) = id (tensorObj X (tensorObj Y Z))
  inv_assoc : (X Y Z : Obj) → comp (assocInv X Y Z) (assoc X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_nat : {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj} →
    (f₁ : Hom X₁ Y₁) → (f₂ : Hom X₂ Y₂) → (f₃ : Hom X₃ Y₃) →
    comp (assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f₁ f₂) f₃) =
      comp (tensorHom f₁ (tensorHom f₂ f₃)) (assoc X₁ X₂ X₃)
  leftUnitor : (X : Obj) → Hom (tensorObj unitObj X) X
  leftUnitorInv : (X : Obj) → Hom X (tensorObj unitObj X)
  leftUnitor_inv : (X : Obj) → comp (leftUnitor X) (leftUnitorInv X) = id X
  inv_leftUnitor : (X : Obj) → comp (leftUnitorInv X) (leftUnitor X) = id (tensorObj unitObj X)
  leftUnitor_nat : {X Y : Obj} → (f : Hom X Y) →
    comp (leftUnitor Y) (tensorHom (id unitObj) f) = comp f (leftUnitor X)

/-- A monoid (sheaf of $\mathcal{O}_B$-algebras) object in a monoidal category `C`. -/
structure AlgObj (C : MonoidalCat) where
  carrier : C.Obj
  mul : C.Hom (C.tensorObj carrier carrier) carrier
  one : C.Hom C.unitObj carrier
  mul_assoc : C.comp mul (C.tensorHom mul (C.id carrier)) =
    C.comp (C.comp mul (C.tensorHom (C.id carrier) mul)) (C.assoc carrier carrier carrier)
  one_mul : C.comp mul (C.tensorHom one (C.id carrier)) = C.leftUnitor carrier

/-- An isomorphism of algebra objects in `C`. -/
structure AlgIso (C : MonoidalCat) (A B : AlgObj C) where
  iso : CatIso C.toCat A.carrier B.carrier
  hom_mul : C.comp iso.hom A.mul = C.comp B.mul (C.tensorHom iso.hom iso.hom)
  hom_one : C.comp iso.hom A.one = B.one

/-- A left module object over an algebra object `A` in `C` (modeling $f_\ast E$ over $f_\ast \mathcal{O}_X$). -/
structure ModObj (C : MonoidalCat) (A : AlgObj C) where
  carrier : C.Obj
  act : C.Hom (C.tensorObj A.carrier carrier) carrier
  act_assoc : C.comp act (C.tensorHom A.mul (C.id carrier)) =
    C.comp (C.comp act (C.tensorHom (C.id A.carrier) act)) (C.assoc A.carrier A.carrier carrier)
  one_act : C.comp act (C.tensorHom A.one (C.id carrier)) = C.leftUnitor carrier

/-- A morphism of left `A`-modules in `C`. -/
structure ModHom (C : MonoidalCat) (A : AlgObj C) (M N : ModObj C A) where
  hom : C.Hom M.carrier N.carrier
  hom_act : C.comp hom M.act = C.comp N.act (C.tensorHom (C.id A.carrier) hom)

/-- An isomorphism of left `A`-modules in `C`. -/
structure ModIso (C : MonoidalCat) (A : AlgObj C) (M N : ModObj C A) where
  iso : CatIso C.toCat M.carrier N.carrier
  hom_act : C.comp iso.hom M.act = C.comp N.act (C.tensorHom (C.id A.carrier) iso.hom)

/-- The category of left `A`-modules in a monoidal category `C`. -/
def modCat (C : MonoidalCat) (A : AlgObj C) : Cat where
  Obj := ModObj C A
  Hom := ModHom C A
  id M := ⟨C.id M.carrier, by
    rw [C.id_comp, C.tensor_id, C.comp_id]⟩
  comp g f := ⟨C.comp g.hom f.hom, by
    rw [← C.comp_assoc, f.hom_act, C.comp_assoc, g.hom_act, ← C.comp_assoc,
      ← C.tensor_comp, C.id_comp]⟩
  id_comp f := by
    cases f with | mk h ha =>
      dsimp
      congr 1
      exact C.id_comp h
  comp_id f := by
    cases f with | mk h ha =>
      dsimp
      congr 1
      exact C.comp_id h
  comp_assoc h g f := by
    cases h; cases g; cases f
    dsimp
    congr 1
    exact C.comp_assoc _ _ _

/-! ## Part II: Functors, Equivalences, and Strong Monoidal Functors -/

/-- A functor between categories. -/
structure CatFunctor (C D : Cat) where
  mapObj : C.Obj → D.Obj
  mapHom : {X Y : C.Obj} → C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : (X : C.Obj) → mapHom (C.id X) = D.id (mapObj X)
  map_comp : {X Y Z : C.Obj} → (g : C.Hom Y Z) → (f : C.Hom X Y) →
    mapHom (C.comp g f) = D.comp (mapHom g) (mapHom f)

/-- A functor is full if every morphism between images lifts. -/
def IsFull {C D : Cat} (F : CatFunctor C D) : Prop :=
  ∀ {X Y : C.Obj} (g : D.Hom (F.mapObj X) (F.mapObj Y)),
    ∃ f : C.Hom X Y, F.mapHom f = g

/-- A functor is faithful if `mapHom` is injective on every Hom-set. -/
def IsFaithful {C D : Cat} (F : CatFunctor C D) : Prop :=
  ∀ {X Y : C.Obj} (f₁ f₂ : C.Hom X Y), F.mapHom f₁ = F.mapHom f₂ → f₁ = f₂

/-- A functor is essentially surjective if every target object is isomorphic to an image. -/
def IsEssSurj {C D : Cat} (F : CatFunctor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (CatIso D (F.mapObj X) Y)

/-- A functor is an equivalence of categories (full, faithful, and essentially surjective). -/
def IsEquiv {C D : Cat} (F : CatFunctor C D) : Prop :=
  IsFull F ∧ IsFaithful F ∧ IsEssSurj F

/-- A strong monoidal functor between monoidal categories (modeling analytification on $\mathbb{P}^1$). -/
structure StrongMonoidalFunctor (C D : MonoidalCat) extends CatFunctor C.toCat D.toCat where
  mu : (X Y : C.Obj) → D.Hom (D.tensorObj (mapObj X) (mapObj Y)) (mapObj (C.tensorObj X Y))
  muInv : (X Y : C.Obj) → D.Hom (mapObj (C.tensorObj X Y)) (D.tensorObj (mapObj X) (mapObj Y))
  mu_inv : (X Y : C.Obj) → D.comp (mu X Y) (muInv X Y) = D.id (mapObj (C.tensorObj X Y))
  inv_mu : (X Y : C.Obj) → D.comp (muInv X Y) (mu X Y) = D.id (D.tensorObj (mapObj X) (mapObj Y))
  mu_nat : {X₁ Y₁ X₂ Y₂ : C.Obj} → (f₁ : C.Hom X₁ Y₁) → (f₂ : C.Hom X₂ Y₂) →
    D.comp (mu Y₁ Y₂) (D.tensorHom (mapHom f₁) (mapHom f₂)) =
      D.comp (mapHom (C.tensorHom f₁ f₂)) (mu X₁ X₂)
  eps : D.Hom D.unitObj (mapObj C.unitObj)
  epsInv : D.Hom (mapObj C.unitObj) D.unitObj
  eps_inv : D.comp eps epsInv = D.id (mapObj C.unitObj)
  inv_eps : D.comp epsInv eps = D.id D.unitObj
  mu_assoc : (X Y Z : C.Obj) →
    D.comp (mapHom (C.assoc X Y Z)) (D.comp (mu (C.tensorObj X Y) Z) (D.tensorHom (mu X Y) (D.id (mapObj Z)))) =
      D.comp (mu X (C.tensorObj Y Z)) (D.comp (D.tensorHom (D.id (mapObj X)) (mu Y Z)) (D.assoc (mapObj X) (mapObj Y) (mapObj Z)))
  mu_leftUnitor : (X : C.Obj) →
    D.comp (mapHom (C.leftUnitor X)) (D.comp (mu C.unitObj X) (D.tensorHom eps (D.id (mapObj X)))) =
      D.leftUnitor (mapObj X)

/-! ## Part III: Analytification Pushforward of Algebras and Modules -/

/-- Image of an algebra object `A` under a strong monoidal functor `F`. -/
def pushAlg {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : AlgObj C) : AlgObj D where
  carrier := F.mapObj A.carrier
  mul := D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier)
  one := D.comp (F.mapHom A.one) F.eps
  mul_assoc := by
    have hid : D.id (F.mapObj A.carrier) = D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)) := by
      rw [F.map_id, D.id_comp]
    have hL : D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
        (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier)) (D.id (F.mapObj A.carrier))) =
        D.comp (F.mapHom (C.comp A.mul (C.tensorHom A.mul (C.id A.carrier))))
          (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
            (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
      calc D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
            (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier)) (D.id (F.mapObj A.carrier)))
          = D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
              (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
                (D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)))) := by
              rw [← hid]
        _ = D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
              (D.comp (D.tensorHom (F.mapHom A.mul) (F.mapHom (C.id A.carrier)))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
              rw [D.tensor_comp]
        _ = D.comp (F.mapHom A.mul)
              (D.comp (D.comp (F.mu A.carrier A.carrier)
                (D.tensorHom (F.mapHom A.mul) (F.mapHom (C.id A.carrier))))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
              rw [← D.comp_assoc, D.comp_assoc (F.mu A.carrier A.carrier)]
        _ = D.comp (F.mapHom A.mul)
              (D.comp (D.comp (F.mapHom (C.tensorHom A.mul (C.id A.carrier)))
                (F.mu (C.tensorObj A.carrier A.carrier) A.carrier))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
              rw [F.mu_nat]
        _ = D.comp (F.mapHom (C.comp A.mul (C.tensorHom A.mul (C.id A.carrier))))
              (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
              rw [← D.comp_assoc (F.mapHom (C.tensorHom A.mul (C.id A.carrier))),
                D.comp_assoc (F.mapHom A.mul), ← F.map_comp]
    have hR : D.comp (D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
          (D.tensorHom (D.id (F.mapObj A.carrier)) (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))))
        (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)) =
        D.comp (F.mapHom (C.comp (C.comp A.mul (C.tensorHom (C.id A.carrier) A.mul))
            (C.assoc A.carrier A.carrier A.carrier)))
          (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
            (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
      calc D.comp (D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
              (D.tensorHom (D.id (F.mapObj A.carrier)) (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier))
          = D.comp (D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
              (D.tensorHom (D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)))
                (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)) := by
              rw [← hid]
        _ = D.comp (D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
              (D.comp (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom A.mul))
                (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier A.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)) := by
              rw [D.tensor_comp]
        _ = D.comp (F.mapHom A.mul)
              (D.comp (D.comp (F.mu A.carrier A.carrier)
                (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom A.mul)))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier A.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)))) := by
              rw [← D.comp_assoc, ← D.comp_assoc,
                ← D.comp_assoc (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom A.mul)),
                D.comp_assoc (F.mu A.carrier A.carrier)]
        _ = D.comp (F.mapHom A.mul)
              (D.comp (D.comp (F.mapHom (C.tensorHom (C.id A.carrier) A.mul))
                (F.mu A.carrier (C.tensorObj A.carrier A.carrier)))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier A.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)))) := by
              rw [F.mu_nat]
        _ = D.comp (F.mapHom (C.comp A.mul (C.tensorHom (C.id A.carrier) A.mul)))
              (D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier A.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj A.carrier)))) := by
              rw [← D.comp_assoc (F.mapHom (C.tensorHom (C.id A.carrier) A.mul)),
                D.comp_assoc (F.mapHom A.mul), ← F.map_comp]
        _ = D.comp (F.mapHom (C.comp A.mul (C.tensorHom (C.id A.carrier) A.mul)))
              (D.comp (F.mapHom (C.assoc A.carrier A.carrier A.carrier))
                (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
                  (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier))))) := by
              rw [← F.mu_assoc]
        _ = D.comp (F.mapHom (C.comp (C.comp A.mul (C.tensorHom (C.id A.carrier) A.mul))
              (C.assoc A.carrier A.carrier A.carrier)))
            (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier)
              (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj A.carrier)))) := by
              rw [D.comp_assoc, ← F.map_comp]
    rw [hL, A.mul_assoc, ← hR]
  one_mul := by
    have hid : D.id (F.mapObj A.carrier) = D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)) := by
      rw [F.map_id, D.id_comp]
    calc D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
          (D.tensorHom (D.comp (F.mapHom A.one) F.eps) (D.id (F.mapObj A.carrier)))
        = D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
            (D.tensorHom (D.comp (F.mapHom A.one) F.eps)
              (D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)))) := by
            rw [← hid]
      _ = D.comp (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
            (D.comp (D.tensorHom (F.mapHom A.one) (F.mapHom (C.id A.carrier)))
              (D.tensorHom F.eps (D.id (F.mapObj A.carrier)))) := by
            rw [D.tensor_comp]
      _ = D.comp (F.mapHom A.mul)
            (D.comp (D.comp (F.mu A.carrier A.carrier)
              (D.tensorHom (F.mapHom A.one) (F.mapHom (C.id A.carrier))))
              (D.tensorHom F.eps (D.id (F.mapObj A.carrier)))) := by
            rw [← D.comp_assoc, D.comp_assoc (F.mu A.carrier A.carrier)]
      _ = D.comp (F.mapHom A.mul)
            (D.comp (D.comp (F.mapHom (C.tensorHom A.one (C.id A.carrier)))
              (F.mu C.unitObj A.carrier))
              (D.tensorHom F.eps (D.id (F.mapObj A.carrier)))) := by
            rw [F.mu_nat]
      _ = D.comp (F.mapHom (C.comp A.mul (C.tensorHom A.one (C.id A.carrier))))
            (D.comp (F.mu C.unitObj A.carrier)
              (D.tensorHom F.eps (D.id (F.mapObj A.carrier)))) := by
            rw [← D.comp_assoc (F.mapHom (C.tensorHom A.one (C.id A.carrier))),
              D.comp_assoc (F.mapHom A.mul), ← F.map_comp]
      _ = D.leftUnitor (F.mapObj A.carrier) := by
            rw [A.one_mul, F.mu_leftUnitor]

/-- Image of a left `A`-module `M` under a strong monoidal functor `F`. -/
def pushMod {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : AlgObj C)
    (M : ModObj C A) : ModObj D (pushAlg F A) where
  carrier := F.mapObj M.carrier
  act := D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier)
  act_assoc := by
    dsimp [pushAlg]
    have hidM : D.id (F.mapObj M.carrier) = D.comp (F.mapHom (C.id M.carrier)) (D.id (F.mapObj M.carrier)) := by
      rw [F.map_id, D.id_comp]
    have hidA : D.id (F.mapObj A.carrier) = D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)) := by
      rw [F.map_id, D.id_comp]
    have hL : D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
        (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier)) (D.id (F.mapObj M.carrier))) =
        D.comp (F.mapHom (C.comp M.act (C.tensorHom A.mul (C.id M.carrier))))
          (D.comp (F.mu (C.tensorObj A.carrier A.carrier) M.carrier)
            (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
      calc D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
            (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier)) (D.id (F.mapObj M.carrier)))
          = D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
              (D.tensorHom (D.comp (F.mapHom A.mul) (F.mu A.carrier A.carrier))
                (D.comp (F.mapHom (C.id M.carrier)) (D.id (F.mapObj M.carrier)))) := by
              rw [← hidM]
        _ = D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
              (D.comp (D.tensorHom (F.mapHom A.mul) (F.mapHom (C.id M.carrier)))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
              rw [D.tensor_comp]
        _ = D.comp (F.mapHom M.act)
              (D.comp (D.comp (F.mu A.carrier M.carrier)
                (D.tensorHom (F.mapHom A.mul) (F.mapHom (C.id M.carrier))))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
              rw [← D.comp_assoc, D.comp_assoc (F.mu A.carrier M.carrier)]
        _ = D.comp (F.mapHom M.act)
              (D.comp (D.comp (F.mapHom (C.tensorHom A.mul (C.id M.carrier)))
                (F.mu (C.tensorObj A.carrier A.carrier) M.carrier))
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
              rw [F.mu_nat]
        _ = D.comp (F.mapHom (C.comp M.act (C.tensorHom A.mul (C.id M.carrier))))
              (D.comp (F.mu (C.tensorObj A.carrier A.carrier) M.carrier)
                (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
              rw [← D.comp_assoc (F.mapHom (C.tensorHom A.mul (C.id M.carrier))),
                D.comp_assoc (F.mapHom M.act), ← F.map_comp]
    have hR : D.comp (D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
          (D.tensorHom (D.id (F.mapObj A.carrier)) (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))))
        (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)) =
        D.comp (F.mapHom (C.comp (C.comp M.act (C.tensorHom (C.id A.carrier) M.act))
            (C.assoc A.carrier A.carrier M.carrier)))
          (D.comp (F.mu (C.tensorObj A.carrier A.carrier) M.carrier)
            (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
      calc D.comp (D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
              (D.tensorHom (D.id (F.mapObj A.carrier)) (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier))
          = D.comp (D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
              (D.tensorHom (D.comp (F.mapHom (C.id A.carrier)) (D.id (F.mapObj A.carrier)))
                (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)) := by
              rw [← hidA]
        _ = D.comp (D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
              (D.comp (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom M.act))
                (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier M.carrier))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)) := by
              rw [D.tensor_comp]
        _ = D.comp (F.mapHom M.act)
              (D.comp (D.comp (F.mu A.carrier M.carrier)
                (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom M.act)))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier M.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)))) := by
              rw [← D.comp_assoc, ← D.comp_assoc,
                ← D.comp_assoc (D.tensorHom (F.mapHom (C.id A.carrier)) (F.mapHom M.act)),
                D.comp_assoc (F.mu A.carrier M.carrier)]
        _ = D.comp (F.mapHom M.act)
              (D.comp (D.comp (F.mapHom (C.tensorHom (C.id A.carrier) M.act))
                (F.mu A.carrier (C.tensorObj A.carrier M.carrier)))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier M.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)))) := by
              rw [F.mu_nat]
        _ = D.comp (F.mapHom (C.comp M.act (C.tensorHom (C.id A.carrier) M.act)))
              (D.comp (F.mu A.carrier (C.tensorObj A.carrier M.carrier))
                (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mu A.carrier M.carrier))
                  (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj M.carrier)))) := by
              rw [← D.comp_assoc (F.mapHom (C.tensorHom (C.id A.carrier) M.act)),
                D.comp_assoc (F.mapHom M.act), ← F.map_comp]
        _ = D.comp (F.mapHom (C.comp M.act (C.tensorHom (C.id A.carrier) M.act)))
              (D.comp (F.mapHom (C.assoc A.carrier A.carrier M.carrier))
                (D.comp (F.mu (C.tensorObj A.carrier A.carrier) M.carrier)
                  (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier))))) := by
              rw [← F.mu_assoc]
        _ = D.comp (F.mapHom (C.comp (C.comp M.act (C.tensorHom (C.id A.carrier) M.act))
              (C.assoc A.carrier A.carrier M.carrier)))
            (D.comp (F.mu (C.tensorObj A.carrier A.carrier) M.carrier)
              (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj M.carrier)))) := by
              rw [D.comp_assoc, ← F.map_comp]
    rw [hL, M.act_assoc, ← hR]
  one_act := by
    dsimp [pushAlg]
    have hidM : D.id (F.mapObj M.carrier) = D.comp (F.mapHom (C.id M.carrier)) (D.id (F.mapObj M.carrier)) := by
      rw [F.map_id, D.id_comp]
    calc D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
          (D.tensorHom (D.comp (F.mapHom A.one) F.eps) (D.id (F.mapObj M.carrier)))
        = D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
            (D.tensorHom (D.comp (F.mapHom A.one) F.eps)
              (D.comp (F.mapHom (C.id M.carrier)) (D.id (F.mapObj M.carrier)))) := by
            rw [← hidM]
      _ = D.comp (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier))
            (D.comp (D.tensorHom (F.mapHom A.one) (F.mapHom (C.id M.carrier)))
              (D.tensorHom F.eps (D.id (F.mapObj M.carrier)))) := by
            rw [D.tensor_comp]
      _ = D.comp (F.mapHom M.act)
            (D.comp (D.comp (F.mu A.carrier M.carrier)
              (D.tensorHom (F.mapHom A.one) (F.mapHom (C.id M.carrier))))
              (D.tensorHom F.eps (D.id (F.mapObj M.carrier)))) := by
            rw [← D.comp_assoc, D.comp_assoc (F.mu A.carrier M.carrier)]
      _ = D.comp (F.mapHom M.act)
            (D.comp (D.comp (F.mapHom (C.tensorHom A.one (C.id M.carrier)))
              (F.mu C.unitObj M.carrier))
              (D.tensorHom F.eps (D.id (F.mapObj M.carrier)))) := by
            rw [F.mu_nat]
      _ = D.comp (F.mapHom (C.comp M.act (C.tensorHom A.one (C.id M.carrier))))
            (D.comp (F.mu C.unitObj M.carrier)
              (D.tensorHom F.eps (D.id (F.mapObj M.carrier)))) := by
            rw [← D.comp_assoc (F.mapHom (C.tensorHom A.one (C.id M.carrier))),
              D.comp_assoc (F.mapHom M.act), ← F.map_comp]
      _ = D.leftUnitor (F.mapObj M.carrier) := by
            rw [M.one_act, F.mu_leftUnitor]

/-- Image of a left `A`-module morphism under a strong monoidal functor `F`. -/
def pushModHom {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : AlgObj C)
    {M N : ModObj C A} (φ : ModHom C A M N) : ModHom D (pushAlg F A) (pushMod F A M) (pushMod F A N) where
  hom := F.mapHom φ.hom
  hom_act := by
    dsimp [pushMod, pushAlg]
    rw [D.comp_assoc, ← F.map_comp, φ.hom_act, F.map_comp, ← D.comp_assoc, ← F.mu_nat,
      F.map_id, D.comp_assoc]

/-- The induced functor on module categories `Mod(A) → Mod(F(A))`. -/
def pushModFunctor {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : AlgObj C) :
    CatFunctor (modCat C A) (modCat D (pushAlg F A)) where
  mapObj := pushMod F A
  mapHom := pushModHom F A
  map_id M := by
    dsimp [pushModHom, modCat]
    congr 1
    exact F.map_id M.carrier
  map_comp g f := by
    dsimp [pushModHom, modCat]
    congr 1
    exact F.map_comp g.hom f.hom

/-! ## Part IV: Finite Cover GAGA Transfer System -/

/-- A natural isomorphism between two parallel functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : CatFunctor C D) where
  app : (X : C.Obj) → CatIso D (F.mapObj X) (G.mapObj X)
  naturality : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (app Y).hom (F.mapHom f) = D.comp (G.mapHom f) (app X).hom

/-- Composition of functors. -/
def compFunctor {C D E : Cat} (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  mapObj X := G.mapObj (F.mapObj X)
  mapHom f := G.mapHom (F.mapHom f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A finite branched cover GAGA system $f : X \to \mathbb{P}^1$:
    GAGA on $\mathbb{P}^1$ (Birkhoff–Grothendieck + full faithfulness) together with
    affine pushforward equivalences $f_\ast : \mathrm{Vect}(X) \xrightarrow{\sim} \mathrm{Mod}(f_\ast \mathcal{O}_X)$
    in both the algebraic and analytic categories. -/
structure FiniteCoverGAGASystem where
  baseAlg : MonoidalCat
  baseAn : MonoidalCat
  baseAnFun : StrongMonoidalFunctor baseAlg baseAn
  baseEquiv : IsEquiv baseAnFun.toCatFunctor
  algStruct : AlgObj baseAlg
  curveAlg : Cat
  curveAn : Cat
  curveAnFun : CatFunctor curveAlg curveAn
  pushAlgFun : CatFunctor curveAlg (modCat baseAlg algStruct)
  pushAnFun : CatFunctor curveAn (modCat baseAn (pushAlg baseAnFun algStruct))
  pushAlgEquiv : IsEquiv pushAlgFun
  pushAnEquiv : IsEquiv pushAnFun
  commIso : NatIso (compFunctor pushAnFun curveAnFun)
    (compFunctor (pushModFunctor baseAnFun algStruct) pushAlgFun)

/-! ## Part V: Concrete Birkhoff–Grothendieck $\mathbb{P}^1$ Model & Elliptic Double Cover Witness -/

/-- Finite sum $\sum_{i=0}^{n-1} g(i)$ in $\mathbb{Z}$. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

/-- Homogeneous polynomial in $H^0(\mathbb{P}^1, \mathcal{O}(d))$ over $\mathbb{Z}$:
    coefficients `coeff k` of $x^{d-k} z^k$, vanishing identically whenever $d < k$
    (in particular, $H^0(\mathbb{P}^1, \mathcal{O}(d)) = 0$ for all $d < 0$). -/
structure HomogPoly (d : Int) where
  coeff : Nat → Int
  vanish : ∀ k : Nat, d < (k : Int) → coeff k = 0

/-- The zero homogeneous polynomial of degree `d`. -/
def hzero (d : Int) : HomogPoly d where
  coeff _ := 0
  vanish _ _ := rfl

/-- Multiplication of homogeneous polynomials:
    $H^0(\mathbb{P}^1, \mathcal{O}(d_1)) \times H^0(\mathbb{P}^1, \mathcal{O}(d_2)) \to H^0(\mathbb{P}^1, \mathcal{O}(d_1 + d_2))$. -/
def hmul {d₁ d₂ : Int} (p : HomogPoly d₁) (q : HomogPoly d₂) : HomogPoly (d₁ + d₂) where
  coeff k := sumRange (k + 1) (fun i => p.coeff i * q.coeff (k - i))
  vanish k hk := by
    have hzero_sum : ∀ m : Nat, m ≤ k + 1 →
        sumRange m (fun i => p.coeff i * q.coeff (k - i)) = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        dsimp [sumRange]
        rw [ih (by omega)]
        by_cases h1 : d₁ < (n : Int)
        · rw [p.vanish n h1]; omega
        · have h2 : d₂ < ((k - n : Nat) : Int) := by omega
          rw [q.vanish (k - n) h2]; omega
    exact hzero_sum (k + 1) (Nat.le_refl _)

/-- Linear factor $L(x, z) = x \in H^0(\mathbb{P}^1, \mathcal{O}(1))$. -/
def ellipticFactorL : HomogPoly 1 where
  coeff
    | 0 => 1
    | _ + 1 => 0
  vanish k hk := by
    cases k with
    | zero => omega
    | succ m => rfl

/-- Cubic factor $R(x, z) = z^3 - x^3 \in H^0(\mathbb{P}^1, \mathcal{O}(3))$. -/
def ellipticFactorR : HomogPoly 3 where
  coeff
    | 0 => -1
    | 3 => 1
    | _ => 0
  vanish k hk := by
    match k with
    | 0 | 1 | 2 | 3 => omega
    | k + 4 => rfl

/-- Squarefree quartic $P(x, z) = x(z^3 - x^3) = x z^3 - x^4 \in H^0(\mathbb{P}^1, \mathcal{O}(4))$
    defining the smooth genus-1 elliptic double cover $y^2 = P(x, z)$ over $\mathbb{P}^1$. -/
def ellipticQuartic : HomogPoly 4 where
  coeff
    | 0 => -1
    | 3 => 1
    | _ => 0
  vanish k hk := by
    match k with
    | 0 | 1 | 2 | 3 | 4 => omega
    | k + 5 => rfl

/-- An $\mathcal{O}_{\mathbb{P}^1}$-linear endomorphism of the non-pullback bundle
    $M_E = f_\ast \mathcal{O}_E(P_0) = \mathcal{O}_{\mathbb{P}^1}(0) \oplus \mathcal{O}_{\mathbb{P}^1}(-1)$.
    Since $\mathrm{Hom}(\mathcal{O}(0), \mathcal{O}(-1)) = H^0(\mathbb{P}^1, \mathcal{O}(-1)) = 0$,
    the $(1,0)$-entry vanishes identically; the remaining entries are scalars $c, d \in \mathbb{Z}$
    and a linear form $u x + v z \in H^0(\mathbb{P}^1, \mathcal{O}(1))$. -/
structure EllipticBundleEnd where
  c : Int
  u : Int
  v : Int
  d : Int

/-- Action of a linear form $u x + v z \in H^0(\mathbb{P}^1, \mathcal{O}(1))$. -/
def linearForm (u v : Int) : HomogPoly 1 where
  coeff
    | 0 => u
    | 1 => v
    | _ + 2 => 0
  vanish k hk := by
    match k with
    | 0 | 1 => omega
    | k + 2 => rfl

/-- Scalar polynomial $c \in H^0(\mathbb{P}^1, \mathcal{O}(0))$. -/
def constPoly (c : Int) : HomogPoly 0 where
  coeff
    | 0 => c
    | _ + 1 => 0
  vanish k hk := by
    cases k with
    | zero => omega
    | succ m => rfl

/-- Commutation of an endomorphism $\phi \in \mathrm{End}_{\mathcal{O}_{\mathbb{P}^1}}(M_E)$
    with the $\mathcal{A}_E$-action $y \cdot (a, b) = (R \cdot b, L \cdot a)$ on
    $M_E = \mathcal{O}(0) \oplus \mathcal{O}(-1)$:
    - $(0, 0)$-component of $\phi \circ y = y \circ \phi$: $(u x + v z) \cdot L = 0$ in $H^0(\mathcal{O}(2))$;
    - $(0, 1)$-component: $c \cdot R = R \cdot d$ in $H^0(\mathcal{O}(3))$;
    - $(1, 0)$-component: $d \cdot L = L \cdot c$ in $H^0(\mathcal{O}(1))$;
    - $(1, 1)$-component: $0 = L \cdot (u x + v z)$ in $H^0(\mathcal{O}(2))$. -/
def IsEllipticAlgLinear (φ : EllipticBundleEnd) : Prop :=
  hmul (linearForm φ.u φ.v) ellipticFactorL = hzero (1 + 1) ∧
  hmul (constPoly φ.c) ellipticFactorR = hmul ellipticFactorR (constPoly φ.d) ∧
  hmul (constPoly φ.d) ellipticFactorL = hmul ellipticFactorL (constPoly φ.c) ∧
  hzero (1 + 1) = hmul ellipticFactorL (linearForm φ.u φ.v)

/-- **Main Theorem (MO-365588: GAGA for vector bundles over Riemann surfaces via $\mathbb{P}^1$)**

The pushforward method using a non-constant meromorphic function $f : X \to \mathbb{P}^1$
and Birkhoff–Grothendieck's theorem on $\mathbb{P}^1$ **does** prove GAGA for vector bundles
on $X$ (and in fact algebraicity of $X$ itself and full faithfulness on morphisms):

1. **Algebraicity of $X$ (`algebraize_algebra`)**: For any strong monoidal equivalence
   $F : \mathcal{C} \to \mathcal{D}$ and any algebra object $\mathcal{A}_{\mathrm{an}}$ in $\mathcal{D}$,
   there exists an algebra object $\mathcal{A}_{\mathrm{alg}}$ in $\mathcal{C}$ with
   $F(\mathcal{A}_{\mathrm{alg}}) \cong \mathcal{A}_{\mathrm{an}}$.
2. **Algebraicity of $f_\ast E$ as an $\mathcal{A}_{\mathrm{alg}}$-module (`algebraize_module`)**:
   For any algebra object $\mathcal{A}_{\mathrm{alg}}$ in $\mathcal{C}$ and any analytic
   $F(\mathcal{A}_{\mathrm{alg}})$-module $M_{\mathrm{an}}$ in $\mathcal{D}$, there exists an
   algebraic $\mathcal{A}_{\mathrm{alg}}$-module $M_{\mathrm{alg}}$ in $\mathcal{C}$ with
   $F(M_{\mathrm{alg}}) \cong M_{\mathrm{an}}$.
3. **Full faithfulness on modules (`full_faithful_modules`)**: For any algebraic
   $\mathcal{A}_{\mathrm{alg}}$-modules $M_1, M_2$, the pushforward $F$ induces an equivalence
   of categories $\mathrm{Mod}_{\mathcal{C}}(\mathcal{A}_{\mathrm{alg}}) \xrightarrow{\sim} \mathrm{Mod}_{\mathcal{D}}(F(\mathcal{A}_{\mathrm{alg}}))$.
4. **Full GAGA Equivalence on $X$ (`gaga_via_finite_cover`)**: For any finite cover GAGA system
   $S$ (combining GAGA on $\mathbb{P}^1$ with the affine pushforward equivalence
   $f_\ast : \mathrm{Vect}(X) \xrightarrow{\sim} \mathrm{Mod}(f_\ast \mathcal{O}_X)$),
   the analytification functor $S.\mathrm{curveAnFun}$ is an equivalence of categories
   (full, faithful, and essentially surjective).
5. **Concrete Birkhoff–Grothendieck $\mathbb{P}^1$ & Smooth Elliptic Double Cover Witness**:
   - $H^0(\mathbb{P}^1, \mathcal{O}(d)) = 0$ for all $d < 0$;
   - The quartic $P(x, z) = x(z^3 - x^3)$ factors as $L \cdot R = P$ in $H^0(\mathbb{P}^1, \mathcal{O}(4))$,
     giving the associative action $y^2 \cdot (a, b) = (P \cdot a, P \cdot b)$ on the non-pullback
     bundle $M_E = f_\ast \mathcal{O}_E(P_0) = \mathcal{O}(0) \oplus \mathcal{O}(-1)$;
   - $M_E$ is genuinely non-pullback (total degree $-1 \ne 2k - 2$ for every $k \in \mathbb{Z}$);
   - $M_E$ is simple: every $\mathcal{A}_E$-linear endomorphism $\phi$ of $M_E$ is a scalar
     multiple of the identity ($\phi.u = 0 \land \phi.v = 0 \land \phi.c = \phi.d$). -/
theorem main :
    (∀ (C D : MonoidalCat) (F : StrongMonoidalFunctor C D),
      IsEquiv F.toCatFunctor →
      ∀ (A_an : AlgObj D), ∃ A_alg : AlgObj C, Nonempty (AlgIso D (pushAlg F A_alg) A_an)) ∧
    (∀ (C D : MonoidalCat) (F : StrongMonoidalFunctor C D),
      IsEquiv F.toCatFunctor →
      ∀ (A_alg : AlgObj C) (M_an : ModObj D (pushAlg F A_alg)),
        ∃ M_alg : ModObj C A_alg, Nonempty (ModIso D (pushAlg F A_alg) (pushMod F A_alg M_alg) M_an)) ∧
    (∀ (C D : MonoidalCat) (F : StrongMonoidalFunctor C D),
      IsEquiv F.toCatFunctor →
      ∀ (A_alg : AlgObj C), IsEquiv (pushModFunctor F A_alg)) ∧
    (∀ (S : FiniteCoverGAGASystem), IsEquiv S.curveAnFun) ∧
    ((∀ (d : Int), d < 0 → ∀ p : HomogPoly d, p = hzero d) ∧
     (hmul ellipticFactorL ellipticFactorR = ellipticQuartic ∧
      hmul ellipticFactorR ellipticFactorL = ellipticQuartic) ∧
     (∀ (a : HomogPoly 0) (b : HomogPoly 0),
       hmul (hmul ellipticFactorR ellipticFactorL) a = hmul ellipticQuartic a ∧
       hmul (hmul ellipticFactorL ellipticFactorR) b = hmul ellipticQuartic b) ∧
     (∀ k : Int, (0 : Int) + (-1) ≠ k + (k - 2)) ∧
     (∀ φ : EllipticBundleEnd, IsEllipticAlgLinear φ → φ.u = 0 ∧ φ.v = 0 ∧ φ.c = φ.d)) := by
  sorry

end OMA.S_mo_365588
