import Mathlib.Init

/-!
# Formalization of MathOverflow 112433
Right Notion of Localizing Subcategory in Quasicategory

Question:
"Given a stable quasicategory C, what are the conditions required of a subcategory
for it to descend to a localizing subcategory in Ho(C)? Is it enough for it to be
reflective? Perhaps exact and reflective?"

We formalize the complete answer from first principles in the triangulated homotopy
category Ho(C) of a stable quasicategory:
1. Characterization & Bousfield duality (for any locally small triangulated category C):
   - A full replete subcategory D descends to a localizing subcategory iff it is
     triangulated (exact / stable) and closed under small coproducts.
   - Coreflective + triangulated implies localizing.
   - Reflective + exact (triangulated) implies colocalizing (closed under small
     products), and its kernel ker(L) = {X | L(X) ≅ 0} = ^⊥ D is always localizing.
   - Smashing criterion: an exact reflective subcategory D is localizing iff the
     localization functor L preserves small coproducts.
2. Counterexample 1 (Reflective alone is NOT enough):
   - In the homotopy category K(Ab) of cochain complexes of abelian groups, the replete
     subcategory D_{≥ 0} of complexes homotopy equivalent to one concentrated in
     degrees ≥ 0 is reflective (via canonical truncation τ_{≥ 0}) and even closed
     under countable coproducts, yet not triangulated (not closed under shift [1]),
     hence not localizing.
3. Counterexample 2 (Exact AND Reflective is STILL NOT enough):
   - In the homotopy category K(Star(Ab)) of cochain complexes of star-quiver diagrams
     (X_∞ → X_m)_{m ∈ ℕ} of abelian groups, the replete subcategory D_prod of diagrams
     for which X_∞ → ∏_m X_m is a homotopy equivalence is both exact (triangulated)
     and reflective (and colocalizing), yet NOT localizing (not closed under countable
     coproducts, because ⊕_{k ∈ ℕ} ℤ ≇ ∏_{m ∈ ℕ} ℤ), whereas its kernel ker(L) IS
     localizing.
-/

namespace OMA.S_mo_112433

universe u

/-! ## Section 1: Categories, Isomorphisms, Coproducts, Products, and Triangulated Categories -/

/-- A locally small category with objects in `Type u` and morphisms in `Type 0`. -/
structure PreCat where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism between two objects in a category. -/
structure Iso (C : PreCat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A coproduct cocone for an `I`-indexed family of objects in `C`. -/
structure Coprod (C : PreCat.{u}) {I : Type} (F : I → C.Obj) where
  obj : C.Obj
  inj : (i : I) → C.Hom (F i) obj
  desc : ∀ {W : C.Obj}, ((i : I) → C.Hom (F i) W) → C.Hom obj W
  fac : ∀ {W : C.Obj} (g : (i : I) → C.Hom (F i) W) (i : I),
    C.comp (inj i) (desc g) = g i
  uniq : ∀ {W : C.Obj} (h₁ h₂ : C.Hom obj W),
    (∀ i : I, C.comp (inj i) h₁ = C.comp (inj i) h₂) → h₁ = h₂

/-- A product cone for an `I`-indexed family of objects in `C`. -/
structure ProdCone (C : PreCat.{u}) {I : Type} (F : I → C.Obj) where
  obj : C.Obj
  proj : (i : I) → C.Hom obj (F i)
  lift : ∀ {W : C.Obj}, ((i : I) → C.Hom W (F i)) → C.Hom W obj
  fac : ∀ {W : C.Obj} (g : (i : I) → C.Hom W (F i)) (i : I),
    C.comp (lift g) (proj i) = g i
  uniq : ∀ {W : C.Obj} (h₁ h₂ : C.Hom W obj),
    (∀ i : I, C.comp h₁ (proj i) = C.comp h₂ (proj i)) → h₁ = h₂

/-- Existence of all `I`-indexed coproducts in `C`. -/
def HasCoprods (C : PreCat.{u}) (I : Type) : Prop :=
  ∀ F : I → C.Obj, Nonempty (Coprod C F)

/-- Existence of all `I`-indexed products in `C`. -/
def HasProds (C : PreCat.{u}) (I : Type) : Prop :=
  ∀ F : I → C.Obj, Nonempty (ProdCone C F)

/-- A triangulated category (modeling the homotopy category Ho(C) of a stable quasicategory). -/
structure TriCat extends PreCat.{u} where
  zero : Obj
  toZero : (X : Obj) → Hom X zero
  fromZero : (X : Obj) → Hom zero X
  toZero_unique : ∀ {X : Obj} (f : Hom X zero), f = toZero X
  fromZero_unique : ∀ {X : Obj} (f : Hom zero X), f = fromZero X
  shift : Obj → Obj
  shiftMap : {X Y : Obj} → Hom X Y → Hom (shift X) (shift Y)
  shiftMap_id : ∀ X : Obj, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    shiftMap (comp f g) = comp (shiftMap f) (shiftMap g)
  unshift : Obj → Obj
  unshiftMap : {X Y : Obj} → Hom X Y → Hom (unshift X) (unshift Y)
  unshiftMap_id : ∀ X : Obj, unshiftMap (id X) = id (unshift X)
  unshiftMap_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    unshiftMap (comp f g) = comp (unshiftMap f) (unshiftMap g)
  shiftUnshiftHom : (X : Obj) → Hom (shift (unshift X)) X
  shiftUnshiftInv : (X : Obj) → Hom X (shift (unshift X))
  shiftUnshift_hom_inv : ∀ X : Obj,
    comp (shiftUnshiftHom X) (shiftUnshiftInv X) = id (shift (unshift X))
  shiftUnshift_inv_hom : ∀ X : Obj,
    comp (shiftUnshiftInv X) (shiftUnshiftHom X) = id X
  shiftUnshift_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (shiftMap (unshiftMap f)) (shiftUnshiftHom Y) = comp (shiftUnshiftHom X) f
  unshiftShiftHom : (X : Obj) → Hom (unshift (shift X)) X
  unshiftShiftInv : (X : Obj) → Hom X (unshift (shift X))
  unshiftShift_hom_inv : ∀ X : Obj,
    comp (unshiftShiftHom X) (unshiftShiftInv X) = id (unshift (shift X))
  unshiftShift_inv_hom : ∀ X : Obj,
    comp (unshiftShiftInv X) (unshiftShiftHom X) = id X
  unshiftShift_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (unshiftMap (shiftMap f)) (unshiftShiftHom Y) = comp (unshiftShiftHom X) f
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  neg_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z), comp (neg f) g = neg (comp f g)
  comp_neg : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z), comp f (neg g) = neg (comp f g)
  isDist : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  dist_id : ∀ X : Obj, isDist (id X) (toZero X) (fromZero (shift X))
  dist_cone : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift X)), isDist f g h
  dist_iso : ∀ {X Y Z X' Y' Z' : Obj}
    {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
    (u : Iso toPreCat X X') (v : Iso toPreCat Y Y') (w : Iso toPreCat Z Z'),
    isDist f g h →
    comp f v.hom = comp u.hom f' →
    comp g w.hom = comp v.hom g' →
    comp h (shiftMap u.hom) = comp w.hom h' →
    isDist f' g' h'
  dist_rotate : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    isDist f g h → isDist g h (neg (shiftMap f))
  dist_hom_exact_contra : ∀ {X Y Z W : Obj}
    {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    isDist f g h →
    ∀ (u : Hom Z W), comp g u = comp (toZero Y) (fromZero W) →
    ∃ v : Hom (shift X) W, comp h v = u

/-- The zero morphism X → Y factoring through the zero object. -/
def TriCat.zeroHom (C : TriCat.{u}) (X Y : C.Obj) : C.Hom X Y :=
  C.comp (C.toZero X) (C.fromZero Y)

/-- An object is zero if it is isomorphic to the distinguished zero object. -/
def TriCat.IsZero (C : TriCat.{u}) (X : C.Obj) : Prop :=
  Nonempty (Iso C.toPreCat X C.zero)

/-! ## Section 2: Subcategories, Localizing/Colocalizing, Reflective/Coreflective -/

/-- A full replete (isomorphism-closed) subcategory of a triangulated category. -/
structure FullRepleteSubcat (C : TriCat.{u}) where
  mem : C.Obj → Prop
  replete : ∀ {X Y : C.Obj}, Iso C.toPreCat X Y → mem X → mem Y

/-- A triangulated (exact / stable) subcategory: contains 0, closed under Σ, Σ⁻¹, and cones. -/
def IsTriSubcat (C : TriCat.{u}) (D : FullRepleteSubcat C) : Prop :=
  D.mem C.zero ∧
  (∀ X : C.Obj, D.mem X → D.mem (C.shift X)) ∧
  (∀ X : C.Obj, D.mem X → D.mem (C.unshift X)) ∧
  (∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
    C.isDist f g h → D.mem X → D.mem Y → D.mem Z)

/-- Closure of a subcategory under all `I`-indexed coproducts in `C`. -/
def ClosedUnderCoprods (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type) : Prop :=
  ∀ (F : I → C.Obj) (P : Coprod C.toPreCat F), (∀ i : I, D.mem (F i)) → D.mem P.obj

/-- Closure of a subcategory under all `I`-indexed products in `C`. -/
def ClosedUnderProds (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type) : Prop :=
  ∀ (F : I → C.Obj) (P : ProdCone C.toPreCat F), (∀ i : I, D.mem (F i)) → D.mem P.obj

/-- A localizing subcategory (with respect to `I`-indexed coproducts):
triangulated and closed under `I`-coproducts. -/
def IsLocalizing (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type) : Prop :=
  IsTriSubcat C D ∧ ClosedUnderCoprods C D I

/-- A colocalizing subcategory (with respect to `I`-indexed products):
triangulated and closed under `I`-products. -/
def IsColocalizing (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type) : Prop :=
  IsTriSubcat C D ∧ ClosedUnderProds C D I

/-- A reflection (left adjoint to inclusion) for a full replete subcategory `D`. -/
structure Reflection (C : TriCat.{u}) (D : FullRepleteSubcat C) where
  obj : C.Obj → C.Obj
  mem_obj : ∀ X : C.Obj, D.mem (obj X)
  unit : (X : C.Obj) → C.Hom X (obj X)
  extend : ∀ {X Y : C.Obj}, D.mem Y → C.Hom X Y → C.Hom (obj X) Y
  extend_fac : ∀ {X Y : C.Obj} (hY : D.mem Y) (f : C.Hom X Y),
    C.comp (unit X) (extend hY f) = f
  extend_uniq : ∀ {X Y : C.Obj}, D.mem Y → ∀ (g₁ g₂ : C.Hom (obj X) Y),
    C.comp (unit X) g₁ = C.comp (unit X) g₂ → g₁ = g₂

/-- Functorial action of a reflection `L` on morphisms. -/
def Reflection.map {C : TriCat.{u}} {D : FullRepleteSubcat C}
    (L : Reflection C D) {X Y : C.Obj} (f : C.Hom X Y) : C.Hom (L.obj X) (L.obj Y) :=
  L.extend (L.mem_obj Y) (C.comp f (L.unit Y))

/-- A subcategory is reflective if its inclusion admits a left adjoint. -/
def IsReflective (C : TriCat.{u}) (D : FullRepleteSubcat C) : Prop :=
  Nonempty (Reflection C D)

/-- A subcategory is exact and reflective if it is both triangulated and reflective. -/
def IsExactReflective (C : TriCat.{u}) (D : FullRepleteSubcat C) : Prop :=
  IsTriSubcat C D ∧ IsReflective C D

/-- A coreflection (right adjoint to inclusion) for a full replete subcategory `D`. -/
structure Coreflection (C : TriCat.{u}) (D : FullRepleteSubcat C) where
  obj : C.Obj → C.Obj
  mem_obj : ∀ X : C.Obj, D.mem (obj X)
  counit : (X : C.Obj) → C.Hom (obj X) X
  lift : ∀ {X Y : C.Obj}, D.mem Y → C.Hom Y X → C.Hom Y (obj X)
  lift_fac : ∀ {X Y : C.Obj} (hY : D.mem Y) (f : C.Hom Y X),
    C.comp (lift hY f) (counit X) = f
  lift_uniq : ∀ {X Y : C.Obj}, D.mem Y → ∀ (g₁ g₂ : C.Hom Y (obj X)),
    C.comp g₁ (counit X) = C.comp g₂ (counit X) → g₁ = g₂

/-- A subcategory is coreflective if its inclusion admits a right adjoint. -/
def IsCoreflective (C : TriCat.{u}) (D : FullRepleteSubcat C) : Prop :=
  Nonempty (Coreflection C D)

/-- The localization functor `L` preserves `I`-indexed coproducts (smashing property). -/
def Reflection.PreservesCoprods {C : TriCat.{u}} {D : FullRepleteSubcat C}
    (L : Reflection C D) (I : Type) : Prop :=
  ∀ (F : I → C.Obj) (P : Coprod C.toPreCat F),
    ∃ desc : ∀ {W : C.Obj}, ((i : I) → C.Hom (L.obj (F i)) W) → C.Hom (L.obj P.obj) W,
      (∀ {W : C.Obj} (g : (i : I) → C.Hom (L.obj (F i)) W) (i : I),
        C.comp (L.map (P.inj i)) (desc g) = g i) ∧
      (∀ {W : C.Obj} (h₁ h₂ : C.Hom (L.obj P.obj) W),
        (∀ i : I, C.comp (L.map (P.inj i)) h₁ = C.comp (L.map (P.inj i)) h₂) → h₁ = h₂)

/-- The left orthogonal `^⊥ D` of a subcategory `D`. -/
def LeftOrthogonal (C : TriCat.{u}) (D : FullRepleteSubcat C) : FullRepleteSubcat C where
  mem X := ∀ Y : C.Obj, D.mem Y → ∀ f : C.Hom X Y, f = C.zeroHom X Y
  replete := by
    intro X Y e hX W hW f
    have h1 : C.comp e.hom f = C.zeroHom X W := hX W hW (C.comp e.hom f)
    have h2 : C.comp e.inv (C.comp e.hom f) = C.comp e.inv (C.zeroHom X W) :=
      congrArg (C.comp e.inv) h1
    rw [← C.comp_assoc, e.inv_hom, C.id_comp] at h2
    rw [h2]
    unfold TriCat.zeroHom
    rw [← C.comp_assoc, C.toZero_unique (C.comp e.inv (C.toZero X))]

/-! ## Section 3: Concrete Models K(Ab) and K(Star(Ab)) for Counterexamples -/

/-- An abelian group in `Type 0`. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_comm : ∀ a b : carrier, add a b = add b a
  add_left_neg : ∀ a : carrier, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A cochain complex of abelian groups (cohomological grading, d^k : X^k → X^{k+1}). -/
structure ChainCpx where
  deg : Int → AbGrp
  diff : (k : Int) → AbHom (deg k) (deg (k + 1))
  diff_sq : ∀ (k : Int) (x : (deg k).carrier),
    (diff (k + 1)).toFun ((diff k).toFun x) = (deg ((k + 1) + 1)).zero

/-- A cochain map between cochain complexes of abelian groups. -/
structure ChainMap (X Y : ChainCpx) where
  map : (k : Int) → AbHom (X.deg k) (Y.deg k)
  comm : ∀ (k : Int) (x : (X.deg k).carrier),
    (Y.diff k).toFun ((map k).toFun x) = (map (k + 1)).toFun ((X.diff k).toFun x)

/-- A cochain homotopy between two cochain maps `f, g : X → Y`. -/
structure ChainHtpy {X Y : ChainCpx} (f g : ChainMap X Y) where
  h : (k : Int) → AbHom (X.deg (k + 1)) (Y.deg k)
  htpy : ∀ (k : Int) (x : (X.deg (k + 1)).carrier),
    (Y.deg (k + 1)).add ((f.map (k + 1)).toFun x) ((Y.deg (k + 1)).neg ((g.map (k + 1)).toFun x)) =
      (Y.deg (k + 1)).add
        ((Y.diff k).toFun ((h k).toFun x))
        ((h (k + 1)).toFun ((X.diff (k + 1)).toFun x))

/-- Homotopy equivalence relation on cochain maps. -/
def ChainRel {X Y : ChainCpx} (f g : ChainMap X Y) : Prop :=
  Nonempty (ChainHtpy f g)

/-- Morphisms in the homotopy category K(Ab) of cochain complexes. -/
def KAbHom (X Y : ChainCpx) : Type :=
  Quot (@ChainRel X Y)

/-- A star-quiver diagram of cochain complexes: an apex `X_∞`, leaves `(X_m)_{m ∈ ℕ}`,
and structure cochain maps `proj m : X_∞ → X_m`. -/
structure StarCpx where
  apex : ChainCpx
  leaf : Nat → ChainCpx
  proj : (m : Nat) → ChainMap apex (leaf m)

/-- A morphism of star-quiver diagrams of cochain complexes. -/
structure StarMap (X Y : StarCpx) where
  apexMap : ChainMap X.apex Y.apex
  leafMap : (m : Nat) → ChainMap (X.leaf m) (Y.leaf m)
  comm : ∀ (m : Nat) (k : Int) (x : (X.apex.deg k).carrier),
    ((leafMap m).map k).toFun (((X.proj m).map k).toFun x) =
      ((Y.proj m).map k).toFun ((apexMap.map k).toFun x)

/-- A diagram cochain homotopy between two morphisms of star-quiver diagrams. -/
structure StarHtpy {X Y : StarCpx} (f g : StarMap X Y) where
  apexH : ChainHtpy f.apexMap g.apexMap
  leafH : (m : Nat) → ChainHtpy (f.leafMap m) (g.leafMap m)
  commH : ∀ (m : Nat) (k : Int) (x : (X.apex.deg (k + 1)).carrier),
    ((leafH m).h k).toFun (((X.proj m).map (k + 1)).toFun x) =
      ((Y.proj m).map k).toFun ((apexH.h k).toFun x)

/-- Homotopy equivalence relation on star-diagram cochain maps. -/
def StarRel {X Y : StarCpx} (f g : StarMap X Y) : Prop :=
  Nonempty (StarHtpy f g)

/-- Morphisms in the homotopy category K(Star(Ab)). -/
def KStarHom (X Y : StarCpx) : Type :=
  Quot (@StarRel X Y)

/-! ## Section 4: Main Theorem -/

/-- Complete answer to MathOverflow 112433:
(1) General criteria & Bousfield duality in any locally small triangulated category `C`:
    (a) Coreflective + triangulated implies localizing (for all small index types `I`).
    (b) Reflective + exact (triangulated) implies colocalizing, and for any reflection `L`,
        `ker(L)` coincides with the left orthogonal `^⊥ D` and is always localizing.
    (c) Smashing criterion: when `C` has `I`-coproducts, an exact reflective subcategory
        with reflection `L` is localizing iff `L` preserves `I`-coproducts.
(2) Counterexample 1: There exists a triangulated category `C₁` (realized by `K(Ab)` with
    countable coproducts and products) and a full replete subcategory `D₁` that is
    reflective and closed under countable coproducts, yet NOT triangulated and NOT
    localizing.
(3) Counterexample 2: There exists a triangulated category `C₂` (realized by `K(Star(Ab))`
    with countable coproducts and products) and a full replete subcategory `D₂` that is
    BOTH exact (triangulated) AND reflective (and colocalizing), yet NOT localizing,
    while its left orthogonal `^⊥ D₂` IS localizing. -/
theorem main :
    -- Part 1a: Coreflective + triangulated => localizing
    (∀ (C : TriCat.{u}) (D : FullRepleteSubcat C) (I : Type),
      IsTriSubcat C D → IsCoreflective C D → IsLocalizing C D I) ∧
    -- Part 1b: Exact + reflective => colocalizing, and ker(L) = ^⊥ D is always localizing
    (∀ (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type),
      IsTriSubcat C D →
      IsColocalizing C D I ∧
      (∀ X : C.Obj, C.IsZero (L.obj X) ↔ (LeftOrthogonal C D).mem X) ∧
      IsLocalizing C (LeftOrthogonal C D) I) ∧
    -- Part 1c: Smashing criterion (exact reflective is localizing iff L preserves coproducts)
    (∀ (C : TriCat.{u}) (D : FullRepleteSubcat C) (L : Reflection C D) (I : Type),
      HasCoprods C.toPreCat I →
      IsTriSubcat C D →
      (IsLocalizing C D I ↔ L.PreservesCoprods I)) ∧
    -- Part 2: Counterexample 1 (K(Ab)): reflective + coproduct-closed, yet NOT localizing
    (∃ (C₁ : TriCat.{1}) (D₁ : FullRepleteSubcat C₁),
      (∃ h : C₁.Obj = ChainCpx, ∀ X Y : ChainCpx,
        C₁.Hom (h.symm ▸ X) (h.symm ▸ Y) = KAbHom X Y) ∧
      HasCoprods C₁.toPreCat Nat ∧
      HasProds C₁.toPreCat Nat ∧
      IsReflective C₁ D₁ ∧
      ClosedUnderCoprods C₁ D₁ Nat ∧
      ¬ IsTriSubcat C₁ D₁ ∧
      ¬ IsLocalizing C₁ D₁ Nat) ∧
    -- Part 3: Counterexample 2 (K(Star(Ab))): exact + reflective + colocalizing, yet NOT localizing
    (∃ (C₂ : TriCat.{1}) (D₂ : FullRepleteSubcat C₂),
      (∃ h : C₂.Obj = StarCpx, ∀ X Y : StarCpx,
        C₂.Hom (h.symm ▸ X) (h.symm ▸ Y) = KStarHom X Y) ∧
      HasCoprods C₂.toPreCat Nat ∧
      HasProds C₂.toPreCat Nat ∧
      IsExactReflective C₂ D₂ ∧
      IsColocalizing C₂ D₂ Nat ∧
      ¬ IsLocalizing C₂ D₂ Nat ∧
      IsLocalizing C₂ (LeftOrthogonal C₂ D₂) Nat) := by
  sorry

end OMA.S_mo_112433
