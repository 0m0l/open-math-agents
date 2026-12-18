import Mathlib.Init

/-!
# Describing Pic(C) for a Braided Fusion Category C over a Symmetric Category E (MathOverflow #500541)

Formalization of the relationship between the Picard groups Pic(E) and Pic(C)
for a braided monoidal category C over a symmetric monoidal category E
(equipped with a fully faithful braided embedding E -> C' into the Muger center of C):

1. **Existence and Uniqueness of the Brauer-Picard Group**: For every braided
   monoidal category C, the quotient of Azumaya algebra objects by Brauer
   equivalence carries a unique group structure whose multiplication is given
   by the braided tensor product of algebras and whose unit is the tensor unit.
2. **Picard Induction Homomorphism and Kernel Characterization**: For every
   braided category C over a symmetric category E, base change along the
   braided embedding E -> C' induces a canonical group homomorphism
   Phi : Pic(E) -> Pic(C), functorial in towers E -> C1 -> C2, whose kernel
   consists precisely of those Azumaya classes in Pic(E) that become
   Brauer-trivial in C (in particular, all classes whose image splits as an
   internal endomorphism algebra in C).
3. **Compatibility with the Davydov-Nikshych Isomorphism**: Given any group
   isomorphisms identifying Pic(E) and Pic(C) with the relative braided
   automorphism groups Aut^br(Z(E); E) and Aut^br(Z(C); C) of their Drinfeld
   centers, Phi corresponds uniquely to a group homomorphism between them with
   isomorphic kernel.
4. **Split Injectivity under Braided Retractions**: Whenever E -> C admits a
   braided retraction R : C -> E (with a monoidal natural isomorphism R o F ~= Id),
   Phi admits a group-homomorphism left inverse and is therefore injective with
   trivial kernel.
5. **Non-Degenerate Concrete Realizations**:
   - Nontrivial kernel (non-injectivity): realized by Rep_Q(V4) -> Rep_Q(D8)
     via the Pauli-adjoint Azumaya algebra M_2(Q) splitting in Rep_Q(D8).
   - Split injectivity with non-surjectivity: realized by Rep_Q(V4) -> Rep_Q(V4 x V4).
   - Genuinely non-symmetric, nondegenerate BFC/E (C' = E): realized by the
     Z/2 x Z/2 toric-code graded extension of Rep_Q(V4), with nontrivial Pic(E)
     and injective Picard induction.
-/

namespace OMA.S_mo_500541

/-! ## Part 1: Groups and Group Homomorphisms -/

structure GroupData (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

structure GroupHom {G H : Type} (gG : GroupData G) (gH : GroupData H) where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (gG.mul a b) = gH.mul (toFun a) (toFun b)
  map_one : toFun gG.one = gH.one

def GroupHom.InKernel {G H : Type} {gG : GroupData G} {gH : GroupData H}
    (f : GroupHom gG gH) (x : G) : Prop :=
  f.toFun x = gH.one

def GroupHom.Injective {G H : Type} {gG : GroupData G} {gH : GroupData H}
    (f : GroupHom gG gH) : Prop :=
  ∀ x y : G, f.toFun x = f.toFun y → x = y

def GroupHom.Surjective {G H : Type} {gG : GroupData G} {gH : GroupData H}
    (f : GroupHom gG gH) : Prop :=
  ∀ y : H, ∃ x : G, f.toFun x = y

def GroupHom.HasLeftInverse {G H : Type} {gG : GroupData G} {gH : GroupData H}
    (f : GroupHom gG gH) : Prop :=
  ∃ r : GroupHom gH gG, ∀ x : G, r.toFun (f.toFun x) = x

structure GroupIso {G H : Type} (gG : GroupData G) (gH : GroupData H) where
  toHom : GroupHom gG gH
  invHom : GroupHom gH gG
  left_inv : ∀ x : G, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H, toHom.toFun (invHom.toFun y) = y

/-! ## Part 2: Braided Monoidal Categories, Muger Center, and BFC/E -/

structure BraidedMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  tensorObj : Obj → Obj → Obj
  tensorUnit : Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  assoc : ∀ X Y Z : Obj,
    Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z : Obj,
    Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv_left : ∀ X Y Z : Obj,
    comp (assoc X Y Z) (assocInv X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_inv_right : ∀ X Y Z : Obj,
    comp (assocInv X Y Z) (assoc X Y Z) = id (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom (tensorHom f g) h) (assoc Y₁ Y₂ Y₃) =
    comp (assoc X₁ X₂ X₃) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Hom (tensorObj tensorUnit X) X
  leftUnitorInv : ∀ X : Obj, Hom X (tensorObj tensorUnit X)
  leftUnitor_inv_left : ∀ X : Obj,
    comp (leftUnitor X) (leftUnitorInv X) = id (tensorObj tensorUnit X)
  leftUnitor_inv_right : ∀ X : Obj,
    comp (leftUnitorInv X) (leftUnitor X) = id X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id tensorUnit) f) (leftUnitor Y) =
    comp (leftUnitor X) f
  rightUnitor : ∀ X : Obj, Hom (tensorObj X tensorUnit) X
  rightUnitorInv : ∀ X : Obj, Hom X (tensorObj X tensorUnit)
  rightUnitor_inv_left : ∀ X : Obj,
    comp (rightUnitor X) (rightUnitorInv X) = id (tensorObj X tensorUnit)
  rightUnitor_inv_right : ∀ X : Obj,
    comp (rightUnitorInv X) (rightUnitor X) = id X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id tensorUnit)) (rightUnitor Y) =
    comp (rightUnitor X) f
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y) (id Z))
      (comp (assoc W (tensorObj X Y) Z) (tensorHom (id W) (assoc X Y Z))) =
    comp (assoc (tensorObj W X) Y Z) (assoc W X (tensorObj Y Z))
  triangle : ∀ X Y : Obj,
    comp (assoc X tensorUnit Y) (tensorHom (id X) (leftUnitor Y)) =
    tensorHom (rightUnitor X) (id Y)
  braid : ∀ X Y : Obj, Hom (tensorObj X Y) (tensorObj Y X)
  braidInv : ∀ X Y : Obj, Hom (tensorObj Y X) (tensorObj X Y)
  braid_inv_left : ∀ X Y : Obj,
    comp (braid X Y) (braidInv X Y) = id (tensorObj X Y)
  braid_inv_right : ∀ X Y : Obj,
    comp (braidInv X Y) (braid X Y) = id (tensorObj Y X)
  braid_nat : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (tensorHom f g) (braid Y₁ Y₂) = comp (braid X₁ X₂) (tensorHom g f)
  hexagon_left : ∀ X Y Z : Obj,
    comp (assoc X Y Z) (comp (braid X (tensorObj Y Z)) (assoc Y Z X)) =
    comp (tensorHom (braid X Y) (id Z))
      (comp (assoc Y X Z) (tensorHom (id Y) (braid X Z)))
  hexagon_right : ∀ X Y Z : Obj,
    comp (assocInv X Y Z) (comp (braid (tensorObj X Y) Z) (assocInv Z X Y)) =
    comp (tensorHom (id X) (braid Y Z))
      (comp (assocInv X Z Y) (tensorHom (braid X Z) (id Y)))

structure CatIso (C : BraidedMonoidalCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

def InMugerCenter (C : BraidedMonoidalCat) (Y : C.Obj) : Prop :=
  ∀ X : C.Obj, C.comp (C.braid X Y) (C.braid Y X) = C.id (C.tensorObj X Y)

def IsSymmetric (C : BraidedMonoidalCat) : Prop :=
  ∀ Y : C.Obj, InMugerCenter C Y

structure BraidedFunctor (E C : BraidedMonoidalCat) where
  obj : E.Obj → C.Obj
  map : ∀ {X Y : E.Obj}, E.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : E.Obj, map (E.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : E.Obj} (f : E.Hom X Y) (g : E.Hom Y Z),
    map (E.comp f g) = C.comp (map f) (map g)
  mu : ∀ X Y : E.Obj, C.Hom (C.tensorObj (obj X) (obj Y)) (obj (E.tensorObj X Y))
  muInv : ∀ X Y : E.Obj, C.Hom (obj (E.tensorObj X Y)) (C.tensorObj (obj X) (obj Y))
  mu_inv_left : ∀ X Y : E.Obj,
    C.comp (mu X Y) (muInv X Y) = C.id (C.tensorObj (obj X) (obj Y))
  mu_inv_right : ∀ X Y : E.Obj,
    C.comp (muInv X Y) (mu X Y) = C.id (obj (E.tensorObj X Y))
  mu_nat : ∀ {X₁ Y₁ X₂ Y₂ : E.Obj} (f : E.Hom X₁ Y₁) (g : E.Hom X₂ Y₂),
    C.comp (C.tensorHom (map f) (map g)) (mu Y₁ Y₂) =
    C.comp (mu X₁ X₂) (map (E.tensorHom f g))
  eps : C.Hom C.tensorUnit (obj E.tensorUnit)
  epsInv : C.Hom (obj E.tensorUnit) C.tensorUnit
  eps_inv_left : C.comp eps epsInv = C.id C.tensorUnit
  eps_inv_right : C.comp epsInv eps = C.id (obj E.tensorUnit)
  map_assoc : ∀ X Y Z : E.Obj,
    C.comp (C.tensorHom (mu X Y) (C.id (obj Z)))
      (C.comp (mu (E.tensorObj X Y) Z) (map (E.assoc X Y Z))) =
    C.comp (C.assoc (obj X) (obj Y) (obj Z))
      (C.comp (C.tensorHom (C.id (obj X)) (mu Y Z)) (mu X (E.tensorObj Y Z)))
  map_leftUnitor : ∀ X : E.Obj,
    C.comp (C.tensorHom eps (C.id (obj X)))
      (C.comp (mu E.tensorUnit X) (map (E.leftUnitor X))) =
    C.leftUnitor (obj X)
  map_rightUnitor : ∀ X : E.Obj,
    C.comp (C.tensorHom (C.id (obj X)) eps)
      (C.comp (mu X E.tensorUnit) (map (E.rightUnitor X))) =
    C.rightUnitor (obj X)
  map_braid : ∀ X Y : E.Obj,
    C.comp (mu X Y) (map (E.braid X Y)) =
    C.comp (C.braid (obj X) (obj Y)) (mu Y X)

def FullyFaithful {E C : BraidedMonoidalCat} (F : BraidedFunctor E C) : Prop :=
  ∀ X Y : E.Obj, ∃ invMap : C.Hom (F.obj X) (F.obj Y) → E.Hom X Y,
    (∀ f : E.Hom X Y, invMap (F.map f) = f) ∧
    (∀ g : C.Hom (F.obj X) (F.obj Y), F.map (invMap g) = g)

structure BraidedRetraction {E C : BraidedMonoidalCat}
    (F : BraidedFunctor E C) (R : BraidedFunctor C E) where
  eta : ∀ X : E.Obj, CatIso E (R.obj (F.obj X)) X
  eta_nat : ∀ {X Y : E.Obj} (f : E.Hom X Y),
    E.comp (R.map (F.map f)) (eta Y).hom = E.comp (eta X).hom f
  eta_tensor : ∀ X Y : E.Obj,
    E.comp (R.mu (F.obj X) (F.obj Y)) (E.comp (R.map (F.mu X Y)) (eta (E.tensorObj X Y)).hom) =
    E.tensorHom (eta X).hom (eta Y).hom
  eta_unit :
    E.comp R.eps (E.comp (R.map F.eps) (eta E.tensorUnit).hom) = E.id E.tensorUnit

structure BfcOver (E C : BraidedMonoidalCat) where
  symmE : IsSymmetric E
  functor : BraidedFunctor E C
  fullyFaithful : FullyFaithful functor
  intoCenter : ∀ X : E.Obj, InMugerCenter C (functor.obj X)

def IsNondegenerateOver {E C : BraidedMonoidalCat} (h : BfcOver E C) : Prop :=
  ∀ Y : C.Obj, InMugerCenter C Y → ∃ X : E.Obj, Nonempty (CatIso C (h.functor.obj X) Y)

/-! ## Part 3: Faithful Dualizable Objects, Algebras, Endomorphism Algebras, and Picard Group -/

structure DualizableObj (C : BraidedMonoidalCat) where
  obj : C.Obj
  dual : C.Obj
  ev : C.Hom (C.tensorObj dual obj) C.tensorUnit
  coev : C.Hom C.tensorUnit (C.tensorObj obj dual)
  zig : C.comp (C.leftUnitorInv obj)
    (C.comp (C.tensorHom coev (C.id obj))
      (C.comp (C.assoc obj dual obj)
        (C.comp (C.tensorHom (C.id obj) ev) (C.rightUnitor obj)))) = C.id obj
  zag : C.comp (C.rightUnitorInv dual)
    (C.comp (C.tensorHom (C.id dual) coev)
      (C.comp (C.assocInv dual obj dual)
        (C.comp (C.tensorHom ev (C.id dual)) (C.leftUnitor dual)))) = C.id dual
  retract : C.Hom (C.tensorObj obj dual) C.tensorUnit
  retract_coev : C.comp coev retract = C.id C.tensorUnit

structure AlgData (C : BraidedMonoidalCat) where
  obj : C.Obj
  mul : C.Hom (C.tensorObj obj obj) obj
  unit : C.Hom C.tensorUnit obj

structure IsAlg (C : BraidedMonoidalCat) (A : AlgData C) : Prop where
  mul_assoc : C.comp (C.tensorHom A.mul (C.id A.obj)) A.mul =
    C.comp (C.assoc A.obj A.obj A.obj) (C.comp (C.tensorHom (C.id A.obj) A.mul) A.mul)
  unit_left : C.comp (C.tensorHom A.unit (C.id A.obj)) A.mul = C.leftUnitor A.obj
  unit_right : C.comp (C.tensorHom (C.id A.obj) A.unit) A.mul = C.rightUnitor A.obj

structure AlgIso (C : BraidedMonoidalCat) (A B : AlgData C) where
  hom : C.Hom A.obj B.obj
  inv : C.Hom B.obj A.obj
  hom_inv : C.comp hom inv = C.id A.obj
  inv_hom : C.comp inv hom = C.id B.obj
  map_mul : C.comp A.mul hom = C.comp (C.tensorHom hom hom) B.mul
  map_unit : C.comp A.unit hom = B.unit

def unitAlgData (C : BraidedMonoidalCat) : AlgData C where
  obj := C.tensorUnit
  mul := C.leftUnitor C.tensorUnit
  unit := C.id C.tensorUnit

def endAlgData (C : BraidedMonoidalCat) (X : DualizableObj C) : AlgData C where
  obj := C.tensorObj X.obj X.dual
  mul := C.comp (C.assoc X.obj X.dual (C.tensorObj X.obj X.dual))
    (C.comp (C.tensorHom (C.id X.obj) (C.assocInv X.dual X.obj X.dual))
      (C.comp (C.tensorHom (C.id X.obj) (C.tensorHom X.ev (C.id X.dual)))
        (C.tensorHom (C.id X.obj) (C.leftUnitor X.dual))))
  unit := X.coev

def algTensorData (C : BraidedMonoidalCat) (A B : AlgData C) : AlgData C where
  obj := C.tensorObj A.obj B.obj
  mul := C.comp (C.assoc A.obj B.obj (C.tensorObj A.obj B.obj))
    (C.comp (C.tensorHom (C.id A.obj) (C.assocInv B.obj A.obj B.obj))
      (C.comp (C.tensorHom (C.id A.obj) (C.tensorHom (C.braid B.obj A.obj) (C.id B.obj)))
        (C.comp (C.tensorHom (C.id A.obj) (C.assoc A.obj B.obj B.obj))
          (C.comp (C.assocInv A.obj A.obj (C.tensorObj B.obj B.obj))
            (C.tensorHom A.mul B.mul)))))
  unit := C.comp (C.leftUnitorInv C.tensorUnit) (C.tensorHom A.unit B.unit)

def mapAlgData {E C : BraidedMonoidalCat} (F : BraidedFunctor E C) (A : AlgData E) : AlgData C where
  obj := F.obj A.obj
  mul := C.comp (F.mu A.obj A.obj) (F.map A.mul)
  unit := C.comp F.eps (F.map A.unit)

def SplitsIn (C : BraidedMonoidalCat) (A : AlgData C) : Prop :=
  ∃ X : DualizableObj C, Nonempty (AlgIso C A (endAlgData C X))

def BrauerEquiv (C : BraidedMonoidalCat) (A B : AlgData C) : Prop :=
  ∃ X Y : DualizableObj C,
    Nonempty (AlgIso C (algTensorData C A (endAlgData C X)) (algTensorData C B (endAlgData C Y)))

structure AzumayaObj (C : BraidedMonoidalCat) where
  alg : AlgData C
  invAlg : AlgData C
  alg_isAlg : IsAlg C alg
  inv_isAlg : IsAlg C invAlg
  left_inv : BrauerEquiv C (algTensorData C invAlg alg) (unitAlgData C)
  right_inv : BrauerEquiv C (algTensorData C alg invAlg) (unitAlgData C)

def PicardCarrier (C : BraidedMonoidalCat) : Type :=
  Quot (fun (a b : AzumayaObj C) => BrauerEquiv C a.alg b.alg)

def IsPicardGroup (C : BraidedMonoidalCat) (G : GroupData (PicardCarrier C)) : Prop :=
  (∀ a : AzumayaObj C, BrauerEquiv C a.alg (unitAlgData C) → Quot.mk _ a = G.one) ∧
  (∀ a b c : AzumayaObj C, BrauerEquiv C c.alg (algTensorData C a.alg b.alg) →
    G.mul (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ c) ∧
  (∀ a b : AzumayaObj C, BrauerEquiv C b.alg a.invAlg →
    G.inv (Quot.mk _ a) = Quot.mk _ b)

def IsPicardInduction {E C : BraidedMonoidalCat} (F : BraidedFunctor E C)
    (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
    (Phi : GroupHom gE gC) : Prop :=
  ∀ (a : AzumayaObj E) (b : AzumayaObj C),
    BrauerEquiv C b.alg (mapAlgData F a.alg) →
    Phi.toFun (Quot.mk _ a) = Quot.mk _ b

/-! ## Part 4: Main Theorem -/

theorem main :
    -- (1) For every braided monoidal category C, the unit algebra, endomorphism algebras,
    -- and braided tensor products are valid algebras, and PicardCarrier C carries a unique
    -- Brauer-Picard group structure.
    (∀ C : BraidedMonoidalCat,
      IsAlg C (unitAlgData C) ∧
      (∀ X : DualizableObj C, IsAlg C (endAlgData C X)) ∧
      (∀ A B : AlgData C, IsAlg C A → IsAlg C B → IsAlg C (algTensorData C A B)) ∧
      (∃ G : GroupData (PicardCarrier C),
        IsPicardGroup C G ∧
        ∀ G' : GroupData (PicardCarrier C), IsPicardGroup C G' →
          (∀ x y, G'.mul x y = G.mul x y) ∧ G'.one = G.one ∧ (∀ x, G'.inv x = G.inv x))) ∧
    -- (2) For every BFC/E (h : BfcOver E C), base change induces a canonical Picard
    -- induction group homomorphism Phi : Pic(E) -> Pic(C) with Brauer-splitting kernel
    -- characterization, Davydov-Nikshych center-automorphism compatibility, and
    -- split injectivity under braided retractions.
    (∀ (E C : BraidedMonoidalCat) (h : BfcOver E C)
       (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C)),
      IsPicardGroup E gE → IsPicardGroup C gC →
      ∃ Phi : GroupHom gE gC,
        IsPicardInduction h.functor gE gC Phi ∧
        -- (2a) Kernel characterization via Brauer-triviality and splitting in C
        (∀ a : AzumayaObj E,
          (Phi.InKernel (Quot.mk _ a) ↔ BrauerEquiv C (mapAlgData h.functor a.alg) (unitAlgData C)) ∧
          (SplitsIn C (mapAlgData h.functor a.alg) → Phi.InKernel (Quot.mk _ a))) ∧
        -- (2b) Compatibility with Davydov-Nikshych relative Drinfeld center automorphisms
        (∀ (GE GC : Type) (gGE : GroupData GE) (gGC : GroupData GC)
           (alphaE : GroupIso gE gGE) (alphaC : GroupIso gC gGC),
          ∃ Psi : GroupHom gGE gGC,
            (∀ x : PicardCarrier E, Psi.toFun (alphaE.toHom.toFun x) = alphaC.toHom.toFun (Phi.toFun x)) ∧
            (∀ x : PicardCarrier E, Phi.InKernel x ↔ Psi.InKernel (alphaE.toHom.toFun x)) ∧
            (∀ Psi' : GroupHom gGE gGC,
              (∀ x : PicardCarrier E, Psi'.toFun (alphaE.toHom.toFun x) = alphaC.toHom.toFun (Phi.toFun x)) →
              ∀ y : GE, Psi'.toFun y = Psi.toFun y)) ∧
        -- (2c) Split injectivity under a braided retraction
        ((∃ (R : BraidedFunctor C E), Nonempty (BraidedRetraction h.functor R)) →
          Phi.HasLeftInverse ∧ Phi.Injective ∧ ∀ x : PicardCarrier E, Phi.InKernel x → x = gE.one)) ∧
    -- (3) Functoriality along towers E -> C1 -> C2 of braided embeddings
    (∀ (E C1 C2 : BraidedMonoidalCat)
       (F1 : BraidedFunctor E C1) (F2 : BraidedFunctor C1 C2)
       (gE : GroupData (PicardCarrier E)) (g1 : GroupData (PicardCarrier C1))
       (g2 : GroupData (PicardCarrier C2))
       (Phi1 : GroupHom gE g1) (Phi2 : GroupHom g1 g2) (Phi12 : GroupHom gE g2),
      IsPicardGroup E gE → IsPicardGroup C1 g1 → IsPicardGroup C2 g2 →
      IsPicardInduction F1 gE g1 Phi1 →
      IsPicardInduction F2 g1 g2 Phi2 →
      (∀ (a : AzumayaObj E) (c : AzumayaObj C2),
        BrauerEquiv C2 c.alg (mapAlgData F2 (mapAlgData F1 a.alg)) →
        Phi12.toFun (Quot.mk _ a) = Quot.mk _ c) →
      ∀ x : PicardCarrier E, Phi12.toFun x = Phi2.toFun (Phi1.toFun x)) ∧
    -- (4) Concrete non-degenerate realization 1: nontrivial kernel (Phi not injective)
    (∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
       (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
       (Phi : GroupHom gE gC) (a : AzumayaObj E),
      IsPicardGroup E gE ∧ IsPicardGroup C gC ∧ IsPicardInduction h.functor gE gC Phi ∧
      Quot.mk _ a ≠ gE.one ∧ SplitsIn C (mapAlgData h.functor a.alg) ∧
      Phi.InKernel (Quot.mk _ a) ∧ ¬ Phi.Injective) ∧
    -- (5) Concrete non-degenerate realization 2: split injective but not surjective
    (∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
       (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
       (Phi : GroupHom gE gC),
      IsPicardGroup E gE ∧ IsPicardGroup C gC ∧ IsPicardInduction h.functor gE gC Phi ∧
      Phi.HasLeftInverse ∧ Phi.Injective ∧ ¬ Phi.Surjective) ∧
    -- (6) Concrete non-degenerate realization 3: genuinely non-symmetric, nondegenerate BFC/E
    (∃ (E C : BraidedMonoidalCat) (h : BfcOver E C)
       (gE : GroupData (PicardCarrier E)) (gC : GroupData (PicardCarrier C))
       (Phi : GroupHom gE gC) (a : AzumayaObj E),
      IsNondegenerateOver h ∧ ¬ IsSymmetric C ∧
      IsPicardGroup E gE ∧ IsPicardGroup C gC ∧ IsPicardInduction h.functor gE gC Phi ∧
      Quot.mk _ a ≠ gE.one ∧ Phi.Injective) := by
  sorry

end OMA.S_mo_500541
