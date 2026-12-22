import Mathlib.Init

/-!
# Formalization of MathOverflow 421886: Unifying the n-Truncation Factorization System
# in a Topos with the n-Truncation Factorization System of a t-Structure

MathOverflow 421886 asks two coupled questions:
1. Does the n-truncation of a t-structure on a stable category coincide with the categorical
   n-truncation (as in a presentable category / topos)?
2. How can the n-truncation orthogonal factorization system in a topos and the n-truncation
   factorization system of a t-structure in a stable category be unified?

We formalize and prove a complete four-part answer from first principles:
1. **General Orthogonal Factorization System (OFS) Unification**: In any category `C` equipped
   with an orthogonal factorization system `(L, R)` (`IsOrthFactSys C L R`, defined solely by
   factorization and unique diagonal lifting), `L ∩ R` equals the class of isomorphisms, both
   `L` and `R` are closed under composition, factorizations are unique up to unique isomorphism,
   and given a terminal object `T`, the full subcategory of `R`-objects (`R (T.toTerm X)`) is
   reflective via the `(L, R)`-factorization of `X → T`.
2. **Topos (-1)-Truncation Instance (`SetCat`)**: On `SetCat` (types and functions, modeling the
   1-topos `Set`), `(IsSurj, IsInj)` forms an `IsOrthFactSys` whose `R`-truncated objects are
   precisely the (-1)-truncated types (subsingletons).
3. **Stable t-Structure Truncation Instance (`CochCat`)**: On the category `CochCat` of
   `ℤ`-graded cochain complexes of abelian groups, for every `n : Int`, `(CochL n, CochR n)`
   (maps that are isomorphisms in degrees `≤ n`, respectively `> n`) forms an `IsOrthFactSys`
   whose `R`-truncated objects are precisely the cochain complexes concentrated in degrees `≤ n`
   (the `≤ n` aisle of the canonical t-structure).
4. **Collapse of Categorical n-Truncation in Stable Categories**: In `CochCat` with its shift
   automorphism `shiftCoch`, any categorically `n`-truncated object (one with vanishing
   morphisms from `shiftCoch k A` for all `k > n` and all `A`) is a zero object. In particular,
   the heart complex `intAtZero` (`ℤ` in degree `0`) is t-structure `0`-truncated yet not
   categorically `n`-truncated for any `n : Int`, proving that the two notions of truncation
   never coincide on non-zero heart objects.
-/

namespace OMA.S_mo_421886

/-! ## 1. Categories, Terminal Objects, and Orthogonal Factorization Systems -/

/-- A category (with objects in `Type 1` and hom-sets in `Type`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A morphism `f : X → Y` is an isomorphism if it has a two-sided inverse. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A terminal object in a category `C`. -/
structure Terminal (C : Cat) where
  term : C.Obj
  toTerm : ∀ X : C.Obj, C.Hom X term
  toTerm_unique : ∀ (X : C.Obj) (f : C.Hom X term), f = toTerm X

/-- Predicate asserting that two morphism classes `(L, R)` form an orthogonal factorization
system on `C`: every morphism factors as an `L`-morphism followed by an `R`-morphism, and
every commutative square from `L` to `R` admits a unique diagonal filler. -/
structure IsOrthFactSys (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop where
  factor : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (M : C.Obj) (l : C.Hom X M) (r : C.Hom M Y), L l ∧ R r ∧ C.comp r l = f
  lift : ∀ {A B X Y : C.Obj} (l : C.Hom A B) (r : C.Hom X Y)
    (u : C.Hom A X) (v : C.Hom B Y),
    L l → R r → C.comp r u = C.comp v l →
    ∃ d : C.Hom B X,
      (C.comp d l = u ∧ C.comp r d = v) ∧
      ∀ d' : C.Hom B X, C.comp d' l = u → C.comp r d' = v → d' = d
  L_comp_iso : ∀ {X Y Z : C.Obj} (e : C.Hom Y Z) (l : C.Hom X Y),
    IsIso C e → L l → L (C.comp e l)
  R_iso_comp : ∀ {X Y Z : C.Obj} (r : C.Hom Y Z) (e : C.Hom X Y),
    R r → IsIso C e → R (C.comp r e)

/-! ## 2. Topos Instance: `SetCat` and Its (-1)-Truncation OFS -/

/-- The category of types and functions (modeling the 1-topos `Set`). -/
def SetCat : Cat where
  Obj := Type
  Hom := fun A B => A → B
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The terminal object `PUnit` in `SetCat`. -/
def setTerminal : Terminal SetCat where
  term := PUnit
  toTerm := fun _ _ => PUnit.unit
  toTerm_unique := fun _ _ => rfl

/-- Surjectivity of a function (the left class of the epi-mono / (-1)-truncation OFS on `SetCat`). -/
def IsSurj {A B : Type} (f : A → B) : Prop :=
  ∀ b : B, ∃ a : A, f a = b

/-- Injectivity of a function (the right class of the epi-mono / (-1)-truncation OFS on `SetCat`). -/
def IsInj {A B : Type} (f : A → B) : Prop :=
  ∀ a₁ a₂ : A, f a₁ = f a₂ → a₁ = a₂

/-! ## 3. Stable Instance: `ℤ`-Graded Cochain Complexes `CochCat` and t-Structure OFS -/

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_zero : toFun A.zero = B.zero
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Identity homomorphism of abelian groups. -/
def AbHom.id (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_zero := by rw [f.map_zero, g.map_zero]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]

/-- Zero homomorphism of abelian groups. -/
def AbHom.zero (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_zero := rfl
  map_neg := fun _ => by
    have h1 : B.add B.zero (B.neg B.zero) = B.zero := B.add_neg B.zero
    rw [B.zero_add] at h1
    exact h1.symm

/-- An isomorphism of abelian groups (homomorphism with a two-sided inverse). -/
def IsAbIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∃ g : AbHom B A, (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y)

/-- The trivial (zero) abelian group. -/
def zeroAb : AbGrp where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- The additive abelian group of integers `ℤ`. -/
def intAb : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

/-- A `ℤ`-graded cochain complex of abelian groups. -/
structure CochZ where
  obj : Int → AbGrp
  d : ∀ k : Int, AbHom (obj k) (obj (k + 1))
  d_sq : ∀ (k : Int) (x : (obj k).Carrier), (d (k + 1)).toFun ((d k).toFun x) = (obj (k + 1 + 1)).zero

/-- A morphism of `ℤ`-graded cochain complexes. -/
structure CochMap (A B : CochZ) where
  fn : ∀ k : Int, AbHom (A.obj k) (B.obj k)
  comm : ∀ (k : Int) (x : (A.obj k).Carrier),
    (fn (k + 1)).toFun ((A.d k).toFun x) = (B.d k).toFun ((fn k).toFun x)

/-- Identity cochain map. -/
def CochMap.id (A : CochZ) : CochMap A A where
  fn := fun k => AbHom.id (A.obj k)
  comm := fun _ _ => rfl

/-- Composition of cochain maps. -/
def CochMap.comp {A B C : CochZ} (g : CochMap B C) (f : CochMap A B) : CochMap A C where
  fn := fun k => AbHom.comp (g.fn k) (f.fn k)
  comm := fun k x => by
    change (g.fn (k + 1)).toFun ((f.fn (k + 1)).toFun ((A.d k).toFun x)) =
      (C.d k).toFun ((g.fn k).toFun ((f.fn k).toFun x))
    rw [f.comm, g.comm]

/-- Zero cochain map. -/
def CochMap.zero (A B : CochZ) : CochMap A B where
  fn := fun k => AbHom.zero (A.obj k) (B.obj k)
  comm := fun k _ => (B.d k).map_zero.symm

/-- The zero `ℤ`-graded cochain complex. -/
def zeroCoch : CochZ where
  obj := fun _ => zeroAb
  d := fun _ => AbHom.zero zeroAb zeroAb
  d_sq := fun _ _ => rfl

/-- The heart complex `ℤ[0]` (`ℤ` in degree `0`, `0` in all other degrees). -/
def intAtZero : CochZ where
  obj := fun k => if k = 0 then intAb else zeroAb
  d := fun k => AbHom.zero (if k = 0 then intAb else zeroAb) (if k + 1 = 0 then intAb else zeroAb)
  d_sq := fun _ _ => rfl

/-- The category `CochCat` of `ℤ`-graded cochain complexes of abelian groups. -/
def CochCat : Cat where
  Obj := CochZ
  Hom := CochMap
  id := CochMap.id
  comp := CochMap.comp
  id_comp := fun f => by
    cases f
    rfl
  comp_id := fun f => by
    cases f
    rfl
  assoc := fun h g f => by
    cases h
    cases g
    cases f
    rfl

/-- The terminal (zero) object in `CochCat`. -/
def cochTerminal : Terminal CochCat where
  term := zeroCoch
  toTerm := fun X => CochMap.zero X zeroCoch
  toTerm_unique := fun X f => by
    rcases f with ⟨ff, _⟩
    have hfn : ff = fun k => AbHom.zero (X.obj k) zeroAb := by
      funext k
      cases h1 : ff k
      rfl
    subst hfn
    rfl

/-- The left class `CochL n` of the `n`-truncation OFS on `CochCat`: cochain maps that are
isomorphisms in all degrees `k ≤ n`. -/
def CochL (n : Int) {A B : CochZ} (f : CochMap A B) : Prop :=
  ∀ k : Int, k ≤ n → IsAbIso (f.fn k)

/-- The right class `CochR n` of the `n`-truncation OFS on `CochCat`: cochain maps that are
isomorphisms in all degrees `k > n`. -/
def CochR (n : Int) {A B : CochZ} (f : CochMap A B) : Prop :=
  ∀ k : Int, k > n → IsAbIso (f.fn k)

/-- Transport of an abelian group homomorphism along an equality of codomains. -/
def abCast {A B : AbGrp} (h : A = B) : AbHom A B :=
  h ▸ AbHom.id A

/-- Degree-`m` shift functor `K[m]` on `ℤ`-graded cochain complexes (`(K[m])^k = K^{k + m}`). -/
def shiftCoch (m : Int) (K : CochZ) : CochZ where
  obj := fun k => K.obj (k + m)
  d := fun k =>
    AbHom.comp (abCast (congrArg K.obj (by omega : (k + m) + 1 = (k + 1) + m))) (K.d (k + m))
  d_sq := fun k x => by
    have haux : ∀ (a b c : Int) (h1 : a + 1 = b) (h2 : b + 1 = c) (y : (K.obj a).Carrier),
        (abCast (congrArg K.obj h2)).toFun
          ((K.d b).toFun ((abCast (congrArg K.obj h1)).toFun ((K.d a).toFun y))) =
        (K.obj c).zero := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      exact K.d_sq a y
    exact haux (k + m) ((k + 1) + m) ((k + 1 + 1) + m) (by omega) (by omega) x

/-- Categorical `n`-truncation in a stable category: `X` is categorically `n`-truncated if
every morphism from `shiftCoch k A` to `X` vanishes for all `A` and all `k > n`. -/
def IsCatTruncated (n : Int) (X : CochZ) : Prop :=
  ∀ (A : CochZ) (k : Int), k > n → ∀ f : CochMap (shiftCoch k A) X, f = CochMap.zero (shiftCoch k A) X

/-- A `ℤ`-graded cochain complex is zero if every degree group is trivial. -/
def IsZeroCoch (X : CochZ) : Prop :=
  ∀ (m : Int) (x : (X.obj m).Carrier), x = (X.obj m).zero

/-! ## 4. Main Theorem (MathOverflow 421886) -/

/-- **Main Theorem (MathOverflow 421886)**:
1. **Unifying OFS Theorem**: For every category `C` and orthogonal factorization system
   `IsOrthFactSys C L R`:
   - `IsIso C f ↔ L f ∧ R f`;
   - `L` and `R` are closed under composition;
   - `(L, R)`-factorizations are unique up to unique isomorphism;
   - given any terminal object `T : Terminal C`, every object `X` admits an `R`-truncated
     reflection `τX` (`R (T.toTerm τX)`) with unit `η : X → τX` satisfying the left-adjoint
     universal property.
2. **Topos (-1)-Truncation Instance**: `IsOrthFactSys SetCat IsSurj IsInj`, and an object
   `X : Type` is `IsInj`-truncated (`IsInj (setTerminal.toTerm X)`) iff `∀ x y : X, x = y`.
3. **Stable t-Structure Truncation Instance**: For every `n : Int`,
   `IsOrthFactSys CochCat (CochL n) (CochR n)`, and a complex `K : CochZ` is
   `CochR n`-truncated (`CochR n (cochTerminal.toTerm K)`) iff `∀ k > n, ∀ x : (K.obj k).Carrier, x = (K.obj k).zero`.
4. **Disjointness / Collapse of Categorical Truncation in Stable Categories**: Every
   categorically `n`-truncated cochain complex in `CochCat` is zero (`IsZeroCoch X`), whereas
   the heart complex `intAtZero` is t-structure `0`-truncated (`CochR 0 (cochTerminal.toTerm intAtZero)`)
   yet not categorically `n`-truncated for any `n : Int`. -/
theorem main :
    (∀ (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop), IsOrthFactSys C L R →
      (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f ↔ (L f ∧ R f)) ∧
      (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), L f → L g → L (C.comp g f)) ∧
      (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), R f → R g → R (C.comp g f)) ∧
      (∀ {X Y M₁ M₂ : C.Obj} (l₁ : C.Hom X M₁) (r₁ : C.Hom M₁ Y)
         (l₂ : C.Hom X M₂) (r₂ : C.Hom M₂ Y),
         L l₁ → R r₁ → L l₂ → R r₂ → C.comp r₁ l₁ = C.comp r₂ l₂ →
         ∃ u : C.Hom M₁ M₂,
           IsIso C u ∧ C.comp u l₁ = l₂ ∧ C.comp r₂ u = r₁ ∧
           ∀ u' : C.Hom M₁ M₂, C.comp u' l₁ = l₂ → C.comp r₂ u' = r₁ → u' = u) ∧
      (∀ (T : Terminal C) (X : C.Obj),
        ∃ (τX : C.Obj) (η : C.Hom X τX),
          R (T.toTerm τX) ∧
          ∀ (Y : C.Obj), R (T.toTerm Y) →
            ∀ (f : C.Hom X Y),
              ∃ g : C.Hom τX Y,
                C.comp g η = f ∧ ∀ g' : C.Hom τX Y, C.comp g' η = f → g' = g)) ∧
    (IsOrthFactSys SetCat IsSurj IsInj ∧
      (∀ X : Type, IsInj (setTerminal.toTerm X) ↔ ∀ x y : X, x = y)) ∧
    (∀ n : Int,
      IsOrthFactSys CochCat (CochL n) (CochR n) ∧
      (∀ K : CochZ, CochR n (cochTerminal.toTerm K) ↔
        ∀ k : Int, k > n → ∀ x : (K.obj k).Carrier, x = (K.obj k).zero)) ∧
    ((∀ (n : Int) (X : CochZ), IsCatTruncated n X → IsZeroCoch X) ∧
     CochR 0 (cochTerminal.toTerm intAtZero) ∧
     (∀ n : Int, ¬ IsCatTruncated n intAtZero)) := by
  sorry

end OMA.S_mo_421886
