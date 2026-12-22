import Mathlib.Init

/-!
# MathOverflow 429229: Does the category of stable categories form a subtractive Waldhausen category?

Reference: https://mathoverflow.net/questions/429229
J. Campbell, *The K-theory spectrum of varieties*, arXiv:1505.03136.

We formalize from first principles:
1. Small stable (pointed, shift-autoequivalence, exact-sequence) categories `StableCat`, exact
   functors `ExactFunctor`, natural isomorphisms `NatIso`, equivalences `IsEquiv`, fully faithful
   functors `IsFullyFaithful`, adjunctions `Adjunction`, and categorical cofibers `IsCofiberOf`.
2. The proposed subtractive Waldhausen structure on `StableCat`:
   - cofibrations `IsCofibration` (fully faithful left adjoints),
   - fibrations `IsFibration` (fully faithful right adjoints),
   - weak equivalences `IsEquiv`,
   - subtraction sequences `IsSubtractionSeq` (semiorthogonal decompositions `A --i--> B <--j-- C`
     whose counit-unit sequence `i(iR(b)) -> b -> j(jL(b))` is exact and `Hom(i(a), j(c)) = 0`).
3. Positive structural properties:
   - `IsCofibration`, `IsFibration`, and `IsEquiv` contain all equivalences and are closed under
     composition;
   - `ZeroCat` is a zero object and direct sums `ProdCat A B` yield subtraction sequences
     `A -> A ⊕ B <- B`;
   - every subtraction sequence `A --i--> B <--j-- C` realizes `jL` as the categorical cofiber of
     `i` and `iR` as the categorical cofiber of `j`.
4. General 2-categorical pullbacks `IsoPullback F G` in `StableCat` and the arrow category
   `ArrowCat D` (`Fun(Δ¹, D)`), with canonical functors:
   - `arrowI2 D : D → ArrowCat D`, `V ↦ (0 → V)` (cofibration),
   - `arrowJ1 D : D → ArrowCat D`, `V ↦ (V → 0)` (fibration),
   - `arrowDiag D : D → ArrowCat D`, `V ↦ (V --id--> V)` (cofibration).
5. Decisive negative answer to MathOverflow 429229:
   - `arrowI2 D` and `arrowJ1 D` form a subtraction sequence in `ArrowCat D`;
   - pulling back both `arrowI2 D` and `arrowJ1 D` along the cofibration `arrowDiag D` yields
     categories equivalent to `ZeroCat`;
   - for ANY `D : StableCat` with a nonzero object (witnessed concretely by `GradedF2Vec`, the
     category of `ℤ`-graded finite-dimensional `𝔽₂`-vector spaces), base change of the subtraction
     sequence along the cofibration `arrowDiag D` is NOT a subtraction sequence, and complement
     functoriality fails (no exact functor `g : D → D` satisfies `arrowJ1 D ∘ g ≅ arrowDiag D`).
   Hence `(StableCat, IsCofibration, IsFibration, IsEquiv, IsSubtractionSeq)` does NOT form a
   subtractive Waldhausen category.
-/

namespace OMA.S_mo_429229

/-! ## Section 1: Small Stable Categories, Exact Functors, and Adjoints -/

/-- A small pointed category equipped with a shift autoequivalence (`shift`, `unshift` with
natural isomorphisms `su : shift ∘ unshift ≅ Id`, `us : unshift ∘ shift ≅ Id`) and a class of
exact sequences `A --f--> B --g--> C`. -/
structure StableCat where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ X : Ob, Hom X X
  comp : ∀ {X Y Z : Ob}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Ob} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Ob} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Ob} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  zero : Ob
  toZero : ∀ X : Ob, Hom X zero
  fromZero : ∀ X : Ob, Hom zero X
  toZero_unique : ∀ {X : Ob} (f : Hom X zero), f = toZero X
  fromZero_unique : ∀ {X : Ob} (f : Hom zero X), f = fromZero X
  shift : Ob → Ob
  unshift : Ob → Ob
  shiftMap : ∀ {X Y : Ob}, Hom X Y → Hom (shift X) (shift Y)
  unshiftMap : ∀ {X Y : Ob}, Hom X Y → Hom (unshift X) (unshift Y)
  shiftMap_id : ∀ X : Ob, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z : Ob} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  unshiftMap_id : ∀ X : Ob, unshiftMap (id X) = id (unshift X)
  unshiftMap_comp : ∀ {X Y Z : Ob} (g : Hom Y Z) (f : Hom X Y),
    unshiftMap (comp g f) = comp (unshiftMap g) (unshiftMap f)
  suHom : ∀ X : Ob, Hom (shift (unshift X)) X
  suInv : ∀ X : Ob, Hom X (shift (unshift X))
  su_inv_hom : ∀ X : Ob, comp (suInv X) (suHom X) = id (shift (unshift X))
  su_hom_inv : ∀ X : Ob, comp (suHom X) (suInv X) = id X
  su_nat : ∀ {X Y : Ob} (f : Hom X Y),
    comp (suHom Y) (shiftMap (unshiftMap f)) = comp f (suHom X)
  usHom : ∀ X : Ob, Hom (unshift (shift X)) X
  usInv : ∀ X : Ob, Hom X (unshift (shift X))
  us_inv_hom : ∀ X : Ob, comp (usInv X) (usHom X) = id (unshift (shift X))
  us_hom_inv : ∀ X : Ob, comp (usHom X) (usInv X) = id X
  us_nat : ∀ {X Y : Ob} (f : Hom X Y),
    comp (usHom Y) (unshiftMap (shiftMap f)) = comp f (usHom X)
  ExactSeq : ∀ {A B C : Ob}, Hom A B → Hom B C → Prop
  exact_comp_zero : ∀ {A B C : Ob} {f : Hom A B} {g : Hom B C},
    ExactSeq f g → comp g f = comp (fromZero C) (toZero A)
  exact_zero_id : ∀ X : Ob, ExactSeq (fromZero X) (id X)
  exact_id_zero : ∀ X : Ob, ExactSeq (id X) (toZero X)
  exact_iso : ∀ {A B C A' B' C' : Ob}
    {f : Hom A B} {g : Hom B C} {f' : Hom A' B'} {g' : Hom B' C'}
    (α : Hom A A') (αi : Hom A' A) (β : Hom B B') (βi : Hom B' B) (γ : Hom C C') (γi : Hom C' C),
    comp αi α = id A → comp α αi = id A' →
    comp βi β = id B → comp β βi = id B' →
    comp γi γ = id C → comp γ γi = id C' →
    comp β f = comp f' α → comp γ g = comp g' β →
    ExactSeq f g → ExactSeq f' g'
  exact_shift : ∀ {A B C : Ob} {f : Hom A B} {g : Hom B C},
    ExactSeq f g → ExactSeq (shiftMap f) (shiftMap g)
  exact_unshift : ∀ {A B C : Ob} {f : Hom A B} {g : Hom B C},
    ExactSeq f g → ExactSeq (unshiftMap f) (unshiftMap g)
  exact_zero_zero : ∀ {X : Ob},
    ExactSeq (fromZero X) (toZero X) →
    comp (fromZero X) (toZero X) = id X
  exact_zero_left : ∀ {X Y : Ob} {u : Hom X Y},
    ExactSeq (fromZero X) u → ∃ v : Hom Y X, comp v u = id X ∧ comp u v = id Y
  exact_zero_right : ∀ {X Y : Ob} {u : Hom X Y},
    ExactSeq u (toZero Y) → ∃ v : Hom Y X, comp v u = id X ∧ comp u v = id Y

/-- The zero morphism between two objects of a `StableCat`. -/
def StableCat.zeroMor (C : StableCat) (X Y : C.Ob) : C.Hom X Y :=
  C.comp (C.fromZero Y) (C.toZero X)

/-- An isomorphism in a `StableCat`. -/
structure CatIso (C : StableCat) (X Y : C.Ob) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A `StableCat` has a nonzero object if some object has `id X ≠ zeroMor X X`. -/
def HasNonzeroObj (C : StableCat) : Prop :=
  ∃ X : C.Ob, C.id X ≠ C.zeroMor X X

/-- An exact functor between `StableCat`s, preserving zero object, shift/unshift (naturally and
coherently with `su`/`us`), and exact sequences. -/
structure ExactFunctor (C D : StableCat) where
  obj : C.Ob → D.Ob
  map : ∀ {X Y : C.Ob}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Ob, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Ob} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  presZero : CatIso D (obj C.zero) D.zero
  presShift : ∀ X : C.Ob, CatIso D (obj (C.shift X)) (D.shift (obj X))
  presShift_nat : ∀ {X Y : C.Ob} (f : C.Hom X Y),
    D.comp (presShift Y).hom (map (C.shiftMap f)) =
    D.comp (D.shiftMap (map f)) (presShift X).hom
  presUnshift : ∀ X : C.Ob, CatIso D (obj (C.unshift X)) (D.unshift (obj X))
  presUnshift_nat : ∀ {X Y : C.Ob} (f : C.Hom X Y),
    D.comp (presUnshift Y).hom (map (C.unshiftMap f)) =
    D.comp (D.unshiftMap (map f)) (presUnshift X).hom
  presSU : ∀ X : C.Ob,
    D.comp (D.suHom (obj X))
      (D.comp (D.shiftMap (presUnshift X).hom) (presShift (C.unshift X)).hom) =
    map (C.suHom X)
  presUS : ∀ X : C.Ob,
    D.comp (D.usHom (obj X))
      (D.comp (D.unshiftMap (presShift X).hom) (presUnshift (C.shift X)).hom) =
    map (C.usHom X)
  map_exact : ∀ {A B C' : C.Ob} {f : C.Hom A B} {g : C.Hom B C'},
    C.ExactSeq f g → D.ExactSeq (map f) (map g)

/-- Identity exact functor. -/
def ExactFunctor.id (C : StableCat) : ExactFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨C.id C.zero, C.id C.zero, C.id_comp _, C.id_comp _⟩
  presShift := fun X => ⟨C.id (C.shift X), C.id (C.shift X), C.id_comp _, C.id_comp _⟩
  presShift_nat := fun f => by rw [C.id_comp, C.comp_id]
  presUnshift := fun X => ⟨C.id (C.unshift X), C.id (C.unshift X), C.id_comp _, C.id_comp _⟩
  presUnshift_nat := fun f => by rw [C.id_comp, C.comp_id]
  presSU := fun X => by rw [C.shiftMap_id, C.id_comp, C.comp_id]
  presUS := fun X => by rw [C.unshiftMap_id, C.id_comp, C.comp_id]
  map_exact := fun h => h

/-- Composition of exact functors. -/
def ExactFunctor.comp {A B C : StableCat} (G : ExactFunctor B C) (F : ExactFunctor A B) :
    ExactFunctor A C where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]
  presZero :=
    { hom := C.comp G.presZero.hom (G.map F.presZero.hom)
      inv := C.comp (G.map F.presZero.inv) G.presZero.inv
      inv_hom := by
        rw [C.comp_assoc, ← C.comp_assoc (G.map F.presZero.inv) G.presZero.inv G.presZero.hom,
            G.presZero.inv_hom, C.comp_id, ← G.map_comp, F.presZero.inv_hom, G.map_id]
      hom_inv := by
        rw [C.comp_assoc, ← C.comp_assoc G.presZero.hom (G.map F.presZero.hom) (G.map F.presZero.inv),
            ← G.map_comp, F.presZero.hom_inv, G.map_id, C.comp_id, G.presZero.hom_inv] }
  presShift := fun X =>
    { hom := C.comp (G.presShift (F.obj X)).hom (G.map (F.presShift X).hom)
      inv := C.comp (G.map (F.presShift X).inv) (G.presShift (F.obj X)).inv
      inv_hom := by
        rw [C.comp_assoc,
            ← C.comp_assoc (G.map (F.presShift X).inv) (G.presShift (F.obj X)).inv (G.presShift (F.obj X)).hom,
            (G.presShift (F.obj X)).inv_hom, C.comp_id,
            ← G.map_comp, (F.presShift X).inv_hom, G.map_id]
      hom_inv := by
        rw [C.comp_assoc,
            ← C.comp_assoc (G.presShift (F.obj X)).hom (G.map (F.presShift X).hom) (G.map (F.presShift X).inv),
            ← G.map_comp, (F.presShift X).hom_inv, G.map_id, C.comp_id, (G.presShift (F.obj X)).hom_inv] }
  presShift_nat := fun f => by
    dsimp only
    rw [← C.comp_assoc, ← G.map_comp, F.presShift_nat, G.map_comp, C.comp_assoc,
        G.presShift_nat, ← C.comp_assoc]
  presUnshift := fun X =>
    { hom := C.comp (G.presUnshift (F.obj X)).hom (G.map (F.presUnshift X).hom)
      inv := C.comp (G.map (F.presUnshift X).inv) (G.presUnshift (F.obj X)).inv
      inv_hom := by
        rw [C.comp_assoc,
            ← C.comp_assoc (G.map (F.presUnshift X).inv) (G.presUnshift (F.obj X)).inv (G.presUnshift (F.obj X)).hom,
            (G.presUnshift (F.obj X)).inv_hom, C.comp_id,
            ← G.map_comp, (F.presUnshift X).inv_hom, G.map_id]
      hom_inv := by
        rw [C.comp_assoc,
            ← C.comp_assoc (G.presUnshift (F.obj X)).hom (G.map (F.presUnshift X).hom) (G.map (F.presUnshift X).inv),
            ← G.map_comp, (F.presUnshift X).hom_inv, G.map_id, C.comp_id, (G.presUnshift (F.obj X)).hom_inv] }
  presUnshift_nat := fun f => by
    dsimp only
    rw [← C.comp_assoc, ← G.map_comp, F.presUnshift_nat, G.map_comp, C.comp_assoc,
        G.presUnshift_nat, ← C.comp_assoc]
  presSU := fun X => by
    dsimp only
    rw [C.shiftMap_comp, ← C.comp_assoc (C.shiftMap (G.presUnshift (F.obj X)).hom),
        C.comp_assoc (C.shiftMap (G.map (F.presUnshift X).hom)),
        ← G.presShift_nat (F.presUnshift X).hom,
        ← C.comp_assoc (G.presShift (B.unshift (F.obj X))).hom, ← G.map_comp,
        C.comp_assoc (C.shiftMap (G.presUnshift (F.obj X)).hom),
        C.comp_assoc (C.suHom _), G.presSU (F.obj X),
        ← G.map_comp, F.presSU X]
  presUS := fun X => by
    dsimp only
    rw [C.unshiftMap_comp, ← C.comp_assoc (C.unshiftMap (G.presShift (F.obj X)).hom),
        C.comp_assoc (C.unshiftMap (G.map (F.presShift X).hom)),
        ← G.presUnshift_nat (F.presShift X).hom,
        ← C.comp_assoc (G.presUnshift (B.shift (F.obj X))).hom, ← G.map_comp,
        C.comp_assoc (C.unshiftMap (G.presShift (F.obj X)).hom),
        C.comp_assoc (C.usHom _), G.presUS (F.obj X),
        ← G.map_comp, F.presUS X]
  map_exact := fun h => G.map_exact (F.map_exact h)

/-- Natural isomorphism between two exact functors. -/
structure NatIso {C D : StableCat} (F G : ExactFunctor C D) where
  app : ∀ X : C.Ob, CatIso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Ob} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- Existence of a natural isomorphism `F ≅ G`. -/
def FunctorEquiv {C D : StableCat} (F G : ExactFunctor C D) : Prop :=
  Nonempty (NatIso F G)

/-- An exact functor is an equivalence of `StableCat`s. -/
def IsEquiv {C D : StableCat} (F : ExactFunctor C D) : Prop :=
  ∃ G : ExactFunctor D C,
    FunctorEquiv (ExactFunctor.comp G F) (ExactFunctor.id C) ∧
    FunctorEquiv (ExactFunctor.comp F G) (ExactFunctor.id D)

/-- An exact functor is fully faithful if its action on every Hom-set is bijective. -/
def IsFullyFaithful {C D : StableCat} (F : ExactFunctor C D) : Prop :=
  ∀ X Y : C.Ob,
    (∀ f₁ f₂ : C.Hom X Y, F.map f₁ = F.map f₂ → f₁ = f₂) ∧
    (∀ g : D.Hom (F.obj X) (F.obj Y), ∃ f : C.Hom X Y, F.map f = g)

/-- An adjunction `L ⊣ R` between exact functors. -/
structure Adjunction {C D : StableCat} (L : ExactFunctor C D) (R : ExactFunctor D C) where
  unit : ∀ X : C.Ob, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y : D.Ob, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X X' : C.Ob} (f : C.Hom X X'),
    C.comp (R.map (L.map f)) (unit X) = C.comp (unit X') f
  counit_nat : ∀ {Y Y' : D.Ob} (g : D.Hom Y Y'),
    D.comp g (counit Y) = D.comp (counit Y') (L.map (R.map g))
  triangle_left : ∀ X : C.Ob,
    D.comp (counit (L.obj X)) (L.map (unit X)) = D.id (L.obj X)
  triangle_right : ∀ Y : D.Ob,
    C.comp (R.map (counit Y)) (unit (R.obj Y)) = C.id (R.obj Y)

/-- An exact functor is a left adjoint. -/
def IsLeftAdjoint {C D : StableCat} (L : ExactFunctor C D) : Prop :=
  ∃ R : ExactFunctor D C, Nonempty (Adjunction L R)

/-- An exact functor is a right adjoint. -/
def IsRightAdjoint {C D : StableCat} (R : ExactFunctor D C) : Prop :=
  ∃ L : ExactFunctor C D, Nonempty (Adjunction L R)

/-! ## Section 2: Proposed Subtractive Waldhausen Data on `StableCat` -/

/-- Cofibrations: fully faithful left adjoint exact functors. -/
def IsCofibration {A B : StableCat} (i : ExactFunctor A B) : Prop :=
  IsFullyFaithful i ∧ IsLeftAdjoint i

/-- Fibrations: fully faithful right adjoint exact functors. -/
def IsFibration {C B : StableCat} (j : ExactFunctor C B) : Prop :=
  IsFullyFaithful j ∧ IsRightAdjoint j

/-- Canonical isomorphism `0 ≅ shift 0` in any `StableCat`. -/
private def shiftZeroIso (D : StableCat) : CatIso D D.zero (D.shift D.zero) where
  hom := D.fromZero (D.shift D.zero)
  inv := D.toZero (D.shift D.zero)
  inv_hom := by rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.id D.zero)]
  hom_inv := by
    have huniq : ∀ f g : D.Hom (D.shift D.zero) (D.shift D.zero), f = g := fun f g => by
      have hf : D.comp (D.usHom D.zero) (D.unshiftMap f) = D.comp (D.usHom D.zero) (D.unshiftMap g) := by
        rw [D.toZero_unique (D.comp _ (D.unshiftMap f)), D.toZero_unique (D.comp _ (D.unshiftMap g))]
      have huf : D.unshiftMap f = D.unshiftMap g := by
        have h1 := congrArg (D.comp (D.usInv D.zero)) hf
        rw [D.comp_assoc, D.comp_assoc, D.us_inv_hom, D.id_comp, D.id_comp] at h1
        exact h1
      have hsf := congrArg (fun t => D.comp (D.suHom (D.shift D.zero)) (D.comp (D.shiftMap t) (D.suInv (D.shift D.zero)))) huf
      rw [D.comp_assoc, D.comp_assoc, D.su_nat f, D.su_nat g, ← D.comp_assoc, ← D.comp_assoc,
          D.su_hom_inv, D.comp_id, D.comp_id] at hsf
      exact hsf
    exact huniq _ _

/-- Canonical isomorphism `0 ≅ unshift 0` in any `StableCat`. -/
private def unshiftZeroIso (D : StableCat) : CatIso D D.zero (D.unshift D.zero) where
  hom := D.fromZero (D.unshift D.zero)
  inv := D.toZero (D.unshift D.zero)
  inv_hom := by rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.id D.zero)]
  hom_inv := by
    have huniq : ∀ f g : D.Hom (D.unshift D.zero) (D.unshift D.zero), f = g := fun f g => by
      have hf : D.comp (D.suHom D.zero) (D.shiftMap f) = D.comp (D.suHom D.zero) (D.shiftMap g) := by
        rw [D.toZero_unique (D.comp _ (D.shiftMap f)), D.toZero_unique (D.comp _ (D.shiftMap g))]
      have hsf : D.shiftMap f = D.shiftMap g := by
        have h1 := congrArg (D.comp (D.suInv D.zero)) hf
        rw [D.comp_assoc, D.comp_assoc, D.su_inv_hom, D.id_comp, D.id_comp] at h1
        exact h1
      have huf := congrArg (fun t => D.comp (D.usHom (D.unshift D.zero)) (D.comp (D.unshiftMap t) (D.usInv (D.unshift D.zero)))) hsf
      rw [D.comp_assoc, D.comp_assoc, D.us_nat f, D.us_nat g, ← D.comp_assoc, ← D.comp_assoc,
          D.us_hom_inv, D.comp_id, D.comp_id] at huf
      exact huf
    exact huniq _ _

/-- Zero exact functor between any two `StableCat`s. -/
def zeroFunctor (C D : StableCat) : ExactFunctor C D where
  obj := fun _ => D.zero
  map := fun _ => D.id D.zero
  map_id := fun _ => rfl
  map_comp := fun _ _ => (D.id_comp (D.id D.zero)).symm
  presZero := ⟨D.id D.zero, D.id D.zero, D.id_comp _, D.id_comp _⟩
  presShift := fun _ => shiftZeroIso D
  presShift_nat := fun _ => by
    dsimp only [shiftZeroIso]
    rw [D.comp_id, D.fromZero_unique (D.comp _ _)]
  presUnshift := fun _ => unshiftZeroIso D
  presUnshift_nat := fun _ => by
    dsimp only [unshiftZeroIso]
    rw [D.comp_id, D.fromZero_unique (D.comp _ _)]
  presSU := fun _ => by
    dsimp only [shiftZeroIso, unshiftZeroIso]
    rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)]
  presUS := fun _ => by
    dsimp only [shiftZeroIso, unshiftZeroIso]
    rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)]
  map_exact := fun _ => by
    have h := D.exact_zero_id D.zero
    rwa [← D.fromZero_unique (D.id D.zero)] at h

/-- Categorical cofiber of `i : A → B` in `StableCat`: an exact functor `p : B → C` such that
`p ∘ i ≅ 0`, and every exact functor `F : B → E` with `F ∘ i ≅ 0` factors through `p` uniquely up
to natural isomorphism. -/
def IsCofiberOf {A B C : StableCat} (i : ExactFunctor A B) (p : ExactFunctor B C) : Prop :=
  FunctorEquiv (ExactFunctor.comp p i) (zeroFunctor A C) ∧
  ∀ (E : StableCat) (F : ExactFunctor B E),
    FunctorEquiv (ExactFunctor.comp F i) (zeroFunctor A E) →
    (∃ G : ExactFunctor C E, FunctorEquiv (ExactFunctor.comp G p) F) ∧
    (∀ G₁ G₂ : ExactFunctor C E,
      FunctorEquiv (ExactFunctor.comp G₁ p) F →
      FunctorEquiv (ExactFunctor.comp G₂ p) F →
      FunctorEquiv G₁ G₂)

/-- Subtraction sequence `A --i--> B <--j-- C` in `StableCat` (semiorthogonal decomposition). -/
def IsSubtractionSeq {A B C : StableCat} (i : ExactFunctor A B) (j : ExactFunctor C B) : Prop :=
  IsFullyFaithful i ∧
  IsFullyFaithful j ∧
  ∃ (iR : ExactFunctor B A) (jL : ExactFunctor B C)
    (adjI : Adjunction i iR) (adjJ : Adjunction jL j),
    (∀ (a : A.Ob) (c : C.Ob) (f : B.Hom (i.obj a) (j.obj c)), f = B.zeroMor (i.obj a) (j.obj c)) ∧
    (∀ b : B.Ob, B.ExactSeq (adjI.counit b) (adjJ.unit b))

/-! ## Section 3: Zero Category, Direct Sums, 2-Categorical Pullbacks, and Arrow Categories -/

/-- The zero `StableCat`. -/
def ZeroCat : StableCat where
  Ob := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zero := PUnit.unit
  toZero := fun _ => PUnit.unit
  fromZero := fun _ => PUnit.unit
  toZero_unique := fun _ => rfl
  fromZero_unique := fun _ => rfl
  shift := fun _ => PUnit.unit
  unshift := fun _ => PUnit.unit
  shiftMap := fun _ => PUnit.unit
  unshiftMap := fun _ => PUnit.unit
  shiftMap_id := fun _ => rfl
  shiftMap_comp := fun _ _ => rfl
  unshiftMap_id := fun _ => rfl
  unshiftMap_comp := fun _ _ => rfl
  suHom := fun _ => PUnit.unit
  suInv := fun _ => PUnit.unit
  su_inv_hom := fun _ => rfl
  su_hom_inv := fun _ => rfl
  su_nat := fun _ => rfl
  usHom := fun _ => PUnit.unit
  usInv := fun _ => PUnit.unit
  us_inv_hom := fun _ => rfl
  us_hom_inv := fun _ => rfl
  us_nat := fun _ => rfl
  ExactSeq := fun _ _ => True
  exact_comp_zero := fun _ => rfl
  exact_zero_id := fun _ => trivial
  exact_id_zero := fun _ => trivial
  exact_iso := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exact_shift := fun _ => trivial
  exact_unshift := fun _ => trivial
  exact_zero_zero := fun _ => rfl
  exact_zero_left := fun _ => ⟨PUnit.unit, rfl, rfl⟩
  exact_zero_right := fun _ => ⟨PUnit.unit, rfl, rfl⟩

/-- Direct sum `A ⊕ B` of two `StableCat`s. -/
def ProdCat (A B : StableCat) : StableCat where
  Ob := A.Ob × B.Ob
  Hom := fun X Y => A.Hom X.1 Y.1 × B.Hom X.2 Y.2
  id := fun X => (A.id X.1, B.id X.2)
  comp := fun g f => (A.comp g.1 f.1, B.comp g.2 f.2)
  id_comp := fun f => Prod.ext (A.id_comp f.1) (B.id_comp f.2)
  comp_id := fun f => Prod.ext (A.comp_id f.1) (B.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (A.comp_assoc h.1 g.1 f.1) (B.comp_assoc h.2 g.2 f.2)
  zero := (A.zero, B.zero)
  toZero := fun X => (A.toZero X.1, B.toZero X.2)
  fromZero := fun X => (A.fromZero X.1, B.fromZero X.2)
  toZero_unique := fun f => Prod.ext (A.toZero_unique f.1) (B.toZero_unique f.2)
  fromZero_unique := fun f => Prod.ext (A.fromZero_unique f.1) (B.fromZero_unique f.2)
  shift := fun X => (A.shift X.1, B.shift X.2)
  unshift := fun X => (A.unshift X.1, B.unshift X.2)
  shiftMap := fun f => (A.shiftMap f.1, B.shiftMap f.2)
  unshiftMap := fun f => (A.unshiftMap f.1, B.unshiftMap f.2)
  shiftMap_id := fun X => Prod.ext (A.shiftMap_id X.1) (B.shiftMap_id X.2)
  shiftMap_comp := fun g f => Prod.ext (A.shiftMap_comp g.1 f.1) (B.shiftMap_comp g.2 f.2)
  unshiftMap_id := fun X => Prod.ext (A.unshiftMap_id X.1) (B.unshiftMap_id X.2)
  unshiftMap_comp := fun g f => Prod.ext (A.unshiftMap_comp g.1 f.1) (B.unshiftMap_comp g.2 f.2)
  suHom := fun X => (A.suHom X.1, B.suHom X.2)
  suInv := fun X => (A.suInv X.1, B.suInv X.2)
  su_inv_hom := fun X => Prod.ext (A.su_inv_hom X.1) (B.su_inv_hom X.2)
  su_hom_inv := fun X => Prod.ext (A.su_hom_inv X.1) (B.su_hom_inv X.2)
  su_nat := fun f => Prod.ext (A.su_nat f.1) (B.su_nat f.2)
  usHom := fun X => (A.usHom X.1, B.usHom X.2)
  usInv := fun X => (A.usInv X.1, B.usInv X.2)
  us_inv_hom := fun X => Prod.ext (A.us_inv_hom X.1) (B.us_inv_hom X.2)
  us_hom_inv := fun X => Prod.ext (A.us_hom_inv X.1) (B.us_hom_inv X.2)
  us_nat := fun f => Prod.ext (A.us_nat f.1) (B.us_nat f.2)
  ExactSeq := fun f g => A.ExactSeq f.1 g.1 ∧ B.ExactSeq f.2 g.2
  exact_comp_zero := fun h => Prod.ext (A.exact_comp_zero h.1) (B.exact_comp_zero h.2)
  exact_zero_id := fun X => ⟨A.exact_zero_id X.1, B.exact_zero_id X.2⟩
  exact_id_zero := fun X => ⟨A.exact_id_zero X.1, B.exact_id_zero X.2⟩
  exact_iso := fun α αi β βi γ γi h1 h2 h3 h4 h5 h6 hc1 hc2 hex =>
    ⟨A.exact_iso α.1 αi.1 β.1 βi.1 γ.1 γi.1
        (congrArg Prod.fst h1) (congrArg Prod.fst h2)
        (congrArg Prod.fst h3) (congrArg Prod.fst h4)
        (congrArg Prod.fst h5) (congrArg Prod.fst h6)
        (congrArg Prod.fst hc1) (congrArg Prod.fst hc2) hex.1,
     B.exact_iso α.2 αi.2 β.2 βi.2 γ.2 γi.2
        (congrArg Prod.snd h1) (congrArg Prod.snd h2)
        (congrArg Prod.snd h3) (congrArg Prod.snd h4)
        (congrArg Prod.snd h5) (congrArg Prod.snd h6)
        (congrArg Prod.snd hc1) (congrArg Prod.snd hc2) hex.2⟩
  exact_shift := fun h => ⟨A.exact_shift h.1, B.exact_shift h.2⟩
  exact_unshift := fun h => ⟨A.exact_unshift h.1, B.exact_unshift h.2⟩
  exact_zero_zero := fun h => Prod.ext (A.exact_zero_zero h.1) (B.exact_zero_zero h.2)
  exact_zero_left := fun h =>
    let ⟨v1, h1l, h1r⟩ := A.exact_zero_left h.1
    let ⟨v2, h2l, h2r⟩ := B.exact_zero_left h.2
    ⟨(v1, v2), Prod.ext h1l h2l, Prod.ext h1r h2r⟩
  exact_zero_right := fun h =>
    let ⟨v1, h1l, h1r⟩ := A.exact_zero_right h.1
    let ⟨v2, h2l, h2r⟩ := B.exact_zero_right h.2
    ⟨(v1, v2), Prod.ext h1l h2l, Prod.ext h1r h2r⟩

/-- First inclusion `A → A ⊕ B`. -/
def prodInl (A B : StableCat) : ExactFunctor A (ProdCat A B) where
  obj := fun a => (a, B.zero)
  map := fun f => (f, B.id B.zero)
  map_id := fun _ => rfl
  map_comp := fun _ _ => Prod.ext rfl (B.id_comp (B.id B.zero)).symm
  presZero := ⟨(A.id A.zero, B.id B.zero), (A.id A.zero, B.id B.zero),
    Prod.ext (A.id_comp _) (B.id_comp _), Prod.ext (A.id_comp _) (B.id_comp _)⟩
  presShift := fun a =>
    ⟨(A.id (A.shift a), (shiftZeroIso B).hom),
     (A.id (A.shift a), (shiftZeroIso B).inv),
     Prod.ext (A.id_comp _) (shiftZeroIso B).inv_hom,
     Prod.ext (A.id_comp _) (shiftZeroIso B).hom_inv⟩
  presShift_nat := fun _ => Prod.ext (by dsimp only [ProdCat]; rw [A.id_comp, A.comp_id])
    (by dsimp only [ProdCat, shiftZeroIso]; rw [B.comp_id, B.fromZero_unique (B.comp _ _)])
  presUnshift := fun a =>
    ⟨(A.id (A.unshift a), (unshiftZeroIso B).hom),
     (A.id (A.unshift a), (unshiftZeroIso B).inv),
     Prod.ext (A.id_comp _) (unshiftZeroIso B).inv_hom,
     Prod.ext (A.id_comp _) (unshiftZeroIso B).hom_inv⟩
  presUnshift_nat := fun _ => Prod.ext (by dsimp only [ProdCat]; rw [A.id_comp, A.comp_id])
    (by dsimp only [ProdCat, unshiftZeroIso]; rw [B.comp_id, B.fromZero_unique (B.comp _ _)])
  presSU := fun _ => Prod.ext (by dsimp only [ProdCat]; rw [A.shiftMap_id, A.id_comp, A.comp_id])
    (by dsimp only [ProdCat, shiftZeroIso, unshiftZeroIso]; rw [B.fromZero_unique (B.comp _ _), B.fromZero_unique (B.id B.zero)])
  presUS := fun _ => Prod.ext (by dsimp only [ProdCat]; rw [A.unshiftMap_id, A.id_comp, A.comp_id])
    (by dsimp only [ProdCat, shiftZeroIso, unshiftZeroIso]; rw [B.fromZero_unique (B.comp _ _), B.fromZero_unique (B.id B.zero)])
  map_exact := fun h => ⟨h, by
    dsimp only [ProdCat]
    have h' := B.exact_zero_id B.zero
    rwa [← B.fromZero_unique (B.id B.zero)] at h'⟩

/-- Second inclusion `B → A ⊕ B`. -/
def prodInr (A B : StableCat) : ExactFunctor B (ProdCat A B) where
  obj := fun b => (A.zero, b)
  map := fun g => (A.id A.zero, g)
  map_id := fun _ => rfl
  map_comp := fun _ _ => Prod.ext (A.id_comp (A.id A.zero)).symm rfl
  presZero := ⟨(A.id A.zero, B.id B.zero), (A.id A.zero, B.id B.zero),
    Prod.ext (A.id_comp _) (B.id_comp _), Prod.ext (A.id_comp _) (B.id_comp _)⟩
  presShift := fun b =>
    ⟨((shiftZeroIso A).hom, B.id (B.shift b)),
     ((shiftZeroIso A).inv, B.id (B.shift b)),
     Prod.ext (shiftZeroIso A).inv_hom (B.id_comp _),
     Prod.ext (shiftZeroIso A).hom_inv (B.id_comp _)⟩
  presShift_nat := fun _ => Prod.ext
    (by dsimp only [ProdCat, shiftZeroIso]; rw [A.comp_id, A.fromZero_unique (A.comp _ _)])
    (by dsimp only [ProdCat]; rw [B.id_comp, B.comp_id])
  presUnshift := fun b =>
    ⟨((unshiftZeroIso A).hom, B.id (B.unshift b)),
     ((unshiftZeroIso A).inv, B.id (B.unshift b)),
     Prod.ext (unshiftZeroIso A).inv_hom (B.id_comp _),
     Prod.ext (unshiftZeroIso A).hom_inv (B.id_comp _)⟩
  presUnshift_nat := fun _ => Prod.ext
    (by dsimp only [ProdCat, unshiftZeroIso]; rw [A.comp_id, A.fromZero_unique (A.comp _ _)])
    (by dsimp only [ProdCat]; rw [B.id_comp, B.comp_id])
  presSU := fun _ => Prod.ext
    (by dsimp only [ProdCat, shiftZeroIso, unshiftZeroIso]; rw [A.fromZero_unique (A.comp _ _), A.fromZero_unique (A.id A.zero)])
    (by dsimp only [ProdCat]; rw [B.shiftMap_id, B.id_comp, B.comp_id])
  presUS := fun _ => Prod.ext
    (by dsimp only [ProdCat, shiftZeroIso, unshiftZeroIso]; rw [A.fromZero_unique (A.comp _ _), A.fromZero_unique (A.id A.zero)])
    (by dsimp only [ProdCat]; rw [B.unshiftMap_id, B.id_comp, B.comp_id])
  map_exact := fun h => ⟨by
    dsimp only [ProdCat]
    have h' := A.exact_zero_id A.zero
    rwa [← A.fromZero_unique (A.id A.zero)] at h', h⟩

/-- Objects of the 2-categorical (iso-comma) pullback `A ×_B E` of `F : A → B` and `G : E → B`. -/
structure PullbackObj {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B) where
  fst : A.Ob
  snd : E.Ob
  iso : CatIso B (F.obj fst) (G.obj snd)

/-- Morphisms of the 2-categorical pullback `A ×_B E`. -/
structure PullbackHom {A B E : StableCat} {F : ExactFunctor A B} {G : ExactFunctor E B}
    (X Y : PullbackObj F G) where
  fst : A.Hom X.fst Y.fst
  snd : E.Hom X.snd Y.snd
  comm : B.comp Y.iso.hom (F.map fst) = B.comp (G.map snd) X.iso.hom

private def pbZeroIso {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B) :
    CatIso B (F.obj A.zero) (G.obj E.zero) where
  hom := B.comp G.presZero.inv F.presZero.hom
  inv := B.comp F.presZero.inv G.presZero.hom
  inv_hom := by
    rw [B.comp_assoc, ← B.comp_assoc F.presZero.inv G.presZero.hom G.presZero.inv,
        G.presZero.hom_inv, B.comp_id, F.presZero.inv_hom]
  hom_inv := by
    rw [B.comp_assoc, ← B.comp_assoc G.presZero.inv F.presZero.hom F.presZero.inv,
        F.presZero.hom_inv, B.comp_id, G.presZero.inv_hom]

private def pbShiftIso {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B)
    (X : PullbackObj F G) :
    CatIso B (F.obj (A.shift X.fst)) (G.obj (E.shift X.snd)) where
  hom := B.comp (G.presShift X.snd).inv (B.comp (B.shiftMap X.iso.hom) (F.presShift X.fst).hom)
  inv := B.comp (F.presShift X.fst).inv (B.comp (B.shiftMap X.iso.inv) (G.presShift X.snd).hom)
  inv_hom := by
    rw [B.comp_assoc, ← B.comp_assoc (F.presShift X.fst).inv,
        ← B.comp_assoc (B.shiftMap X.iso.inv) (G.presShift X.snd).hom (G.presShift X.snd).inv,
        (G.presShift X.snd).hom_inv, B.comp_id,
        ← B.comp_assoc (F.presShift X.fst).inv, B.comp_assoc (B.shiftMap X.iso.inv),
        ← B.shiftMap_comp, X.iso.inv_hom, B.shiftMap_id, B.id_comp, (F.presShift X.fst).inv_hom]
  hom_inv := by
    rw [B.comp_assoc, ← B.comp_assoc (G.presShift X.snd).inv,
        ← B.comp_assoc (B.shiftMap X.iso.hom) (F.presShift X.fst).hom (F.presShift X.fst).inv,
        (F.presShift X.fst).hom_inv, B.comp_id,
        ← B.comp_assoc (G.presShift X.snd).inv, B.comp_assoc (B.shiftMap X.iso.hom),
        ← B.shiftMap_comp, X.iso.hom_inv, B.shiftMap_id, B.id_comp, (G.presShift X.snd).inv_hom]

private def pbUnshiftIso {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B)
    (X : PullbackObj F G) :
    CatIso B (F.obj (A.unshift X.fst)) (G.obj (E.unshift X.snd)) where
  hom := B.comp (G.presUnshift X.snd).inv (B.comp (B.unshiftMap X.iso.hom) (F.presUnshift X.fst).hom)
  inv := B.comp (F.presUnshift X.fst).inv (B.comp (B.unshiftMap X.iso.inv) (G.presUnshift X.snd).hom)
  inv_hom := by
    rw [B.comp_assoc, ← B.comp_assoc (F.presUnshift X.fst).inv,
        ← B.comp_assoc (B.unshiftMap X.iso.inv) (G.presUnshift X.snd).hom (G.presUnshift X.snd).inv,
        (G.presUnshift X.snd).hom_inv, B.comp_id,
        ← B.comp_assoc (F.presUnshift X.fst).inv, B.comp_assoc (B.unshiftMap X.iso.inv),
        ← B.unshiftMap_comp, X.iso.inv_hom, B.unshiftMap_id, B.id_comp, (F.presUnshift X.fst).inv_hom]
  hom_inv := by
    rw [B.comp_assoc, ← B.comp_assoc (G.presUnshift X.snd).inv,
        ← B.comp_assoc (B.unshiftMap X.iso.hom) (F.presUnshift X.fst).hom (F.presUnshift X.fst).inv,
        (F.presUnshift X.fst).hom_inv, B.comp_id,
        ← B.comp_assoc (G.presUnshift X.snd).inv, B.comp_assoc (B.unshiftMap X.iso.hom),
        ← B.unshiftMap_comp, X.iso.hom_inv, B.unshiftMap_id, B.id_comp, (G.presUnshift X.snd).inv_hom]

/-- The 2-categorical (iso-comma) pullback `A ×_B E` of any two exact functors `F : A → B` and
`G : E → B` is a genuine `StableCat`. -/
def IsoPullback {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B) : StableCat :=
  let ext : ∀ {X Y : PullbackObj F G} {f g : PullbackHom X Y}, f.fst = g.fst → f.snd = g.snd → f = g := by
    intro X Y f g h1 h2; cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl
  let suComm : ∀ X : PullbackObj F G,
      B.comp X.iso.hom (F.map (A.suHom X.fst)) =
      B.comp (G.map (E.suHom X.snd))
        (pbShiftIso F G ⟨A.unshift X.fst, E.unshift X.snd, pbUnshiftIso F G X⟩).hom := fun X => by
    dsimp only [pbShiftIso, pbUnshiftIso]
    rw [← F.presSU X.fst, ← G.presSU X.snd]
    rw [← B.comp_assoc (B.suHom (G.obj X.snd)),
        ← B.comp_assoc (B.shiftMap (G.presUnshift X.snd).hom),
        B.comp_assoc (G.presShift (E.unshift X.snd)).hom,
        (G.presShift (E.unshift X.snd)).hom_inv, B.id_comp,
        B.comp_assoc (B.shiftMap (G.presUnshift X.snd).hom),
        ← B.shiftMap_comp, B.comp_assoc (G.presUnshift X.snd).hom,
        (G.presUnshift X.snd).hom_inv, B.id_comp, B.shiftMap_comp,
        B.comp_assoc (B.suHom (G.obj X.snd)),
        B.comp_assoc (B.suHom (G.obj X.snd)),
        B.su_nat X.iso.hom, ← B.comp_assoc, ← B.comp_assoc]
  let usComm : ∀ X : PullbackObj F G,
      B.comp X.iso.hom (F.map (A.usHom X.fst)) =
      B.comp (G.map (E.usHom X.snd))
        (pbUnshiftIso F G ⟨A.shift X.fst, E.shift X.snd, pbShiftIso F G X⟩).hom := fun X => by
    dsimp only [pbShiftIso, pbUnshiftIso]
    rw [← F.presUS X.fst, ← G.presUS X.snd]
    rw [← B.comp_assoc (B.usHom (G.obj X.snd)),
        ← B.comp_assoc (B.unshiftMap (G.presShift X.snd).hom),
        B.comp_assoc (G.presUnshift (E.shift X.snd)).hom,
        (G.presUnshift (E.shift X.snd)).hom_inv, B.id_comp,
        B.comp_assoc (B.unshiftMap (G.presShift X.snd).hom),
        ← B.unshiftMap_comp, B.comp_assoc (G.presShift X.snd).hom,
        (G.presShift X.snd).hom_inv, B.id_comp, B.unshiftMap_comp,
        B.comp_assoc (B.usHom (G.obj X.snd)),
        B.comp_assoc (B.usHom (G.obj X.snd)),
        B.us_nat X.iso.hom, ← B.comp_assoc, ← B.comp_assoc]
  { Ob := PullbackObj F G
    Hom := PullbackHom
    id := fun X => ⟨A.id X.fst, E.id X.snd, by rw [F.map_id, G.map_id, B.comp_id, B.id_comp]⟩
    comp := fun g f =>
      ⟨A.comp g.fst f.fst, E.comp g.snd f.snd, by
        rw [F.map_comp, G.map_comp, B.comp_assoc, g.comm, ← B.comp_assoc, f.comm, B.comp_assoc]⟩
    id_comp := fun f => ext (A.id_comp f.fst) (E.id_comp f.snd)
    comp_id := fun f => ext (A.comp_id f.fst) (E.comp_id f.snd)
    comp_assoc := fun h g f => ext (A.comp_assoc h.fst g.fst f.fst) (E.comp_assoc h.snd g.snd f.snd)
    zero := ⟨A.zero, E.zero, pbZeroIso F G⟩
    toZero := fun X =>
      ⟨A.toZero X.fst, E.toZero X.snd, by
        dsimp only [pbZeroIso]
        have h1 : B.comp F.presZero.hom (F.map (A.toZero X.fst)) = B.toZero (F.obj X.fst) :=
          B.toZero_unique _
        have h2 : B.comp G.presZero.hom (B.comp (G.map (E.toZero X.snd)) X.iso.hom) = B.toZero (F.obj X.fst) :=
          B.toZero_unique _
        rw [← B.comp_assoc, h1, ← h2, B.comp_assoc, G.presZero.inv_hom, B.id_comp]⟩
    fromZero := fun X =>
      ⟨A.fromZero X.fst, E.fromZero X.snd, by
        dsimp only [pbZeroIso]
        have h1 : B.comp (B.comp X.iso.hom (F.map (A.fromZero X.fst))) F.presZero.inv = B.fromZero (G.obj X.snd) :=
          B.fromZero_unique _
        have h2 : B.comp (G.map (E.fromZero X.snd)) G.presZero.inv = B.fromZero (G.obj X.snd) :=
          B.fromZero_unique _
        rw [B.comp_assoc, h2, ← h1, ← B.comp_assoc, F.presZero.inv_hom, B.comp_id]⟩
    toZero_unique := fun f => ext (A.toZero_unique f.fst) (E.toZero_unique f.snd)
    fromZero_unique := fun f => ext (A.fromZero_unique f.fst) (E.fromZero_unique f.snd)
    shift := fun X => ⟨A.shift X.fst, E.shift X.snd, pbShiftIso F G X⟩
    unshift := fun X => ⟨A.unshift X.fst, E.unshift X.snd, pbUnshiftIso F G X⟩
    shiftMap := fun {X Y} f => ⟨A.shiftMap f.fst, E.shiftMap f.snd, by
      dsimp only [pbShiftIso]
      have hG : B.comp (G.presShift Y.snd).hom (G.map (E.shiftMap f.snd)) =
          B.comp (B.shiftMap (G.map f.snd)) (G.presShift X.snd).hom := G.presShift_nat f.snd
      have hG' : B.comp (G.map (E.shiftMap f.snd)) (G.presShift X.snd).inv =
          B.comp (G.presShift Y.snd).inv (B.shiftMap (G.map f.snd)) := by
        have h1 := congrArg (fun t => B.comp (G.presShift Y.snd).inv (B.comp t (G.presShift X.snd).inv)) hG
        rw [B.comp_assoc, B.comp_assoc, (G.presShift Y.snd).inv_hom, B.id_comp,
            ← B.comp_assoc (B.shiftMap _), (G.presShift X.snd).hom_inv, B.comp_id] at h1
        exact h1
      rw [← B.comp_assoc, ← B.comp_assoc, F.presShift_nat,
          B.comp_assoc (B.shiftMap Y.iso.hom), ← B.shiftMap_comp, f.comm, B.shiftMap_comp,
          ← B.comp_assoc (B.shiftMap (G.map f.snd)), B.comp_assoc (G.presShift Y.snd).inv,
          ← hG', ← B.comp_assoc]⟩
    unshiftMap := fun {X Y} f => ⟨A.unshiftMap f.fst, E.unshiftMap f.snd, by
      dsimp only [pbUnshiftIso]
      have hG : B.comp (G.presUnshift Y.snd).hom (G.map (E.unshiftMap f.snd)) =
          B.comp (B.unshiftMap (G.map f.snd)) (G.presUnshift X.snd).hom := G.presUnshift_nat f.snd
      have hG' : B.comp (G.map (E.unshiftMap f.snd)) (G.presUnshift X.snd).inv =
          B.comp (G.presUnshift Y.snd).inv (B.unshiftMap (G.map f.snd)) := by
        have h1 := congrArg (fun t => B.comp (G.presUnshift Y.snd).inv (B.comp t (G.presUnshift X.snd).inv)) hG
        rw [B.comp_assoc, B.comp_assoc, (G.presUnshift Y.snd).inv_hom, B.id_comp,
            ← B.comp_assoc (B.unshiftMap _), (G.presUnshift X.snd).hom_inv, B.comp_id] at h1
        exact h1
      rw [← B.comp_assoc, ← B.comp_assoc, F.presUnshift_nat,
          B.comp_assoc (B.unshiftMap Y.iso.hom), ← B.unshiftMap_comp, f.comm, B.unshiftMap_comp,
          ← B.comp_assoc (B.unshiftMap (G.map f.snd)), B.comp_assoc (G.presUnshift Y.snd).inv,
          ← hG', ← B.comp_assoc]⟩
    shiftMap_id := fun X => ext (A.shiftMap_id X.fst) (E.shiftMap_id X.snd)
    shiftMap_comp := fun g f => ext (A.shiftMap_comp g.fst f.fst) (E.shiftMap_comp g.snd f.snd)
    unshiftMap_id := fun X => ext (A.unshiftMap_id X.fst) (E.unshiftMap_id X.snd)
    unshiftMap_comp := fun g f => ext (A.unshiftMap_comp g.fst f.fst) (E.unshiftMap_comp g.snd f.snd)
    suHom := fun X => ⟨A.suHom X.fst, E.suHom X.snd, suComm X⟩
    suInv := fun X => ⟨A.suInv X.fst, E.suInv X.snd, by
      have h := suComm X
      have h1 := congrArg (fun t => B.comp (G.map (E.suInv X.snd)) (B.comp t (F.map (A.suInv X.fst)))) h
      rw [← B.comp_assoc X.iso.hom, ← F.map_comp, A.su_hom_inv, F.map_id, B.comp_id,
          B.comp_assoc (G.map (E.suInv X.snd)), B.comp_assoc (G.map (E.suInv X.snd)),
          ← G.map_comp, E.su_inv_hom, G.map_id, B.id_comp] at h1
      exact h1.symm⟩
    su_inv_hom := fun X => ext (A.su_inv_hom X.fst) (E.su_inv_hom X.snd)
    su_hom_inv := fun X => ext (A.su_hom_inv X.fst) (E.su_hom_inv X.snd)
    su_nat := fun f => ext (A.su_nat f.fst) (E.su_nat f.snd)
    usHom := fun X => ⟨A.usHom X.fst, E.usHom X.snd, usComm X⟩
    usInv := fun X => ⟨A.usInv X.fst, E.usInv X.snd, by
      have h := usComm X
      have h1 := congrArg (fun t => B.comp (G.map (E.usInv X.snd)) (B.comp t (F.map (A.usInv X.fst)))) h
      rw [← B.comp_assoc X.iso.hom, ← F.map_comp, A.us_hom_inv, F.map_id, B.comp_id,
          B.comp_assoc (G.map (E.usInv X.snd)), B.comp_assoc (G.map (E.usInv X.snd)),
          ← G.map_comp, E.us_inv_hom, G.map_id, B.id_comp] at h1
      exact h1.symm⟩
    us_inv_hom := fun X => ext (A.us_inv_hom X.fst) (E.us_inv_hom X.snd)
    us_hom_inv := fun X => ext (A.us_hom_inv X.fst) (E.us_hom_inv X.snd)
    us_nat := fun f => ext (A.us_nat f.fst) (E.us_nat f.snd)
    ExactSeq := fun f g => A.ExactSeq f.fst g.fst ∧ E.ExactSeq f.snd g.snd
    exact_comp_zero := fun h => ext (A.exact_comp_zero h.1) (E.exact_comp_zero h.2)
    exact_zero_id := fun X => ⟨A.exact_zero_id X.fst, E.exact_zero_id X.snd⟩
    exact_id_zero := fun X => ⟨A.exact_id_zero X.fst, E.exact_id_zero X.snd⟩
    exact_iso := fun α αi β βi γ γi h1 h2 h3 h4 h5 h6 hc1 hc2 hex =>
      ⟨A.exact_iso α.fst αi.fst β.fst βi.fst γ.fst γi.fst
          (congrArg PullbackHom.fst h1) (congrArg PullbackHom.fst h2)
          (congrArg PullbackHom.fst h3) (congrArg PullbackHom.fst h4)
          (congrArg PullbackHom.fst h5) (congrArg PullbackHom.fst h6)
          (congrArg PullbackHom.fst hc1) (congrArg PullbackHom.fst hc2) hex.1,
       E.exact_iso α.snd αi.snd β.snd βi.snd γ.snd γi.snd
          (congrArg PullbackHom.snd h1) (congrArg PullbackHom.snd h2)
          (congrArg PullbackHom.snd h3) (congrArg PullbackHom.snd h4)
          (congrArg PullbackHom.snd h5) (congrArg PullbackHom.snd h6)
          (congrArg PullbackHom.snd hc1) (congrArg PullbackHom.snd hc2) hex.2⟩
    exact_shift := fun h => ⟨A.exact_shift h.1, E.exact_shift h.2⟩
    exact_unshift := fun h => ⟨A.exact_unshift h.1, E.exact_unshift h.2⟩
    exact_zero_zero := fun h => ext (A.exact_zero_zero h.1) (E.exact_zero_zero h.2)
    exact_zero_left := fun {X Y} {u} h =>
      let ⟨v1, h1l, h1r⟩ := A.exact_zero_left h.1
      let ⟨v2, h2l, h2r⟩ := E.exact_zero_left h.2
      ⟨⟨v1, v2, by
        have hc := congrArg (fun t => B.comp (G.map v2) (B.comp t (F.map v1))) u.comm
        rw [← B.comp_assoc Y.iso.hom, ← F.map_comp, h1r, F.map_id, B.comp_id,
            B.comp_assoc (G.map v2), B.comp_assoc (G.map v2), ← G.map_comp, h2l, G.map_id,
            B.id_comp] at hc
        exact hc.symm⟩,
       ext h1l h2l, ext h1r h2r⟩
    exact_zero_right := fun {X Y} {u} h =>
      let ⟨v1, h1l, h1r⟩ := A.exact_zero_right h.1
      let ⟨v2, h2l, h2r⟩ := E.exact_zero_right h.2
      ⟨⟨v1, v2, by
        have hc := congrArg (fun t => B.comp (G.map v2) (B.comp t (F.map v1))) u.comm
        rw [← B.comp_assoc Y.iso.hom, ← F.map_comp, h1r, F.map_id, B.comp_id,
            B.comp_assoc (G.map v2), B.comp_assoc (G.map v2), ← G.map_comp, h2l, G.map_id,
            B.id_comp] at hc
        exact hc.symm⟩,
       ext h1l h2l, ext h1r h2r⟩ }

/-- Second projection `A ×_B E → E` (the base change of `F` along `G`). -/
def pbSnd {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B) :
    ExactFunctor (IsoPullback F G) E where
  obj := fun X => X.snd
  map := fun f => f.snd
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨E.id E.zero, E.id E.zero, E.id_comp _, E.id_comp _⟩
  presShift := fun X => ⟨E.id (E.shift X.snd), E.id (E.shift X.snd), E.id_comp _, E.id_comp _⟩
  presShift_nat := fun _ => by dsimp only [IsoPullback]; rw [E.id_comp, E.comp_id]
  presUnshift := fun X => ⟨E.id (E.unshift X.snd), E.id (E.unshift X.snd), E.id_comp _, E.id_comp _⟩
  presUnshift_nat := fun _ => by dsimp only [IsoPullback]; rw [E.id_comp, E.comp_id]
  presSU := fun _ => by dsimp only [IsoPullback]; rw [E.shiftMap_id, E.id_comp, E.comp_id]
  presUS := fun _ => by dsimp only [IsoPullback]; rw [E.unshiftMap_id, E.id_comp, E.comp_id]
  map_exact := fun h => h.2

/-- Objects of the arrow category `ArrowCat D` (`Fun(Δ¹, D)`). -/
structure ArrowObj (D : StableCat) where
  src : D.Ob
  tgt : D.Ob
  arr : D.Hom src tgt

/-- Morphisms of `ArrowCat D` (commutative squares). -/
structure ArrowHom (D : StableCat) (X Y : ArrowObj D) where
  hsrc : D.Hom X.src Y.src
  htgt : D.Hom X.tgt Y.tgt
  comm : D.comp Y.arr hsrc = D.comp htgt X.arr

/-- The arrow category `ArrowCat D` is a genuine `StableCat` for every `D : StableCat`. -/
def ArrowCat (D : StableCat) : StableCat :=
  let ext : ∀ {X Y : ArrowObj D} {f g : ArrowHom D X Y}, f.hsrc = g.hsrc → f.htgt = g.htgt → f = g := by
    intro X Y f g h1 h2; cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl
  { Ob := ArrowObj D
    Hom := ArrowHom D
    id := fun X => ⟨D.id X.src, D.id X.tgt, by rw [D.comp_id, D.id_comp]⟩
    comp := fun g f =>
      ⟨D.comp g.hsrc f.hsrc, D.comp g.htgt f.htgt, by
        rw [D.comp_assoc, g.comm, ← D.comp_assoc, f.comm, D.comp_assoc]⟩
    id_comp := fun f => ext (D.id_comp f.hsrc) (D.id_comp f.htgt)
    comp_id := fun f => ext (D.comp_id f.hsrc) (D.comp_id f.htgt)
    comp_assoc := fun h g f => ext (D.comp_assoc h.hsrc g.hsrc f.hsrc) (D.comp_assoc h.htgt g.htgt f.htgt)
    zero := ⟨D.zero, D.zero, D.id D.zero⟩
    toZero := fun X => ⟨D.toZero X.src, D.toZero X.tgt, by
      rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.comp _ _)]⟩
    fromZero := fun X => ⟨D.fromZero X.src, D.fromZero X.tgt, by
      rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.comp _ _)]⟩
    toZero_unique := fun f => ext (D.toZero_unique f.hsrc) (D.toZero_unique f.htgt)
    fromZero_unique := fun f => ext (D.fromZero_unique f.hsrc) (D.fromZero_unique f.htgt)
    shift := fun X => ⟨D.shift X.src, D.shift X.tgt, D.shiftMap X.arr⟩
    unshift := fun X => ⟨D.unshift X.src, D.unshift X.tgt, D.unshiftMap X.arr⟩
    shiftMap := fun f =>
      ⟨D.shiftMap f.hsrc, D.shiftMap f.htgt, by rw [← D.shiftMap_comp, f.comm, D.shiftMap_comp]⟩
    unshiftMap := fun f =>
      ⟨D.unshiftMap f.hsrc, D.unshiftMap f.htgt, by rw [← D.unshiftMap_comp, f.comm, D.unshiftMap_comp]⟩
    shiftMap_id := fun X => ext (D.shiftMap_id X.src) (D.shiftMap_id X.tgt)
    shiftMap_comp := fun g f => ext (D.shiftMap_comp g.hsrc f.hsrc) (D.shiftMap_comp g.htgt f.htgt)
    unshiftMap_id := fun X => ext (D.unshiftMap_id X.src) (D.unshiftMap_id X.tgt)
    unshiftMap_comp := fun g f => ext (D.unshiftMap_comp g.hsrc f.hsrc) (D.unshiftMap_comp g.htgt f.htgt)
    suHom := fun X => ⟨D.suHom X.src, D.suHom X.tgt, (D.su_nat X.arr).symm⟩
    suInv := fun X =>
      ⟨D.suInv X.src, D.suInv X.tgt, by
        have h := D.su_nat X.arr
        have h1 := congrArg (fun t => D.comp (D.suInv X.tgt) (D.comp t (D.suInv X.src))) h
        rw [D.comp_assoc, D.comp_assoc, D.su_inv_hom, D.id_comp,
            ← D.comp_assoc X.arr, D.su_hom_inv, D.comp_id] at h1
        exact h1⟩
    su_inv_hom := fun X => ext (D.su_inv_hom X.src) (D.su_inv_hom X.tgt)
    su_hom_inv := fun X => ext (D.su_hom_inv X.src) (D.su_hom_inv X.tgt)
    su_nat := fun f => ext (D.su_nat f.hsrc) (D.su_nat f.htgt)
    usHom := fun X => ⟨D.usHom X.src, D.usHom X.tgt, (D.us_nat X.arr).symm⟩
    usInv := fun X =>
      ⟨D.usInv X.src, D.usInv X.tgt, by
        have h := D.us_nat X.arr
        have h1 := congrArg (fun t => D.comp (D.usInv X.tgt) (D.comp t (D.usInv X.src))) h
        rw [D.comp_assoc, D.comp_assoc, D.us_inv_hom, D.id_comp,
            ← D.comp_assoc X.arr, D.us_hom_inv, D.comp_id] at h1
        exact h1⟩
    us_inv_hom := fun X => ext (D.us_inv_hom X.src) (D.us_inv_hom X.tgt)
    us_hom_inv := fun X => ext (D.us_hom_inv X.src) (D.us_hom_inv X.tgt)
    us_nat := fun f => ext (D.us_nat f.hsrc) (D.us_nat f.htgt)
    ExactSeq := fun f g => D.ExactSeq f.hsrc g.hsrc ∧ D.ExactSeq f.htgt g.htgt
    exact_comp_zero := fun h => ext (D.exact_comp_zero h.1) (D.exact_comp_zero h.2)
    exact_zero_id := fun X => ⟨D.exact_zero_id X.src, D.exact_zero_id X.tgt⟩
    exact_id_zero := fun X => ⟨D.exact_id_zero X.src, D.exact_id_zero X.tgt⟩
    exact_iso := fun α αi β βi γ γi h1 h2 h3 h4 h5 h6 hc1 hc2 hex =>
      ⟨D.exact_iso α.hsrc αi.hsrc β.hsrc βi.hsrc γ.hsrc γi.hsrc
          (congrArg ArrowHom.hsrc h1) (congrArg ArrowHom.hsrc h2)
          (congrArg ArrowHom.hsrc h3) (congrArg ArrowHom.hsrc h4)
          (congrArg ArrowHom.hsrc h5) (congrArg ArrowHom.hsrc h6)
          (congrArg ArrowHom.hsrc hc1) (congrArg ArrowHom.hsrc hc2) hex.1,
       D.exact_iso α.htgt αi.htgt β.htgt βi.htgt γ.htgt γi.htgt
          (congrArg ArrowHom.htgt h1) (congrArg ArrowHom.htgt h2)
          (congrArg ArrowHom.htgt h3) (congrArg ArrowHom.htgt h4)
          (congrArg ArrowHom.htgt h5) (congrArg ArrowHom.htgt h6)
          (congrArg ArrowHom.htgt hc1) (congrArg ArrowHom.htgt hc2) hex.2⟩
    exact_shift := fun h => ⟨D.exact_shift h.1, D.exact_shift h.2⟩
    exact_unshift := fun h => ⟨D.exact_unshift h.1, D.exact_unshift h.2⟩
    exact_zero_zero := fun h => ext (D.exact_zero_zero h.1) (D.exact_zero_zero h.2)
    exact_zero_left := fun {X Y} {u} h =>
      let ⟨v1, h1l, h1r⟩ := D.exact_zero_left h.1
      let ⟨v2, h2l, h2r⟩ := D.exact_zero_left h.2
      ⟨⟨v1, v2, by
        have hc := congrArg (fun t => D.comp v2 (D.comp t v1)) u.comm
        rw [← D.comp_assoc Y.arr, h1r, D.comp_id,
            D.comp_assoc v2, D.comp_assoc v2, h2l, D.id_comp] at hc
        exact hc.symm⟩,
       ext h1l h2l, ext h1r h2r⟩
    exact_zero_right := fun {X Y} {u} h =>
      let ⟨v1, h1l, h1r⟩ := D.exact_zero_right h.1
      let ⟨v2, h2l, h2r⟩ := D.exact_zero_right h.2
      ⟨⟨v1, v2, by
        have hc := congrArg (fun t => D.comp v2 (D.comp t v1)) u.comm
        rw [← D.comp_assoc Y.arr, h1r, D.comp_id,
            D.comp_assoc v2, D.comp_assoc v2, h2l, D.id_comp] at hc
        exact hc.symm⟩,
       ext h1l h2l, ext h1r h2r⟩ }

/-- Right-admissible inclusion `i₂ : D → ArrowCat D`, sending `V ↦ (0 → V)`. -/
def arrowI2 (D : StableCat) : ExactFunctor D (ArrowCat D) :=
  let ext : ∀ {X Y : ArrowObj D} {f g : ArrowHom D X Y}, f.hsrc = g.hsrc → f.htgt = g.htgt → f = g := by
    intro X Y f g h1 h2; cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl
  { obj := fun V => ⟨D.zero, V, D.fromZero V⟩
    map := fun f => ⟨D.id D.zero, f, by rw [D.comp_id, D.fromZero_unique (D.comp _ _)]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => ext (D.id_comp (D.id D.zero)).symm rfl
    presZero :=
      ⟨⟨D.id D.zero, D.id D.zero, by
          dsimp only [ArrowCat]; rw [D.comp_id, D.id_comp, D.fromZero_unique (D.id D.zero)]⟩,
       ⟨D.id D.zero, D.id D.zero, by
          dsimp only [ArrowCat]; rw [D.comp_id, D.id_comp, D.fromZero_unique (D.id D.zero)]⟩,
       ext (D.id_comp _) (D.id_comp _), ext (D.id_comp _) (D.id_comp _)⟩
    presShift := fun V =>
      ⟨⟨(shiftZeroIso D).hom, D.id (D.shift V), by
          dsimp only [ArrowCat, shiftZeroIso]; rw [D.id_comp, D.fromZero_unique (D.comp _ _)]⟩,
       ⟨(shiftZeroIso D).inv, D.id (D.shift V), by
          dsimp only [ArrowCat, shiftZeroIso]
          rw [D.id_comp, ← D.comp_id (D.shiftMap (D.fromZero V)), ← (shiftZeroIso D).hom_inv,
              D.comp_assoc, D.fromZero_unique (D.comp (D.shiftMap _) _)]; rfl⟩,
       ext (shiftZeroIso D).inv_hom (D.id_comp _),
       ext (shiftZeroIso D).hom_inv (D.id_comp _)⟩
    presShift_nat := fun _ =>
      ext (by dsimp only [ArrowCat, shiftZeroIso]; rw [D.comp_id, D.fromZero_unique (D.comp _ _)])
        (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
    presUnshift := fun V =>
      ⟨⟨(unshiftZeroIso D).hom, D.id (D.unshift V), by
          dsimp only [ArrowCat, unshiftZeroIso]; rw [D.id_comp, D.fromZero_unique (D.comp _ _)]⟩,
       ⟨(unshiftZeroIso D).inv, D.id (D.unshift V), by
          dsimp only [ArrowCat, unshiftZeroIso]
          rw [D.id_comp, ← D.comp_id (D.unshiftMap (D.fromZero V)), ← (unshiftZeroIso D).hom_inv,
              D.comp_assoc, D.fromZero_unique (D.comp (D.unshiftMap _) _)]; rfl⟩,
       ext (unshiftZeroIso D).inv_hom (D.id_comp _),
       ext (unshiftZeroIso D).hom_inv (D.id_comp _)⟩
    presUnshift_nat := fun _ =>
      ext (by dsimp only [ArrowCat, unshiftZeroIso]; rw [D.comp_id, D.fromZero_unique (D.comp _ _)])
        (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
    presSU := fun _ =>
      ext (by dsimp only [ArrowCat, shiftZeroIso, unshiftZeroIso]; rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)])
        (by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp, D.comp_id])
    presUS := fun _ =>
      ext (by dsimp only [ArrowCat, shiftZeroIso, unshiftZeroIso]; rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)])
        (by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp, D.comp_id])
    map_exact := fun h => ⟨by
      dsimp only [ArrowCat]
      have h' := D.exact_zero_id D.zero
      rwa [← D.fromZero_unique (D.id D.zero)] at h', h⟩ }

/-- Left-admissible inclusion `j₁ : D → ArrowCat D`, sending `V ↦ (V → 0)`. -/
def arrowJ1 (D : StableCat) : ExactFunctor D (ArrowCat D) :=
  let ext : ∀ {X Y : ArrowObj D} {f g : ArrowHom D X Y}, f.hsrc = g.hsrc → f.htgt = g.htgt → f = g := by
    intro X Y f g h1 h2; cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl
  { obj := fun V => ⟨V, D.zero, D.toZero V⟩
    map := fun f => ⟨f, D.id D.zero, by rw [D.id_comp, D.toZero_unique (D.comp _ _)]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => ext rfl (D.id_comp (D.id D.zero)).symm
    presZero :=
      ⟨⟨D.id D.zero, D.id D.zero, by
          dsimp only [ArrowCat]; rw [D.comp_id, D.id_comp, D.toZero_unique (D.id D.zero)]⟩,
       ⟨D.id D.zero, D.id D.zero, by
          dsimp only [ArrowCat]; rw [D.comp_id, D.id_comp, D.toZero_unique (D.id D.zero)]⟩,
       ext (D.id_comp _) (D.id_comp _), ext (D.id_comp _) (D.id_comp _)⟩
    presShift := fun V =>
      ⟨⟨D.id (D.shift V), (shiftZeroIso D).hom, by
          dsimp only [ArrowCat]
          rw [D.comp_id, ← D.id_comp (D.shiftMap (D.toZero V)), ← (shiftZeroIso D).hom_inv,
              ← D.comp_assoc]
          dsimp only [shiftZeroIso]
          rw [D.toZero_unique (D.comp (D.toZero _) _)]⟩,
       ⟨D.id (D.shift V), (shiftZeroIso D).inv, by
          dsimp only [ArrowCat, shiftZeroIso]; rw [D.comp_id, D.toZero_unique (D.comp _ _)]⟩,
       ext (D.id_comp _) (shiftZeroIso D).inv_hom,
       ext (D.id_comp _) (shiftZeroIso D).hom_inv⟩
    presShift_nat := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
        (by dsimp only [ArrowCat, shiftZeroIso]; rw [D.comp_id, D.fromZero_unique (D.comp _ _)])
    presUnshift := fun V =>
      ⟨⟨D.id (D.unshift V), (unshiftZeroIso D).hom, by
          dsimp only [ArrowCat]
          rw [D.comp_id, ← D.id_comp (D.unshiftMap (D.toZero V)), ← (unshiftZeroIso D).hom_inv,
              ← D.comp_assoc]
          dsimp only [unshiftZeroIso]
          rw [D.toZero_unique (D.comp (D.toZero _) _)]⟩,
       ⟨D.id (D.unshift V), (unshiftZeroIso D).inv, by
          dsimp only [ArrowCat, unshiftZeroIso]; rw [D.comp_id, D.toZero_unique (D.comp _ _)]⟩,
       ext (D.id_comp _) (unshiftZeroIso D).inv_hom,
       ext (D.id_comp _) (unshiftZeroIso D).hom_inv⟩
    presUnshift_nat := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
        (by dsimp only [ArrowCat, unshiftZeroIso]; rw [D.comp_id, D.fromZero_unique (D.comp _ _)])
    presSU := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp, D.comp_id])
        (by dsimp only [ArrowCat, shiftZeroIso, unshiftZeroIso]; rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)])
    presUS := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp, D.comp_id])
        (by dsimp only [ArrowCat, shiftZeroIso, unshiftZeroIso]; rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)])
    map_exact := fun h => ⟨h, by
      dsimp only [ArrowCat]
      have h' := D.exact_zero_id D.zero
      rwa [← D.fromZero_unique (D.id D.zero)] at h'⟩ }

/-- Diagonal cofibration `Δ : D → ArrowCat D`, sending `V ↦ (V --id--> V)`. -/
def arrowDiag (D : StableCat) : ExactFunctor D (ArrowCat D) :=
  let ext : ∀ {X Y : ArrowObj D} {f g : ArrowHom D X Y}, f.hsrc = g.hsrc → f.htgt = g.htgt → f = g := by
    intro X Y f g h1 h2; cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl
  { obj := fun V => ⟨V, V, D.id V⟩
    map := fun f => ⟨f, f, by rw [D.id_comp, D.comp_id]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    presZero := ⟨⟨D.id D.zero, D.id D.zero, rfl⟩, ⟨D.id D.zero, D.id D.zero, rfl⟩,
      ext (D.id_comp _) (D.id_comp _), ext (D.id_comp _) (D.id_comp _)⟩
    presShift := fun V =>
      ⟨⟨D.id (D.shift V), D.id (D.shift V), by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp]⟩,
       ⟨D.id (D.shift V), D.id (D.shift V), by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp]⟩,
       ext (D.id_comp _) (D.id_comp _), ext (D.id_comp _) (D.id_comp _)⟩
    presShift_nat := fun _ => ext (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id]) (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
    presUnshift := fun V =>
      ⟨⟨D.id (D.unshift V), D.id (D.unshift V), by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp]⟩,
       ⟨D.id (D.unshift V), D.id (D.unshift V), by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp]⟩,
       ext (D.id_comp _) (D.id_comp _), ext (D.id_comp _) (D.id_comp _)⟩
    presUnshift_nat := fun _ => ext (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id]) (by dsimp only [ArrowCat]; rw [D.id_comp, D.comp_id])
    presSU := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp, D.comp_id]) (by dsimp only [ArrowCat]; rw [D.shiftMap_id, D.id_comp, D.comp_id])
    presUS := fun _ =>
      ext (by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp, D.comp_id]) (by dsimp only [ArrowCat]; rw [D.unshiftMap_id, D.id_comp, D.comp_id])
    map_exact := fun h => ⟨h, h⟩ }

/-! ## Section 4: Concrete Non-Degenerate Stable Category `GradedF2Vec` (`D^b(𝔽₂)`) -/

/-- Degree-preserving `𝔽₂`-linear maps between `ℤ`-graded finite-dimensional `𝔽₂`-vector spaces
(objects `V : Int → Nat`, representing `⨁_n 𝔽₂^{V n}`). -/
structure GradedF2Hom (V W : Int → Nat) where
  toFun : ∀ n : Int, (Fin (V n) → Bool) → (Fin (W n) → Bool)
  map_zero : ∀ n : Int, toFun n (fun _ => false) = (fun _ => false)
  map_add : ∀ (n : Int) (u v : Fin (V n) → Bool),
    toFun n (fun i => xor (u i) (v i)) = (fun j => xor (toFun n u j) (toFun n v j))

/-- Transport a `Fin`-indexed `Bool` vector along an index equality. -/
private def vecCast {a b : Nat} (h : a = b) (u : Fin a → Bool) : Fin b → Bool :=
  fun i => u ⟨i.val, h ▸ i.isLt⟩

/-- The concrete `StableCat` of `ℤ`-graded finite-dimensional `𝔽₂`-vector spaces (with shift
`(ΣV)_n = V_{n+1}` and degreewise short exactness). -/
def GradedF2Vec : StableCat :=
  let ext : ∀ {V W : Int → Nat} {f g : GradedF2Hom V W}, (∀ n u, f.toFun n u = g.toFun n u) → f = g := by
    intro V W f g h
    cases f with
    | mk tf mz ma =>
      cases g with
      | mk tg _ _ =>
        have htf : tf = tg := funext fun n => funext fun u => h n u
        subst htf; rfl
  let castNat : ∀ {V W : Int → Nat} (f : GradedF2Hom V W) {a b : Int} (h : a = b) (u : Fin (V a) → Bool),
      f.toFun b (vecCast (congrArg V h) u) = vecCast (congrArg W h) (f.toFun a u) := by
    intro V W f a b h u; cases h; rfl
  { Ob := Int → Nat
    Hom := GradedF2Hom
    id := fun _ => ⟨fun _ u => u, fun _ => rfl, fun _ _ _ => rfl⟩
    comp := fun g f =>
      ⟨fun n u => g.toFun n (f.toFun n u),
       fun n => by rw [f.map_zero, g.map_zero],
       fun n u v => by rw [f.map_add, g.map_add]⟩
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
    zero := fun _ => 0
    toZero := fun _ => ⟨fun _ _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i,
      fun _ _ _ => funext fun i => Fin.elim0 i⟩
    fromZero := fun _ => ⟨fun _ _ _ => false, fun _ => rfl, fun _ _ _ => rfl⟩
    toZero_unique := fun _ => ext fun _ _ => funext fun i => Fin.elim0 i
    fromZero_unique := fun f => ext fun n u => by
      have hu : u = (fun _ => false) := funext fun i => Fin.elim0 i
      rw [hu, f.map_zero]
    shift := fun V n => V (n + 1)
    unshift := fun V n => V (n - 1)
    shiftMap := fun f =>
      ⟨fun n u => f.toFun (n + 1) u, fun n => f.map_zero (n + 1), fun n u v => f.map_add (n + 1) u v⟩
    unshiftMap := fun f =>
      ⟨fun n u => f.toFun (n - 1) u, fun n => f.map_zero (n - 1), fun n u v => f.map_add (n - 1) u v⟩
    shiftMap_id := fun _ => rfl
    shiftMap_comp := fun _ _ => rfl
    unshiftMap_id := fun _ => rfl
    unshiftMap_comp := fun _ _ => rfl
    suHom := fun V =>
      ⟨fun n u => vecCast (congrArg V (Int.add_sub_cancel n 1)) u,
       fun _ => rfl, fun _ _ _ => rfl⟩
    suInv := fun V =>
      ⟨fun n u => vecCast (congrArg V (Int.add_sub_cancel n 1).symm) u,
       fun _ => rfl, fun _ _ _ => rfl⟩
    su_inv_hom := fun _ => ext fun _ _ => funext fun _ => rfl
    su_hom_inv := fun _ => ext fun _ _ => funext fun _ => rfl
    su_nat := fun f => ext fun n u => (castNat f (Int.add_sub_cancel n 1) u).symm
    usHom := fun V =>
      ⟨fun n u => vecCast (congrArg V (Int.sub_add_cancel n 1)) u,
       fun _ => rfl, fun _ _ _ => rfl⟩
    usInv := fun V =>
      ⟨fun n u => vecCast (congrArg V (Int.sub_add_cancel n 1).symm) u,
       fun _ => rfl, fun _ _ _ => rfl⟩
    us_inv_hom := fun _ => ext fun _ _ => funext fun _ => rfl
    us_hom_inv := fun _ => ext fun _ _ => funext fun _ => rfl
    us_nat := fun f => ext fun n u => (castNat f (Int.sub_add_cancel n 1) u).symm
    ExactSeq := fun f g =>
      ∀ n : Int,
        (∀ u₁ u₂, f.toFun n u₁ = f.toFun n u₂ → u₁ = u₂) ∧
        (∀ w, ∃ v, g.toFun n v = w) ∧
        (∀ u, g.toFun n (f.toFun n u) = (fun _ => false)) ∧
        (∀ v, g.toFun n v = (fun _ => false) → ∃ u, f.toFun n u = v)
    exact_comp_zero := fun h => ext fun n u => (h n).2.2.1 u
    exact_zero_id := fun _ _ =>
      ⟨fun _ _ _ => funext fun i => Fin.elim0 i, fun w => ⟨w, rfl⟩,
       fun _ => rfl, fun _ hv => ⟨fun i => Fin.elim0 i, hv.symm⟩⟩
    exact_id_zero := fun _ _ =>
      ⟨fun _ _ h => h, fun _ => ⟨fun _ => false, funext fun i => Fin.elim0 i⟩,
       fun _ => funext fun i => Fin.elim0 i, fun v _ => ⟨v, rfl⟩⟩
    exact_iso := fun {_ _ _ _ _ _} {f g f' _} α αi β βi γ γi _ h2 h3 h4 h5 h6 hc1 hc2 hex n => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u₁ u₂ hu
        have h1' := congrFun (congrFun (congrArg GradedF2Hom.toFun hc1) n) (αi.toFun n u₁)
        have h2' := congrFun (congrFun (congrArg GradedF2Hom.toFun hc1) n) (αi.toFun n u₂)
        have ha1 := congrFun (congrFun (congrArg GradedF2Hom.toFun h2) n) u₁
        have ha2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h2) n) u₂
        dsimp only at h1' h2' ha1 ha2
        rw [ha1] at h1'; rw [ha2] at h2'
        have hβeq : β.toFun n (f.toFun n (αi.toFun n u₁)) = β.toFun n (f.toFun n (αi.toFun n u₂)) := by
          rw [h1', h2', hu]
        have hf1 := congrArg (βi.toFun n) hβeq
        have hb1 := congrFun (congrFun (congrArg GradedF2Hom.toFun h3) n) (f.toFun n (αi.toFun n u₁))
        have hb2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h3) n) (f.toFun n (αi.toFun n u₂))
        dsimp only at hb1 hb2
        rw [hb1, hb2] at hf1
        have hαeq := (hex n).1 _ _ hf1
        have hfin := congrArg (α.toFun n) hαeq
        rw [ha1, ha2] at hfin
        exact hfin
      · intro w
        rcases (hex n).2.1 (γi.toFun n w) with ⟨v, hv⟩
        refine ⟨β.toFun n v, ?_⟩
        have h1' := congrFun (congrFun (congrArg GradedF2Hom.toFun hc2) n) v
        have hg2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h6) n) w
        dsimp only at h1' hg2
        rw [← h1', hv, hg2]
      · intro u
        have hα := (hex n).2.2.1 (αi.toFun n u)
        have hβ : β.toFun n (f.toFun n (αi.toFun n u)) = f'.toFun n u := by
          have h := congrFun (congrFun (congrArg GradedF2Hom.toFun hc1) n) (αi.toFun n u)
          have hα2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h2) n) u
          dsimp only at h hα2
          rw [h, hα2]
        have hγ := congrFun (congrFun (congrArg GradedF2Hom.toFun hc2) n) (f.toFun n (αi.toFun n u))
        dsimp only at hγ
        rw [← hβ, ← hγ, hα, γ.map_zero]
      · intro v hv
        have hγ : g.toFun n (βi.toFun n v) = (fun _ => false) := by
          have h1' := congrFun (congrFun (congrArg GradedF2Hom.toFun hc2) n) (βi.toFun n v)
          have hβ2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h4) n) v
          dsimp only at h1' hβ2
          rw [hβ2, hv] at h1'
          have h2' := congrArg (γi.toFun n) h1'
          have hγ1 := congrFun (congrFun (congrArg GradedF2Hom.toFun h5) n) (g.toFun n (βi.toFun n v))
          dsimp only at hγ1
          rw [hγ1, γi.map_zero] at h2'
          exact h2'
        rcases (hex n).2.2.2 (βi.toFun n v) hγ with ⟨u, hu⟩
        refine ⟨α.toFun n u, ?_⟩
        have h1' := congrFun (congrFun (congrArg GradedF2Hom.toFun hc1) n) u
        have hβ2 := congrFun (congrFun (congrArg GradedF2Hom.toFun h4) n) v
        dsimp only at h1' hβ2
        rw [← h1', hu, hβ2]
    exact_shift := fun h n => h (n + 1)
    exact_unshift := fun h n => h (n - 1)
    exact_zero_zero := fun h => ext fun n u => by
      rcases (h n).2.2.2 u (funext fun i => Fin.elim0 i) with ⟨_, hw⟩
      exact hw
    exact_zero_left := fun {X Y} {u} h => by
      have hinj : ∀ n a b, u.toFun n a = u.toFun n b → a = b := fun n a b hab => by
        have hxor : u.toFun n (fun i => xor (a i) (b i)) = (fun _ => false) := by
          rw [u.map_add, hab]
          funext j; cases u.toFun n b j <;> rfl
        rcases (h n).2.2.2 _ hxor with ⟨_, hz⟩
        funext i
        have hi := congrFun hz i
        dsimp only at hi
        cases ha : a i <;> cases hb : b i <;> rw [ha, hb] at hi <;> first | rfl | cases hi
      let invFun : ∀ n, (Fin (Y n) → Bool) → (Fin (X n) → Bool) :=
        fun n w => Classical.choose ((h n).2.1 w)
      have hrinv : ∀ n w, u.toFun n (invFun n w) = w :=
        fun n w => Classical.choose_spec ((h n).2.1 w)
      have hlinv : ∀ n a, invFun n (u.toFun n a) = a :=
        fun n a => hinj n _ _ (hrinv n (u.toFun n a))
      refine ⟨⟨invFun,
        fun n => hinj n _ _ (by rw [hrinv, u.map_zero]),
        fun n w₁ w₂ => hinj n _ _ (by rw [hrinv, u.map_add, hrinv, hrinv])⟩,
        ext fun n a => hlinv n a,
        ext fun n w => hrinv n w⟩
    exact_zero_right := fun {X Y} {u} h => by
      have hsurj : ∀ n w, ∃ a, u.toFun n a = w :=
        fun n w => (h n).2.2.2 w (funext fun i => Fin.elim0 i)
      let invFun : ∀ n, (Fin (Y n) → Bool) → (Fin (X n) → Bool) :=
        fun n w => Classical.choose (hsurj n w)
      have hrinv : ∀ n w, u.toFun n (invFun n w) = w :=
        fun n w => Classical.choose_spec (hsurj n w)
      have hlinv : ∀ n a, invFun n (u.toFun n a) = a :=
        fun n a => (h n).1 _ _ (hrinv n (u.toFun n a))
      refine ⟨⟨invFun,
        fun n => (h n).1 _ _ (by rw [hrinv, u.map_zero]),
        fun n w₁ w₂ => (h n).1 _ _ (by rw [hrinv, u.map_add, hrinv, hrinv])⟩,
        ext fun n a => hlinv n a,
        ext fun n w => hrinv n w⟩ }

/-! ## Section 5: Campbell's Subtractive Waldhausen Axioms Under Test -/

/-- Campbell's base-change axiom for subtraction sequences: pulling back any subtraction sequence
`A --i--> B <--j-- C` along any exact functor `f : E → B` yields a subtraction sequence
`A ×_B E --snd--> E <--snd-- C ×_B E`. -/
def SatisfiesSubSeqBaseChange : Prop :=
  ∀ {A B C E : StableCat} (i : ExactFunctor A B) (j : ExactFunctor C B) (f : ExactFunctor E B),
    IsSubtractionSeq i j →
    IsSubtractionSeq (pbSnd i f) (pbSnd j f)

/-- Campbell's complement-functoriality axiom on pullback squares of cofibrations (restricted to
pullback squares of the form `(0 → E, 0 → E, f, i)`): given a subtraction sequence
`A --i--> B <--j-- C` and a cofibration `f : E → B` whose pullback with `i` is equivalent to
`ZeroCat` (so the complement of `0 → E` is `id : E → E`), there exists an induced exact functor
`g : E → C` making `j ∘ g ≅ f` commute. -/
def SatisfiesCofibPullbackComplement : Prop :=
  ∀ {A B C E : StableCat} (i : ExactFunctor A B) (j : ExactFunctor C B) (f : ExactFunctor E B),
    IsSubtractionSeq i j →
    IsCofibration f →
    IsEquiv (zeroFunctor (IsoPullback i f) ZeroCat) →
    ∃ g : ExactFunctor E C, FunctorEquiv (ExactFunctor.comp j g) f

/-! ## Main Theorem -/

/-- Complete resolution of MathOverflow 429229:
1. Positive axioms that hold on `StableCat`:
   - `IsEquiv`, `IsCofibration`, and `IsFibration` contain all equivalences and are closed under
     composition;
   - direct sums `A → A ⊕ B ← B` are subtraction sequences;
   - every subtraction sequence `A --i--> B <--j-- C` satisfies the prompt's cofiber
     characterization (`jL` is the categorical cofiber of `i`, and `iR` is the categorical cofiber
     of `j`).
2. Universal counterexample construction in `ArrowCat D`:
   - for every `D : StableCat`, `arrowI2 D` is a cofibration, `arrowJ1 D` is a fibration,
     `arrowDiag D` is a cofibration, and `D --i₂--> ArrowCat D <--j₁-- D` is a subtraction
     sequence;
   - the 2-categorical pullbacks of both `arrowI2 D` and `arrowJ1 D` along `arrowDiag D` are
     equivalent to `ZeroCat`;
   - whenever `HasNonzeroObj D`, the base-changed sequence along `arrowDiag D` is NOT a
     subtraction sequence, and no exact functor `g : D → D` satisfies `arrowJ1 D ∘ g ≅ arrowDiag D`.
3. Concrete non-degenerate witness (`GradedF2Vec`) and unconditional refutation:
   - `HasNonzeroObj GradedF2Vec`;
   - `¬ SatisfiesSubSeqBaseChange` and `¬ SatisfiesCofibPullbackComplement`. -/
theorem main :
    (∀ (A B : StableCat) (F : ExactFunctor A B),
      IsEquiv F → IsCofibration F ∧ IsFibration F) ∧
    (∀ (A B C : StableCat) (F : ExactFunctor A B) (G : ExactFunctor B C),
      IsCofibration F → IsCofibration G → IsCofibration (ExactFunctor.comp G F)) ∧
    (∀ (A B C : StableCat) (F : ExactFunctor A B) (G : ExactFunctor B C),
      IsFibration F → IsFibration G → IsFibration (ExactFunctor.comp G F)) ∧
    (∀ (A B : StableCat), IsSubtractionSeq (prodInl A B) (prodInr A B)) ∧
    (∀ (A B C : StableCat) (i : ExactFunctor A B) (j : ExactFunctor C B),
      IsSubtractionSeq i j →
      ∃ (iR : ExactFunctor B A) (jL : ExactFunctor B C),
        Nonempty (Adjunction i iR) ∧ Nonempty (Adjunction jL j) ∧
        IsCofiberOf i jL ∧ IsCofiberOf j iR) ∧
    (∀ D : StableCat,
      IsCofibration (arrowI2 D) ∧ IsFibration (arrowJ1 D) ∧ IsCofibration (arrowDiag D) ∧
      IsSubtractionSeq (arrowI2 D) (arrowJ1 D)) ∧
    (∀ D : StableCat,
      IsEquiv (zeroFunctor (IsoPullback (arrowI2 D) (arrowDiag D)) ZeroCat) ∧
      IsEquiv (zeroFunctor (IsoPullback (arrowJ1 D) (arrowDiag D)) ZeroCat)) ∧
    (∀ D : StableCat, HasNonzeroObj D →
      ¬ IsSubtractionSeq (pbSnd (arrowI2 D) (arrowDiag D)) (pbSnd (arrowJ1 D) (arrowDiag D)) ∧
      ¬ (∃ g : ExactFunctor D D, FunctorEquiv (ExactFunctor.comp (arrowJ1 D) g) (arrowDiag D))) ∧
    HasNonzeroObj GradedF2Vec ∧
    ¬ SatisfiesSubSeqBaseChange ∧
    ¬ SatisfiesCofibPullbackComplement := by
  sorry

end OMA.S_mo_429229
