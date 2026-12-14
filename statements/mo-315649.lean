import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 315649:
"Monoidal equivalence of categories of modules in different models of higher algebra"
https://mathoverflow.net/questions/315649

Formalization of the categorical mechanism behind why a strong monoidal equivalence between
models of higher algebra (such as Shipley's equivalence `Mod_A ≃ Mod_{HA}`) preserves the
relative tensor product `M ⊗_A N` (defined as the coequalizer of the two-sided action diagram
`A ⊗ M ⊗ N ⇉ M ⊗ N`), together with a sharp counterexample showing that preserving the
absolute tensor product alone (without preserving coequalizers) is insufficient:
1. **Equivalences Preserve Coequalizers**: Any categorical equivalence `(F ⊣ G)` (modeled by
   an adjunction equivalence `Equiv (D.Hom (F.obj X) Z) (C.Hom X (G.obj Z))` natural in `X`)
   automatically sends any coequalizer `(Q, q)` of a parallel pair `(d₀, d₁)` in `C` to a
   coequalizer `(F.obj Q, F.map q)` of `(F.map d₀, F.map d₁)` in `D`.
2. **Coequalizer Uniqueness up to Canonical Isomorphism**: Any two coequalizers `(Q, q)` and
   `(Q', q')` of the same parallel pair `(d₀, d₁)` are canonically isomorphic via mutually
   inverse morphisms `φ : Q → Q'`, `ψ : Q' → Q` commuting with `q` and `q'`.
3. **Preservation of Relative Tensor Products under Strong Monoidal Equivalence**:
   Given a strict strong monoidal equivalence `E : C ≃^⊗ D`, an `A`-module action pair
   `(d₀, d₁ : A ⊗ M ⊗ N ⇉ M ⊗ N)` in `C` with relative tensor product coequalizer `M ⊗_A N`,
   and any relative tensor product coequalizer `F(M) ⊗_{F(A)} F(N)` in `D`, there is a
   canonical two-sided isomorphism `F(M ⊗_A N) ≅ F(M) ⊗_{F(A)} F(N)` commuting with the
   quotient projections.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **Positive (`BoolMonCat`)**: Concrete non-trivial monoidal category with `≥ 2` distinct
     objects and `≥ 2` distinct morphisms, supporting a non-trivial strong monoidal
     self-equivalence and a concrete coequalizer with `≥ 2` distinct morphisms out of it;
   - **Negative (`diagSquare(X) = X × X` preserves absolute products `×` but NOT coequalizers)**:
     The squaring functor `X ↦ X × X` is strong monoidal (`Equiv ((X × Y) × (X × Y)) ((X × X) × (Y × Y))`),
     yet for the parallel pair `d₀, d₁ : Unit ⇉ Bool` (`false`, `true`), the coequalizer
     in `Type` is `Unit` (`|Unit × Unit| = 1`), whereas the coequalizer of `(d₀ × d₀, d₁ × d₁)`
     on `Bool × Bool` has at least 3 pairwise distinct classes — so there is NO equivalence
     `Equiv (Unit × Unit) (Quot (DiagPairRel))`.
-/

namespace OMA.S_mo_315649

/-- Strict monoidal category (modeling symmetric monoidal categories of spectra / dg-modules). -/
structure StrictMonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  unitObj : Obj

/-- Functor between strict monoidal categories. -/
structure CatFunctor (C D : StrictMonCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Adjunction equivalence `F ⊣ G` (captures equivalences of categories constructively via
natural Hom-set bijections). -/
structure LeftAdjEquiv (C D : StrictMonCat) where
  F : CatFunctor C D
  G : CatFunctor D C
  homEquiv : ∀ (X : C.Obj) (Z : D.Obj), Equiv (D.Hom (F.obj X) Z) (C.Hom X (G.obj Z))
  homEquiv_nat_left : ∀ {X Y : C.Obj} {Z : D.Obj} (u : C.Hom X Y) (k : D.Hom (F.obj Y) Z),
    (homEquiv X Z).toFun (D.comp (F.map u) k) = C.comp u ((homEquiv Y Z).toFun k)

/-- Strict strong monoidal equivalence `C ≃^⊗ D` (a categorical equivalence whose left functor
`F` strictly preserves the absolute tensor product and monoidal unit). -/
structure StrongMonEquiv (C D : StrictMonCat) extends LeftAdjEquiv C D where
  pres_tensorObj : ∀ X Y : C.Obj, F.obj (C.tensorObj X Y) = D.tensorObj (F.obj X) (F.obj Y)
  pres_unitObj : F.obj C.unitObj = D.unitObj

/-- Universal coequalizer of a parallel pair `d₀, d₁ : X ⇉ Y` in `C`:
an object `obj` and morphism `proj : Y → obj` such that `d₀ ∘ proj = d₁ ∘ proj` and
precomposition with `proj` gives an equivalence `Hom(obj, Z) ≃ { h : Hom(Y, Z) // d₀ ∘ h = d₁ ∘ h }`. -/
structure Coequalizer (C : StrictMonCat) {X Y : C.Obj} (d₀ d₁ : C.Hom X Y) where
  obj : C.Obj
  proj : C.Hom Y obj
  coeq_cond : C.comp d₀ proj = C.comp d₁ proj
  univEquiv : ∀ Z : C.Obj,
    Equiv (C.Hom obj Z) { h : C.Hom Y Z // C.comp d₀ h = C.comp d₁ h }
  univEquiv_toFun : ∀ (Z : C.Obj) (u : C.Hom obj Z),
    ((univEquiv Z).toFun u).val = C.comp proj u

/-- Two-sided isomorphism between objects `A, B` in `D` commuting with morphisms `p : Y → A`
and `q : Y → B`. -/
def IsoUnder (D : StrictMonCat) {Y A B : D.Obj} (p : D.Hom Y A) (q : D.Hom Y B) : Prop :=
  ∃ (φ : D.Hom A B) (ψ : D.Hom B A),
    D.comp φ ψ = D.id A ∧ D.comp ψ φ = D.id B ∧ D.comp p φ = q ∧ D.comp q ψ = p

/-- Relative tensor product diagram `A ⊗ (M ⊗ N) ⇉ M ⊗ N` for an `A`-module pair `(M, N)`
in a monoidal category `C`. -/
structure RelTensorDiagram (C : StrictMonCat) where
  ringObj : C.Obj
  leftMod : C.Obj
  rightMod : C.Obj
  actLeft : C.Hom (C.tensorObj ringObj (C.tensorObj leftMod rightMod))
                  (C.tensorObj leftMod rightMod)
  actRight : C.Hom (C.tensorObj ringObj (C.tensorObj leftMod rightMod))
                   (C.tensorObj leftMod rightMod)

/-! ### Concrete Non-Degenerate Positive & Negative Witnesses -/

/-- Concrete non-trivial monoidal category `BoolMonCat`: objects `Bool`, morphisms `Bool`
with `id := true`, `comp := (&&)`, `tensorObj := (&&)`, `unitObj := true`. -/
def BoolMonCat : StrictMonCat where
  Obj := Bool
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := Bool.true_and f
  comp_id f := Bool.and_true f
  comp_assoc f g h := Bool.and_assoc f g h
  tensorObj a b := a && b
  tensorHom f g := f && g
  tensor_id _ _ := rfl
  tensor_comp f₁ g₁ f₂ g₂ := by cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl
  unitObj := true

/-- Identity strong monoidal equivalence on `BoolMonCat`. -/
def boolIdMonEquiv : StrongMonEquiv BoolMonCat BoolMonCat where
  F := { obj := fun x => x, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  G := { obj := fun x => x, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  homEquiv _ _ := Equiv.refl Bool
  homEquiv_nat_left _ _ := rfl
  pres_tensorObj _ _ := rfl
  pres_unitObj := rfl

/-- Concrete coequalizer in `BoolMonCat` for the parallel pair `(true, true) : true ⇉ true`,
having `2` distinct morphisms out of the coequalizer object. -/
def boolTrivCoeq : Coequalizer BoolMonCat (X := true) (Y := true) true true where
  obj := true
  proj := true
  coeq_cond := rfl
  univEquiv _ := {
    toFun := fun u => ⟨true && u, rfl⟩
    invFun := fun h => h.val
    left_inv := fun u => Bool.true_and u
    right_inv := fun h => Subtype.ext (Bool.true_and h.val)
  }
  univEquiv_toFun _ _ := rfl

/-- Relation on `Bool × Bool` identifying only `(false, false)` with `(true, true)` (the image
of `(d₀ × d₀, d₁ × d₁)` where `d₀ () = false`, `d₁ () = true`). -/
inductive DiagPairRel : (Bool × Bool) → (Bool × Bool) → Prop
  | glue : DiagPairRel (false, false) (true, true)

/-- Concrete quotient `Quot DiagPairRel` representing `coeq(d₀ × d₀, d₁ × d₁)` on `Bool × Bool`. -/
def DiagPairCoeq : Type := Quot DiagPairRel

/--
Main theorem answering MathOverflow 315649 (*Monoidal equivalence of categories of modules in
different models of higher algebra*):
1. **Equivalences Preserve Coequalizers**: For any `E : LeftAdjEquiv C D`, any parallel pair
   `d₀, d₁ : X ⇉ Y` in `C`, and any `coeq : Coequalizer C d₀ d₁`, the image
   `(E.F.obj coeq.obj, E.F.map coeq.proj)` is a coequalizer of `(E.F.map d₀, E.F.map d₁)` in `D`.
2. **Coequalizer Uniqueness**: Any two coequalizers `Q₁, Q₂ : Coequalizer D d₀ d₁` are
   canonically isomorphic (`IsoUnder D Q₁.proj Q₂.proj`).
3. **Preservation of Relative Tensor Products under Strong Monoidal Equivalence**:
   Given `E : StrongMonEquiv C D`, a relative tensor diagram `diag : RelTensorDiagram C`
   with coequalizer `Q : Coequalizer C diag.actLeft diag.actRight`, and any coequalizer
   `Q' : Coequalizer D (E.F.map diag.actLeft) (E.F.map diag.actRight)` in `D`, we have
   `IsoUnder D (E.F.map Q.proj) Q'.proj` (i.e., `F(M ⊗_A N) ≅ F(M) ⊗_{F(A)} F(N)`).
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **Positive (`BoolMonCat`)**: `BoolMonCat` has `≥ 2` distinct objects (`false ≠ true`) and
     `boolTrivCoeq` has `≥ 2` distinct outgoing morphisms `BoolMonCat.Hom boolTrivCoeq.obj true`;
   - **Negative (`X ↦ X × X` preserves absolute products `×` but fails to preserve coequalizers)**:
     - For all `X Y : Type`, `Nonempty (Equiv ((X × Y) × (X × Y)) ((X × X) × (Y × Y)))`
       (strong monoidal for the absolute product `×`);
     - Yet `DiagPairCoeq = Quot DiagPairRel` has 3 pairwise distinct classes (`[(false, false)]`,
       `[(false, true)]`, `[(true, false)]`), and there is NO equivalence
       `Equiv (Unit × Unit) DiagPairCoeq`.
-/
theorem main :
    (∀ {C D : StrictMonCat} (E : LeftAdjEquiv C D) {X Y : C.Obj} (d₀ d₁ : C.Hom X Y)
       (Q : Coequalizer C d₀ d₁),
       Nonempty (Coequalizer D (E.F.map d₀) (E.F.map d₁))) ∧
    (∀ {D : StrictMonCat} {X Y : D.Obj} {d₀ d₁ : D.Hom X Y}
       (Q₁ Q₂ : Coequalizer D d₀ d₁),
       IsoUnder D Q₁.proj Q₂.proj) ∧
    (∀ {C D : StrictMonCat} (E : StrongMonEquiv C D) (diag : RelTensorDiagram C)
       (Q : Coequalizer C diag.actLeft diag.actRight)
       (Q' : Coequalizer D (E.F.map diag.actLeft) (E.F.map diag.actRight)),
       IsoUnder D (E.F.map Q.proj) Q'.proj) ∧
    ((∃ X Y : BoolMonCat.Obj, X ≠ Y) ∧
     (∃ u v : BoolMonCat.Hom boolTrivCoeq.obj true, u ≠ v) ∧
     (∀ X Y : Type, Nonempty (Equiv ((X × Y) × (X × Y)) ((X × X) × (Y × Y)))) ∧
     (Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (false, true) ∧
      Quot.mk DiagPairRel (false, true) ≠ Quot.mk DiagPairRel (true, false) ∧
      Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (true, false)) ∧
     ¬ Nonempty (Equiv (Unit × Unit) DiagPairCoeq)) := by
  sorry

end OMA.S_mo_315649
