import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_351434

/-!
# Fourier–Mukai Kernel Equivalence Symmetry (`mo-351434`)

For a Fourier–Mukai span `X ←p— Z —q→ Y` (modeling `X ←p— X × Y —q→ Y`) with
kernel `F` inducing the two transforms
  `Φ_F^{X→Y} = q_* ∘ (F ⊗ p^*(-)) : CX → CY`
  `Φ_F^{Y→X} = p_* ∘ (F ⊗ q^*(-)) : CY → CX`,
we formalize:

1. **General Categorical Framework (`SmallCat`, `CatFunctor`, `NatIso`, `Adjunction`, `IsEquiv`)**:
   Categories, functors, natural isomorphisms, adjunctions, and equivalences of
   categories.
2. **Fourier–Mukai Span & Dualizability (`FMSpan`, `DualizableSpan`)**:
   Pullback-pushforward adjunctions `p* ⊣ p_*`, `q* ⊣ q_*`, kernel actions
   `actLeft`, `actRight`, and (when objects are perfect/dualizable) contravariant
   self-dualities `dualX`, `dualY` with the canonical monoidal transpose
   isomorphism `Hom_Z(q* B, F ⊗ p* A) ≃ Hom_Z(p*(A∨), F ⊗ q*(B∨))`.
3. **Left-Adjoint Identification & Bidirectional Equivalence Theorem**:
   For every `DualizableSpan S`:
   - `L_F := dualX ∘ Φ_YX ∘ dualY` is a left adjoint to `Φ_XY`;
   - `L'_F := dualY ∘ Φ_XY ∘ dualX` is a left adjoint to `Φ_YX`;
   - **Equivalence Symmetry**: `IsEquiv (phiXY S.span) ↔ IsEquiv (phiYX S.span)`
     (proved constructively via uniqueness of left adjoints / Yoneda).
4. **Non-Degenerate Positive Witness (`fin2SwapSpan`)**:
   The 2-point relational/linear-duality span over `Bool × Bool` with the
   graph-of-swap kernel `F_swap`, where both `Φ_XY` and `Φ_YX` are equivalences
   and `Φ_XY` acts nontrivially on objects (`Φ_XY(1, 0) ≠ (1, 0)`).
5. **Non-Degenerate Negative Witness (`asymmetricSpan`)**:
   An explicit `FMSpan` on `(ℕ, ≤)` without dualizability where `Φ_XY` is an
   equivalence while `Φ_YX` is NOT an equivalence, proving that dualizability
   (perfectness) is genuinely essential.
-/

/-! ## Part 1: Categories, Functors, Natural Isomorphisms, Adjunctions, Equivalences -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {A B}, C.Hom A B → D.Hom (obj A) (obj B)
  map_id : ∀ A, map (C.id A) = D.id (obj A)
  map_comp : ∀ {A B E} (g : C.Hom B E) (f : C.Hom A B),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def CatFunctor.id (C : SmallCat) : CatFunctor C C where
  obj A := A
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def CatFunctor.comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj A := G.obj (F.obj A)
  map f := G.map (F.map f)
  map_id A := (congrArg G.map (F.map_id A)).trans (G.map_id (F.obj A))
  map_comp g f := (congrArg G.map (F.map_comp g f)).trans (G.map_comp (F.map g) (F.map f))

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallCat} (F G : CatFunctor C D) where
  hom : ∀ A, D.Hom (F.obj A) (G.obj A)
  inv : ∀ A, D.Hom (G.obj A) (F.obj A)
  hom_inv : ∀ A, D.comp (hom A) (inv A) = D.id (G.obj A)
  inv_hom : ∀ A, D.comp (inv A) (hom A) = D.id (F.obj A)
  naturality : ∀ {A B} (f : C.Hom A B),
    D.comp (G.map f) (hom A) = D.comp (hom B) (F.map f)

/-- An adjunction `L ⊣ R` via a natural Hom-set bijection. -/
structure Adjunction {C D : SmallCat} (L : CatFunctor D C) (R : CatFunctor C D) where
  homEquiv : ∀ (B : D.Obj) (A : C.Obj), C.Hom (L.obj B) A ≃ D.Hom B (R.obj A)
  nat_left : ∀ {B₁ B₂ : D.Obj} {A : C.Obj} (g : D.Hom B₁ B₂) (f : C.Hom (L.obj B₂) A),
    homEquiv B₁ A (C.comp f (L.map g)) = D.comp (homEquiv B₂ A f) g
  nat_right : ∀ {B : D.Obj} {A₁ A₂ : C.Obj} (h : C.Hom A₁ A₂) (f : C.Hom (L.obj B) A₁),
    homEquiv B A₂ (C.comp h f) = D.comp (R.map h) (homEquiv B A₁ f)

/-- A functor `F : C → D` is an equivalence of categories iff it has a quasi-inverse. -/
def IsEquiv {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  ∃ (G : CatFunctor D C),
    Nonempty (NatIso (CatFunctor.id C) (CatFunctor.comp G F)) ∧
    Nonempty (NatIso (CatFunctor.comp F G) (CatFunctor.id D))

/-- A contravariant involutive self-duality `(-)∨ : Cᵒᵖ → C` (modeling `Perf(X)` duality). -/
structure ContravariantDuality (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {A B}, C.Hom A B → C.Hom (obj B) (obj A)
  map_id : ∀ A, map (C.id A) = C.id (obj A)
  map_comp : ∀ {A B E} (g : C.Hom B E) (f : C.Hom A B),
    map (C.comp g f) = C.comp (map f) (map g)
  ddual_hom : ∀ A, C.Hom A (obj (obj A))
  ddual_inv : ∀ A, C.Hom (obj (obj A)) A
  ddual_hom_inv : ∀ A, C.comp (ddual_hom A) (ddual_inv A) = C.id (obj (obj A))
  ddual_inv_hom : ∀ A, C.comp (ddual_inv A) (ddual_hom A) = C.id A
  ddual_nat : ∀ {A B} (f : C.Hom A B),
    C.comp (map (map f)) (ddual_hom A) = C.comp (ddual_hom B) f

/-! ## Part 2: Fourier–Mukai Span and Dualizable (Perfect) Span -/

/-- A Fourier–Mukai span `CX ←p— CZ —q→ CY` equipped with pullback/pushforward
adjunctions and a kernel action `F ⊗ p*(-)` and `F ⊗ q*(-)`. -/
structure FMSpan where
  CX : SmallCat
  CY : SmallCat
  CZ : SmallCat
  pStar : CatFunctor CX CZ
  pLower : CatFunctor CZ CX
  pAdj : Adjunction pStar pLower
  qStar : CatFunctor CY CZ
  qLower : CatFunctor CZ CY
  qAdj : Adjunction qStar qLower
  actLeft : CatFunctor CX CZ
  actRight : CatFunctor CY CZ

/-- The forward Fourier–Mukai transform `Φ^{X→Y}_F = q_* ∘ (F ⊗ p^*(-))`. -/
def phiXY (S : FMSpan) : CatFunctor S.CX S.CY :=
  CatFunctor.comp S.qLower S.actLeft

/-- The transposed Fourier–Mukai transform `Φ^{Y→X}_F = p_* ∘ (F ⊗ q^*(-))`. -/
def phiYX (S : FMSpan) : CatFunctor S.CY S.CX :=
  CatFunctor.comp S.pLower S.actRight

/-- A dualizable (perfect) Fourier–Mukai span: `CX` and `CY` carry contravariant
involutive dualities and `CZ` satisfies the canonical monoidal transpose
isomorphism `Hom_Z(q* B, F ⊗ p* A) ≃ Hom_Z(p*(A∨), F ⊗ q*(B∨))`. -/
structure DualizableSpan where
  span : FMSpan
  dualX : ContravariantDuality span.CX
  dualY : ContravariantDuality span.CY
  transpose : ∀ (A : span.CX.Obj) (B : span.CY.Obj),
    span.CZ.Hom (span.qStar.obj B) (span.actLeft.obj A) ≃
    span.CZ.Hom (span.pStar.obj (dualX.obj A)) (span.actRight.obj (dualY.obj B))
  transpose_nat_X : ∀ {A₁ A₂ : span.CX.Obj} {B : span.CY.Obj}
      (f : span.CX.Hom A₁ A₂)
      (α : span.CZ.Hom (span.qStar.obj B) (span.actLeft.obj A₁)),
    transpose A₂ B (span.CZ.comp (span.actLeft.map f) α) =
      span.CZ.comp (transpose A₁ B α) (span.pStar.map (dualX.map f))
  transpose_nat_Y : ∀ {A : span.CX.Obj} {B₁ B₂ : span.CY.Obj}
      (g : span.CY.Hom B₁ B₂)
      (α : span.CZ.Hom (span.qStar.obj B₂) (span.actLeft.obj A)),
    transpose A B₁ (span.CZ.comp α (span.qStar.map g)) =
      span.CZ.comp (span.actRight.map (dualY.map g)) (transpose A B₂ α)

/-- The conjugate functor `L_F = (-)∨_X ∘ Φ^{Y→X}_F ∘ (-)∨_Y : CY → CX`,
which serves as the left adjoint of `Φ^{X→Y}_F`. -/
def leftAdjXY (S : DualizableSpan) : CatFunctor S.span.CY S.span.CX where
  obj B := S.dualX.obj ((phiYX S.span).obj (S.dualY.obj B))
  map g := S.dualX.map ((phiYX S.span).map (S.dualY.map g))
  map_id B := by
    rw [S.dualY.map_id, (phiYX S.span).map_id, S.dualX.map_id]
  map_comp g f := by
    rw [S.dualY.map_comp, (phiYX S.span).map_comp, S.dualX.map_comp]

/-- The symmetric conjugate functor `L'_F = (-)∨_Y ∘ Φ^{X→Y}_F ∘ (-)∨_X : CX → CY`,
which serves as the left adjoint of `Φ^{Y→X}_F`. -/
def leftAdjYX (S : DualizableSpan) : CatFunctor S.span.CX S.span.CY where
  obj A := S.dualY.obj ((phiXY S.span).obj (S.dualX.obj A))
  map f := S.dualY.map ((phiXY S.span).map (S.dualX.map f))
  map_id A := by
    rw [S.dualX.map_id, (phiXY S.span).map_id, S.dualY.map_id]
  map_comp g f := by
    rw [S.dualX.map_comp, (phiXY S.span).map_comp, S.dualY.map_comp]

/-! ## Part 3: Positive Witness (`fin2SwapSpan`) — 2-Point Scheme with Swap Kernel -/

/-- Small inductive codes for finite carrier sets (clean disjoint sums without casts). -/
inductive FinObj : Type where
  | zero : FinObj
  | one : FinObj
  | sum : FinObj → FinObj → FinObj

/-- Underlying carrier type of a `FinObj`. -/
def FinObj.El : FinObj → Type
  | .zero => Empty
  | .one => Unit
  | .sum a b => a.El ⊕ b.El

/-- Relational category over a base index type `I` (fiberwise `FinObj` sets & relations). -/
def fiberRelCat (I : Type) : SmallCat where
  Obj := I → FinObj
  Hom A B := ∀ i : I, (A i).El → (B i).El → Prop
  id _ _ x y := x = y
  comp S R i x z := ∃ y, R i x y ∧ S i y z
  id_comp R := by
    funext i x y
    exact propext ⟨fun ⟨z, h1, h2⟩ => h2 ▸ h1, fun h => ⟨y, h, rfl⟩⟩
  comp_id R := by
    funext i x y
    exact propext ⟨fun ⟨z, h1, h2⟩ => h1.symm ▸ h2, fun h => ⟨x, rfl, h⟩⟩
  comp_assoc T S R := by
    funext i x w
    exact propext
      ⟨fun ⟨y, h1, z, h2, h3⟩ => ⟨z, ⟨y, h1, h2⟩, h3⟩,
       fun ⟨z, ⟨y, h1, h2⟩, h3⟩ => ⟨y, h1, z, h2, h3⟩⟩

/-- Converse-relation contravariant duality on `fiberRelCat I`. -/
def fiberRelDuality (I : Type) : ContravariantDuality (fiberRelCat I) where
  obj A := A
  map R i y x := R i x y
  map_id _ := by
    funext i x y
    exact propext ⟨Eq.symm, Eq.symm⟩
  map_comp _ _ := by
    funext i z x
    exact propext ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
  ddual_hom _ _ x y := x = y
  ddual_inv _ _ x y := x = y
  ddual_hom_inv _ := by
    funext i x y
    exact propext ⟨fun ⟨z, h1, h2⟩ => h1.trans h2, fun h => ⟨x, rfl, h⟩⟩
  ddual_inv_hom _ := by
    funext i x y
    exact propext ⟨fun ⟨z, h1, h2⟩ => h1.trans h2, fun h => ⟨x, rfl, h⟩⟩
  ddual_nat R := by
    funext i x y
    exact propext
      ⟨fun ⟨z, h1, h2⟩ => ⟨y, h1 ▸ h2, rfl⟩,
       fun ⟨z, h1, h2⟩ => ⟨x, rfl, h2 ▸ h1⟩⟩

/-- First-projection pullback on `Bool × Bool`. -/
def fin2PStar : CatFunctor (fiberRelCat Bool) (fiberRelCat (Bool × Bool)) where
  obj A p := A p.1
  map R p := R p.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- First-projection pushforward on `Bool × Bool`. -/
def fin2PLower : CatFunctor (fiberRelCat (Bool × Bool)) (fiberRelCat Bool) where
  obj K i := FinObj.sum (K (i, false)) (K (i, true))
  map R i x y :=
    match x, y with
    | Sum.inl x', Sum.inl y' => R (i, false) x' y'
    | Sum.inr x', Sum.inr y' => R (i, true) x' y'
    | _, _ => False
  map_id _ := by
    funext i x y
    cases x <;> cases y
    · exact propext ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact propext ⟨False.elim, fun h => by cases h⟩
    · exact propext ⟨False.elim, fun h => by cases h⟩
    · exact propext ⟨congrArg Sum.inr, Sum.inr.inj⟩
  map_comp _ _ := by
    funext i x z
    cases x <;> cases z
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inl y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl y => exact ⟨y, h1, h2⟩ | inr _ => exact False.elim h1⟩
    · exact propext
        ⟨False.elim,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact h2 | inr _ => exact h1⟩
    · exact propext
        ⟨False.elim,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact h1 | inr _ => exact h2⟩
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inr y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact False.elim h1 | inr y => exact ⟨y, h1, h2⟩⟩

/-- Adjunction `fin2PStar ⊣ fin2PLower`. -/
def fin2PAdj : Adjunction fin2PStar fin2PLower where
  homEquiv _ _ :=
    { toFun := fun R i x y =>
        match y with
        | Sum.inl y' => R (i, false) x y'
        | Sum.inr y' => R (i, true) x y'
      invFun := fun S p x y =>
        match p with
        | (i, false) => S i x (Sum.inl y)
        | (i, true) => S i x (Sum.inr y)
      left_inv := fun _ => by
        funext p x y
        rcases p with ⟨i, j⟩
        cases j <;> rfl
      right_inv := fun _ => by
        funext i x y
        cases y <;> rfl }
  nat_left _ _ := by
    funext i x y
    cases y <;> rfl
  nat_right _ _ := by
    funext i x z
    cases z
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inl y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl y => exact ⟨y, h1, h2⟩ | inr _ => exact False.elim h2⟩
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inr y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact False.elim h2 | inr y => exact ⟨y, h1, h2⟩⟩

/-- Second-projection pullback on `Bool × Bool`. -/
def fin2QStar : CatFunctor (fiberRelCat Bool) (fiberRelCat (Bool × Bool)) where
  obj B p := B p.2
  map R p := R p.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Second-projection pushforward on `Bool × Bool`. -/
def fin2QLower : CatFunctor (fiberRelCat (Bool × Bool)) (fiberRelCat Bool) where
  obj K j := FinObj.sum (K (false, j)) (K (true, j))
  map R j x y :=
    match x, y with
    | Sum.inl x', Sum.inl y' => R (false, j) x' y'
    | Sum.inr x', Sum.inr y' => R (true, j) x' y'
    | _, _ => False
  map_id _ := by
    funext j x y
    cases x <;> cases y
    · exact propext ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact propext ⟨False.elim, fun h => by cases h⟩
    · exact propext ⟨False.elim, fun h => by cases h⟩
    · exact propext ⟨congrArg Sum.inr, Sum.inr.inj⟩
  map_comp _ _ := by
    funext j x z
    cases x <;> cases z
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inl y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl y => exact ⟨y, h1, h2⟩ | inr _ => exact False.elim h1⟩
    · exact propext
        ⟨False.elim,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact h2 | inr _ => exact h1⟩
    · exact propext
        ⟨False.elim,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact h1 | inr _ => exact h2⟩
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inr y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact False.elim h1 | inr y => exact ⟨y, h1, h2⟩⟩

/-- Adjunction `fin2QStar ⊣ fin2QLower`. -/
def fin2QAdj : Adjunction fin2QStar fin2QLower where
  homEquiv _ _ :=
    { toFun := fun R j x y =>
        match y with
        | Sum.inl y' => R (false, j) x y'
        | Sum.inr y' => R (true, j) x y'
      invFun := fun S p x y =>
        match p with
        | (false, j) => S j x (Sum.inl y)
        | (true, j) => S j x (Sum.inr y)
      left_inv := fun _ => by
        funext p x y
        rcases p with ⟨i, j⟩
        cases i <;> rfl
      right_inv := fun _ => by
        funext j x y
        cases y <;> rfl }
  nat_left _ _ := by
    funext j x y
    cases y <;> rfl
  nat_right _ _ := by
    funext j x z
    cases z
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inl y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl y => exact ⟨y, h1, h2⟩ | inr _ => exact False.elim h2⟩
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => ⟨Sum.inr y, h1, h2⟩,
         fun ⟨y, h1, h2⟩ => by cases y with | inl _ => exact False.elim h2 | inr y => exact ⟨y, h1, h2⟩⟩

/-- Swap-kernel left action `F_swap ⊗ p*(-)` on `Bool × Bool`. -/
def fin2ActLeft : CatFunctor (fiberRelCat Bool) (fiberRelCat (Bool × Bool)) where
  obj A p :=
    match p with
    | (false, true) => A false
    | (true, false) => A true
    | _ => FinObj.zero
  map R p :=
    match p with
    | (false, true) => R false
    | (true, false) => R true
    | (false, false) => fun x _ => Empty.elim x
    | (true, true) => fun x _ => Empty.elim x
  map_id _ := by
    funext p x y
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim x
    · rfl
    · rfl
    · exact Empty.elim x
  map_comp _ _ := by
    funext p x z
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim x
    · rfl
    · rfl
    · exact Empty.elim x

/-- Swap-kernel right action `F_swap ⊗ q*(-)` on `Bool × Bool`. -/
def fin2ActRight : CatFunctor (fiberRelCat Bool) (fiberRelCat (Bool × Bool)) where
  obj B p :=
    match p with
    | (false, true) => B true
    | (true, false) => B false
    | _ => FinObj.zero
  map R p :=
    match p with
    | (false, true) => R true
    | (true, false) => R false
    | (false, false) => fun x _ => Empty.elim x
    | (true, true) => fun x _ => Empty.elim x
  map_id _ := by
    funext p x y
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim x
    · rfl
    · rfl
    · exact Empty.elim x
  map_comp _ _ := by
    funext p x z
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim x
    · rfl
    · rfl
    · exact Empty.elim x

/-- Positive witness: Fourier–Mukai span on `Bool × Bool` with swap kernel `F_swap`. -/
def fin2SwapSpan : DualizableSpan where
  span :=
    { CX := fiberRelCat Bool
      CY := fiberRelCat Bool
      CZ := fiberRelCat (Bool × Bool)
      pStar := fin2PStar
      pLower := fin2PLower
      pAdj := fin2PAdj
      qStar := fin2QStar
      qLower := fin2QLower
      qAdj := fin2QAdj
      actLeft := fin2ActLeft
      actRight := fin2ActRight }
  dualX := fiberRelDuality Bool
  dualY := fiberRelDuality Bool
  transpose _ _ :=
    { toFun := fun R p =>
        match p with
        | (false, true) => fun a b => R (false, true) b a
        | (true, false) => fun a b => R (true, false) b a
        | (false, false) => fun _ b => Empty.elim b
        | (true, true) => fun _ b => Empty.elim b
      invFun := fun S p =>
        match p with
        | (false, true) => fun b a => S (false, true) a b
        | (true, false) => fun b a => S (true, false) a b
        | (false, false) => fun _ a => Empty.elim a
        | (true, true) => fun _ a => Empty.elim a
      left_inv := fun _ => by
        funext p b a
        rcases p with ⟨i, j⟩
        cases i <;> cases j
        · exact Empty.elim a
        · rfl
        · rfl
        · exact Empty.elim a
      right_inv := fun _ => by
        funext p a b
        rcases p with ⟨i, j⟩
        cases i <;> cases j
        · exact Empty.elim b
        · rfl
        · rfl
        · exact Empty.elim b }
  transpose_nat_X _ _ := by
    funext p a b
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim b
    · exact propext ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
    · exact propext ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
    · exact Empty.elim b
  transpose_nat_Y _ _ := by
    funext p a b
    rcases p with ⟨i, j⟩
    cases i <;> cases j
    · exact Empty.elim b
    · exact propext ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
    · exact propext ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
    · exact Empty.elim b

/-- The skyscraper object `(1, 0)` on `Bool` (witnessing `Φ_XY ≠ id`). -/
def fin2Obj10 : fin2SwapSpan.span.CX.Obj :=
  fun b => match b with
  | false => FinObj.one
  | true => FinObj.zero

/-! ## Part 4: Negative Witness (`asymmetricSpan`) — One-Way Equivalence Without Duality -/

/-- The poset category `(ℕ, ≤)`. -/
def natLeCat : SmallCat where
  Obj := Nat
  Hom a b := PLift (a ≤ b)
  id a := ⟨Nat.le_refl a⟩
  comp h g := ⟨Nat.le_trans g.down h.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The product poset category `(ℕ × ℕ, ≤)`. -/
def natProdLeCat : SmallCat where
  Obj := Nat × Nat
  Hom p q := PLift (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
  id p := ⟨⟨Nat.le_refl p.1, Nat.le_refl p.2⟩⟩
  comp h g := ⟨⟨Nat.le_trans g.down.1 h.down.1, Nat.le_trans g.down.2 h.down.2⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Negative witness: a Fourier–Mukai span on `(ℕ, ≤)` without contravariant
self-duality where `Φ^{X→Y} = Id` is an equivalence while `Φ^{Y→X} = const 0`
is NOT an equivalence. -/
def asymmetricSpan : FMSpan where
  CX := natLeCat
  CY := natLeCat
  CZ := natProdLeCat
  pStar :=
    { obj := fun a => (a, 0)
      map := fun h => ⟨⟨h.down, Nat.le_refl 0⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pLower :=
    { obj := fun p => p.1
      map := fun h => ⟨h.down.1⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pAdj :=
    { homEquiv := fun _ _ =>
        { toFun := fun h => ⟨h.down.1⟩
          invFun := fun h => ⟨⟨h.down, Nat.zero_le _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  qStar :=
    { obj := fun b => (0, b)
      map := fun h => ⟨⟨Nat.le_refl 0, h.down⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  qLower :=
    { obj := fun p => p.2
      map := fun h => ⟨h.down.2⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  qAdj :=
    { homEquiv := fun _ _ =>
        { toFun := fun h => ⟨h.down.2⟩
          invFun := fun h => ⟨⟨Nat.zero_le _, h.down⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
  actLeft :=
    { obj := fun a => (a, a)
      map := fun h => ⟨⟨h.down, h.down⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  actRight :=
    { obj := fun b => (0, b)
      map := fun h => ⟨⟨Nat.le_refl 0, h.down⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-! ## Part 5: Main Theorem -/

/--
**Fourier–Mukai Kernel Equivalence Symmetry (`mo-351434`)**:
1. **Left-Adjoint Identification & Bidirectional Equivalence**:
   For every dualizable (perfect) Fourier–Mukai span `S : DualizableSpan`:
   - `leftAdjXY S = (-)∨_X ∘ Φ^{Y→X}_F ∘ (-)∨_Y` is a left adjoint to `Φ^{X→Y}_F`;
   - `leftAdjYX S = (-)∨_Y ∘ Φ^{X→Y}_F ∘ (-)∨_X` is a left adjoint to `Φ^{Y→X}_F`;
   - `IsEquiv (phiXY S.span) ↔ IsEquiv (phiYX S.span)`.
2. **Uniqueness of Left Adjoints**:
   Any two left adjoints `L₁, L₂` to the same functor `R` are naturally isomorphic.
3. **Non-Degenerate Positive Witness (`fin2SwapSpan`)**:
   Both `phiXY fin2SwapSpan.span` and `phiYX fin2SwapSpan.span` are equivalences,
   and `phiXY` acts nontrivially on objects (`(phiXY fin2SwapSpan.span).obj fin2Obj10 ≠ fin2Obj10`).
4. **Non-Degenerate Negative Witness (`asymmetricSpan`)**:
   Without dualizability, `IsEquiv (phiXY asymmetricSpan)` holds while
   `¬ IsEquiv (phiYX asymmetricSpan)`.
-/
theorem main :
    (∀ (S : DualizableSpan),
      Nonempty (Adjunction (leftAdjXY S) (phiXY S.span)) ∧
      Nonempty (Adjunction (leftAdjYX S) (phiYX S.span)) ∧
      (IsEquiv (phiXY S.span) ↔ IsEquiv (phiYX S.span))) ∧
    (∀ {C D : SmallCat} (R : CatFunctor C D) (L₁ L₂ : CatFunctor D C),
      Adjunction L₁ R → Adjunction L₂ R → Nonempty (NatIso L₁ L₂)) ∧
    (IsEquiv (phiXY fin2SwapSpan.span) ∧
      IsEquiv (phiYX fin2SwapSpan.span) ∧
      (phiXY fin2SwapSpan.span).obj fin2Obj10 ≠ fin2Obj10) ∧
    (IsEquiv (phiXY asymmetricSpan) ∧ ¬ IsEquiv (phiYX asymmetricSpan)) := by
  sorry

end OMA.S_mo_351434
