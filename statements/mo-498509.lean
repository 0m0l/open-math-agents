import Mathlib.Logic.Basic

/-!
# MathOverflow 498509: On the morphism from Proposition 3.1.9(iii) in Kashiwara–Schapira

Given a Cartesian square of spaces
```
  Y' --f'--> X'
  |          |
  g'         g
  v          v
  Y  ---f--> X
```
with adjunctions `f_! ⊣ f^!` and `f'_! ⊣ (f')^!` and proper base-change isomorphism
`β : g⁻¹ ∘ f_! ≅ f'_! ∘ (g')⁻¹`, Kashiwara–Schapira (Proposition 3.1.9(iii)) construct
the mate morphism
  `μ(β⁻¹) : (g')⁻¹ ∘ f^! ⟹ (f')^! ∘ g⁻¹`
as the composite
  `(g')⁻¹ f^! —η_{f'}→ (f')^! f'_! (g')⁻¹ f^! —(f')^! β⁻¹ f^!→ (f')^! g⁻¹ f_! f^! —(f')^! g⁻¹ ε_f→ (f')^! g⁻¹`.

We formalize from first principles:
1. **Naturality and Universal Characterization**: `μ(γ)` is natural and uniquely
   characterized by its `f'_! ⊣ (f')^!` adjunction transpose being `(g⁻¹ * ε_f) ∘ (γ * f^!)`.
2. **Counterexample in General and on the Constant Sheaf**: For the closed immersion
   `i : {c} ↪ S` into the locally compact Sierpiński space `S = {o, c}` with Cartesian
   square `f = g = i`, `f' = g' = id`, the proper base-change isomorphism `i⁻¹ ∘ i_! ≅ id`
   yields `μ_F : ker(r) ↪ F_c`, which fails to be an isomorphism on the constant sheaf
   `ℤ_S = (ℤ, ℤ, id_ℤ)`.
3. **Étale / Local Diffeomorphism Resolution**: When `g⁻¹` and `(g')⁻¹` admit left adjoints
   `g_! ⊣ g⁻¹` and `g'_! ⊣ (g')⁻¹` (as for local diffeomorphisms where `g⁻¹ ≅ g^!`) and `γ`
   is the Beck–Chevalley base-change morphism of a commuting-square isomorphism
   `α : g_! ∘ f'_! ≅ f_! ∘ g'_!`, the Kashiwara–Schapira morphism `μ(γ)` coincides
   identically with the canonical right-adjoint mate isomorphism `α^∨ : (g')⁻¹ f^! ≅ (f')^! g⁻¹`
   and is therefore a natural isomorphism with explicit two-sided inverse.
4. **Vertical Pasting Functoriality**: Under vertical composition `f ∘ h` of Cartesian
   squares, `μ` respects pasting of base-change morphisms and preserves natural isomorphisms.
-/

namespace OMA.S_mo_498509

/-! ### Part 1: Locally Small Categories, Functors, Natural Transformations, and Adjunctions -/

/-- A locally small category (`Obj : Type 1`, `Hom : Obj → Obj → Type`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between locally small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on a category `C`. -/
def idFunctor (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation `F ⟹ G`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A natural isomorphism `F ≅ G`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- An adjunction `L ⊣ R` specified by unit, counit, and the two triangle identities. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  unit : NatTrans (idFunctor C) (compFunctor R L)
  counit : NatTrans (compFunctor L R) (idFunctor D)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit.app (L.obj X)) (L.map (unit.app X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (R.map (counit.app Y)) (unit.app (R.obj Y)) = C.id (R.obj Y)

/-! ### Part 2: The Kashiwara–Schapira Proposition 3.1.9(iii) Morphism -/

/-- Component at `X : CX.Obj` of the Kashiwara–Schapira Proposition 3.1.9(iii) morphism
`(g')⁻¹ ∘ f^! ⟹ (f')^! ∘ g⁻¹` associated to a base-change natural transformation
`γ : f'_! ∘ (g')⁻¹ ⟹ g⁻¹ ∘ f_!` (typically `γ = β⁻¹`). -/
def ksMorphismApp
    {CX CY CX' CY' : Cat}
    {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
    (adj_f : Adjunction f_shriek f_upper)
    {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
    (adj_f' : Adjunction f'_shriek f'_upper)
    {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (X : CX.Obj) :
    CY'.Hom (g'_inv.obj (f_upper.obj X)) (f'_upper.obj (g_inv.obj X)) :=
  CY'.comp
    (f'_upper.map (g_inv.map (adj_f.counit.app X)))
    (CY'.comp
      (f'_upper.map (γ.app (f_upper.obj X)))
      (adj_f'.unit.app (g'_inv.obj (f_upper.obj X))))

/-- Component of the Beck–Chevalley base-change morphism `f'_! ∘ (g')⁻¹ ⟹ g⁻¹ ∘ f_!`
induced by a commuting-square morphism `α : g_! ∘ f'_! ⟹ f_! ∘ g'_!` when `g_! ⊣ g⁻¹`
and `g'_! ⊣ (g')⁻¹`. -/
def bcBaseChangeApp
    {CX CY CX' CY' : Cat}
    {f_shriek : Functor CY CX} {f'_shriek : Functor CY' CX'}
    {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
    (adj_g : Adjunction g_shriek g_inv)
    {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
    (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    (Y : CY.Obj) :
    CX'.Hom (f'_shriek.obj (g'_inv.obj Y)) (g_inv.obj (f_shriek.obj Y)) :=
  CX'.comp
    (g_inv.map (f_shriek.map (adj_g'.counit.app Y)))
    (CX'.comp
      (g_inv.map (α.app (g'_inv.obj Y)))
      (adj_g.unit.app (f'_shriek.obj (g'_inv.obj Y))))

/-- Component of the canonical right-adjoint mate `(g')⁻¹ ∘ f^! ⟹ (f')^! ∘ g⁻¹`
associated to `α : g_! ∘ f'_! ⟹ f_! ∘ g'_!` via the composite adjunctions
`(g_! ∘ f'_!) ⊣ ((f')^! ∘ g⁻¹)` and `(f_! ∘ g'_!) ⊣ ((g')⁻¹ ∘ f^!)`. -/
def canonicalRightMateApp
    {CX CY CX' CY' : Cat}
    {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
    (adj_f : Adjunction f_shriek f_upper)
    {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
    (adj_f' : Adjunction f'_shriek f'_upper)
    {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
    (adj_g : Adjunction g_shriek g_inv)
    {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
    (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatTrans (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    (X : CX.Obj) :
    CY'.Hom (g'_inv.obj (f_upper.obj X)) (f'_upper.obj (g_inv.obj X)) :=
  CY'.comp
    (f'_upper.map (g_inv.map (CX.comp (adj_f.counit.app X)
      (f_shriek.map (adj_g'.counit.app (f_upper.obj X))))))
    (CY'.comp
      (f'_upper.map (g_inv.map (α.app (g'_inv.obj (f_upper.obj X)))))
      (CY'.comp
        (f'_upper.map (adj_g.unit.app (f'_shriek.obj (g'_inv.obj (f_upper.obj X)))))
        (adj_f'.unit.app (g'_inv.obj (f_upper.obj X)))))

/-! ### Part 3: Sheaves of Abelian Groups on the Sierpiński Space `S = {o, c}` -/

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_zero : toFun A.zero = B.zero

/-- The category of abelian groups (sheaves on the one-point space `{c}`). -/
def AbCat : Cat where
  Obj := AbGrp
  Hom := AbHom
  id := fun A => ⟨fun a => a, fun _ _ => rfl, rfl⟩
  comp := fun g f => ⟨fun a => g.toFun (f.toFun a),
    fun a b => by rw [f.map_add, g.map_add],
    by rw [f.map_zero, g.map_zero]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The additive group of integers `ℤ`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg

/-- The trivial abelian group `{0}`. -/
def zeroAbGrp : AbGrp where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl

/-- The kernel subgroup `ker(r) = { a ∈ A | r(a) = 0 }`. -/
def kerAbGrp {A B : AbGrp} (r : AbHom A B) : AbGrp where
  Carrier := { a : A.Carrier // r.toFun a = B.zero }
  zero := ⟨A.zero, r.map_zero⟩
  add := fun x y => ⟨A.add x.1 y.1, by rw [r.map_add, x.2, y.2, B.zero_add]⟩
  neg := fun x => ⟨A.neg x.1, by
    have h1 : B.add (r.toFun x.1) (r.toFun (A.neg x.1)) = B.zero := by
      rw [← r.map_add, A.add_neg, r.map_zero]
    rw [x.2, B.zero_add] at h1
    exact h1⟩
  add_assoc := fun a b c => Subtype.ext (A.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (A.zero_add a.1)
  add_comm := fun a b => Subtype.ext (A.add_comm a.1 b.1)
  add_neg := fun a => Subtype.ext (A.add_neg a.1)

/-- A sheaf of abelian groups on the Sierpiński space `S = {o, c}` (`{o}` open, `{c}` closed):
equivalently a restriction homomorphism `res : F_c → F_o` from the closed stalk (global sections)
to the open stalk. -/
structure SierpSheaf where
  stalkC : AbGrp
  stalkO : AbGrp
  res : AbHom stalkC stalkO

/-- A morphism of sheaves on the Sierpiński space `S = {o, c}`. -/
structure SierpHom (F G : SierpSheaf) where
  mapC : AbHom F.stalkC G.stalkC
  mapO : AbHom F.stalkO G.stalkO
  comm : ∀ x : F.stalkC.Carrier, G.res.toFun (mapC.toFun x) = mapO.toFun (F.res.toFun x)

/-- The category of sheaves of abelian groups on the Sierpiński space `S = {o, c}`. -/
def SierpCat : Cat where
  Obj := SierpSheaf
  Hom := SierpHom
  id := fun F => ⟨AbCat.id F.stalkC, AbCat.id F.stalkO, fun _ => rfl⟩
  comp := fun ψ φ => ⟨AbCat.comp ψ.mapC φ.mapC, AbCat.comp ψ.mapO φ.mapO,
    fun x => by dsimp [AbCat]; rw [ψ.comm, φ.comm]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The constant sheaf `ℤ_S = (ℤ, ℤ, id_ℤ)` on the Sierpiński space `S`. -/
def constZSheaf : SierpSheaf where
  stalkC := intAbGrp
  stalkO := intAbGrp
  res := AbCat.id intAbGrp

/-- Pushforward with proper support `i_! = i_* : Sh({c}) → Sh(S)` along the closed
immersion `i : {c} ↪ S`, sending `M` to `(M, 0, 0)`. -/
def iShriek : Functor AbCat SierpCat where
  obj := fun M => ⟨M, zeroAbGrp, ⟨fun _ => PUnit.unit, fun _ _ => rfl, rfl⟩⟩
  map := fun φ => ⟨φ, AbCat.id zeroAbGrp, fun _ => rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Exceptional pullback `i^! : Sh(S) → Sh({c})` (sections with support in `{c}`),
sending `(F_c, F_o, r)` to `ker(r)`. -/
def iUpper : Functor SierpCat AbCat where
  obj := fun F => kerAbGrp F.res
  map := fun φ => ⟨fun x => ⟨φ.mapC.toFun x.1, by rw [φ.comm, x.2, φ.mapO.map_zero]⟩,
    fun _ _ => Subtype.ext (φ.mapC.map_add _ _),
    Subtype.ext φ.mapC.map_zero⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Stalk pullback `i⁻¹ : Sh(S) → Sh({c})`, sending `(F_c, F_o, r)` to `F_c`. -/
def iInv : Functor SierpCat AbCat where
  obj := fun F => F.stalkC
  map := fun φ => φ.mapC
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Naturality and adjunction-transpose characterization of Kashiwara–Schapira 3.1.9(iii)
    (∀ {CX CY CX' CY' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}
      (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)),
      ∃ μ : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv),
        (∀ X, μ.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (μ.app X)) =
          CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) ∧
        (∀ (ν : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
          (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ν.app X)) =
            CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) →
          ∀ X, ν.app X = μ.app X)) ∧
    -- Pillar 2: Failure in general and on the constant sheaf ℤ_S (Sierpiński closed immersion)
    (∃ (adj_i : Adjunction iShriek iUpper)
      (adj_id : Adjunction (idFunctor AbCat) (idFunctor AbCat))
      (β : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat))),
      (∀ (F : SierpSheaf) (x : (kerAbGrp F.res).Carrier),
        (ksMorphismApp adj_i adj_id β.inv F).toFun x = x.1) ∧
      (¬ ∃ ψ : AbHom (iInv.obj constZSheaf) (iUpper.obj constZSheaf),
        AbCat.comp (ksMorphismApp adj_i adj_id β.inv constZSheaf) ψ =
          AbCat.id (iInv.obj constZSheaf))) ∧
    -- Pillar 3: Étale / local diffeomorphism base change (g_! ⊣ g⁻¹, g'_! ⊣ (g')⁻¹)
    (∀ {CX CY CX' CY' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
      (adj_g : Adjunction g_shriek g_inv)
      {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}
      (adj_g' : Adjunction g'_shriek g'_inv)
      (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)),
      ∃ (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
        (μIso : NatIso (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
        (∀ Y, γ.app Y = bcBaseChangeApp adj_g adj_g' α.hom Y) ∧
        (∀ X, μIso.hom.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, ksMorphismApp adj_f adj_f' γ X =
          canonicalRightMateApp adj_f adj_f' adj_g adj_g' α.hom X)) ∧
    -- Pillar 4: Vertical pasting functoriality of Kashiwara–Schapira 3.1.9(iii)
    (∀ {CX CY CZ CX' CY' CZ' : Cat}
      {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
      (adj_f : Adjunction f_shriek f_upper)
      {h_shriek : Functor CZ CY} {h_upper : Functor CY CZ}
      (adj_h : Adjunction h_shriek h_upper)
      {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
      (adj_f' : Adjunction f'_shriek f'_upper)
      {h'_shriek : Functor CZ' CY'} {h'_upper : Functor CY' CZ'}
      (adj_h' : Adjunction h'_shriek h'_upper)
      {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'} {g''_inv : Functor CZ CZ'}
      (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
      (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)),
      ∃ (adj_fh : Adjunction (compFunctor f_shriek h_shriek) (compFunctor h_upper f_upper))
        (adj_f'h' : Adjunction (compFunctor f'_shriek h'_shriek) (compFunctor h'_upper f'_upper))
        (γ_fh : NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
          (compFunctor g_inv (compFunctor f_shriek h_shriek))),
        (∀ Z, γ_fh.app Z =
          CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z))) ∧
        (∀ X, ksMorphismApp adj_fh adj_f'h' γ_fh X =
          CZ'.comp
            (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
            (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X)))) := by
  sorry

end OMA.S_mo_498509
