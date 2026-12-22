import Mathlib.Logic.Basic

/-!
# MathOverflow 476113: The Étale Fundamental Group of a Deligne-Mumford Stack Acting on a Locally Constant Sheaf

Formalization of the natural action of the étale fundamental group $\pi_1^{\mathrm{ét}}(W, w) = \mathrm{Aut}(F_w)$
on the stalk $M_w$ of a sheaf of $\Lambda$-modules $M$ on the finite étale site $\mathrm{FEt}(W)$
of a connected Deligne-Mumford stack $W$ with geometric point $w$ (cf. Abramovich–Caporaso–Payne,
*The tropicalization of the moduli space of curves*, p. 790).

We formalize from first principles:
1. Categories (`Cat`) and functors into `Type` (`FiberFunctor C`), modeling the finite étale site
   $\mathcal{C} = \mathrm{FEt}(W)$ together with the fiber functor $F_w : \mathrm{FEt}(W) \to \mathrm{Set}$.
2. Pointed finite-product / cofiltered fiber-functor data (`EtaleFiberSite C F`), encoding the
   basepoint $(W, w)$, fiber products $Y_1 \times_W Y_2$ preserved by $F_w$, and pullbacks of
   compatible pointed neighborhoods (providing cofilteredness for stalks).
3. The étale fundamental group `Pi1 F` of natural automorphisms $\sigma : F_w \xrightarrow{\sim} F_w$,
   with identity `pi1Id`, multiplication `pi1Mul`, and inverse `pi1Inv`.
4. Rings (`RingData`), left `R`-module structures (`ModStruct R A`), `R`-linear maps (`ModHom`),
   and presheaves of `R`-modules (`ModPresheaf C R`) with morphisms (`ModPresheafHom`).
5. Explicit stalk construction (`GermRep`, `StalkRel`, `Stalk`) as the filtered colimit of
   triples `(Y, y, t)` with `y ∈ F_w(Y)` and `t ∈ M(Y)`, together with the representable
   set-valued presheaf stalk (`RepGerm`, `RepStalkRel`, `RepStalk`) for finite étale covers `X ∈ C`.

Main theorem (`main`):
For every étale fiber site `(C, F, S)` and every ring `R`:
1. **Stalk Module Structure**: For every `R`-module presheaf `M` on `C`, `StalkRel M` is an
   equivalence relation and `Stalk M` carries a canonical `R`-module structure `stalkMod M`.
2. **Natural `π₁`-Action on the Stalk**: For every `M`, `Pi1 F` acts on `Stalk M` via
   `σ • [(Y, y, t)] = [(Y, σ_Y(y), t)]`, yielding a well-defined `R`-linear group action
   (identity, multiplicativity, inverses, and `R`-linearity).
3. **Functorial Naturality**: Every morphism `φ : M → N` of `R`-module presheaves induces a
   `Pi1 F`-equivariant `R`-linear map `φ_w : Stalk M → Stalk N` sending
   `[(Y, y, t)] ↦ [(Y, y, φ_Y(t))]`.
4. **Compatibility with Finite Étale Covers (Set-Valued Case)**: For every cover `X : C.Obj`,
   evaluating `[(Y, y, f)] ↦ F.map f y` gives a bijection between the stalk `RepStalk F X` of
   `Hom(-, X)` and the fiber `F.obj X` under which the tuple action
   `[(Y, y, f)] ↦ [(Y, σ_Y(y), f)]` coincides with the canonical fiber action `σ.app X`.
-/

namespace OMA.S_mo_476113

/-- A category (diagrammatic composition order `comp : Hom X Y → Hom Y Z → Hom X Z`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A covariant functor `F : C → Type`, modeling the geometric fiber functor `F_w`. -/
structure FiberFunctor (C : Cat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj X → obj Y
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (x : obj X),
    map (C.comp f g) x = map g (map f x)

/-- The étale fundamental group `π₁(C, F) = Aut(F)` of natural automorphisms of `F`. -/
structure Pi1 {C : Cat} (F : FiberFunctor C) where
  app : ∀ X : C.Obj, F.obj X → F.obj X
  inv : ∀ X : C.Obj, F.obj X → F.obj X
  inv_app : ∀ (X : C.Obj) (x : F.obj X), inv X (app X x) = x
  app_inv : ∀ (X : C.Obj) (x : F.obj X), app X (inv X x) = x
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (x : F.obj X),
    F.map f (app X x) = app Y (F.map f x)

/-- Identity element of `Pi1 F`. -/
abbrev pi1Id {C : Cat} (F : FiberFunctor C) : Pi1 F where
  app := fun _ x => x
  inv := fun _ x => x
  inv_app := fun _ _ => rfl
  app_inv := fun _ _ => rfl
  naturality := fun _ _ => rfl

/-- Composition (group multiplication) in `Pi1 F`: `(σ * τ)_X = σ_X ∘ τ_X`. -/
abbrev pi1Mul {C : Cat} {F : FiberFunctor C} (σ τ : Pi1 F) : Pi1 F where
  app := fun X x => σ.app X (τ.app X x)
  inv := fun X x => τ.inv X (σ.inv X x)
  inv_app := fun X x => by rw [σ.inv_app, τ.inv_app]
  app_inv := fun X x => by rw [τ.app_inv, σ.app_inv]
  naturality := fun f x => by rw [σ.naturality, τ.naturality]

/-- Inverse element in `Pi1 F`. -/
abbrev pi1Inv {C : Cat} {F : FiberFunctor C} (σ : Pi1 F) : Pi1 F where
  app := σ.inv
  inv := σ.app
  inv_app := σ.app_inv
  app_inv := σ.inv_app
  naturality := fun {X Y} f x => by
    have h := σ.naturality f (σ.inv X x)
    rw [σ.app_inv X x] at h
    calc F.map f (σ.inv X x)
        = σ.inv Y (σ.app Y (F.map f (σ.inv X x))) := (σ.inv_app Y _).symm
      _ = σ.inv Y (F.map f x) := by rw [← h]

/-- Finite-product and cofiltered-pullback structure on `(C, F)` for computing stalks at a
    geometric point `w`, matching the finite étale site `FEt(W)` of a DM stack. -/
structure EtaleFiberSite (C : Cat) (F : FiberFunctor C) where
  baseObj : C.Obj
  basePt : F.obj baseObj
  prodObj : C.Obj → C.Obj → C.Obj
  fst : ∀ {X Y : C.Obj}, C.Hom (prodObj X Y) X
  snd : ∀ {X Y : C.Obj}, C.Hom (prodObj X Y) Y
  pair : ∀ {Z X Y : C.Obj}, C.Hom Z X → C.Hom Z Y → C.Hom Z (prodObj X Y)
  pair_fst : ∀ {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) fst = f
  pair_snd : ∀ {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) snd = g
  prodPt : ∀ {X Y : C.Obj}, F.obj X → F.obj Y → F.obj (prodObj X Y)
  prodPt_fst : ∀ {X Y : C.Obj} (x : F.obj X) (y : F.obj Y),
    F.map fst (prodPt x y) = x
  prodPt_snd : ∀ {X Y : C.Obj} (x : F.obj X) (y : F.obj Y),
    F.map snd (prodPt x y) = y
  prodPt_uniq : ∀ {X Y : C.Obj} (w : F.obj (prodObj X Y)) (x : F.obj X) (y : F.obj Y),
    F.map fst w = x → F.map snd w = y → w = prodPt x y
  pullback : ∀ {Z₁ Z₂ Y : C.Obj} (q₁ : C.Hom Z₁ Y) (q₂ : C.Hom Z₂ Y)
    (z₁ : F.obj Z₁) (z₂ : F.obj Z₂),
    F.map q₁ z₁ = F.map q₂ z₂ →
    ∃ (W : C.Obj) (w : F.obj W) (r₁ : C.Hom W Z₁) (r₂ : C.Hom W Z₂),
      F.map r₁ w = z₁ ∧ F.map r₂ w = z₂ ∧ C.comp r₁ q₁ = C.comp r₂ q₂

/-- A unital associative ring `Λ`. -/
structure RingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier

/-- A left `R`-module structure on a carrier type `A`. -/
structure ModStruct (R : RingData) (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  smul : R.Carrier → A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  zero_add : ∀ x : A, add zero x = x
  neg_add : ∀ x : A, add (neg x) x = zero
  one_smul : ∀ x : A, smul R.one x = x
  mul_smul : ∀ (r s : R.Carrier) (x : A), smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ (r : R.Carrier) (x y : A), smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ (r s : R.Carrier) (x : A), smul (R.add r s) x = add (smul r x) (smul s x)
  zero_smul : ∀ x : A, smul R.zero x = zero

/-- An `R`-linear map between left `R`-modules. -/
structure ModHom {R : RingData} {A B : Type} (MA : ModStruct R A) (MB : ModStruct R B) where
  toFun : A → B
  map_zero : toFun MA.zero = MB.zero
  map_add : ∀ x y : A, toFun (MA.add x y) = MB.add (toFun x) (toFun y)
  map_smul : ∀ (r : R.Carrier) (x : A), toFun (MA.smul r x) = MB.smul r (toFun x)

/-- A presheaf of `R`-modules `M : Cᵒᵖ → Mod_R`. -/
structure ModPresheaf (C : Cat) (R : RingData) where
  obj : C.Obj → Type
  mod : ∀ X : C.Obj, ModStruct R (obj X)
  res : ∀ {X Y : C.Obj}, C.Hom X Y → ModHom (mod Y) (mod X)
  res_id : ∀ (X : C.Obj) (t : obj X), (res (C.id X)).toFun t = t
  res_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (t : obj Z),
    (res (C.comp f g)).toFun t = (res f).toFun ((res g).toFun t)

/-- A morphism of presheaves of `R`-modules. -/
structure ModPresheafHom {C : Cat} {R : RingData} (M N : ModPresheaf C R) where
  app : ∀ X : C.Obj, ModHom (M.mod X) (N.mod X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (t : M.obj Y),
    (N.res f).toFun ((app Y).toFun t) = (app X).toFun ((M.res f).toFun t)

/-- A germ representative `(Y, y, t)` for the stalk `M_w`, where `y ∈ F(Y)` and `t ∈ M(Y)`. -/
structure GermRep {C : Cat} {F : FiberFunctor C} {R : RingData} (M : ModPresheaf C R) where
  Y : C.Obj
  y : F.obj Y
  t : M.obj Y

/-- Equivalence of germ representatives in the filtered colimit defining the stalk `M_w`. -/
def StalkRel {C : Cat} {F : FiberFunctor C} {R : RingData} (M : ModPresheaf C R)
    (a b : GermRep (F := F) M) : Prop :=
  ∃ (Z : C.Obj) (z : F.obj Z) (p₁ : C.Hom Z a.Y) (p₂ : C.Hom Z b.Y),
    F.map p₁ z = a.y ∧ F.map p₂ z = b.y ∧
      (M.res p₁).toFun a.t = (M.res p₂).toFun b.t

/-- The stalk `M_w` of `M` at `w`, defined as the quotient of germ representatives `(Y, y, t)`
    by `StalkRel M`. -/
def Stalk {C : Cat} {F : FiberFunctor C} {R : RingData} (M : ModPresheaf C R) : Type :=
  Quot (StalkRel (F := F) M)

/-- A germ representative `(Y, y, f)` for the stalk of the representable presheaf `Hom(-, X)`. -/
structure RepGerm {C : Cat} (F : FiberFunctor C) (X : C.Obj) where
  Y : C.Obj
  y : F.obj Y
  f : C.Hom Y X

/-- Equivalence of germ representatives for the representable presheaf `Hom(-, X)`. -/
def RepStalkRel {C : Cat} (F : FiberFunctor C) (X : C.Obj)
    (a b : RepGerm F X) : Prop :=
  ∃ (Z : C.Obj) (z : F.obj Z) (p₁ : C.Hom Z a.Y) (p₂ : C.Hom Z b.Y),
    F.map p₁ z = a.y ∧ F.map p₂ z = b.y ∧
      C.comp p₁ a.f = C.comp p₂ b.f

/-- The stalk of the representable presheaf `Hom(-, X)` at `w`. -/
def RepStalk {C : Cat} (F : FiberFunctor C) (X : C.Obj) : Type :=
  Quot (RepStalkRel F X)

/-- **Main Theorem (MathOverflow 476113)**:
    For any étale fiber site `(C, F, S)` and any ring `R`:
    1. For every `R`-module presheaf `M`, `StalkRel M` is an equivalence relation and `Stalk M`
       carries a canonical `R`-module structure `stalkMod M` on which `Pi1 F` acts naturally by
       `σ • [(Y, y, t)] = [(Y, σ.app Y y, t)]`, forming an `R`-linear group action with inverses.
    2. Every morphism `φ : M → N` of `R`-module presheaves induces a `Pi1 F`-equivariant
       `R`-linear map `φ_w : Stalk M → Stalk N` sending `[(Y, y, t)] ↦ [(Y, y, φ.app Y t)]`.
    3. For every finite étale cover `X : C.Obj`, the evaluation map `[(Y, y, f)] ↦ F.map f y`
       is a bijection `RepStalk F X ≃ F.obj X` intertwining the tuple action
       `[(Y, y, f)] ↦ [(Y, σ.app Y y, f)]` with the canonical fiber action `σ.app X`. -/
theorem main :
    ∀ (C : Cat) (F : FiberFunctor C) (_S : EtaleFiberSite C F) (R : RingData),
      (∃ (stalkMod : ∀ M : ModPresheaf C R, ModStruct R (Stalk (F := F) M))
         (act : ∀ (M : ModPresheaf C R), Pi1 F → ModHom (stalkMod M) (stalkMod M)),
        (∀ M : ModPresheaf C R, Equivalence (StalkRel (F := F) M)) ∧
        (∀ (M : ModPresheaf C R) (σ : Pi1 F) (a : GermRep (F := F) M),
          (act M σ).toFun (Quot.mk _ a) = Quot.mk _ ⟨a.Y, σ.app a.Y a.y, a.t⟩) ∧
        (∀ (M : ModPresheaf C R) (x : Stalk (F := F) M),
          (act M (pi1Id F)).toFun x = x) ∧
        (∀ (M : ModPresheaf C R) (σ τ : Pi1 F) (x : Stalk (F := F) M),
          (act M (pi1Mul σ τ)).toFun x = (act M σ).toFun ((act M τ).toFun x)) ∧
        (∀ (M : ModPresheaf C R) (σ : Pi1 F) (x : Stalk (F := F) M),
          (act M (pi1Inv σ)).toFun ((act M σ).toFun x) = x ∧
          (act M σ).toFun ((act M (pi1Inv σ)).toFun x) = x) ∧
        (∀ {M N : ModPresheaf C R} (φ : ModPresheafHom M N),
          ∃ (φw : ModHom (stalkMod M) (stalkMod N)),
            (∀ a : GermRep (F := F) M,
              φw.toFun (Quot.mk _ a) = Quot.mk _ ⟨a.Y, a.y, (φ.app a.Y).toFun a.t⟩) ∧
            (∀ (σ : Pi1 F) (x : Stalk (F := F) M),
              φw.toFun ((act M σ).toFun x) = (act N σ).toFun (φw.toFun x)))) ∧
      (∀ (X : C.Obj),
        ∃ (eval : RepStalk F X → F.obj X) (sec : F.obj X → RepStalk F X)
          (repAct : Pi1 F → RepStalk F X → RepStalk F X),
          (∀ a : RepGerm F X, eval (Quot.mk _ a) = F.map a.f a.y) ∧
          (∀ x : F.obj X, eval (sec x) = x) ∧
          (∀ q : RepStalk F X, sec (eval q) = q) ∧
          (∀ (σ : Pi1 F) (a : RepGerm F X),
            repAct σ (Quot.mk _ a) = Quot.mk _ ⟨a.Y, σ.app a.Y a.y, a.f⟩) ∧
          (∀ (σ : Pi1 F) (q : RepStalk F X),
            eval (repAct σ q) = σ.app X (eval q))) := by
  sorry

end OMA.S_mo_476113
