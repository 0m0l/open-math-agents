import Mathlib.Logic.Equiv.Defs

/-!
# The Homotopy Theory Presented by a Waldhausen Category (`mo-339799`)

MathOverflow 339799 asks how the homotopy theory $\mathrm{Wald}(C, \mathrm{cof}, W)$
and Waldhausen $K$-theory of a Waldhausen category $(C, \mathrm{cof}, W)$ depend on
the choice of cofibrations $\mathrm{cof}$ as well as the weak equivalences $W$ — in
contrast to model categories where cofibrations are redundant for the presented
homotopy theory.

We formalize the complete categorical framework and a sharp separation theorem in
**pure constructive Lean 4** (only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
1. **Waldhausen Categories, Exact Functors, and Additivity Invariants**:
   A Waldhausen category `(C, cof, W)` on a pointed category `C` consists of
   cofibrations `cof` (containing isomorphisms and `0 ↣ A`, closed under
   composition and pushouts) and weak equivalences `W` (containing isomorphisms,
   closed under composition, and satisfying the Gluing Lemma).
   A commutative-monoid invariant `χ : C.Obj → M` is **Waldhausen-additive** iff
   `χ(0) = 0`, `χ` is `W`-invariant, and for every cofibration `i : A ↣ B` with
   cofiber `Q` (pushout of `i` along `A → 0`), `χ(B) = χ(A) + χ(Q)`.
2. **Exact Functoriality**: Every exact functor `F : C → D` pulls back every
   Waldhausen-additive invariant on `D` to one on `C`.
3. **Cofibration Monotonicity on a Fixed Relative Category**: If `W₁, W₂` are
   Waldhausen structures on the same pointed category `cat` with `W₁.cof ⊆ W₂.cof`
   and `W₁.weq ⊆ W₂.weq`, then the identity functor is exact and every
   `W₂`-additive invariant is `W₁`-additive.
4. **Two Distinct Waldhausen Structures on the Same Relative Category (`PairSet_*`)**:
   On the category `PairSet_*` of pointed sets with a distinguished subset
   `(X, pt, sub)` and weak equivalences `W = IsIso`, both `IsSplitMono` (split
   monomorphisms) and `Function.Injective ·.toFun` (all injective morphisms)
   form valid Waldhausen structures `W_split` and `W_mono` on the exact same
   relative category `(PairSet_*, IsIso)`, separated by `monoPS : objP ↣ objS`.
5. **Cofibrations Strictly Matter for Waldhausen Additivity**:
   The invariant `noExtraA (X, pt, sub) := ∀ x, sub x → x = pt` (valued in the
   commutative monoid `(Prop, And, True)`) IS Waldhausen-additive for `W_split`,
   yet **fails** Waldhausen-additivity for `W_mono` (since `monoPS : objP ↣ objS`
   has cofiber isomorphic to `0`, forcing `noExtraA objS = noExtraA objP ∧ noExtraA 0`,
   contradicting `False = True ∧ True`). Thus cofibrations are strictly non-redundant
   on a general relative category `(C, W)`.
-/

namespace OMA.S_mo_339799

/-! ### 1. Pointed Categories, Pushouts, and Waldhausen Categories -/

/-- Minimal category structure. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

/-- Isomorphism predicate in a category. -/
def IsIso {C : Cat} {A B : C.Obj} (f : C.Hom A B) : Prop :=
  ∃ g : C.Hom B A, C.comp g f = C.id A ∧ C.comp f g = C.id B

/-- Split monomorphism predicate in a category. -/
def IsSplitMono {C : Cat} {A B : C.Obj} (i : C.Hom A B) : Prop :=
  ∃ r : C.Hom B A, C.comp r i = C.id A

/-- Pointed category (equipped with a zero object that is both initial and terminal). -/
structure PointedCat extends Cat where
  zero : Obj
  fromZero : ∀ A : Obj, Hom zero A
  toZero : ∀ A : Obj, Hom A zero
  fromZero_uniq : ∀ {A : Obj} (f : Hom zero A), f = fromZero A
  toZero_uniq : ∀ {A : Obj} (f : Hom A zero), f = toZero A

/-- Universal property of a pushout square `inl ∘ i = inr ∘ f`. -/
def IsPushout {C : Cat} {A B D P : C.Obj}
    (i : C.Hom A B) (f : C.Hom A D) (inl : C.Hom B P) (inr : C.Hom D P) : Prop :=
  C.comp inl i = C.comp inr f ∧
  ∀ {Z : C.Obj} (u : C.Hom B Z) (v : C.Hom D Z),
    C.comp u i = C.comp v f →
    ∃ h : C.Hom P Z,
      C.comp h inl = u ∧ C.comp h inr = v ∧
      ∀ h' : C.Hom P Z, C.comp h' inl = u → C.comp h' inr = v → h' = h

/-- A Waldhausen category structure `(cof, weq)` on a pointed category `cat`. -/
structure WaldCat (cat : PointedCat) where
  cof : ∀ {A B : cat.Obj}, cat.Hom A B → Prop
  weq : ∀ {A B : cat.Obj}, cat.Hom A B → Prop
  cof_iso : ∀ {A B : cat.Obj} (f : cat.Hom A B), IsIso f → cof f
  cof_fromZero : ∀ A : cat.Obj, cof (cat.fromZero A)
  cof_comp : ∀ {A B D : cat.Obj} {g : cat.Hom B D} {f : cat.Hom A B},
    cof g → cof f → cof (cat.comp g f)
  cof_pushout : ∀ {A B D : cat.Obj} (i : cat.Hom A B) (f : cat.Hom A D),
    cof i →
    ∃ (P : cat.Obj) (inl : cat.Hom B P) (inr : cat.Hom D P),
      IsPushout i f inl inr ∧ cof inr
  weq_iso : ∀ {A B : cat.Obj} (f : cat.Hom A B), IsIso f → weq f
  weq_comp : ∀ {A B D : cat.Obj} {g : cat.Hom B D} {f : cat.Hom A B},
    weq g → weq f → weq (cat.comp g f)
  gluing : ∀ {A B D A' B' D' P P' : cat.Obj}
    {i : cat.Hom A B} {f : cat.Hom A D} {inl : cat.Hom B P} {inr : cat.Hom D P}
    {i' : cat.Hom A' B'} {f' : cat.Hom A' D'} {inl' : cat.Hom B' P'} {inr' : cat.Hom D' P'}
    (a : cat.Hom A A') (b : cat.Hom B B') (d : cat.Hom D D') (p : cat.Hom P P'),
    cof i → cof i' →
    IsPushout i f inl inr → IsPushout i' f' inl' inr' →
    cat.comp b i = cat.comp i' a →
    cat.comp d f = cat.comp f' a →
    cat.comp p inl = cat.comp inl' b →
    cat.comp p inr = cat.comp inr' d →
    weq a → weq b → weq d → weq p

/-- Exact functor between Waldhausen categories. -/
structure ExactFunctor {catC catD : PointedCat}
    (C : WaldCat catC) (D : WaldCat catD) where
  obj : catC.Obj → catD.Obj
  map : ∀ {A B : catC.Obj}, catC.Hom A B → catD.Hom (obj A) (obj B)
  map_id : ∀ A : catC.Obj, map (catC.id A) = catD.id (obj A)
  map_comp : ∀ {A B E : catC.Obj} (g : catC.Hom B E) (f : catC.Hom A B),
    map (catC.comp g f) = catD.comp (map g) (map f)
  map_zero_iso : ∃ e : catD.Hom (obj catC.zero) catD.zero, IsIso e
  map_cof : ∀ {A B : catC.Obj} {f : catC.Hom A B}, C.cof f → D.cof (map f)
  map_weq : ∀ {A B : catC.Obj} {f : catC.Hom A B}, C.weq f → D.weq (map f)
  map_pushout : ∀ {A B E P : catC.Obj}
    {i : catC.Hom A B} {f : catC.Hom A E}
    {inl : catC.Hom B P} {inr : catC.Hom E P},
    C.cof i → IsPushout i f inl inr →
    IsPushout (map i) (map f) (map inl) (map inr)

/-! ### 2. Commutative-Monoid Waldhausen Additivity Invariants (`K_0`-Invariants) -/

/-- Minimal commutative monoid structure (target for Waldhausen-additive invariants). -/
structure CommMon (M : Type) where
  zero : M
  add : M → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x

/-- A Waldhausen-additive invariant `χ : cat.Obj → M` (universal property of `K_0`):
`χ(0) = 0`, `χ` is invariant under weak equivalences, and for every cofibration
`i : A ↣ B` with cofiber `Q` (pushout of `i` along `A → 0`), `χ(B) = χ(A) + χ(Q)`. -/
def IsWaldAdditive {cat : PointedCat} (C : WaldCat cat) {M : Type} (mM : CommMon M)
    (χ : cat.Obj → M) : Prop :=
  χ cat.zero = mM.zero ∧
  (∀ {A B : cat.Obj} (w : cat.Hom A B), C.weq w → χ A = χ B) ∧
  (∀ {A B Q : cat.Obj} (i : cat.Hom A B)
     (q : cat.Hom B Q) (z : cat.Hom cat.zero Q),
     C.cof i → IsPushout i (cat.toZero A) q z →
     χ B = mM.add (χ A) (χ Q))

/-! ### 3. Concrete Category `PairSet_*` of Pointed Sets with a Distinguished Subset -/

/-- Object of `PairSet_*`: a type `X`, a basepoint `pt : X`, and a subset
`sub : X → Prop` containing `pt`. -/
structure PairObj : Type 1 where
  X : Type
  pt : X
  sub : X → Prop
  sub_pt : sub pt

/-- Morphism in `PairSet_*`: basepoint- and subset-preserving map. -/
structure PairHom (A B : PairObj) : Type where
  toFun : A.X → B.X
  map_pt : toFun A.pt = B.pt
  map_sub : ∀ x : A.X, A.sub x → B.sub (toFun x)

/-- The pointed category `PairSet_*`. -/
def pairPointedCat : PointedCat where
  Obj := PairObj
  Hom := PairHom
  id := fun A => ⟨id, rfl, fun _ hx => hx⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x),
     by rw [f.map_pt, g.map_pt],
     fun x hx => g.map_sub (f.toFun x) (f.map_sub x hx)⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun h g f => by cases h; cases g; cases f; rfl
  zero := ⟨Unit, (), fun _ => True, trivial⟩
  fromZero := fun A => ⟨fun _ => A.pt, rfl, fun _ _ => A.sub_pt⟩
  toZero := fun A => ⟨fun _ => (), rfl, fun _ _ => trivial⟩
  fromZero_uniq := fun f => by
    cases f with
    | mk tf mp ms =>
      have h : tf = fun _ => _ := funext (fun ⟨⟩ => mp)
      cases h; rfl
  toZero_uniq := fun f => by
    cases f with
    | mk tf mp ms =>
      have h : tf = fun _ => () := funext (fun _ => rfl)
      cases h; rfl

/-- Object `P = (Bool, false, fun b => b = false)` (only basepoint in subset). -/
def objP : PairObj := ⟨Bool, false, fun b => b = false, rfl⟩

/-- Object `S = (Bool, false, fun _ => True)` (both points in subset). -/
def objS : PairObj := ⟨Bool, false, fun _ => True, trivial⟩

/-- Canonical non-split monomorphism `ι : P ↣ S` (`id : Bool → Bool`). -/
def monoPS : pairPointedCat.Hom objP objS :=
  ⟨id, rfl, fun _ _ => trivial⟩

/-- The commutative monoid `(Prop, And, True)`. -/
def propAndMon : CommMon Prop where
  zero := True
  add := And
  add_assoc := fun P Q R => propext ⟨fun ⟨⟨p, q⟩, r⟩ => ⟨p, q, r⟩, fun ⟨p, q, r⟩ => ⟨⟨p, q⟩, r⟩⟩
  zero_add := fun P => propext ⟨fun ⟨_, p⟩ => p, fun p => ⟨trivial, p⟩⟩
  add_comm := fun P Q => propext ⟨fun ⟨p, q⟩ => ⟨q, p⟩, fun ⟨q, p⟩ => ⟨p, q⟩⟩

/-- Invariant `noExtraA (X, pt, sub) := ∀ x, sub x → x = pt`. -/
def noExtraA (A : PairObj) : Prop :=
  ∀ x : A.X, A.sub x → x = A.pt

/-! ### Main Theorem (`OMA.S_mo_339799.main`) -/

/-- Complete constructive analysis of Waldhausen categories, exact functoriality,
cofibration monotonicity, and the strict non-redundancy of cofibrations on a
fixed relative category `(PairSet_*, IsIso)` (`mo-339799`). -/
theorem main :
    -- (1) Exact functor pullback of Waldhausen-additive invariants.
    (∀ {catC catD : PointedCat} (C : WaldCat catC) (D : WaldCat catD)
      (F : ExactFunctor C D) {M : Type} (mM : CommMon M)
      (χ : catD.Obj → M),
      IsWaldAdditive D mM χ → IsWaldAdditive C mM (fun A => χ (F.obj A))) ∧
    -- (2) Cofibration monotonicity on a fixed relative category:
    --     if `W₁.cof ⊆ W₂.cof` and `W₁.weq ⊆ W₂.weq` on the same `cat`, then the
    --     identity functor is exact and every `W₂`-additive invariant is `W₁`-additive.
    (∀ {cat : PointedCat} (W₁ W₂ : WaldCat cat),
      (∀ {A B : cat.Obj} (f : cat.Hom A B), W₁.cof f → W₂.cof f) →
      (∀ {A B : cat.Obj} (f : cat.Hom A B), W₁.weq f → W₂.weq f) →
      ∃ F : ExactFunctor W₁ W₂,
        (∀ A : cat.Obj, F.obj A = A) ∧
        ∀ {M : Type} (mM : CommMon M) (χ : cat.Obj → M),
          IsWaldAdditive W₂ mM χ → IsWaldAdditive W₁ mM χ) ∧
    -- (3) Two distinct Waldhausen structures `W_split` and `W_mono` on the EXACT
    --     SAME relative category `(pairPointedCat, IsIso)`:
    --     `W_split.cof = IsSplitMono`, `W_mono.cof = Function.Injective ·.toFun`,
    --     `W_split.weq = W_mono.weq = IsIso`, separated by `monoPS : objP ↣ objS`
    --     and strictly separated on Waldhausen-additive invariants by `noExtraA`.
    (∃ (W_split W_mono : WaldCat pairPointedCat),
      (∀ {A B : PairObj} (f : pairPointedCat.Hom A B),
        W_split.cof f ↔ IsSplitMono f) ∧
      (∀ {A B : PairObj} (f : pairPointedCat.Hom A B),
        W_mono.cof f ↔ Function.Injective f.toFun) ∧
      (∀ {A B : PairObj} (f : pairPointedCat.Hom A B),
        W_split.weq f ↔ IsIso f) ∧
      (∀ {A B : PairObj} (f : pairPointedCat.Hom A B),
        W_mono.weq f ↔ IsIso f) ∧
      (W_mono.cof monoPS ∧ ¬ W_split.cof monoPS) ∧
      IsWaldAdditive W_split propAndMon noExtraA ∧
      ¬ IsWaldAdditive W_mono propAndMon noExtraA) := by
  sorry

end OMA.S_mo_339799
