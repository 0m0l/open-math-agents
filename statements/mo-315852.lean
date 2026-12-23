import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 315852: Analogue of Final Functors for Genuine 2-Categorical ($\sigma$-)Limits

Formalization of 1-categorical finality/initiality and its genuine 2-categorical analogue
for $\sigma$-limits (marked lax limits interpolating between lax limits and pseudo-limits):

1. **1-Categorical Initiality Theorem (Baseline)**:
   If a strict functor $f : I \to J$ is **initial** (every comma category $(f \downarrow j)$
   is inhabited and zigzag-connected, witnessed by `InitialWitness1 f`), then for every
   category $\mathcal{C}$, diagram $D : J \to \mathcal{C}$, and apex $X \in \mathcal{C}$,
   precomposition along $f$ induces a bijection (`Equiv`) between strict cones over $D$
   and strict cones over $D \circ f$.

2. **2-Categorical $\sigma$-Initiality Theorem (Marked Limits)**:
   In any Poset-enriched 2-category $\mathcal{C}$ (supporting genuine non-invertible 2-cells),
   given marked categories $(I, M_I)$ and $(J, M_J)$, if a marking-preserving functor
   $f : I \to J$ admits a marking-preserving retraction $r : J \to I$ (`r ∘ f = id`) with a
   natural counit $\varepsilon_j : f(r(j)) \to j$ whose components are all **marked**
   ($\varepsilon_j \in M_J$) and satisfy $\varepsilon_{f(i)} = \mathrm{id}_{f(i)}$, then
   precomposition along $f$ induces a bijection (`Equiv`) between $\sigma$-cones over
   $(J, M_J, F)$ and $\sigma$-cones over $(I, M_I, F \circ f)$.

3. **Concrete Non-Degenerate Positive & Negative Witnesses (`inc0 : 1 ↪ (0 ≤ 1)`)**:
   For the inclusion `inc0 : unitCat → arrowCat` (`() ↦ 0`) into the walking arrow `0 ≤ 1`
   and the constant diagram `constTwoDiag` into the non-trivial 2-category `two2Cat`
   (which has a non-invertible 2-cell `false ≤ true`):
   - *(Positive — Pseudo-limit / All-marked)* `inc0` is 1-initial (`Nonempty (InitialWitness1 inc0)`),
     and when all arrows are marked (`markAll`), restriction along `inc0` is a bijection on $\sigma$-cones.
   - *(Negative — Lax-limit / Identity-only marked)* When only identities are marked
     (`markId`), restriction along the exact same 1-initial functor `inc0` is **not injective**:
     there exist two distinct lax cones `c1 ≠ c2` over `arrowCat` with identical restriction to `unitCat`.
-/

namespace OMA.S_mo_315852

/-- Minimal small 1-category structure. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Strict functor between small 1-categories. -/
structure Functor1 (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of 1-functors. -/
def Functor1.comp {C D E : SmallCat} (G : Functor1 D E) (F : Functor1 C D) : Functor1 C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Strict cone over a 1-diagram `D : J → C` with apex `X : C.Obj`. -/
structure Cone1 {J C : SmallCat} (D : Functor1 J C) (X : C.Obj) where
  leg : (j : J.Obj) → C.Hom X (D.obj j)
  comm : ∀ {j j' : J.Obj} (u : J.Hom j j'), C.comp (D.map u) (leg j) = leg j'

/-- Restriction of a 1-cone along `f : I → J`. -/
def Cone1.restrict {I J C : SmallCat} (f : Functor1 I J) {D : Functor1 J C} {X : C.Obj}
    (c : Cone1 D X) : Cone1 (D.comp f) X where
  leg i := c.leg (f.obj i)
  comm u := c.comm (f.map u)

/-- Objects of the comma category `(f ↓ j)`: pairs `(i, α : f(i) → j)`. -/
structure CommaObj {I J : SmallCat} (f : Functor1 I J) (j : J.Obj) where
  idx : I.Obj
  mor : J.Hom (f.obj idx) j

/-- Single-step morphism in `(f ↓ j)` from `p` to `q`. -/
def CommaStep {I J : SmallCat} {f : Functor1 I J} {j : J.Obj}
    (p q : CommaObj f j) : Prop :=
  ∃ v : I.Hom p.idx q.idx, J.comp q.mor (f.map v) = p.mor

/-- Zigzag connectedness in `(f ↓ j)`: symmetric-transitive closure of `CommaStep`. -/
inductive CommaZigzag {I J : SmallCat} {f : Functor1 I J} {j : J.Obj} :
    CommaObj f j → CommaObj f j → Prop
  | refl (p) : CommaZigzag p p
  | fwd {p q r} : CommaStep p q → CommaZigzag q r → CommaZigzag p r
  | bwd {p q r} : CommaStep q p → CommaZigzag q r → CommaZigzag p r

/-- Constructive 1-categorical initiality witness for `f : I → J`: every comma category
    `(f ↓ j)` has a chosen object `pick j` and is zigzag-connected. -/
structure InitialWitness1 {I J : SmallCat} (f : Functor1 I J) where
  pick : (j : J.Obj) → CommaObj f j
  connected : ∀ (j : J.Obj) (p q : CommaObj f j), CommaZigzag p q

/-- Locally posetal strict 2-category (a genuine 2-category with possibly non-invertible 2-cells
    where 2-isomorphisms are equalities by antisymmetry). -/
structure Poset2Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  TwoCell : {X Y : Obj} → Hom X Y → Hom X Y → Prop
  two_refl : ∀ {X Y} (f : Hom X Y), TwoCell f f
  two_trans : ∀ {X Y} {f g h : Hom X Y}, TwoCell f g → TwoCell g h → TwoCell f h
  two_antisymm : ∀ {X Y} {f g : Hom X Y}, TwoCell f g → TwoCell g f → f = g
  whisker_left : ∀ {X Y Z} (g : Hom Y Z) {f1 f2 : Hom X Y},
    TwoCell f1 f2 → TwoCell (comp g f1) (comp g f2)
  whisker_right : ∀ {X Y Z} {g1 g2 : Hom Y Z} (f : Hom X Y),
    TwoCell g1 g2 → TwoCell (comp g1 f) (comp g2 f)

/-- A 1-category diagram into a Poset-enriched 2-category `C`. -/
structure Diagram2 (J : SmallCat) (C : Poset2Cat) where
  obj : J.Obj → C.Obj
  map : {X Y : J.Obj} → J.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X, map (J.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z} (g : J.Hom Y Z) (f : J.Hom X Y),
    map (J.comp g f) = C.comp (map g) (map f)

/-- Precomposition of a 2-diagram with a 1-functor. -/
def Diagram2.precomp {I J : SmallCat} {C : Poset2Cat} (F : Diagram2 J C) (f : Functor1 I J) :
    Diagram2 I C where
  obj i := F.obj (f.obj i)
  map u := F.map (f.map u)
  map_id i := by rw [f.map_id, F.map_id]
  map_comp g u := by rw [f.map_comp, F.map_comp]

/-- A marking on a small category `J`: a class of 1-cells containing all identities. -/
structure Marking (J : SmallCat) where
  mem : ∀ {X Y : J.Obj}, J.Hom X Y → Prop
  mem_id : ∀ X, mem (J.id X)

/-- A $\sigma$-cone over `(J, M, F)` with apex `X : C.Obj`: lax 2-cells `F(u) ∘ leg j ≤ leg j'`
    that are invertible (bidirectional 2-cells) whenever `u ∈ M`. -/
structure SigmaCone {J : SmallCat} (M : Marking J) {C : Poset2Cat}
    (F : Diagram2 J C) (X : C.Obj) where
  leg : (j : J.Obj) → C.Hom X (F.obj j)
  lax : ∀ {j j' : J.Obj} (u : J.Hom j j'),
    C.TwoCell (C.comp (F.map u) (leg j)) (leg j')
  marked_inv : ∀ {j j' : J.Obj} (u : J.Hom j j'),
    M.mem u → C.TwoCell (leg j') (C.comp (F.map u) (leg j))

/-- Restriction of a $\sigma$-cone along a marking-preserving functor `f : (I, MI) → (J, MJ)`. -/
def SigmaCone.restrict {I J : SmallCat} {MI : Marking I} {MJ : Marking J}
    (f : Functor1 I J) (hf : ∀ {a b} (u : I.Hom a b), MI.mem u → MJ.mem (f.map u))
    {C : Poset2Cat} {F : Diagram2 J C} {X : C.Obj}
    (c : SigmaCone MJ F X) : SigmaCone MI (F.precomp f) X where
  leg i := c.leg (f.obj i)
  lax u := c.lax (f.map u)
  marked_inv u hu := c.marked_inv (f.map u) (hf u hu)

/-- Marked retraction witness for 2-categorical $\sigma$-initiality:
    a retraction `r : J → I` (`r ∘ f = id`) preserving markings, together with a natural counit
    `ε j : f(r(j)) → j` whose components all lie in `MJ` and satisfy `ε (f i) = id (f i)`. -/
structure MarkedRetraction {I J : SmallCat} (MI : Marking I) (MJ : Marking J)
    (f : Functor1 I J) where
  r : Functor1 J I
  r_obj_f : ∀ i, r.obj (f.obj i) = i
  r_mem : ∀ {a b} (u : J.Hom a b), MJ.mem u → MI.mem (r.map u)
  eps : (j : J.Obj) → J.Hom (f.obj (r.obj j)) j
  eps_marked : ∀ j, MJ.mem (eps j)
  eps_nat : ∀ {j j' : J.Obj} (u : J.Hom j j'),
    J.comp u (eps j) = J.comp (eps j') (f.map (r.map u))
  eps_on_f : ∀ i, HEq (eps (f.obj i)) (J.id (f.obj i))

/-! ### Concrete Non-Degenerate Categories and Diagrams for Part 3 -/

/-- Terminal 1-object category `1`. -/
def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Walking arrow category `0 ≤ 1` (objects `false < true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a; exact Or.inl rfl; exact Or.inr rfl⟩
  comp {a b c} g f :=
    ⟨by
      cases a
      · exact Or.inl rfl
      · cases c
        · cases b
          · rcases f with ⟨h1 | h2⟩
            · exact Bool.noConfusion h1
            · exact Bool.noConfusion h2
          · rcases g with ⟨h1 | h2⟩
            · exact Bool.noConfusion h1
            · exact Bool.noConfusion h2
        · exact Or.inr rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Inclusion `inc0 : 1 ↪ (0 ≤ 1)` sending `()` to the initial object `false`. -/
def inc0 : Functor1 unitCat arrowCat where
  obj _ := false
  map _ := ⟨Or.inl rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- All-marked structure on any category (models pseudo-limits). -/
def markAll (J : SmallCat) : Marking J where
  mem _ := True
  mem_id _ := trivial

/-- Identity-only marking on any category (models lax limits). -/
def markId (J : SmallCat) : Marking J where
  mem {X Y} u := ∃ _ : X = Y, HEq u (J.id X)
  mem_id _ := ⟨rfl, HEq.rfl⟩

/-- Non-trivial Poset-enriched 2-category `two2Cat`: one 0-cell `()`, two 1-cells `false, true`
    (with composition `||` and identity `false`), and a non-invertible 2-cell `false ≤ true`. -/
def two2Cat : Poset2Cat where
  Obj := PUnit
  Hom _ _ := Bool
  id _ := false
  comp a b := a || b
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
  TwoCell f g := f = false ∨ g = true
  two_refl f := by cases f; exact Or.inl rfl; exact Or.inr rfl
  two_trans {X Y f g h} h1 h2 := by
    cases f
    · exact Or.inl rfl
    · cases h
      · cases g
        · rcases h1 with h1 | h1
          · exact Bool.noConfusion h1
          · exact Bool.noConfusion h1
        · rcases h2 with h2 | h2
          · exact Bool.noConfusion h2
          · exact Bool.noConfusion h2
      · exact Or.inr rfl
  two_antisymm {X Y f g} h1 h2 := by
    cases f <;> cases g
    · rfl
    · rcases h2 with h2 | h2
      · exact Bool.noConfusion h2
      · exact Bool.noConfusion h2
    · rcases h1 with h1 | h1
      · exact Bool.noConfusion h1
      · exact Bool.noConfusion h1
    · rfl
  whisker_left {X Y Z} g {f1 f2} h := by
    cases g <;> cases f1 <;> cases f2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h with h | h
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  whisker_right {X Y Z g1 g2} f h := by
    cases f <;> cases g1 <;> cases g2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h with h | h
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

/-- Constant diagram `arrowCat → two2Cat` sending every object to `()` and every morphism to `id`. -/
def constTwoDiag : Diagram2 arrowCat two2Cat where
  obj _ := PUnit.unit
  map _ := false
  map_id _ := rfl
  map_comp _ _ := rfl

/--
Main theorem for MathOverflow 315852 (2-categorical finality for $\sigma$-limits):

1. **1-Categorical Initiality Theorem**:
   For any small categories `I, J`, any 1-initiality witness `InitialWitness1 f`, any category `C`,
   diagram `D : J → C`, and apex `X : C.Obj`, there exists a bijection
   `e : Cone1 D X ≃ Cone1 (D.comp f) X` whose forward map is restriction along `f`.

2. **2-Categorical $\sigma$-Initiality Theorem**:
   For any marked categories `(I, MI), (J, MJ)`, any marking-preserving functor `f : I → J`
   equipped with a `MarkedRetraction MI MJ f`, any Poset-enriched 2-category `C`, diagram
   `F : J → C`, and apex `X : C.Obj`, there exists a bijection
   `e : SigmaCone MJ F X ≃ SigmaCone MI (F.precomp f) X` whose forward map is `SigmaCone.restrict`.

3. **Concrete Non-Degenerate Positive & Negative Witnesses (`inc0 : unitCat → arrowCat`)**:
   - *(Positive — Pseudo-limit)* `Nonempty (InitialWitness1 inc0)` holds, and with all arrows
     marked (`markAll`), restriction along `inc0` is a bijection
     `SigmaCone (markAll arrowCat) constTwoDiag () ≃ SigmaCone (markAll unitCat) (constTwoDiag.precomp inc0) ()`.
   - *(Negative — Lax-limit obstruction)* With only identities marked (`markId`), there exist two
     distinct lax cones `c1 ≠ c2 : SigmaCone (markId arrowCat) constTwoDiag ()` whose restrictions
     along `inc0` are strictly equal (so 1-initiality fails to identify lax limits).
-/
theorem main :
    (∀ (I J : SmallCat) (f : Functor1 I J),
      InitialWitness1 f →
      ∀ (C : SmallCat) (D : Functor1 J C) (X : C.Obj),
        ∃ e : Cone1 D X ≃ Cone1 (D.comp f) X,
          ∀ c : Cone1 D X, e c = c.restrict f) ∧
    (∀ (I J : SmallCat) (MI : Marking I) (MJ : Marking J)
        (f : Functor1 I J) (hf : ∀ {a b} (u : I.Hom a b), MI.mem u → MJ.mem (f.map u)),
      MarkedRetraction MI MJ f →
      ∀ (C : Poset2Cat) (F : Diagram2 J C) (X : C.Obj),
        ∃ e : SigmaCone MJ F X ≃ SigmaCone MI (F.precomp f) X,
          ∀ c : SigmaCone MJ F X, e c = c.restrict f hf) ∧
    (Nonempty (InitialWitness1 inc0) ∧
     (∃ e : SigmaCone (markAll arrowCat) constTwoDiag PUnit.unit ≃
            SigmaCone (markAll unitCat) (constTwoDiag.precomp inc0) PUnit.unit,
        ∀ c, e c = c.restrict inc0 (fun _ _ => trivial)) ∧
     (∃ (hf : ∀ {a b} (u : unitCat.Hom a b), (markId unitCat).mem u → (markId arrowCat).mem (inc0.map u))
        (c1 c2 : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit),
        c1 ≠ c2 ∧ c1.restrict inc0 hf = c2.restrict inc0 hf)) := by
  sorry

end OMA.S_mo_315852
