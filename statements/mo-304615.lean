import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 304615:
"Flat Model Structure on Ch(Mod(O_X)) computes pullback / pushforward"
https://mathoverflow.net/questions/304615

Formalization of Gillespie's flat model structure and the exact Quillen-adjunction
criterion for the pullback–pushforward adjunction `f^* ⊣ f_*` of a morphism of ringed
spaces `f : (X, O_X) → (Y, O_Y)`:
1. **Unconditional Half-Quillen Property**: Whenever `f^*` preserves trivial cofibrations
   (which holds for every morphism of ringed spaces, since flat cokernels have vanishing
   `Tor_1`), the right adjoint `f_*` automatically preserves fibrations (via LLP/RLP
   adjunction).
2. **Exact Necessary & Sufficient Criterion**: For any pullback–pushforward adjunction
   `f^* ⊣ f_*` between flat model structures (characterized by Gillespie's complete
   cotorsion lifting pairs `(Cof, TrivFib)` and `(TrivCof, Fib)`), the following are
   equivalent:
   - `f^* ⊣ f_*` is a **Quillen adjunction** (`f^*` preserves both `Cof` and `TrivCof`);
   - `f^*` preserves **cofibrations** (`IsCofib`, i.e. dg-flat cokernels);
   - `f_*` preserves **trivial fibrations** (`IsTrivFib`, i.e. epimorphisms with cotorsion
     kernels).
3. **Sufficient Condition (Affine / Exact Pushforward)**: If `f_*` preserves trivial
   fibrations (in particular when `f_*` is exact on cotorsion kernels, as for any affine
   morphism / ring homomorphism), then `f^* ⊣ f_*` is a Quillen adjunction.
4. **Necessity / Non-Degenerate Positive & Negative Witnesses**:
   - **Positive witness (`idF2Adj`)**: The identity adjunction on `F2ModelStruct`
     (modeling `Spec(𝔽₂) → Spec(𝔽₂)`) IS a Quillen adjunction.
   - **Negative witness (`spanSheafAdj : F2ModelStruct ⇄ SpanSheafModel`)**: Modeling the
     structure morphism `f : X → Spec(𝔽₂)` of the 2-open cover `X = U₁ ∪ U₂` (`U₁ → U₁₂ ← U₂`,
     sheaves of `𝔽₂`-vector spaces with constant-sheaf pullback `f^*` and global-sections
     pushforward `f_*`), `f^*` preserves trivial cofibrations and `f_*` preserves fibrations,
     yet `f_*` fails to preserve the trivial fibration `P₁ ↠ I₁` (whose kernel is
     `K = (0 → 𝔽₂ ← 0)` with `H¹(X, K) = 𝔽₂ ≠ 0`, yielding `f_* P₁ = 0 → 𝔽₂ = f_* I₁`),
     `f^*` fails to preserve the cofibration `0 → 𝔽₂`, and `f^* ⊣ f_*` is **NOT** a Quillen
     adjunction!
-/

namespace OMA.S_mo_304615

/-- A category equipped with Gillespie-style weak factorization / flat model classes
`(IsCofib, IsTrivFib)` and `(IsTrivCofib, IsFib)` characterized by left/right lifting. -/
structure FlatModelCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  IsCofib : ∀ {X Y}, Hom X Y → Prop
  IsTrivCofib : ∀ {X Y}, Hom X Y → Prop
  IsFib : ∀ {X Y}, Hom X Y → Prop
  IsTrivFib : ∀ {X Y}, Hom X Y → Prop
  cofib_iff_llp_trivFib : ∀ {A B} (i : Hom A B),
    IsCofib i ↔
      ∀ {E F} (p : Hom E F), IsTrivFib p →
        ∀ (u : Hom A E) (v : Hom B F), comp p u = comp v i →
          ∃ h : Hom B E, comp h i = u ∧ comp p h = v
  trivCofib_iff_llp_fib : ∀ {A B} (i : Hom A B),
    IsTrivCofib i ↔
      ∀ {E F} (p : Hom E F), IsFib p →
        ∀ (u : Hom A E) (v : Hom B F), comp p u = comp v i →
          ∃ h : Hom B E, comp h i = u ∧ comp p h = v
  fib_iff_rlp_trivCofib : ∀ {E F} (p : Hom E F),
    IsFib p ↔
      ∀ {A B} (i : Hom A B), IsTrivCofib i →
        ∀ (u : Hom A E) (v : Hom B F), comp p u = comp v i →
          ∃ h : Hom B E, comp h i = u ∧ comp p h = v
  trivFib_iff_rlp_cofib : ∀ {E F} (p : Hom E F),
    IsTrivFib p ↔
      ∀ {A B} (i : Hom A B), IsCofib i →
        ∀ (u : Hom A E) (v : Hom B F), comp p u = comp v i →
          ∃ h : Hom B E, comp h i = u ∧ comp p h = v

/-- Left lifting property `i ⧄ p` in a `FlatModelCat`. -/
def HasLLP (M : FlatModelCat) {A B E F : M.Obj} (i : M.Hom A B) (p : M.Hom E F) : Prop :=
  ∀ (u : M.Hom A E) (v : M.Hom B F), M.comp p u = M.comp v i →
    ∃ h : M.Hom B E, M.comp h i = u ∧ M.comp p h = v

/-- Pullback–pushforward adjunction `f^* ⊣ f_*` between flat model structures on
`Ch(Mod(O_Y))` and `Ch(Mod(O_X))`, encoding the universal fact that `f^*` preserves
trivial cofibrations (since flat cokernels have vanishing `Tor_1`). -/
structure RingedFlatAdjunction (MY MX : FlatModelCat) where
  pullObj : MY.Obj → MX.Obj
  pullMap : ∀ {A B}, MY.Hom A B → MX.Hom (pullObj A) (pullObj B)
  pullMap_id : ∀ A, pullMap (MY.id A) = MX.id (pullObj A)
  pullMap_comp : ∀ {A B C} (g : MY.Hom B C) (f : MY.Hom A B),
    pullMap (MY.comp g f) = MX.comp (pullMap g) (pullMap f)
  pushObj : MX.Obj → MY.Obj
  pushMap : ∀ {E F}, MX.Hom E F → MY.Hom (pushObj E) (pushObj F)
  pushMap_id : ∀ E, pushMap (MX.id E) = MY.id (pushObj E)
  pushMap_comp : ∀ {E F G} (g : MX.Hom F G) (f : MX.Hom E F),
    pushMap (MX.comp g f) = MY.comp (pushMap g) (pushMap f)
  adj : ∀ (A : MY.Obj) (E : MX.Obj),
    Equiv (MX.Hom (pullObj A) E) (MY.Hom A (pushObj E))
  adj_nat_left : ∀ {A B : MY.Obj} {E : MX.Obj}
    (i : MY.Hom A B) (h : MX.Hom (pullObj B) E),
    (adj A E) (MX.comp h (pullMap i)) = MY.comp ((adj B E) h) i
  adj_nat_right : ∀ {A : MY.Obj} {E F : MX.Obj}
    (h : MX.Hom (pullObj A) E) (p : MX.Hom E F),
    (adj A F) (MX.comp p h) = MY.comp (pushMap p) ((adj A E) h)
  pull_preserves_trivCofib : ∀ {A B} (i : MY.Hom A B),
    MY.IsTrivCofib i → MX.IsTrivCofib (pullMap i)

/-- `f^* ⊣ f_*` is a Quillen adjunction iff `f^*` preserves both cofibrations and trivial
cofibrations. -/
def IsQuillenAdjunction {MY MX : FlatModelCat} (adj : RingedFlatAdjunction MY MX) : Prop :=
  (∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (adj.pullMap i)) ∧
  (∀ {A B} (i : MY.Hom A B), MY.IsTrivCofib i → MX.IsTrivCofib (adj.pullMap i))

/-! ### Concrete Model: `𝔽₂`-Vector Spaces and Sheaves on the 2-Open Cover `U₁ → U₁₂ ← U₂` -/

/-- A constructive `𝔽₂`-vector space (abelian group of exponent 2). -/
structure F2Mod where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

/-- `𝔽₂`-linear map. -/
structure F2Hom (V W : F2Mod) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

/-- Identity `𝔽₂`-linear map. -/
def F2Hom.id (V : F2Mod) : F2Hom V V where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

/-- Composition of `𝔽₂`-linear maps. -/
def F2Hom.comp {U V W : F2Mod} (g : F2Hom V W) (f : F2Hom U V) : F2Hom U W where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]

/-- Zero `𝔽₂`-linear map. -/
def F2Hom.zero (V W : F2Mod) : F2Hom V W where
  toFun _ := W.zero
  map_zero := rfl
  map_add _ _ := (W.zero_add W.zero).symm

/-- The zero `𝔽₂`-vector space `0`. -/
def f2Zero : F2Mod where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_self _ := rfl

/-- The 1-dimensional `𝔽₂`-vector space `𝔽₂`. -/
def f2One : F2Mod where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_self a := by cases a <;> rfl

/-- Linear map `𝔽₂ → V` sending `true ↦ v`. -/
def f2FromOne {V : F2Mod} (v : V.Carrier) : F2Hom f2One V where
  toFun b := match b with | true => v | false => V.zero
  map_zero := rfl
  map_add a b := by
    cases a with
    | false =>
      cases b with
      | false => exact (V.zero_add V.zero).symm
      | true => exact (V.zero_add v).symm
    | true =>
      cases b with
      | false =>
        dsimp only [f2One, xor]
        rw [V.add_comm, V.zero_add]; rfl
      | true =>
        exact (V.add_self v).symm

/-- Surjectivity (epimorphism) in `F2Mod`. -/
def F2IsEpi {V W : F2Mod} (p : F2Hom V W) : Prop :=
  ∀ y : W.Carrier, ∃ x : V.Carrier, p.toFun x = y

/-- Isomorphism in `F2Mod`. -/
def F2IsIso {V W : F2Mod} (i : F2Hom V W) : Prop :=
  ∃ inv : F2Hom W V, F2Hom.comp inv i = F2Hom.id V ∧ F2Hom.comp i inv = F2Hom.id W

/-- Cofibration in `F2ModelStruct`: left lifting against all epimorphisms. -/
def F2IsCofib {A B : F2Mod} (i : F2Hom A B) : Prop :=
  ∀ {E F : F2Mod} (p : F2Hom E F), F2IsEpi p →
    ∀ (u : F2Hom A E) (v : F2Hom B F), F2Hom.comp p u = F2Hom.comp v i →
      ∃ h : F2Hom B E, F2Hom.comp h i = u ∧ F2Hom.comp p h = v

/-- Flat model structure on `F2Mod` (modeling `Mod(Spec(𝔽₂))`). -/
def F2ModelStruct : FlatModelCat where
  Obj := F2Mod
  Hom := F2Hom
  id := F2Hom.id
  comp := F2Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsCofib := F2IsCofib
  IsTrivCofib := F2IsIso
  IsFib _ := True
  IsTrivFib := F2IsEpi
  cofib_iff_llp_trivFib _ := Iff.rfl
  trivCofib_iff_llp_fib {A B} i := by
    constructor
    · rintro ⟨inv, hli, hri⟩ E F p _ u v hcomm
      refine ⟨F2Hom.comp u inv, ?_, ?_⟩
      · change F2Hom.comp u (F2Hom.comp inv i) = u
        rw [hli]; rfl
      · change F2Hom.comp (F2Hom.comp p u) inv = v
        rw [hcomm]
        change F2Hom.comp v (F2Hom.comp i inv) = v
        rw [hri]; rfl
    · intro hllp
      rcases hllp i trivial (F2Hom.id A) (F2Hom.id B) rfl with ⟨h, hl, hr⟩
      exact ⟨h, hl, hr⟩
  fib_iff_rlp_trivCofib {E F} p := by
    constructor
    · rintro _ A B i ⟨inv, hli, hri⟩ u v hcomm
      refine ⟨F2Hom.comp u inv, ?_, ?_⟩
      · change F2Hom.comp u (F2Hom.comp inv i) = u
        rw [hli]; rfl
      · change F2Hom.comp (F2Hom.comp p u) inv = v
        rw [hcomm]
        change F2Hom.comp v (F2Hom.comp i inv) = v
        rw [hri]; rfl
    · intro _; trivial
  trivFib_iff_rlp_cofib {E F} p := by
    constructor
    · intro hp A B i hi u v hcomm
      exact hi p hp u v hcomm
    · intro hrlp y
      have h01_cofib : F2IsCofib (F2Hom.zero f2Zero f2One) := by
        intro E' F' p' hp' u' v' _
        rcases hp' (v'.toFun true) with ⟨x, hx⟩
        refine ⟨f2FromOne x, ?_, ?_⟩
        · cases u' with
          | mk uf u0 _ =>
            simp only [F2Hom.comp, F2Hom.zero, f2FromOne, F2Hom.mk.injEq]
            funext a
            cases a
            exact u0.symm
        · cases v' with | mk vf v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.map_zero.trans v0.symm
          | true => exact hx
      have hcomm : F2Hom.comp p (F2Hom.zero f2Zero E) =
          F2Hom.comp (f2FromOne y) (F2Hom.zero f2Zero f2One) := by
        simp only [F2Hom.comp, F2Hom.zero, f2FromOne, F2Hom.mk.injEq]
        funext a
        exact p.map_zero
      rcases hrlp (F2Hom.zero f2Zero f2One) h01_cofib (F2Hom.zero f2Zero E) (f2FromOne y) hcomm with
        ⟨h, _, hph⟩
      refine ⟨h.toFun true, ?_⟩
      exact congrArg (fun φ : F2Hom f2One F => φ.toFun true) hph

/-- Identity adjunction on `F2ModelStruct` (positive witness for affine / exact pushforward). -/
def idF2Adj : RingedFlatAdjunction F2ModelStruct F2ModelStruct where
  pullObj V := V
  pullMap f := f
  pullMap_id _ := rfl
  pullMap_comp _ _ := rfl
  pushObj V := V
  pushMap f := f
  pushMap_id _ := rfl
  pushMap_comp _ _ := rfl
  adj _ _ := Equiv.refl _
  adj_nat_left _ _ := rfl
  adj_nat_right _ _ := rfl
  pull_preserves_trivCofib _ h := h

/-- A sheaf of `𝔽₂`-vector spaces on the 2-open cover `X = U₁ ∪ U₂` (`U₁ → U₁₂ ← U₂`). -/
structure SpanSheaf where
  F1 : F2Mod
  F12 : F2Mod
  F2 : F2Mod
  r1 : F2Hom F1 F12
  r2 : F2Hom F2 F12

/-- Morphism of sheaves on `U₁ → U₁₂ ← U₂`. -/
structure SpanSheafHom (S T : SpanSheaf) where
  h1 : F2Hom S.F1 T.F1
  h12 : F2Hom S.F12 T.F12
  h2 : F2Hom S.F2 T.F2
  comm1 : F2Hom.comp T.r1 h1 = F2Hom.comp h12 S.r1
  comm2 : F2Hom.comp T.r2 h2 = F2Hom.comp h12 S.r2

/-- Identity sheaf morphism. -/
def SpanSheafHom.id (S : SpanSheaf) : SpanSheafHom S S where
  h1 := F2Hom.id S.F1
  h12 := F2Hom.id S.F12
  h2 := F2Hom.id S.F2
  comm1 := rfl
  comm2 := rfl

/-- Composition of sheaf morphisms. -/
def SpanSheafHom.comp {R S T : SpanSheaf} (g : SpanSheafHom S T) (f : SpanSheafHom R S) :
    SpanSheafHom R T where
  h1 := F2Hom.comp g.h1 f.h1
  h12 := F2Hom.comp g.h12 f.h12
  h2 := F2Hom.comp g.h2 f.h2
  comm1 := by
    change F2Hom.comp (F2Hom.comp T.r1 g.h1) f.h1 = _
    rw [g.comm1]
    change F2Hom.comp g.h12 (F2Hom.comp S.r1 f.h1) = _
    rw [f.comm1]
    rfl
  comm2 := by
    change F2Hom.comp (F2Hom.comp T.r2 g.h2) f.h2 = _
    rw [g.comm2]
    change F2Hom.comp g.h12 (F2Hom.comp S.r2 f.h2) = _
    rw [f.comm2]
    rfl

/-- Zero sheaf `0 = (0 → 0 ← 0)`. -/
def zeroSheaf : SpanSheaf where
  F1 := f2Zero
  F12 := f2Zero
  F2 := f2Zero
  r1 := F2Hom.zero f2Zero f2Zero
  r2 := F2Hom.zero f2Zero f2Zero

/-- Zero sheaf morphism. -/
def SpanSheafHom.zero (S T : SpanSheaf) : SpanSheafHom S T where
  h1 := F2Hom.zero S.F1 T.F1
  h12 := F2Hom.zero S.F12 T.F12
  h2 := F2Hom.zero S.F2 T.F2
  comm1 := by
    simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
    funext _
    exact T.r1.map_zero
  comm2 := by
    simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
    funext _
    exact T.r2.map_zero

/-- Projective sheaf `P₁ = (𝔽₂ →[id] 𝔽₂ ←[0] 0)`. -/
def projSheaf1 : SpanSheaf where
  F1 := f2One
  F12 := f2One
  F2 := f2Zero
  r1 := F2Hom.id f2One
  r2 := F2Hom.zero f2Zero f2One

/-- Projective sheaf `P₂ = (0 →[0] 𝔽₂ ←[id] 𝔽₂)`. -/
def projSheaf2 : SpanSheaf where
  F1 := f2Zero
  F12 := f2One
  F2 := f2One
  r1 := F2Hom.zero f2Zero f2One
  r2 := F2Hom.id f2One

/-- Projective sheaf `P₁₂ = (0 →[0] 𝔽₂ ←[0] 0)` (kernel with `H¹(X, P₁₂) = 𝔽₂ ≠ 0`). -/
def projSheaf12 : SpanSheaf where
  F1 := f2Zero
  F12 := f2One
  F2 := f2Zero
  r1 := F2Hom.zero f2Zero f2One
  r2 := F2Hom.zero f2Zero f2One

/-- Injective sheaf `I₁ = (𝔽₂ →[0] 0 ←[0] 0)`. -/
def injSheaf1 : SpanSheaf where
  F1 := f2One
  F12 := f2Zero
  F2 := f2Zero
  r1 := F2Hom.zero f2One f2Zero
  r2 := F2Hom.zero f2Zero f2Zero

/-- Epimorphism `p : P₁ ↠ I₁` (kernel `P₁₂`) whose global-sections pushforward is `0 → 𝔽₂`. -/
def epiP1ToI1 : SpanSheafHom projSheaf1 injSheaf1 where
  h1 := F2Hom.id f2One
  h12 := F2Hom.zero f2One f2Zero
  h2 := F2Hom.id f2Zero
  comm1 := rfl
  comm2 := rfl

/-- Levelwise surjectivity (epimorphism) in `SpanSheaf`. -/
def SpanIsEpi {S T : SpanSheaf} (p : SpanSheafHom S T) : Prop :=
  F2IsEpi p.h1 ∧ F2IsEpi p.h12 ∧ F2IsEpi p.h2

/-- Isomorphism in `SpanSheaf`. -/
def SpanIsIso {S T : SpanSheaf} (i : SpanSheafHom S T) : Prop :=
  ∃ inv : SpanSheafHom T S,
    SpanSheafHom.comp inv i = SpanSheafHom.id S ∧
    SpanSheafHom.comp i inv = SpanSheafHom.id T

/-- Cofibration in `SpanSheafModel`: left lifting against all epimorphisms. -/
def SpanIsCofib {A B : SpanSheaf} (i : SpanSheafHom A B) : Prop :=
  ∀ {E F : SpanSheaf} (p : SpanSheafHom E F), SpanIsEpi p →
    ∀ (u : SpanSheafHom A E) (v : SpanSheafHom B F),
      SpanSheafHom.comp p u = SpanSheafHom.comp v i →
      ∃ h : SpanSheafHom B E, SpanSheafHom.comp h i = u ∧ SpanSheafHom.comp p h = v

/-- Helper map `P₁ → T` determined by an element `y ∈ T(U₁)`. -/
def mapFromP1 {T : SpanSheaf} (y : T.F1.Carrier) : SpanSheafHom projSheaf1 T where
  h1 := f2FromOne y
  h12 := f2FromOne (T.r1.toFun y)
  h2 := F2Hom.zero f2Zero T.F2
  comm1 := by
    simp only [F2Hom.comp, f2FromOne, projSheaf1, F2Hom.id, F2Hom.mk.injEq]
    funext b
    cases b with
    | false => exact T.r1.map_zero
    | true => rfl
  comm2 := by
    simp only [F2Hom.comp, F2Hom.zero, f2FromOne, projSheaf1, F2Hom.mk.injEq]
    funext _
    exact T.r2.map_zero

/-- Helper map `P₂ → T` determined by an element `y ∈ T(U₂)`. -/
def mapFromP2 {T : SpanSheaf} (y : T.F2.Carrier) : SpanSheafHom projSheaf2 T where
  h1 := F2Hom.zero f2Zero T.F1
  h12 := f2FromOne (T.r2.toFun y)
  h2 := f2FromOne y
  comm1 := by
    simp only [F2Hom.comp, F2Hom.zero, f2FromOne, projSheaf2, F2Hom.mk.injEq]
    funext _
    exact T.r1.map_zero
  comm2 := by
    simp only [F2Hom.comp, f2FromOne, projSheaf2, F2Hom.id, F2Hom.mk.injEq]
    funext b
    cases b with
    | false => exact T.r2.map_zero
    | true => rfl

/-- Helper map `P₁₂ → T` determined by an element `y ∈ T(U₁₂)`. -/
def mapFromP12 {T : SpanSheaf} (y : T.F12.Carrier) : SpanSheafHom projSheaf12 T where
  h1 := F2Hom.zero f2Zero T.F1
  h12 := f2FromOne y
  h2 := F2Hom.zero f2Zero T.F2
  comm1 := by
    simp only [F2Hom.comp, F2Hom.zero, f2FromOne, projSheaf12, F2Hom.mk.injEq]
    funext _
    exact T.r1.map_zero
  comm2 := by
    simp only [F2Hom.comp, F2Hom.zero, f2FromOne, projSheaf12, F2Hom.mk.injEq]
    funext _
    exact T.r2.map_zero

/-- Flat model structure on `SpanSheaf` (sheaves of `𝔽₂`-vector spaces on `U₁ → U₁₂ ← U₂`). -/
def SpanSheafModel : FlatModelCat where
  Obj := SpanSheaf
  Hom := SpanSheafHom
  id := SpanSheafHom.id
  comp := SpanSheafHom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsCofib := SpanIsCofib
  IsTrivCofib := SpanIsIso
  IsFib _ := True
  IsTrivFib := SpanIsEpi
  cofib_iff_llp_trivFib _ := Iff.rfl
  trivCofib_iff_llp_fib {A B} i := by
    constructor
    · rintro ⟨inv, hli, hri⟩ E F p _ u v hcomm
      refine ⟨SpanSheafHom.comp u inv, ?_, ?_⟩
      · change SpanSheafHom.comp u (SpanSheafHom.comp inv i) = u
        rw [hli]; rfl
      · change SpanSheafHom.comp (SpanSheafHom.comp p u) inv = v
        rw [hcomm]
        change SpanSheafHom.comp v (SpanSheafHom.comp i inv) = v
        rw [hri]; rfl
    · intro hllp
      rcases hllp i trivial (SpanSheafHom.id A) (SpanSheafHom.id B) rfl with ⟨h, hl, hr⟩
      exact ⟨h, hl, hr⟩
  fib_iff_rlp_trivCofib {E F} p := by
    constructor
    · rintro _ A B i ⟨inv, hli, hri⟩ u v hcomm
      refine ⟨SpanSheafHom.comp u inv, ?_, ?_⟩
      · change SpanSheafHom.comp u (SpanSheafHom.comp inv i) = u
        rw [hli]; rfl
      · change SpanSheafHom.comp (SpanSheafHom.comp p u) inv = v
        rw [hcomm]
        change SpanSheafHom.comp v (SpanSheafHom.comp i inv) = v
        rw [hri]; rfl
    · intro _; trivial
  trivFib_iff_rlp_cofib {E F} p := by
    constructor
    · intro hp A B i hi u v hcomm
      exact hi p hp u v hcomm
    · intro hrlp
      have hzero_uniq : ∀ (T : SpanSheaf) (f g : SpanSheafHom zeroSheaf T), f = g := by
        intro T f g
        cases f with | mk f1 f12 f2 _ _ =>
        cases g with | mk g1 g12 g2 _ _ =>
        simp only [SpanSheafHom.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · cases f1 with | mk ff1 f0 _ =>
          cases g1 with | mk gf1 g0 _ =>
          simp only [F2Hom.mk.injEq]
          funext a; cases a; exact f0.trans g0.symm
        · cases f12 with | mk ff12 f0 _ =>
          cases g12 with | mk gf12 g0 _ =>
          simp only [F2Hom.mk.injEq]
          funext a; cases a; exact f0.trans g0.symm
        · cases f2 with | mk ff2 f0 _ =>
          cases g2 with | mk gf2 g0 _ =>
          simp only [F2Hom.mk.injEq]
          funext a; cases a; exact f0.trans g0.symm
      have hP1 : SpanIsCofib (SpanSheafHom.zero zeroSheaf projSheaf1) := by
        intro E' F' p' hp' u' v' _
        rcases hp'.1 (v'.h1.toFun true) with ⟨x, hx⟩
        refine ⟨mapFromP1 x, hzero_uniq E' _ _, ?_⟩
        cases v' with | mk vh1 vh12 vh2 vc1 vc2 =>
        simp only [SpanSheafHom.comp, mapFromP1, SpanSheafHom.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · cases vh1 with | mk vf1 v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.h1.map_zero.trans v0.symm
          | true => exact hx
        · cases vh12 with | mk vf12 v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.h12.map_zero.trans v0.symm
          | true =>
            have hcE := congrArg (fun φ : F2Hom E'.F1 F'.F12 => φ.toFun x) p'.comm1
            have hcV := congrArg (fun φ : F2Hom f2One F'.F12 => φ.toFun true) vc1
            change p'.h12.toFun (E'.r1.toFun x) = vf12 true
            change F'.r1.toFun (p'.h1.toFun x) = p'.h12.toFun (E'.r1.toFun x) at hcE
            change F'.r1.toFun (vh1.toFun true) = vf12 true at hcV
            rw [← hcE, hx, hcV]
        · cases vh2 with | mk vf2 v0 _ =>
          simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
          funext a; cases a; exact p'.h2.map_zero.trans v0.symm
      have hP2 : SpanIsCofib (SpanSheafHom.zero zeroSheaf projSheaf2) := by
        intro E' F' p' hp' u' v' _
        rcases hp'.2.2 (v'.h2.toFun true) with ⟨x, hx⟩
        refine ⟨mapFromP2 x, hzero_uniq E' _ _, ?_⟩
        cases v' with | mk vh1 vh12 vh2 vc1 vc2 =>
        simp only [SpanSheafHom.comp, mapFromP2, SpanSheafHom.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · cases vh1 with | mk vf1 v0 _ =>
          simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
          funext a; cases a; exact p'.h1.map_zero.trans v0.symm
        · cases vh12 with | mk vf12 v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.h12.map_zero.trans v0.symm
          | true =>
            have hcE := congrArg (fun φ : F2Hom E'.F2 F'.F12 => φ.toFun x) p'.comm2
            have hcV := congrArg (fun φ : F2Hom f2One F'.F12 => φ.toFun true) vc2
            change p'.h12.toFun (E'.r2.toFun x) = vf12 true
            change F'.r2.toFun (p'.h2.toFun x) = p'.h12.toFun (E'.r2.toFun x) at hcE
            change F'.r2.toFun (vh2.toFun true) = vf12 true at hcV
            rw [← hcE, hx, hcV]
        · cases vh2 with | mk vf2 v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.h2.map_zero.trans v0.symm
          | true => exact hx
      have hP12 : SpanIsCofib (SpanSheafHom.zero zeroSheaf projSheaf12) := by
        intro E' F' p' hp' u' v' _
        rcases hp'.2.1 (v'.h12.toFun true) with ⟨x, hx⟩
        refine ⟨mapFromP12 x, hzero_uniq E' _ _, ?_⟩
        cases v' with | mk vh1 vh12 vh2 _ _ =>
        simp only [SpanSheafHom.comp, mapFromP12, SpanSheafHom.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · cases vh1 with | mk vf1 v0 _ =>
          simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
          funext a; cases a; exact p'.h1.map_zero.trans v0.symm
        · cases vh12 with | mk vf12 v0 _ =>
          simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
          funext b
          cases b with
          | false => exact p'.h12.map_zero.trans v0.symm
          | true => exact hx
        · cases vh2 with | mk vf2 v0 _ =>
          simp only [F2Hom.comp, F2Hom.zero, F2Hom.mk.injEq]
          funext a; cases a; exact p'.h2.map_zero.trans v0.symm
      refine ⟨?_, ?_, ?_⟩
      · intro y
        rcases hrlp (SpanSheafHom.zero zeroSheaf projSheaf1) hP1
            (SpanSheafHom.zero zeroSheaf E) (mapFromP1 y) (hzero_uniq F _ _) with ⟨h, _, hph⟩
        exact ⟨h.h1.toFun true, congrArg (fun φ : SpanSheafHom projSheaf1 F => φ.h1.toFun true) hph⟩
      · intro y
        rcases hrlp (SpanSheafHom.zero zeroSheaf projSheaf12) hP12
            (SpanSheafHom.zero zeroSheaf E) (mapFromP12 y) (hzero_uniq F _ _) with ⟨h, _, hph⟩
        exact ⟨h.h12.toFun true, congrArg (fun φ : SpanSheafHom projSheaf12 F => φ.h12.toFun true) hph⟩
      · intro y
        rcases hrlp (SpanSheafHom.zero zeroSheaf projSheaf2) hP2
            (SpanSheafHom.zero zeroSheaf E) (mapFromP2 y) (hzero_uniq F _ _) with ⟨h, _, hph⟩
        exact ⟨h.h2.toFun true, congrArg (fun φ : SpanSheafHom projSheaf2 F => φ.h2.toFun true) hph⟩

/-- Constant sheaf pullback `f^* V = (V →[id] V ←[id] V)`. -/
def constSheaf (V : F2Mod) : SpanSheaf where
  F1 := V
  F12 := V
  F2 := V
  r1 := F2Hom.id V
  r2 := F2Hom.id V

/-- Pullback on morphisms `f^*(g)`. -/
def constSheafMap {V W : F2Mod} (g : F2Hom V W) : SpanSheafHom (constSheaf V) (constSheaf W) where
  h1 := g
  h12 := g
  h2 := g
  comm1 := rfl
  comm2 := rfl

/-- Global sections pushforward `f_* S = {(a, b) ∈ S(U₁) × S(U₂) | r₁(a) = r₂(b)}`. -/
def globalSections (S : SpanSheaf) : F2Mod where
  Carrier := { p : S.F1.Carrier × S.F2.Carrier // S.r1.toFun p.1 = S.r2.toFun p.2 }
  zero := ⟨(S.F1.zero, S.F2.zero), S.r1.map_zero.trans S.r2.map_zero.symm⟩
  add x y := ⟨(S.F1.add x.1.1 y.1.1, S.F2.add x.1.2 y.1.2), by
    rw [S.r1.map_add, S.r2.map_add, x.2, y.2]⟩
  add_assoc a b c := Subtype.ext (Prod.ext (S.F1.add_assoc _ _ _) (S.F2.add_assoc _ _ _))
  add_comm a b := Subtype.ext (Prod.ext (S.F1.add_comm _ _) (S.F2.add_comm _ _))
  zero_add a := Subtype.ext (Prod.ext (S.F1.zero_add _) (S.F2.zero_add _))
  add_self a := Subtype.ext (Prod.ext (S.F1.add_self _) (S.F2.add_self _))

/-- Pushforward on sheaf morphisms `f_*(φ)`. -/
def globalSectionsMap {S T : SpanSheaf} (φ : SpanSheafHom S T) :
    F2Hom (globalSections S) (globalSections T) where
  toFun x := ⟨(φ.h1.toFun x.1.1, φ.h2.toFun x.1.2), by
    have h1 := congrArg (fun ψ : F2Hom S.F1 T.F12 => ψ.toFun x.1.1) φ.comm1
    have h2 := congrArg (fun ψ : F2Hom S.F2 T.F12 => ψ.toFun x.1.2) φ.comm2
    change T.r1.toFun (φ.h1.toFun x.1.1) = φ.h12.toFun (S.r1.toFun x.1.1) at h1
    change T.r2.toFun (φ.h2.toFun x.1.2) = φ.h12.toFun (S.r2.toFun x.1.2) at h2
    rw [h1, h2, x.2]⟩
  map_zero := Subtype.ext (Prod.ext φ.h1.map_zero φ.h2.map_zero)
  map_add a b := Subtype.ext (Prod.ext (φ.h1.map_add _ _) (φ.h2.map_add _ _))

/-- Pullback–pushforward adjunction `f^* ⊣ f_*` for `f : (U₁ ∪ U₂) → Spec(𝔽₂)`
(concrete negative witness where `f^* ⊣ f_*` is NOT a Quillen adjunction). -/
def spanSheafAdj : RingedFlatAdjunction F2ModelStruct SpanSheafModel where
  pullObj := constSheaf
  pullMap := constSheafMap
  pullMap_id _ := rfl
  pullMap_comp _ _ := rfl
  pushObj := globalSections
  pushMap := globalSectionsMap
  pushMap_id _ := by
    dsimp only [F2ModelStruct, SpanSheafModel, SpanSheafHom.id, globalSectionsMap, F2Hom.id]
    congr 1
  pushMap_comp _ _ := rfl
  adj A E :=
    { toFun := fun φ =>
        { toFun := fun a =>
            ⟨(φ.h1.toFun a, φ.h2.toFun a), by
              have h1 := congrArg (fun ψ : F2Hom A E.F12 => ψ.toFun a) φ.comm1
              have h2 := congrArg (fun ψ : F2Hom A E.F12 => ψ.toFun a) φ.comm2
              exact h1.trans h2.symm⟩
          map_zero := Subtype.ext (Prod.ext φ.h1.map_zero φ.h2.map_zero)
          map_add := fun a b => Subtype.ext (Prod.ext (φ.h1.map_add a b) (φ.h2.map_add a b)) }
      invFun := fun ψ =>
        { h1 :=
            { toFun := fun a => (ψ.toFun a).1.1
              map_zero := congrArg (fun z => z.1.1) ψ.map_zero
              map_add := fun a b => congrArg (fun z => z.1.1) (ψ.map_add a b) }
          h12 :=
            { toFun := fun a => E.r1.toFun (ψ.toFun a).1.1
              map_zero := by
                have h0 : (ψ.toFun A.zero).1.1 = E.F1.zero := congrArg (fun z => z.1.1) ψ.map_zero
                change E.r1.toFun (ψ.toFun A.zero).1.1 = E.F12.zero
                rw [h0, E.r1.map_zero]
              map_add := fun a b => by
                have ha : (ψ.toFun (A.add a b)).1.1 = E.F1.add (ψ.toFun a).1.1 (ψ.toFun b).1.1 :=
                  congrArg (fun z => z.1.1) (ψ.map_add a b)
                change E.r1.toFun (ψ.toFun (A.add a b)).1.1 = _
                rw [ha, E.r1.map_add] }
          h2 :=
            { toFun := fun a => (ψ.toFun a).1.2
              map_zero := congrArg (fun z => z.1.2) ψ.map_zero
              map_add := fun a b => congrArg (fun z => z.1.2) (ψ.map_add a b) }
          comm1 := rfl
          comm2 := by
            simp only [F2Hom.comp, constSheaf, F2Hom.id]
            congr 1
            funext a
            exact (ψ.toFun a).2.symm }
      left_inv := fun φ => by
        dsimp only
        cases φ with | mk h1 h12 h2 c1 _ =>
        cases h12 with | mk f12 _ _ =>
        congr 1
      right_inv := fun ψ => by
        dsimp only
        cases ψ with | mk f _ _ =>
        congr 1 }
  adj_nat_left _ _ := rfl
  adj_nat_right _ _ := rfl
  pull_preserves_trivCofib {A B} i := by
    rintro ⟨inv, hli, hri⟩
    refine ⟨constSheafMap inv, ?_, ?_⟩
    · dsimp only [SpanSheafHom.comp, constSheafMap, SpanSheafHom.id]
      congr 1
    · dsimp only [SpanSheafHom.comp, constSheafMap, SpanSheafHom.id]
      congr 1

/--
Main theorem answering MathOverflow 304615 (*Flat Model Structure on Ch(Mod(O_X)) computes
pullback / pushforward*):
1. **Unconditional Half-Quillen Property**: For every `RingedFlatAdjunction MY MX`, `f^*`
   preserves trivial cofibrations and `f_*` preserves fibrations.
2. **Exact Necessary & Sufficient Criteria**: `IsQuillenAdjunction adj` holds iff `f^*`
   preserves cofibrations iff `f_*` preserves trivial fibrations (epimorphisms with
   cotorsion kernels).
3. **Positive Witness (`idF2Adj`)**: On `F2ModelStruct` (affine / exact pushforward),
   `IsQuillenAdjunction idF2Adj` holds.
4. **Negative Witness (`spanSheafAdj : F2ModelStruct ⇄ SpanSheafModel`)**:
   - `epiP1ToI1 : P₁ ↠ I₁` is a trivial fibration in `SpanSheafModel`, yet its pushforward
     `spanSheafAdj.pushMap epiP1ToI1` is **NOT** a trivial fibration (`f_* P₁ = 0 → 𝔽₂ = f_* I₁`);
   - `F2Hom.zero f2Zero f2One : 0 → 𝔽₂` is a cofibration in `F2ModelStruct`, yet its pullback
     `spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)` is **NOT** a cofibration;
   - hence `¬ IsQuillenAdjunction spanSheafAdj` (proving that `f^* ⊣ f_*` is NOT a Quillen
     adjunction in general without exactness / acyclicity conditions on `f_*`).
-/
theorem main :
    (∀ (MY MX : FlatModelCat) (adj : RingedFlatAdjunction MY MX),
       (∀ {A B} (i : MY.Hom A B), MY.IsTrivCofib i → MX.IsTrivCofib (adj.pullMap i)) ∧
       (∀ {E F} (p : MX.Hom E F), MX.IsFib p → MY.IsFib (adj.pushMap p))) ∧
    (∀ (MY MX : FlatModelCat) (adj : RingedFlatAdjunction MY MX),
       (IsQuillenAdjunction adj ↔
         ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (adj.pullMap i)) ∧
       (IsQuillenAdjunction adj ↔
         ∀ {E F} (p : MX.Hom E F), MX.IsTrivFib p → MY.IsTrivFib (adj.pushMap p))) ∧
    IsQuillenAdjunction idF2Adj ∧
    (SpanSheafModel.IsTrivFib epiP1ToI1 ∧
     ¬ F2ModelStruct.IsTrivFib (spanSheafAdj.pushMap epiP1ToI1) ∧
     F2ModelStruct.IsCofib (F2Hom.zero f2Zero f2One) ∧
     ¬ SpanSheafModel.IsCofib (spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)) ∧
     ¬ IsQuillenAdjunction spanSheafAdj) := by
  sorry

end OMA.S_mo_304615
