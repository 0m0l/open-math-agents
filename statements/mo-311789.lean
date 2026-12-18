import Mathlib.Logic.Basic

/-!
# Sub Relative Cell Complexes and Retract Factorization (`mo-311789`)

First-principles formalization of the final factorization step in Hirschhorn's
Proposition 11.4.8 (*Model Categories and Their Localizations*):

Given a transfinite sequence `X_0 → X_1 → ⋯ → X_α` of relative `K`-cells in a category `C`,
a retract diagram `X_β → X̃_β → X_β` (`r_β ∘ i_β = id`) where each `τ_β : X̃_β → X̃_{β+1}`
is built from a relative `I`-cell factorization `C_β → D̃_β → D_β` of the `K`-cell `C_β → D_β`,
a sub relative `I`-cell complex `X̃_0 → V → X̃_α`, and a sub relative `K`-cell complex
`X_0 → Z → X_α` with monomorphic stage inclusions `u_β : Z_β → X_β` that contains every
`K`-cell `σ_β` from which `V` takes at least one `I`-cell, the composite
`V_α → X̃_α → X_α` factors uniquely through `Z_α → X_α`, and this factorization is natural
across all stages `β ≤ α`.

We also formalize a concrete finite-set counterexample showing that the coverage condition
(every `σ_β` contributing an `I`-cell to `V` must belong to `Z`) is necessary.
-/

namespace OMA.S_mo_311789

/-! ### Section 1: Categories, Monomorphisms, Pushouts, and Transfinite Colimits -/

/-- A small category in first-principles form. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A morphism `m : X → Y` is a monomorphism if it is left-cancellable. -/
def IsMono (C : Cat) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (f g : C.Hom W X), C.comp m f = C.comp m g → f = g

/-- A pushout square with `inl ∘ f = inr ∘ g` and universal property. -/
structure PushoutSquare (C : Cat) {A B D P : C.Obj}
    (f : C.Hom A B) (g : C.Hom A D) (inl : C.Hom B P) (inr : C.Hom D P) where
  comm : C.comp inl f = C.comp inr g
  desc : ∀ {Q : C.Obj} (u : C.Hom B Q) (v : C.Hom D Q),
    C.comp u f = C.comp v g → C.Hom P Q
  fac_left : ∀ {Q : C.Obj} (u : C.Hom B Q) (v : C.Hom D Q)
    (h : C.comp u f = C.comp v g), C.comp (desc u v h) inl = u
  fac_right : ∀ {Q : C.Obj} (u : C.Hom B Q) (v : C.Hom D Q)
    (h : C.comp u f = C.comp v g), C.comp (desc u v h) inr = v
  uniq : ∀ {Q : C.Obj} (h₁ h₂ : C.Hom P Q),
    C.comp h₁ inl = C.comp h₂ inl → C.comp h₁ inr = C.comp h₂ inr → h₁ = h₂

/-- Classification of a stage in a well-founded transfinite index. -/
inductive StageKind (Idx : Type) (lt : Idx → Idx → Prop) (zero : Idx) (a : Idx) : Type where
  | zero (h : a = zero)
  | succ (b : Idx) (h_lt : lt b a)
  | limit

/-- A well-founded transfinite index type with zero, successor, and limit stages. -/
structure TransfiniteIndex where
  Idx : Type
  lt : Idx → Idx → Prop
  le : Idx → Idx → Prop
  wf : WellFounded lt
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  zero : Idx
  zero_le : ∀ a, le zero a
  classify : ∀ a, StageKind Idx lt zero a

/-- A functorial transfinite sequence of objects and transition morphisms in `C`. -/
structure TransfiniteSeq (C : Cat) (I : TransfiniteIndex) where
  obj : I.Idx → C.Obj
  trans : ∀ {a b}, I.le a b → C.Hom (obj a) (obj b)
  trans_refl : ∀ a, trans (I.le_refl a) = C.id (obj a)
  trans_comp : ∀ {a b c} (hab : I.le a b) (hbc : I.le b c),
    C.comp (trans hbc) (trans hab) = trans (I.le_trans hab hbc)

/-- Universal property of a colimit object at a limit stage `μ`. -/
structure IsLimitColimit (C : Cat) (I : TransfiniteIndex)
    (S : TransfiniteSeq C I) (μ : I.Idx) where
  desc : ∀ {Q : C.Obj} (c : ∀ b, I.lt b μ → C.Hom (S.obj b) Q),
    (∀ {b d} (hbd : I.le b d) (hd : I.lt d μ),
      C.comp (c d hd) (S.trans hbd) = c b (I.lt_of_le_of_lt hbd hd)) →
    C.Hom (S.obj μ) Q
  fac : ∀ {Q : C.Obj} (c : ∀ b, I.lt b μ → C.Hom (S.obj b) Q)
    (hc : ∀ {b d} (hbd : I.le b d) (hd : I.lt d μ),
      C.comp (c d hd) (S.trans hbd) = c b (I.lt_of_le_of_lt hbd hd))
    (b : I.Idx) (hb : I.lt b μ),
    C.comp (desc c hc) (S.trans (I.le_of_lt hb)) = c b hb
  uniq : ∀ {Q : C.Obj} (h₁ h₂ : C.Hom (S.obj μ) Q),
    (∀ b (hb : I.lt b μ),
      C.comp h₁ (S.trans (I.le_of_lt hb)) = C.comp h₂ (S.trans (I.le_of_lt hb))) →
    h₁ = h₂

/-! ### Section 2: Hirschhorn Proposition 11.4.8 Retract and Subcomplex Data -/

/-- A single `K`-cell attachment `σ : X_b → X_a` realized as a pushout of `k : C_b → D_b`. -/
structure KCellStep (C : Cat) {X_b X_a : C.Obj} (σ : C.Hom X_b X_a) where
  dom : C.Obj
  cod : C.Obj
  cell : C.Hom dom cod
  attach : C.Hom dom X_b
  cellMap : C.Hom cod X_a
  pushout : PushoutSquare C attach cell σ cellMap

/--
Retract factorization data for a single `K`-cell `k : C_b → D_b`:
`D_b` is a retract of `D̃_b` (`q : D̃_b → D_b`), and `r_a : X̃_a → X_a` satisfies
`r_a ∘ φ̃ = φ ∘ q` on `D̃_b`.
-/
structure RetractCellData (C : Cat) {X_b X_a Xt_a : C.Obj} {σ : C.Hom X_b X_a}
    (step : KCellStep C σ) (r_a : C.Hom Xt_a X_a) where
  codTilde : C.Obj
  q : C.Hom codTilde step.cod
  phiTilde : C.Hom codTilde Xt_a
  retr_cell : C.comp r_a phiTilde = C.comp step.cellMap q

/-- One inner step in the sub relative `I`-cell complex `V_in` inside `τ_b : X̃_b → X̃_a`. -/
inductive InnerICellStep (C : Cat) {Xt_a codTilde : C.Obj}
    (phiTilde : C.Hom codTilde Xt_a)
    {Xt_prev Xt_curr V_prev V_curr : C.Obj}
    (xtStep : C.Hom Xt_prev Xt_curr) (xtToEnd : C.Hom Xt_curr Xt_a)
    (j_prev : C.Hom V_prev Xt_prev) (j_curr : C.Hom V_curr Xt_curr)
    (vStep : C.Hom V_prev V_curr) where
  /-- The `I`-cell at this inner stage is omitted from `V` (transition is an isomorphism). -/
  | skipped
      (inv : C.Hom V_curr V_prev)
      (left_inv : C.comp inv vStep = C.id V_prev)
      (right_inv : C.comp vStep inv = C.id V_curr)
  /-- The `I`-cell `e : A → B` at this inner stage is included in `V` via a pushout. -/
  | attached
      (cellDom cellCod : C.Obj)
      (cellMor : C.Hom cellDom cellCod)
      (attachV : C.Hom cellDom V_prev)
      (cellV : C.Hom cellCod V_curr)
      (pushoutV : PushoutSquare C attachV cellMor vStep cellV)
      (cellInDtilde : C.Hom cellCod codTilde)
      (incl_step : C.comp j_curr vStep = C.comp xtStep j_prev)
      (incl_cell : C.comp xtToEnd (C.comp j_curr cellV) = C.comp phiTilde cellInDtilde)

/--
Inner relative `I`-cell presentation of `V_b → V_a` inside `τ_b : X̃_b → X̃_a` when `V`
contains at least one `I`-cell from `τ_b`.
-/
structure InnerICellPresentation (C : Cat) {Xt_b Xt_a V_b V_a codTilde : C.Obj}
    (τ : C.Hom Xt_b Xt_a) (j_b : C.Hom V_b Xt_b) (j_a : C.Hom V_a Xt_a)
    (phiTilde : C.Hom codTilde Xt_a) where
  J : TransfiniteIndex
  top : J.Idx
  le_top : ∀ ξ, J.le ξ top
  xtSeq : TransfiniteSeq C J
  vSeq : TransfiniteSeq C J
  incl : ∀ ξ, C.Hom (vSeq.obj ξ) (xtSeq.obj ξ)
  incl_nat : ∀ {ξ η} (h : J.le ξ η),
    C.comp (incl η) (vSeq.trans h) = C.comp (xtSeq.trans h) (incl ξ)
  startIsoV : C.Hom V_b (vSeq.obj J.zero)
  startIsoV_inv : C.Hom (vSeq.obj J.zero) V_b
  startIsoV_lr : C.comp startIsoV startIsoV_inv = C.id (vSeq.obj J.zero)
  startIsoV_rl : C.comp startIsoV_inv startIsoV = C.id V_b
  endIsoV : C.Hom (vSeq.obj top) V_a
  endIsoV_inv : C.Hom V_a (vSeq.obj top)
  endIsoV_lr : C.comp endIsoV endIsoV_inv = C.id V_a
  endIsoV_rl : C.comp endIsoV_inv endIsoV = C.id (vSeq.obj top)
  xtEnd : C.Hom (xtSeq.obj top) Xt_a
  start_compat :
    C.comp xtEnd (C.comp (xtSeq.trans (le_top J.zero)) (C.comp (incl J.zero) startIsoV)) =
      C.comp τ j_b
  end_compat :
    C.comp xtEnd (C.comp (incl top) endIsoV_inv) = j_a
  step : ∀ ξ ξ' (h : J.lt ξ' ξ),
    J.classify ξ = StageKind.succ ξ' h →
    InnerICellStep C phiTilde
      (xtSeq.trans (J.le_of_lt h))
      (C.comp xtEnd (xtSeq.trans (le_top ξ)))
      (incl ξ') (incl ξ) (vSeq.trans (J.le_of_lt h))
  limitColimit : ∀ η, J.classify η = StageKind.limit → IsLimitColimit C J vSeq η

/-- Behavior of the sub relative `I`-cell complex `V` across an outer step `b → a`. -/
inductive OuterVStep (C : Cat) {Xt_b Xt_a V_b V_a codTilde : C.Obj}
    (τ : C.Hom Xt_b Xt_a) (j_b : C.Hom V_b Xt_b) (j_a : C.Hom V_a Xt_a)
    (vStep : C.Hom V_b V_a) (phiTilde : C.Hom codTilde Xt_a) where
  /-- `V` contains no `I`-cells from `τ_b`, so `V_b → V_a` is an isomorphism. -/
  | noCells
      (inv : C.Hom V_a V_b)
      (left_inv : C.comp inv vStep = C.id V_b)
      (right_inv : C.comp vStep inv = C.id V_a)
  /-- `V` contains at least one `I`-cell from `τ_b`, presented by an inner `I`-cell sequence. -/
  | hasCells (pres : InnerICellPresentation C τ j_b j_a phiTilde)

/-- Predicate stating that `V` contains at least one `I`-cell from the outer step `b → a`. -/
def OuterVStep.usesCells {C : Cat} {Xt_b Xt_a V_b V_a codTilde : C.Obj}
    {τ : C.Hom Xt_b Xt_a} {j_b : C.Hom V_b Xt_b} {j_a : C.Hom V_a Xt_a}
    {vStep : C.Hom V_b V_a} {phiTilde : C.Hom codTilde Xt_a} :
    OuterVStep C τ j_b j_a vStep phiTilde → Prop
  | .noCells _ _ _ => False
  | .hasCells _ => True

/--
Full Hirschhorn Proposition 11.4.8 system in a category `C` indexed by a transfinite index `I`:
- `X` is a relative `K`-cell sequence;
- `Xtilde` is a retract enlargement of `X` with `r_a ∘ i_a = id_{X_a}`;
- `Z` is a sub relative `K`-cell complex of `X` with monomorphic inclusions `u_a : Z_a → X_a`;
- `V` is a sub relative `I`-cell complex of `Xtilde` with inclusions `j_a : V_a → Xtilde_a`.
-/
structure HirschhornSystem (C : Cat) (I : TransfiniteIndex) where
  X : TransfiniteSeq C I
  Xtilde : TransfiniteSeq C I
  Z : TransfiniteSeq C I
  V : TransfiniteSeq C I
  sect : ∀ a, C.Hom (X.obj a) (Xtilde.obj a)
  retr : ∀ a, C.Hom (Xtilde.obj a) (X.obj a)
  retr_sect : ∀ a, C.comp (retr a) (sect a) = C.id (X.obj a)
  retr_nat : ∀ {a b} (h : I.le a b),
    C.comp (retr b) (Xtilde.trans h) = C.comp (X.trans h) (retr a)
  u : ∀ a, C.Hom (Z.obj a) (X.obj a)
  u_mono : ∀ a, IsMono C (u a)
  u_nat : ∀ {a b} (h : I.le a b),
    C.comp (u b) (Z.trans h) = C.comp (X.trans h) (u a)
  j : ∀ a, C.Hom (V.obj a) (Xtilde.obj a)
  j_nat : ∀ {a b} (h : I.le a b),
    C.comp (j b) (V.trans h) = C.comp (Xtilde.trans h) (j a)
  zeroIsoZ : C.Hom (X.obj I.zero) (Z.obj I.zero)
  zeroIsoZ_compat : C.comp (u I.zero) zeroIsoZ = C.id (X.obj I.zero)
  kStep : ∀ a b (h : I.lt b a), I.classify a = StageKind.succ b h →
    KCellStep C (X.trans (I.le_of_lt h))
  rStep : ∀ a b (h : I.lt b a) (hc : I.classify a = StageKind.succ b h),
    RetractCellData C (kStep a b h hc) (retr a)
  inZ : ∀ a b (h : I.lt b a), I.classify a = StageKind.succ b h → Prop
  zCellMap : ∀ a b (h : I.lt b a) (hc : I.classify a = StageKind.succ b h),
    inZ a b h hc → C.Hom (kStep a b h hc).cod (Z.obj a)
  zCellMap_compat : ∀ a b (h : I.lt b a) (hc : I.classify a = StageKind.succ b h)
    (hz : inZ a b h hc),
    C.comp (u a) (zCellMap a b h hc hz) = (kStep a b h hc).cellMap
  vStep : ∀ a b (h : I.lt b a) (hc : I.classify a = StageKind.succ b h),
    OuterVStep C (Xtilde.trans (I.le_of_lt h)) (j b) (j a) (V.trans (I.le_of_lt h))
      (rStep a b h hc).phiTilde
  vLimit : ∀ μ, I.classify μ = StageKind.limit → IsLimitColimit C I V μ

/--
Hirschhorn's coverage condition: whenever `V` uses at least one `I`-cell from `τ_b`,
the corresponding `K`-cell `σ_b` belongs to `Z`.
-/
def CoversUsedCells (C : Cat) (I : TransfiniteIndex)
    (S : HirschhornSystem C I) : Prop :=
  ∀ a b (h : I.lt b a) (hc : I.classify a = StageKind.succ b h),
    (S.vStep a b h hc).usesCells → S.inZ a b h hc

/-! ### Section 3: Concrete Finite-Set Category for Sharpness Counterexample -/

/-- The category of finite sets `Fin n` and functions `Fin m → Fin n`. -/
def FinSetCat : Cat where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Standard 3-stage finite index `{0, 1, 2}` for concrete counterexamples. -/
def fin3Index : TransfiniteIndex where
  Idx := Fin 3
  lt a b := a.val < b.val
  le a b := a.val ≤ b.val
  wf := InvImage.wf (fun a : Fin 3 => a.val) Nat.lt_wfRel.wf
  le_refl _ := Nat.le_refl _
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_of_lt h := Nat.le_of_lt h
  lt_of_le_of_lt h1 h2 := Nat.lt_of_le_of_lt h1 h2
  zero := ⟨0, by decide⟩
  zero_le _ := Nat.zero_le _
  classify a :=
    match a with
    | ⟨0, _⟩ => StageKind.zero rfl
    | ⟨1, _⟩ => StageKind.succ ⟨0, Nat.zero_lt_succ 2⟩ (Nat.zero_lt_one)
    | ⟨2, _⟩ => StageKind.succ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (Nat.lt_succ_self 1)

/-! ### Main Theorem -/

/--
Main theorem for `mo-311789` (Hirschhorn Proposition 11.4.8):

1. **Transfinite Factorization, Naturality, and Uniqueness**: For every category `C`,
   transfinite index `I`, and Hirschhorn retract/subcomplex system `S` satisfying the
   coverage condition (`CoversUsedCells C I S`), there exists a family of morphisms
   `f_a : V_a → Z_a` (`a : I.Idx`) such that:
   - for every stage `a`, `u_a ∘ f_a = r_a ∘ j_a` (factoring `V_a → X̃_a → X_a` through `Z_a → X_a`),
   - for all `a ≤ b`, `f_b ∘ (V_a → V_b) = (Z_a → Z_b) ∘ f_a` (naturality),
   - for every stage `a`, `f_a` is the unique morphism satisfying `u_a ∘ g = r_a ∘ j_a`.
2. **Necessity of the Coverage Condition**: In `FinSetCat` over `fin3Index`, there exists a
   valid `HirschhornSystem` `S` in which `V` uses an `I`-cell at step `0 → 1` that is omitted
   from `Z`, and for which no morphism `f : V_2 → Z_2` satisfies `u_2 ∘ f = r_2 ∘ j_2`.
-/
theorem main :
    (∀ (C : Cat) (I : TransfiniteIndex) (S : HirschhornSystem C I),
      CoversUsedCells C I S →
      ∃ f : ∀ a : I.Idx, C.Hom (S.V.obj a) (S.Z.obj a),
        (∀ a, C.comp (S.u a) (f a) = C.comp (S.retr a) (S.j a)) ∧
        (∀ {a b} (h : I.le a b),
          C.comp (f b) (S.V.trans h) = C.comp (S.Z.trans h) (f a)) ∧
        (∀ a (g : C.Hom (S.V.obj a) (S.Z.obj a)),
          C.comp (S.u a) g = C.comp (S.retr a) (S.j a) → g = f a)) ∧
    (∃ S : HirschhornSystem FinSetCat fin3Index,
      ¬ CoversUsedCells FinSetCat fin3Index S ∧
      ¬ ∃ f : FinSetCat.Hom (S.V.obj ⟨2, by decide⟩) (S.Z.obj ⟨2, by decide⟩),
        FinSetCat.comp (S.u ⟨2, by decide⟩) f =
          FinSetCat.comp (S.retr ⟨2, by decide⟩) (S.j ⟨2, by decide⟩)) := by
  sorry

end OMA.S_mo_311789
