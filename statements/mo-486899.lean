import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_486899

/-!
# Internal Logic of Markov Categories (`mo-486899`)

We formalize the syntax, equational inference system, and categorical semantics
of the internal logic of Markov categories (affine-with-copying / commutative
call-by-value `let`-calculus), together with its canonical model in the Kleisli
category of the finite rational distribution monad (`FinStoch`) and concrete
positive and negative witnesses separating Markov logic from Cartesian logic.
-/

/-! ## Section 1: Markov Categories -/

/-- A symmetric monoidal category equipped with coherent commutative comonoids
`(copy, del)` whose discard morphism `del` is natural (semicartesian/causal). -/
structure MarkovCat (Obj : Type) (Hom : Obj → Obj → Type)
    (unitObj : Obj) (tensorObj : Obj → Obj → Obj) where
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (g₂ : Hom Y₂ Z₂) (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    comp (tensorHom g₁ g₂) (tensorHom f₁ f₂) = tensorHom (comp g₁ f₁) (comp g₂ f₂)
  assoc : ∀ X Y Z : Obj, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z : Obj, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv : ∀ X Y Z : Obj, comp (assoc X Y Z) (assocInv X Y Z) = id (tensorObj X (tensorObj Y Z))
  inv_assoc : ∀ X Y Z : Obj, comp (assocInv X Y Z) (assoc X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_nat : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f₁ f₂) f₃) =
    comp (tensorHom f₁ (tensorHom f₂ f₃)) (assoc X₁ X₂ X₃)
  lunit : ∀ X : Obj, Hom (tensorObj unitObj X) X
  lunitInv : ∀ X : Obj, Hom X (tensorObj unitObj X)
  lunit_inv : ∀ X : Obj, comp (lunit X) (lunitInv X) = id X
  inv_lunit : ∀ X : Obj, comp (lunitInv X) (lunit X) = id (tensorObj unitObj X)
  lunit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (lunit Y) (tensorHom (id unitObj) f) = comp f (lunit X)
  runit : ∀ X : Obj, Hom (tensorObj X unitObj) X
  runitInv : ∀ X : Obj, Hom X (tensorObj X unitObj)
  runit_inv : ∀ X : Obj, comp (runit X) (runitInv X) = id X
  inv_runit : ∀ X : Obj, comp (runitInv X) (runit X) = id (tensorObj X unitObj)
  runit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (runit Y) (tensorHom f (id unitObj)) = comp f (runit X)
  swap : ∀ X Y : Obj, Hom (tensorObj X Y) (tensorObj Y X)
  swap_swap : ∀ X Y : Obj, comp (swap Y X) (swap X Y) = id (tensorObj X Y)
  swap_nat : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    comp (swap Y₁ Y₂) (tensorHom f₁ f₂) = comp (tensorHom f₂ f₁) (swap X₁ X₂)
  lunit_swap : ∀ X : Obj, comp (lunit X) (swap X unitObj) = runit X
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (lunit Y)) (assoc X unitObj Y) = tensorHom (runit X) (id Y)
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (id W) (assoc X Y Z)) (comp (assoc W (tensorObj X Y) Z) (tensorHom (assoc W X Y) (id Z))) =
    comp (assoc W X (tensorObj Y Z)) (assoc (tensorObj W X) Y Z)
  hexagon : ∀ X Y Z : Obj,
    comp (assoc Y Z X) (comp (swap X (tensorObj Y Z)) (assoc X Y Z)) =
    comp (tensorHom (id Y) (swap X Z)) (comp (assoc Y X Z) (tensorHom (swap X Y) (id Z)))
  copy : ∀ X : Obj, Hom X (tensorObj X X)
  del : ∀ X : Obj, Hom X unitObj
  del_natural : ∀ {X Y : Obj} (f : Hom X Y), comp (del Y) f = del X
  del_unit : del unitObj = id unitObj
  del_tensor : ∀ X Y : Obj,
    del (tensorObj X Y) = comp (lunit unitObj) (tensorHom (del X) (del Y))
  copy_assoc : ∀ X : Obj,
    comp (assoc X X X) (comp (tensorHom (copy X) (id X)) (copy X)) =
    comp (tensorHom (id X) (copy X)) (copy X)
  copy_comm : ∀ X : Obj, comp (swap X X) (copy X) = copy X
  copy_del_left : ∀ X : Obj,
    comp (lunit X) (comp (tensorHom (del X) (id X)) (copy X)) = id X
  copy_del_right : ∀ X : Obj,
    comp (runit X) (comp (tensorHom (id X) (del X)) (copy X)) = id X
  copy_unit : copy unitObj = lunitInv unitObj
  copy_tensor : ∀ X Y : Obj,
    copy (tensorObj X Y) =
    comp (assocInv X Y (tensorObj X Y))
      (comp (tensorHom (id X) (assoc Y X Y))
        (comp (tensorHom (id X) (tensorHom (swap X Y) (id Y)))
          (comp (tensorHom (id X) (assocInv X Y Y))
            (comp (assoc X X (tensorObj Y Y))
              (tensorHom (copy X) (copy Y))))))

/-- A morphism `f : X → Y` in a Markov category is deterministic iff it
commutes with `copy`. -/
def IsDet {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    (C : MarkovCat Obj Hom unitObj tensorObj)
    {X Y : Obj} (f : Hom X Y) : Prop :=
  C.comp (C.copy Y) f = C.comp (C.tensorHom f f) (C.copy X)

/-! ## Section 2: Syntax and Equational Inference System -/

/-- Types of the internal logic over a set of base types `B`. -/
inductive Ty (B : Type) : Type where
  | unit : Ty B
  | base : B → Ty B
  | pair : Ty B → Ty B → Ty B

/-- A signature specifying base types and primitive typed operations. -/
structure Sig where
  Base : Type
  Op : Ty Base → Ty Base → Type

/-- Contexts are lists of types (interpreted as right-associated tensor products). -/
abbrev Ctx (B : Type) := List (Ty B)

/-- Intrinsically typed de Bruijn variables in a context. -/
inductive Var {B : Type} : Ctx B → Ty B → Type where
  | here : ∀ {A : Ty B} {Γ : Ctx B}, Var (A :: Γ) A
  | there : ∀ {A C : Ty B} {Γ : Ctx B}, Var Γ A → Var (C :: Γ) A

/-- Intrinsically typed terms of the Markov `let`-calculus. -/
inductive Term (S : Sig) : Ctx S.Base → Ty S.Base → Type where
  | var : ∀ {Γ A}, Var Γ A → Term S Γ A
  | tt : ∀ {Γ}, Term S Γ .unit
  | op : ∀ {Γ A B}, S.Op A B → Term S Γ A → Term S Γ B
  | pair : ∀ {Γ A B}, Term S Γ A → Term S Γ B → Term S Γ (.pair A B)
  | fst : ∀ {Γ A B}, Term S Γ (.pair A B) → Term S Γ A
  | snd : ∀ {Γ A B}, Term S Γ (.pair A B) → Term S Γ B
  | letIn : ∀ {Γ A B}, Term S Γ A → Term S (A :: Γ) B → Term S Γ B

/-- Context renaming (variable-to-variable map). -/
abbrev Ren {B : Type} (Γ Δ : Ctx B) := ∀ {A : Ty B}, Var Γ A → Var Δ A

/-- Lift a renaming under a binder. -/
def liftRen {B : Type} {Γ Δ : Ctx B} {C : Ty B} (ρ : Ren Γ Δ) : Ren (C :: Γ) (C :: Δ)
  | _, .here => .here
  | _, .there v => .there (ρ v)

/-- Apply a renaming to a term. -/
def renTerm {S : Sig} {Γ Δ : Ctx S.Base} (ρ : Ren Γ Δ) :
    ∀ {A : Ty S.Base}, Term S Γ A → Term S Δ A
  | _, .var v => .var (ρ v)
  | _, .tt => .tt
  | _, .op f t => .op f (renTerm ρ t)
  | _, .pair t u => .pair (renTerm ρ t) (renTerm ρ u)
  | _, .fst t => .fst (renTerm ρ t)
  | _, .snd t => .snd (renTerm ρ t)
  | _, .letIn t u => .letIn (renTerm ρ t) (renTerm (liftRen ρ) u)

/-- Weakening by one variable at the head of the context. -/
def wkTerm {S : Sig} {Γ : Ctx S.Base} {A C : Ty S.Base} (t : Term S Γ A) :
    Term S (C :: Γ) A :=
  renTerm (fun v => .there v) t

/-- Weakening under one binder (inserting a variable in position 1). -/
def wk2Term {S : Sig} {Γ : Ctx S.Base} {A B C : Ty S.Base} (t : Term S (B :: Γ) C) :
    Term S (B :: A :: Γ) C :=
  renTerm (liftRen (fun v => .there v)) t

/-- Swapping the top two variables in the context. -/
def swapTopRen {B : Type} {Γ : Ctx B} {A₁ A₂ : Ty B} :
    Ren (A₂ :: A₁ :: Γ) (A₁ :: A₂ :: Γ)
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there v) => .there (.there v)

/-- Apply top-two-variable swap to a term. -/
def swapTopTerm {S : Sig} {Γ : Ctx S.Base} {A₁ A₂ B : Ty S.Base}
    (t : Term S (A₂ :: A₁ :: Γ) B) : Term S (A₁ :: A₂ :: Γ) B :=
  renTerm swapTopRen t

/-- Substituting the top bound variable by an existing context variable `v`. -/
def substTopVarRen {B : Type} {Γ : Ctx B} {A : Ty B} (v : Var Γ A) :
    Ren (A :: Γ) Γ
  | _, .here => v
  | _, .there w => w

/-- Apply variable-for-variable substitution for the top binder. -/
def substTopVar {S : Sig} {Γ : Ctx S.Base} {A B : Ty S.Base}
    (v : Var Γ A) (u : Term S (A :: Γ) B) : Term S Γ B :=
  renTerm (substTopVarRen v) u

/-- Equational inference system of the internal logic of Markov categories. -/
inductive MarkovEquiv {S : Sig} :
    ∀ {Γ : Ctx S.Base} {A : Ty S.Base}, Term S Γ A → Term S Γ A → Prop where
  | refl : ∀ {Γ A} (t : Term S Γ A), MarkovEquiv t t
  | symm : ∀ {Γ A} {t u : Term S Γ A}, MarkovEquiv t u → MarkovEquiv u t
  | trans : ∀ {Γ A} {t u v : Term S Γ A},
      MarkovEquiv t u → MarkovEquiv u v → MarkovEquiv t v
  | cong_op : ∀ {Γ A B} (f : S.Op A B) {t₁ t₂ : Term S Γ A},
      MarkovEquiv t₁ t₂ → MarkovEquiv (.op f t₁) (.op f t₂)
  | cong_pair : ∀ {Γ A B} {t₁ t₂ : Term S Γ A} {u₁ u₂ : Term S Γ B},
      MarkovEquiv t₁ t₂ → MarkovEquiv u₁ u₂ →
      MarkovEquiv (.pair t₁ u₁) (.pair t₂ u₂)
  | cong_fst : ∀ {Γ A B} {t₁ t₂ : Term S Γ (.pair A B)},
      MarkovEquiv t₁ t₂ → MarkovEquiv (.fst t₁) (.fst t₂)
  | cong_snd : ∀ {Γ A B} {t₁ t₂ : Term S Γ (.pair A B)},
      MarkovEquiv t₁ t₂ → MarkovEquiv (.snd t₁) (.snd t₂)
  | cong_letIn : ∀ {Γ A B} {t₁ t₂ : Term S Γ A} {u₁ u₂ : Term S (A :: Γ) B},
      MarkovEquiv t₁ t₂ → MarkovEquiv u₁ u₂ →
      MarkovEquiv (.letIn t₁ u₁) (.letIn t₂ u₂)
  | unit_eta : ∀ {Γ} (t : Term S Γ .unit),
      MarkovEquiv t .tt
  | let_discard : ∀ {Γ A B} (t : Term S Γ A) (u : Term S Γ B),
      MarkovEquiv (.letIn t (wkTerm u)) u
  | let_id : ∀ {Γ A} (t : Term S Γ A),
      MarkovEquiv (.letIn t (.var .here)) t
  | fst_pair : ∀ {Γ A B} (t : Term S Γ A) (u : Term S Γ B),
      MarkovEquiv (.fst (.pair t u)) t
  | snd_pair : ∀ {Γ A B} (t : Term S Γ A) (u : Term S Γ B),
      MarkovEquiv (.snd (.pair t u)) u
  | let_pair_eta : ∀ {Γ A B} (t : Term S Γ (.pair A B)),
      MarkovEquiv (.letIn t (.pair (.fst (.var .here)) (.snd (.var .here)))) t
  | let_var : ∀ {Γ A B} (v : Var Γ A) (u : Term S (A :: Γ) B),
      MarkovEquiv (.letIn (.var v) u) (substTopVar v u)
  | let_comm : ∀ {Γ A₁ A₂ B} (t₁ : Term S Γ A₁) (t₂ : Term S Γ A₂)
      (u : Term S (A₂ :: A₁ :: Γ) B),
      MarkovEquiv
        (.letIn t₁ (.letIn (wkTerm t₂) u))
        (.letIn t₂ (.letIn (wkTerm t₁) (swapTopTerm u)))
  | let_assoc : ∀ {Γ A B C} (t : Term S Γ A) (u : Term S (A :: Γ) B)
      (v : Term S (B :: Γ) C),
      MarkovEquiv
        (.letIn (.letIn t u) v)
        (.letIn t (.letIn u (wk2Term v)))

/-! ## Section 3: Denotational Semantics in Any Markov Category -/

/-- Denotation of a type given a base-type assignment `tyObj`. -/
def denoteTyBase {B Obj : Type} (unitObj : Obj) (tensorObj : Obj → Obj → Obj)
    (tyObj : B → Obj) : Ty B → Obj
  | .unit => unitObj
  | .base b => tyObj b
  | .pair A₁ A₂ => tensorObj (denoteTyBase unitObj tensorObj tyObj A₁)
                             (denoteTyBase unitObj tensorObj tyObj A₂)

/-- Interpretation of a signature `S` in a Markov category `C`. -/
structure Interp (S : Sig) {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    (_C : MarkovCat Obj Hom unitObj tensorObj) where
  tyObj : S.Base → Obj
  opHom : ∀ {A B : Ty S.Base}, S.Op A B →
    Hom (denoteTyBase unitObj tensorObj tyObj A)
        (denoteTyBase unitObj tensorObj tyObj B)

/-- Denotation of a type in `C`. -/
def denoteTy {S : Sig} {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    (I : Interp S C) (A : Ty S.Base) : Obj :=
  denoteTyBase unitObj tensorObj I.tyObj A

/-- Denotation of a context as a right-associated tensor product in `C`. -/
def denoteCtx {S : Sig} {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    (I : Interp S C) : Ctx S.Base → Obj
  | [] => unitObj
  | A :: Γ => tensorObj (denoteTy I A) (denoteCtx I Γ)

/-- Projection morphism `X ⊗ Y → X` via `runit ∘ (id ⊗ del)`. -/
def fstProj {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    (C : MarkovCat Obj Hom unitObj tensorObj) (X Y : Obj) :
    Hom (tensorObj X Y) X :=
  C.comp (C.runit X) (C.tensorHom (C.id X) (C.del Y))

/-- Projection morphism `X ⊗ Y → Y` via `lunit ∘ (del ⊗ id)`. -/
def sndProj {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    (C : MarkovCat Obj Hom unitObj tensorObj) (X Y : Obj) :
    Hom (tensorObj X Y) Y :=
  C.comp (C.lunit Y) (C.tensorHom (C.del X) (C.id Y))

/-- Denotation of a de Bruijn variable as a projection morphism. -/
def denoteVar {S : Sig} {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    (I : Interp S C) :
    ∀ {Γ : Ctx S.Base} {A : Ty S.Base}, Var Γ A → Hom (denoteCtx I Γ) (denoteTy I A)
  | _ :: _, _, .here => fstProj C _ _
  | _ :: _, _, .there v => C.comp (denoteVar I v) (sndProj C _ _)

/-- Denotation of a well-typed term as a morphism `⟦Γ⟧ → ⟦A⟧` in `C`. -/
def denoteTerm {S : Sig} {Obj : Type} {Hom : Obj → Obj → Type}
    {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
    {C : MarkovCat Obj Hom unitObj tensorObj}
    (I : Interp S C) :
    ∀ {Γ : Ctx S.Base} {A : Ty S.Base}, Term S Γ A → Hom (denoteCtx I Γ) (denoteTy I A)
  | _, _, .var v => denoteVar I v
  | _, _, .tt => C.del _
  | _, _, .op f t => C.comp (I.opHom f) (denoteTerm I t)
  | _, _, .pair t u =>
      C.comp (C.tensorHom (denoteTerm I t) (denoteTerm I u)) (C.copy _)
  | _, _, .fst t => C.comp (fstProj C _ _) (denoteTerm I t)
  | _, _, .snd t => C.comp (sndProj C _ _) (denoteTerm I t)
  | _, _, .letIn t u =>
      C.comp (denoteTerm I u)
        (C.comp (C.tensorHom (denoteTerm I t) (C.id _)) (C.copy _))

/-! ## Section 4: Finite Non-Negative Rationals & Kleisli of Distribution Monad (`FinStoch`) -/

/-- Positive-denominator non-negative rational representative. -/
structure PreProb where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Equivalence of non-negative rational fractions. -/
def PreProb.equiv (a b : PreProb) : Prop :=
  a.num * b.den = b.num * a.den

/-- Setoid on `PreProb`. -/
def preProbSetoid : Setoid PreProb where
  r := PreProb.equiv
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} hab hbc => by
      have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
        calc a.num * c.den * b.den
            = (a.num * b.den) * c.den := by
                rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
          _ = (b.num * a.den) * c.den := by rw [hab]
          _ = (b.num * c.den) * a.den := by
                rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
          _ = (c.num * b.den) * a.den := by rw [hbc]
          _ = c.num * a.den * b.den := by
                rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right b.den_pos h1
  }

/-- Non-negative rational numbers `ℚ≥0`. -/
def Prob : Type := Quotient preProbSetoid

/-- Construct a non-negative rational `p / q` (`q > 0`). -/
def mkProb (p q : Nat) (hq : 0 < q) : Prob :=
  Quotient.mk preProbSetoid ⟨p, q, hq⟩

/-- Zero probability `0`. -/
def probZero : Prob := mkProb 0 1 (Nat.zero_lt_one)

/-- Unit probability `1`. -/
def probOne : Prob := mkProb 1 1 (Nat.zero_lt_one)

/-- Fair-coin probability `1/2`. -/
def probHalf : Prob := mkProb 1 2 (by decide)

/-- Addition on `Prob`. -/
def probAdd : Prob → Prob → Prob :=
  Quotient.lift₂
    (fun a b => mkProb (a.num * b.den + b.num * a.den) (a.den * b.den)
      (Nat.mul_pos a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
      have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [h1, h2])

/-- Multiplication on `Prob`. -/
def probMul : Prob → Prob → Prob :=
  Quotient.lift₂
    (fun a b => mkProb (a.num * b.num) (a.den * b.den)
      (Nat.mul_pos a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
      calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
              simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
        _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
              simp only [Nat.mul_left_comm, Nat.mul_comm])

/-- Finite sum of `Prob` values over a list. -/
def probSum {α : Type} (l : List α) (f : α → Prob) : Prob :=
  match l with
  | [] => probZero
  | x :: xs => probAdd (f x) (probSum xs f)

/-- Finite state spaces as objects of `FinStoch`. -/
inductive FinObj : Type where
  | unit : FinObj
  | fin : Nat → FinObj
  | prod : FinObj → FinObj → FinObj

/-- Underlying type of elements of a `FinObj`. -/
def FinEl : FinObj → Type
  | .unit => Unit
  | .fin n => Fin n
  | .prod A B => FinEl A × FinEl B

/-- Decidable equality on `FinEl A`. -/
def finElDecEq : ∀ (A : FinObj) (x y : FinEl A), Decidable (x = y)
  | .unit, (), () => isTrue rfl
  | .fin _, x, y =>
      match Nat.decEq x.val y.val with
      | isTrue h => isTrue (Fin.ext h)
      | isFalse h => isFalse (fun heq => h (congrArg Fin.val heq))
  | .prod A B, (x₁, x₂), (y₁, y₂) =>
      match finElDecEq A x₁ y₁, finElDecEq B x₂ y₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
      | isFalse h₁, _ => isFalse (fun h => h₁ (congrArg Prod.fst h))
      | _, isFalse h₂ => isFalse (fun h => h₂ (congrArg Prod.snd h))

/-- Canonical duplicate-free enumeration of `FinEl A`. -/
def finEnum : (A : FinObj) → List (FinEl A)
  | .unit => [()]
  | .fin n => List.finRange n
  | .prod A B => (finEnum A).flatMap (fun a => (finEnum B).map (fun b => (a, b)))

/-- A Markov kernel `A → B` (Kleisli morphism of the finite rational distribution monad). -/
structure FinKernel (A B : FinObj) where
  prob : FinEl A → FinEl B → Prob
  sum_one : ∀ a : FinEl A, probSum (finEnum B) (fun b => prob a b) = probOne

/-- Kleisli composition (Chapman-Kolmogorov) of Markov kernels. -/
def kernelCompFn {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B) :
    FinEl A → FinEl C → Prob :=
  fun a c => probSum (finEnum B) (fun b => probMul (f.prob a b) (g.prob b c))

/-- Independent product of Markov kernels. -/
def kernelTensorFn {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂) :
    FinEl (.prod A₁ A₂) → FinEl (.prod B₁ B₂) → Prob :=
  fun p q => probMul (f₁.prob p.1 q.1) (f₂.prob p.2 q.2)

/-! ## Section 5: Concrete Signature & Fair-Coin Witness -/

/-- A concrete signature with one base type `bit`, a stochastic `coin`, and a deterministic `notOp`. -/
inductive BitBase : Type where
  | bit : BitBase

/-- Primitive operations on `BitBase`: a coin flip `unit → bit` and negation `bit → bit`. -/
inductive BitOp : Ty BitBase → Ty BitBase → Type where
  | coin : BitOp .unit (.base .bit)
  | notOp : BitOp (.base .bit) (.base .bit)

/-- Concrete signature for the coin-flip / negation witnesses. -/
def bitSig : Sig where
  Base := BitBase
  Op := BitOp

/-- Fair coin kernel `unit → fin 2` assigning probability `1/2` to both outcomes. -/
def fairCoinKernel : FinKernel .unit (.fin 2) where
  prob := fun _ _ => probHalf
  sum_one := fun () => by
    apply Quotient.sound
    rfl

/-- Boolean negation on `Fin 2`. -/
def bitNotFn : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

/-- Deterministic negation kernel `fin 2 → fin 2`. -/
def bitNotKernel : FinKernel (.fin 2) (.fin 2) where
  prob := fun a b => if (finElDecEq (.fin 2) (bitNotFn a) b).decide then probOne else probZero
  sum_one := fun a => by
    match a with
    | ⟨0, _⟩ =>
      change probAdd probZero (probAdd probOne probZero) = probOne
      apply Quotient.sound; rfl
    | ⟨1, _⟩ =>
      change probAdd probOne (probAdd probZero probZero) = probOne
      apply Quotient.sound; rfl

/-- Explicit interpretation of `bitSig` in any Markov category on `(FinObj, FinKernel)`. -/
def bitInterp (FS : MarkovCat FinObj FinKernel .unit .prod) : Interp bitSig FS where
  tyObj := fun .bit => .fin 2
  opHom := fun
    | .coin => fairCoinKernel
    | .notOp => bitNotKernel

/-- The coin-flip term in any context `Γ`. -/
def coinTerm {Γ : Ctx BitBase} : Term bitSig Γ (.base .bit) :=
  .op .coin .tt

/-- The correlated pair term `let x ← coin in (x, x)` in the empty context. -/
def corrCoinPair : Term bitSig [] (.pair (.base .bit) (.base .bit)) :=
  .letIn coinTerm (.pair (.var .here) (.var .here))

/-- The independent pair term `(coin, coin)` in the empty context. -/
def indepCoinPair : Term bitSig [] (.pair (.base .bit) (.base .bit)) :=
  .pair coinTerm coinTerm

/-! ## Main Theorem -/

/-- Complete formalization of the internal logic of Markov categories:
1. Universal soundness of the Markov `let`-calculus equational inference system
   in every Markov category `C`.
2. Exact semantic characterization of determinism via call-by-name duplication:
   `IsDet C ⟦t⟧ ↔ ⟦let x ← t in (x, x)⟧ = ⟦(t, t)⟧`.
3. Existence of the canonical Markov category `FinStoch` (Kleisli category of
   the finite rational distribution monad) on `(FinObj, FinKernel, .unit, .prod)`
   with Chapman-Kolmogorov composition and product-distribution tensor.
4. Concrete positive and negative witnesses under `bitInterp FS` (`fairCoinKernel`
   and `bitNotKernel`):
   - (a) Positive syntactic inferences: Fubini swap of independent coin draws
     and discarding an unused coin draw are syntactically derivable.
   - (b) Negative witness 1 (non-Cartesian duplication): `corrCoinPair` and
     `indepCoinPair` have distinct denotations, and `coinTerm` is not deterministic.
   - (c) Negative witness 2 (failure of Cartesian pair-eta): correlated pair-eta
     under `let` is derivable, yet `pair (fst corrCoinPair) (snd corrCoinPair)`
     has a strictly different denotation from `corrCoinPair`.
   - (d) Positive deterministic witness: `notOp` commutes with `let`-duplication
     and is deterministic in `FinStoch`. -/
theorem main :
    -- (1) Soundness of the Markov internal logic in every Markov category
    (∀ {Obj : Type} {Hom : Obj → Obj → Type}
       {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
       (C : MarkovCat Obj Hom unitObj tensorObj)
       (S : Sig) (I : Interp S C)
       {Γ : Ctx S.Base} {A : Ty S.Base} {t₁ t₂ : Term S Γ A},
       MarkovEquiv t₁ t₂ → denoteTerm I t₁ = denoteTerm I t₂) ∧
    -- (2) Exact characterization of deterministic terms via let-duplication
    (∀ {Obj : Type} {Hom : Obj → Obj → Type}
       {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
       (C : MarkovCat Obj Hom unitObj tensorObj)
       (S : Sig) (I : Interp S C)
       {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A),
       IsDet C (denoteTerm I t) ↔
       denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) =
       denoteTerm I (.pair t t)) ∧
    -- (3)-(4) Canonical Kleisli Markov category FinStoch and concrete witnesses
    (∃ (FS : MarkovCat FinObj FinKernel .unit .prod),
      (∀ {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B),
        (FS.comp g f).prob = kernelCompFn g f) ∧
      (∀ {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂),
        (FS.tensorHom f₁ f₂).prob = kernelTensorFn f₁ f₂) ∧
      -- (4a) Positive syntactic inferences (Fubini swap & discardability)
      MarkovEquiv
        (.letIn (coinTerm (Γ := []))
          (.letIn (wkTerm (coinTerm (Γ := [])))
            (.pair (.var (.there .here)) (.var .here))))
        (.letIn (coinTerm (Γ := []))
          (.letIn (wkTerm (coinTerm (Γ := [])))
            (.pair (.var .here) (.var (.there .here))))) ∧
      MarkovEquiv
        (.letIn (coinTerm (Γ := [.base .bit])) (wkTerm (.var .here)))
        (.var .here) ∧
      -- (4b) Negative witness 1: let-duplication ≠ independent pairing for fair coin
      denoteTerm (bitInterp FS) corrCoinPair ≠ denoteTerm (bitInterp FS) indepCoinPair ∧
      ¬ IsDet FS (denoteTerm (bitInterp FS) (coinTerm (Γ := []))) ∧
      -- (4c) Negative witness 2: Markov pair-eta holds under let, Cartesian pair-eta fails
      MarkovEquiv
        (.letIn corrCoinPair (.pair (.fst (.var .here)) (.snd (.var .here))))
        corrCoinPair ∧
      denoteTerm (bitInterp FS) (.pair (.fst corrCoinPair) (.snd corrCoinPair)) ≠
        denoteTerm (bitInterp FS) corrCoinPair ∧
      -- (4d) Positive deterministic witness: negation commutes with let-duplication
      IsDet FS (denoteTerm (bitInterp FS) (.op .notOp (.var (.here (Γ := []))))) ∧
      denoteTerm (bitInterp FS)
        (.letIn (.op .notOp (.var (.here (Γ := []))))
          (.pair (.var .here) (.var .here))) =
      denoteTerm (bitInterp FS)
        (.pair (.op .notOp (.var (.here (Γ := []))))
               (.op .notOp (.var (.here (Γ := [])))))) := by
  sorry

end OMA.S_mo_486899
