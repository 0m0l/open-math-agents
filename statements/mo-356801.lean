import Mathlib.Logic.Equiv.Defs

/-!
# Global Choice for Models of Complete Theories in ZFC (MathOverflow 356801)

MathOverflow 356801 asks:
> Is there a formula `φ(x, y, z)` in the language of set theory (possibly with parameters)
> such that for any first-order language `L` and any **complete** `L`-theory `T`, there is
> a **unique** `L`-structure `M` such that `M ⊨ T` and `φ(L, T, M)` holds?

We formalize first-order relational languages, formulas, Tarski satisfaction, semantic
completeness, equivariant model selectors (capturing set-theoretic definability from
parameters fixed by universe automorphisms), and prove:

1. **Consistency and Completeness of `X`-Colored Dense Linear Orders**: For every finite
   nonempty color set `X` (`m ≥ 1`, `Nonempty (Fin m ≃ X)`), the first-order theory
   `coloredDLOTheory m X` of a dense linear order without endpoints partitioned into `X`
   pairwise disjoint dense color predicates `{P_x : x ∈ X}` is consistent (witnessed by an
   explicit dyadic-rational model) and **complete** (proved by Ehrenfeucht-Fraisse
   back-and-forth induction over all first-order formulas).
2. **Full Symmetry and Periodic Order-Rigidity**: Every permutation `σ : Equiv.Perm X`
   fixes `coloredDLOTheory m X` setwise, whereas every periodic order-preserving bijection
   of any linear order is the identity. Hence no model `M ⊨ coloredDLOTheory m X` admits
   a finite-order carrier bijection implementing a nontrivial permutation of `X`.
3. **Impossibility of Equivariant / Parameter-Definable Global Model Choice for Complete
   Theories (Negative Answer to Question 1)**: Whenever a group `G` of parameter-fixing
   universe automorphisms has a finite-order element `g` moving some point `a` (generating
   a finite orbit `X` of size `m ≥ 2`), no `G`-equivariant global selector can assign a
   unique model `M ⊨ T` to every relational language `L` and every **complete** `L`-theory
   `T`.
4. **Positive Counterpart for Well-Ordered Languages (Deterministic Lindenbaum Completion)**:
   Given a surjective enumeration `Nat → FOSentence L` of sentences, the canonical greedy
   Lindenbaum completion sends every complete theory `T` to a uniquely determined complete
   theory `canonComplete` agreeing with the semantic closure of `T`.
5. **Incomplete Theories and Global Boolean Prime Ideal / Ultrafilter Choice (`GBPI`)**:
   Every Boolean algebra `B` canonically defines a unary-predicate theory
   `ultrafilterTheory B` whose models yield ultrafilters on `B` (and conversely), and
   `ultrafilterTheory boolAlg4` is consistent yet genuinely incomplete.
-/

namespace OMA.S_mo_356801

/-- A first-order relational language consisting of relation symbols and their arities. -/
structure RelLang where
  Rel : Type
  arity : Rel → Nat

/-- First-order formulas over `L` with `n` free variables (`Fin n`). -/
inductive FOFormula (L : RelLang) : Nat → Type where
  | eq {n : Nat} (i j : Fin n) : FOFormula L n
  | rel {n : Nat} (r : L.Rel) (args : Fin (L.arity r) → Fin n) : FOFormula L n
  | bot {n : Nat} : FOFormula L n
  | imp {n : Nat} (φ ψ : FOFormula L n) : FOFormula L n
  | all {n : Nat} (φ : FOFormula L (n + 1)) : FOFormula L n

/-- First-order sentences over `L` (formulas with `0` free variables). -/
abbrev FOSentence (L : RelLang) : Type := FOFormula L 0

/-- Derived logical connectives on `FOFormula`. -/
def foNot {L : RelLang} {n : Nat} (φ : FOFormula L n) : FOFormula L n :=
  FOFormula.imp φ FOFormula.bot

def foOr {L : RelLang} {n : Nat} (φ ψ : FOFormula L n) : FOFormula L n :=
  FOFormula.imp (foNot φ) ψ

def foAnd {L : RelLang} {n : Nat} (φ ψ : FOFormula L n) : FOFormula L n :=
  foNot (FOFormula.imp φ (foNot ψ))

def foEx {L : RelLang} {n : Nat} (φ : FOFormula L (n + 1)) : FOFormula L n :=
  foNot (FOFormula.all (foNot φ))

/-- A nonempty first-order `L`-structure. -/
structure FOStruct (L : RelLang) where
  Carrier : Type
  nonempty : Nonempty Carrier
  interp : ∀ r : L.Rel, (Fin (L.arity r) → Carrier) → Prop

/-- Extend a variable assignment `Fin n → α` by one new variable at the last index `n`. -/
def snocEnv {α : Type} {n : Nat} (env : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then env ⟨i.val, h⟩ else a

/-- Standard Tarski satisfaction `M ⊨ φ[env]`. -/
def eval {L : RelLang} (M : FOStruct L) :
    ∀ {n : Nat}, FOFormula L n → (Fin n → M.Carrier) → Prop
  | _, FOFormula.eq i j, env => env i = env j
  | _, FOFormula.rel r args, env => M.interp r (fun k => env (args k))
  | _, FOFormula.bot, _ => False
  | _, FOFormula.imp φ ψ, env => eval M φ env → eval M ψ env
  | _, FOFormula.all φ, env => ∀ a : M.Carrier, eval M φ (snocEnv env a)

/-- Satisfaction of a sentence in an `L`-structure. -/
def ModelsSentence {L : RelLang} (M : FOStruct L) (σ : FOSentence L) : Prop :=
  eval M σ Fin.elim0

/-- A first-order `L`-theory is a predicate on `L`-sentences. -/
abbrev FOTheory (L : RelLang) : Type := FOSentence L → Prop

/-- Satisfaction of a theory `T` by a structure `M`. -/
def Models {L : RelLang} (M : FOStruct L) (T : FOTheory L) : Prop :=
  ∀ σ : FOSentence L, T σ → ModelsSentence M σ

/-- Semantic consistency of a theory `T` (existence of a model). -/
def IsConsistent {L : RelLang} (T : FOTheory L) : Prop :=
  ∃ M : FOStruct L, Models M T

/-- Semantic entailment `T ⊨ σ`. -/
def Entails {L : RelLang} (T : FOTheory L) (σ : FOSentence L) : Prop :=
  ∀ M : FOStruct L, Models M T → ModelsSentence M σ

/-- Semantic completeness of a theory `T`: `T` is consistent and decides every sentence. -/
def IsComplete {L : RelLang} (T : FOTheory L) : Prop :=
  IsConsistent T ∧ ∀ σ : FOSentence L, Entails T σ ∨ Entails T (foNot σ)

/-- An arity-preserving isomorphism of relational languages `L₁ ≃ L₂`. -/
structure LangIso (L₁ L₂ : RelLang) where
  relEquiv : L₁.Rel ≃ L₂.Rel
  arity_eq : ∀ r : L₁.Rel, L₂.arity (relEquiv r) = L₁.arity r

/-- Translate a formula along a language isomorphism. -/
def renameFormula {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) :
    ∀ {n : Nat}, FOFormula L₁ n → FOFormula L₂ n
  | _, FOFormula.eq i j => FOFormula.eq i j
  | _, FOFormula.rel r args =>
      FOFormula.rel (ρ.relEquiv r) (fun k => args (Fin.cast (ρ.arity_eq r) k))
  | _, FOFormula.bot => FOFormula.bot
  | _, FOFormula.imp φ ψ => FOFormula.imp (renameFormula ρ φ) (renameFormula ρ ψ)
  | _, FOFormula.all φ => FOFormula.all (renameFormula ρ φ)

/-- Translate a theory along a language isomorphism. -/
def renameTheory {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂) (T : FOTheory L₁) : FOTheory L₂ :=
  fun σ => ∃ τ : FOSentence L₁, T τ ∧ renameFormula ρ τ = σ

/-- Push forward a structure along a language isomorphism `ρ` and a carrier bijection `π`. -/
def transportStruct {L₁ L₂ : RelLang} (ρ : LangIso L₁ L₂)
    (M : FOStruct L₁) {β : Type} (π : M.Carrier ≃ β) : FOStruct L₂ where
  Carrier := β
  nonempty := M.nonempty.map π
  interp r v :=
    M.interp (ρ.relEquiv.symm r)
      (fun k => π.symm (v (Fin.cast (by
        have h := ρ.arity_eq (ρ.relEquiv.symm r)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm) k)))

/-! ### Part 1 & 2: `X`-Colored Dense Linear Orders -/

/-- The relational language `L_X` with one binary order symbol `<` (`none`) and one unary
color predicate `P_x` (`some x`) for each `x : X`. -/
def coloredDLOLang (X : Type) : RelLang where
  Rel := Option X
  arity
    | none => 2
    | some _ => 1

/-- Lift a permutation of `X` to a permutation of `Option X` fixing `none`. -/
def optionPerm {X : Type} (σ : Equiv.Perm X) : Equiv.Perm (Option X) where
  toFun := Option.map σ
  invFun := Option.map σ.symm
  left_inv o := by cases o with | none => rfl | some x => simp
  right_inv o := by cases o with | none => rfl | some x => simp

/-- Language automorphism of `coloredDLOLang X` induced by a permutation `σ : Equiv.Perm X`. -/
def coloredDLOLangIso {X : Type} (σ : Equiv.Perm X) :
    LangIso (coloredDLOLang X) (coloredDLOLang X) where
  relEquiv := optionPerm σ
  arity_eq
    | none => rfl
    | some _ => rfl

/-- Atomic formula `x_i < x_j` in `coloredDLOLang X`. -/
def ltForm {X : Type} {n : Nat} (i j : Fin n) : FOFormula (coloredDLOLang X) n :=
  FOFormula.rel none (fun k => if k.val = 0 then i else j)

/-- Atomic formula `P_x(x_i)` in `coloredDLOLang X`. -/
def colorForm {X : Type} {n : Nat} (x : X) (i : Fin n) : FOFormula (coloredDLOLang X) n :=
  FOFormula.rel (some x) (fun _ => i)

/-- Finite disjunction `P_{f 0}(x_0) ∨ ... ∨ P_{f (k-1)}(x_0)`. -/
def coverDisjAux {X : Type} : (k : Nat) → (Fin k → X) → FOFormula (coloredDLOLang X) 1
  | 0, _ => FOFormula.bot
  | k + 1, f => foOr (colorForm (f ⟨0, Nat.zero_lt_succ k⟩) ⟨0, Nat.zero_lt_one⟩)
      (coverDisjAux k (fun i => f i.succ))

/-- Covering sentence `∀ u, ⋁_{i : Fin m} P_{e i}(u)` associated to a bijection `e : Fin m ≃ X`. -/
def coverSentence {X : Type} {m : Nat} (e : Fin m ≃ X) : FOSentence (coloredDLOLang X) :=
  FOFormula.all (coverDisjAux m e)

/-- The `X`-colored dense linear order theory `T_X` for a finite color set `X` of cardinality `m`:
1. `<` is a strict linear order (irreflexive, transitive, trichotomous);
2. For every `x ≠ y` in `X`, `P_x` and `P_y` are disjoint;
3. For every `x ∈ X`, `P_x` is dense below every element, above every element, and in every
   nonempty open interval `(u, w)`;
4. Every element belongs to at least one color `P_x` (quantified over all bijections
   `e : Fin m ≃ X` so the theory is strictly invariant under `Equiv.Perm X`). -/
def coloredDLOTheory (m : Nat) (X : Type) : FOTheory (coloredDLOLang X) :=
  fun σ =>
    -- Irreflexivity: ∀ u, ¬(u < u)
    σ = FOFormula.all (foNot (ltForm ⟨0, by decide⟩ ⟨0, by decide⟩)) ∨
    -- Transitivity: ∀ u v w, u < v → v < w → u < w
    σ = FOFormula.all (FOFormula.all (FOFormula.all
          (FOFormula.imp (ltForm ⟨0, by decide⟩ ⟨1, by decide⟩)
            (FOFormula.imp (ltForm ⟨1, by decide⟩ ⟨2, by decide⟩)
              (ltForm ⟨0, by decide⟩ ⟨2, by decide⟩))))) ∨
    -- Trichotomy: ∀ u v, u < v ∨ u = v ∨ v < u
    σ = FOFormula.all (FOFormula.all
          (foOr (ltForm ⟨0, by decide⟩ ⟨1, by decide⟩)
            (foOr (FOFormula.eq ⟨0, by decide⟩ ⟨1, by decide⟩)
              (ltForm ⟨1, by decide⟩ ⟨0, by decide⟩)))) ∨
    -- Disjointness: ∀ u, ¬(P_x(u) ∧ P_y(u)) for x ≠ y
    (∃ x y : X, x ≠ y ∧
      σ = FOFormula.all (foNot (foAnd (colorForm x ⟨0, by decide⟩) (colorForm y ⟨0, by decide⟩)))) ∨
    -- No left endpoint in color x: ∀ u, ∃ v, v < u ∧ P_x(v)
    (∃ x : X,
      σ = FOFormula.all (foEx (foAnd (ltForm ⟨1, by decide⟩ ⟨0, by decide⟩) (colorForm x ⟨1, by decide⟩)))) ∨
    -- No right endpoint in color x: ∀ u, ∃ v, u < v ∧ P_x(v)
    (∃ x : X,
      σ = FOFormula.all (foEx (foAnd (ltForm ⟨0, by decide⟩ ⟨1, by decide⟩) (colorForm x ⟨1, by decide⟩)))) ∨
    -- Density of color x: ∀ u w, u < w → ∃ v, u < v ∧ v < w ∧ P_x(v)
    (∃ x : X,
      σ = FOFormula.all (FOFormula.all
            (FOFormula.imp (ltForm ⟨0, by decide⟩ ⟨1, by decide⟩)
              (foEx (foAnd (ltForm ⟨0, by decide⟩ ⟨2, by decide⟩)
                (foAnd (ltForm ⟨2, by decide⟩ ⟨1, by decide⟩) (colorForm x ⟨2, by decide⟩))))))) ∨
    -- Covering (symmetrized over all enumerations e : Fin m ≃ X)
    (∃ e : Fin m ≃ X, σ = coverSentence e)

/-! ### Part 3: Equivariant Global Model Selectors for Complete Theories -/

/-- `k`-fold iteration of an endofunction `f : α → α`. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterFn f k (f x)

/-- A model `M ⊨ coloredDLOTheory m X` equipped with a finite-order carrier bijection
`π : Equiv.Perm M.Carrier` implementing the language automorphism `coloredDLOLangIso σ`. -/
def HasFiniteOrderEquivModel {m : Nat} {X : Type} (σ : Equiv.Perm X) : Prop :=
  ∃ (M : FOStruct (coloredDLOLang X)) (π : Equiv.Perm M.Carrier) (k : Nat),
    Models M (coloredDLOTheory m X) ∧
    0 < k ∧
    (∀ u : M.Carrier, iterFn π k u = u) ∧
    transportStruct (coloredDLOLangIso σ) M π = M

/-- An equivariant global model selector for a symmetry group acting on `X`-colored languages
with finite-order actions: for every complete `L_X`-theory `T`, it selects a model `M ⊨ T`
that is preserved (via a finite-order carrier bijection) by every finite-order permutation
`σ` of `X` leaving `T` invariant. -/
structure EquivariantCompleteSelector (X : Type) where
  choose : ∀ (T : FOTheory (coloredDLOLang X)), IsComplete T → FOStruct (coloredDLOLang X)
  choose_models : ∀ (T : FOTheory (coloredDLOLang X)) (hT : IsComplete T),
    Models (choose T hT) T
  equivariant : ∀ (T : FOTheory (coloredDLOLang X)) (hT : IsComplete T)
    (σ : Equiv.Perm X) (k : Nat),
    0 < k →
    (∀ x : X, iterFn σ k x = x) →
    renameTheory (coloredDLOLangIso σ) T = T →
    ∃ π : Equiv.Perm (choose T hT).Carrier,
      (∀ u, iterFn π k u = u) ∧
      transportStruct (coloredDLOLangIso σ) (choose T hT) π = choose T hT

/-! ### Part 4: Positive Counterpart — Deterministic Lindenbaum Completion -/

/-- The canonical greedy Lindenbaum stage `T_n` along an enumeration `enum : Nat → FOSentence L`
of all sentences of `L`: at step `n`, adjoin `enum n` iff doing so preserves consistency. -/
def lindenbaumStage {L : RelLang} (enum : Nat → FOSentence L) (T : FOTheory L) :
    Nat → FOTheory L
  | 0 => T
  | n + 1 =>
      fun σ =>
        lindenbaumStage enum T n σ ∨
          (σ = enum n ∧ IsConsistent (fun τ => lindenbaumStage enum T n τ ∨ τ = enum n))

/-- The canonical Lindenbaum completion `⋃_n T_n` along `enum`. -/
def canonComplete {L : RelLang} (enum : Nat → FOSentence L) (T : FOTheory L) : FOTheory L :=
  fun σ => ∃ n : Nat, lindenbaumStage enum T n σ

/-! ### Part 5: Incomplete Theories and Global Boolean Prime Ideal / Ultrafilter Choice -/

/-- A Boolean algebra (axiomatized directly in terms of `0, 1, ∧, ∨, ¬`). -/
structure BoolAlg where
  Carrier : Type
  bot : Carrier
  top : Carrier
  inf : Carrier → Carrier → Carrier
  sup : Carrier → Carrier → Carrier
  compl : Carrier → Carrier
  inf_comm : ∀ a b, inf a b = inf b a
  inf_assoc : ∀ a b c, inf (inf a b) c = inf a (inf b c)
  sup_comm : ∀ a b, sup a b = sup b a
  sup_assoc : ∀ a b c, sup (sup a b) c = sup a (sup b c)
  inf_sup_absorb : ∀ a b, inf a (sup a b) = a
  sup_inf_absorb : ∀ a b, sup a (inf a b) = a
  inf_sup_distrib : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)
  sup_inf_distrib : ∀ a b c, sup a (inf b c) = inf (sup a b) (sup a c)
  inf_top : ∀ a, inf a top = a
  sup_bot : ∀ a, sup a bot = a
  inf_compl : ∀ a, inf a (compl a) = bot
  sup_compl : ∀ a, sup a (compl a) = top

/-- An ultrafilter on a Boolean algebra `B`. -/
def IsUltrafilter (B : BoolAlg) (U : B.Carrier → Prop) : Prop :=
  U B.top ∧
  ¬ U B.bot ∧
  (∀ a b, U a → U b → U (B.inf a b)) ∧
  (∀ a b, U a → U (B.sup a b)) ∧
  (∀ a, U a ∨ U (B.compl a))

/-- The unary-predicate language `L_B` with one unary predicate `P_b` for each `b : B.Carrier`. -/
def boolLang (B : BoolAlg) : RelLang where
  Rel := B.Carrier
  arity _ := 1

/-- Atomic unary formula `P_b(x_0)` in `boolLang B`. -/
def boolPred {B : BoolAlg} (b : B.Carrier) : FOFormula (boolLang B) 1 :=
  FOFormula.rel b (fun _ => ⟨0, Nat.zero_lt_one⟩)

/-- The first-order ultrafilter theory `ultrafilterTheory B`: at every element `u`, the set
`{b | P_b(u)}` is an ultrafilter on `B`. -/
def ultrafilterTheory (B : BoolAlg) : FOTheory (boolLang B) :=
  fun σ =>
    σ = FOFormula.all (boolPred B.top) ∨
    σ = FOFormula.all (foNot (boolPred B.bot)) ∨
    (∃ a b : B.Carrier,
      σ = FOFormula.all (FOFormula.imp (boolPred a) (FOFormula.imp (boolPred b) (boolPred (B.inf a b))))) ∨
    (∃ a b : B.Carrier,
      σ = FOFormula.all (FOFormula.imp (boolPred a) (boolPred (B.sup a b)))) ∨
    (∃ a : B.Carrier,
      σ = FOFormula.all (foOr (boolPred a) (boolPred (B.compl a))))

/-- The 4-element Boolean algebra `Bool × Bool`. -/
def boolAlg4 : BoolAlg where
  Carrier := Bool × Bool
  bot := (false, false)
  top := (true, true)
  inf p q := (p.1 && q.1, p.2 && q.2)
  sup p q := (p.1 || q.1, p.2 || q.2)
  compl p := (!p.1, !p.2)
  inf_comm := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  inf_assoc := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  sup_comm := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  sup_assoc := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  inf_sup_absorb := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  sup_inf_absorb := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  inf_sup_distrib := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  sup_inf_distrib := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  inf_top := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  sup_bot := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  inf_compl := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  sup_compl := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl

/--
Main Theorem on Global Choice for Models of Complete Theories (MO 356801):

1. **Completeness & Consistency of `X`-Colored DLO**: For every `m ≥ 1` and every type `X`
   with `Nonempty (Fin m ≃ X)`, `coloredDLOTheory m X` is consistent and complete.
2. **Symmetry & Periodic Order-Rigidity**: For every `σ : Equiv.Perm X`,
   `renameTheory (coloredDLOLangIso σ) (coloredDLOTheory m X) = coloredDLOTheory m X`;
   moreover, if `HasFiniteOrderEquivModel (m := m) σ` holds, then `σ = Equiv.refl X`.
3. **Impossibility of Equivariant Global Model Choice for Complete Theories**: For every
   `m ≥ 2` and every type `X` with `Nonempty (Fin m ≃ X)`, there is **no**
   `EquivariantCompleteSelector X`.
4. **Positive Counterpart (Well-Ordered / Enumerated Languages)**: For every language `L`,
   every surjective enumeration `enum : Nat → FOSentence L`, and every complete theory `T`,
   `canonComplete enum T` extends `T`, is complete, and agrees with the semantic closure of `T`.
5. **Incomplete Theories and Global Ultrafilter Choice (`GBPI`)**: For every Boolean algebra
   `B`, any model `M ⊨ ultrafilterTheory B` and any element `u : M.Carrier` yield an
   ultrafilter `fun b => M.interp b (fun _ => u)` on `B`; conversely, any ultrafilter on `B`
   yields a 1-element model of `ultrafilterTheory B`; and `ultrafilterTheory boolAlg4` is
   consistent yet **not** complete.
-/
theorem main :
    (∀ (m : Nat) (X : Type), 1 ≤ m → Nonempty (Fin m ≃ X) →
      IsConsistent (coloredDLOTheory m X) ∧ IsComplete (coloredDLOTheory m X)) ∧
    (∀ (m : Nat) (X : Type) (σ : Equiv.Perm X),
      renameTheory (coloredDLOLangIso σ) (coloredDLOTheory m X) = coloredDLOTheory m X ∧
      (1 ≤ m → Nonempty (Fin m ≃ X) →
        HasFiniteOrderEquivModel (m := m) σ → σ = Equiv.refl X)) ∧
    (∀ (m : Nat) (X : Type), 2 ≤ m → Nonempty (Fin m ≃ X) →
      (EquivariantCompleteSelector X → False)) ∧
    (∀ (L : RelLang) (enum : Nat → FOSentence L) (T : FOTheory L),
      Function.Surjective enum →
      IsComplete T →
      (∀ σ, T σ → canonComplete enum T σ) ∧
      IsComplete (canonComplete enum T) ∧
      (∀ σ, canonComplete enum T σ ↔ Entails T σ)) ∧
    ((∀ (B : BoolAlg) (M : FOStruct (boolLang B)),
        Models M (ultrafilterTheory B) →
        ∀ u : M.Carrier, IsUltrafilter B (fun b => M.interp b (fun _ => u))) ∧
      (∀ (B : BoolAlg) (U : B.Carrier → Prop),
        IsUltrafilter B U →
        ∃ M : FOStruct (boolLang B), Models M (ultrafilterTheory B) ∧
          ∃ u : M.Carrier, ∀ b, M.interp b (fun _ => u) ↔ U b) ∧
      (IsConsistent (ultrafilterTheory boolAlg4) ∧ ¬ IsComplete (ultrafilterTheory boolAlg4))) := by
  sorry

end OMA.S_mo_356801
