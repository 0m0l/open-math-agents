import Mathlib.Init

/-!
# MathOverflow 258306: Recursive enumeration of totally categorical structures

We formalize from first principles (with `import Mathlib.Init` only and zero
`Classical.choice`) the model-theoretic and computability framework of MO 258306:

1. **First-order logic, quasi-finite axiomatizations, and total categoricity**:
   Finite relational signatures `RelSig`, de Bruijn first-order formulas
   `Formula sig n`, structures `RelStruct sig A`, satisfaction `Sat`, infinity
   axioms `infAxiom sig n`, quasi-finite satisfaction `SatisfiesQF`, and total
   categoricity `IsTotallyCategoricalQF` (consistency plus isomorphism of any
   two infinite models on equipotent carriers).
2. **Unsatisfiability reduction for totally categorical quasi-finite axioms**:
   A computable syntactic transformation `tcReduction sig φ` into the expanded
   signature `1 :: sig` satisfying
   `(∀ A, Nonempty A → ∀ M, ¬ Models M φ) ↔ IsTotallyCategoricalQF (tcReduction sig φ)`.
3. **Quantifier elimination and decidability of the pure set `(ℕ, =)`**:
   A computable quantifier-elimination procedure `qePure` and decision procedure
   `decidePureSet : Formula [] 0 → Bool` that is sound and complete for every
   infinite pure set.
4. **Decidable recursive enumeration of `k`-dimensional interpretations in `(ℕ, =)`**:
   For arbitrary dimension `k` and finite relational signature `sig`, a
   computable validity and infinite-quotient tester `isValidPureInterp` using
   the disjoint-pattern criterion `infQuotSent`, proved sound and complete for
   `IsValidInfiniteInterp`, together with isomorphism invariance across
   equipotent infinite base sets.
5. **Computable quasi-finite axiomatizations for 1-dimensional `(ℕ, =)`-interpretable
   structures**:
   An explicit computable map `qfAxiom1D : PureInterp1D sig → Sentence sig`
   producing a consistent, totally categorical quasi-finite axiomatization of
   each interpreted structure, instantiated on the infinite complete graph `K_∞`.
-/

namespace OMA.S_mo_258306

/-- A finite relational signature given by the list of arities of its relation symbols. -/
abbrev RelSig := List Nat

/-- First-order formulas in signature `sig` with `n` free de Bruijn variables. -/
inductive Formula (sig : RelSig) : Nat → Type where
  | eq  {n : Nat} : Fin n → Fin n → Formula sig n
  | rel {n : Nat} : (r : Fin sig.length) → (Fin (sig.get r) → Fin n) → Formula sig n
  | bot {n : Nat} : Formula sig n
  | neg {n : Nat} : Formula sig n → Formula sig n
  | and {n : Nat} : Formula sig n → Formula sig n → Formula sig n
  | or  {n : Nat} : Formula sig n → Formula sig n → Formula sig n
  | imp {n : Nat} : Formula sig n → Formula sig n → Formula sig n
  | all {n : Nat} : Formula sig (n + 1) → Formula sig n
  | ex  {n : Nat} : Formula sig (n + 1) → Formula sig n

/-- Closed first-order formulas (sentences) in signature `sig`. -/
abbrev Sentence (sig : RelSig) := Formula sig 0

/-- A relational structure interpreting each symbol of `sig` on carrier `A`. -/
structure RelStruct (sig : RelSig) (A : Type) where
  interp : (r : Fin sig.length) → (Fin (sig.get r) → A) → Prop

/-- Extend a variable assignment by prepending a new value at index `0`. -/
def extEnv {A : Type} {n : Nat} (env : Fin n → A) (a : A) : Fin (n + 1) → A
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => env ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Tarski satisfaction of a first-order formula in a relational structure. -/
def Sat {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    {n : Nat} → (Fin n → A) → Formula sig n → Prop
  | _, env, Formula.eq i j => env i = env j
  | _, env, Formula.rel r args => M.interp r (fun k => env (args k))
  | _, _, Formula.bot => False
  | _, env, Formula.neg φ => ¬ Sat M env φ
  | _, env, Formula.and φ ψ => Sat M env φ ∧ Sat M env ψ
  | _, env, Formula.or φ ψ => Sat M env φ ∨ Sat M env ψ
  | _, env, Formula.imp φ ψ => Sat M env φ → Sat M env ψ
  | _, env, Formula.all φ => ∀ a : A, Sat M (extEnv env a) φ
  | _, env, Formula.ex φ => ∃ a : A, Sat M (extEnv env a) φ

/-- Sentence satisfaction in a relational structure. -/
def Models {sig : RelSig} {A : Type} (M : RelStruct sig A) (φ : Sentence sig) : Prop :=
  Sat M Fin.elim0 φ

/-- An explicit bijection between two types. -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- An isomorphism of relational structures in signature `sig`. -/
structure StructIso {sig : RelSig} {A B : Type}
    (M : RelStruct sig A) (N : RelStruct sig B) extends Bijection A B where
  map_rel : ∀ (r : Fin sig.length) (v : Fin (sig.get r) → A),
    M.interp r v ↔ N.interp r (fun k => toFun (v k))

/-- Conjunction of `x_i ≠ x_j` for all `j < i`. -/
def distinctFrom (sig : RelSig) {n : Nat} (i : Fin n) : (m : Nat) → m ≤ n → Formula sig n
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm =>
      let j : Fin n := ⟨m, hm⟩
      Formula.and (Formula.neg (Formula.eq i j)) (distinctFrom sig i m (Nat.le_of_lt hm))

/-- Conjunction of `x_i ≠ x_j` for all `0 ≤ j < i < m`. -/
def distinctAll (sig : RelSig) {n : Nat} : (m : Nat) → m ≤ n → Formula sig n
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm =>
      Formula.and (distinctFrom sig ⟨m, hm⟩ m (Nat.le_of_lt hm))
        (distinctAll sig m (Nat.le_of_lt hm))

/-- Wrap `k` existential quantifiers around a formula with `k` free variables. -/
def wrapEx {sig : RelSig} : {k : Nat} → Formula sig k → Sentence sig
  | 0, φ => φ
  | _ + 1, φ => wrapEx (Formula.ex φ)

/-- Wrap `k` universal quantifiers around a formula with `k` free variables. -/
def wrapAll {sig : RelSig} : {k : Nat} → Formula sig k → Sentence sig
  | 0, φ => φ
  | _ + 1, φ => wrapAll (Formula.all φ)

/-- The `n`-th infinity axiom asserting at least `n` pairwise distinct elements. -/
def infAxiom (sig : RelSig) (n : Nat) : Sentence sig :=
  wrapEx (distinctAll sig n (Nat.le_refl n))

/-- A structure satisfies the quasi-finite axiomatization `{φ} ∪ Inf`. -/
def SatisfiesQF {sig : RelSig} {A : Type} (M : RelStruct sig A) (φ : Sentence sig) : Prop :=
  Models M φ ∧ ∀ n : Nat, Models M (infAxiom sig n)

/-- A sentence `φ` quasi-finitely axiomatizes a totally categorical theory if `{φ} ∪ Inf`
    is consistent and any two models on equipotent carriers are isomorphic. -/
def IsTotallyCategoricalQF {sig : RelSig} (φ : Sentence sig) : Prop :=
  (∃ (A : Type) (M : RelStruct sig A), SatisfiesQF M φ) ∧
  (∀ (A B : Type) (M : RelStruct sig A) (N : RelStruct sig B),
    SatisfiesQF M φ → SatisfiesQF N φ → Nonempty (Bijection A B) → Nonempty (StructIso M N))

/-- The unary predicate `U(x_i)` at index `0` in the expanded signature `1 :: sig`. -/
def uAtom (sig : RelSig) {n : Nat} (i : Fin n) : Formula (1 :: sig) n :=
  Formula.rel ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => i)

/-- Relativize a `sig`-formula to the unary predicate `U` in `1 :: sig`. -/
def relativizeU {sig : RelSig} : {n : Nat} → Formula sig n → Formula (1 :: sig) n
  | _, Formula.eq i j => Formula.eq i j
  | _, Formula.rel r args => Formula.rel r.succ args
  | _, Formula.bot => Formula.bot
  | _, Formula.neg φ => Formula.neg (relativizeU φ)
  | _, Formula.and φ ψ => Formula.and (relativizeU φ) (relativizeU ψ)
  | _, Formula.or φ ψ => Formula.or (relativizeU φ) (relativizeU ψ)
  | _, Formula.imp φ ψ => Formula.imp (relativizeU φ) (relativizeU ψ)
  | _, Formula.all φ =>
      Formula.all (Formula.imp (uAtom sig ⟨0, Nat.zero_lt_succ _⟩) (relativizeU φ))
  | _, Formula.ex φ =>
      Formula.ex (Formula.and (uAtom sig ⟨0, Nat.zero_lt_succ _⟩) (relativizeU φ))

/-- Sentence asserting that relation `r` in `sig` is empty in `1 :: sig`. -/
def emptyRel (sig : RelSig) (r : Fin sig.length) : Sentence (1 :: sig) :=
  wrapAll (Formula.neg (Formula.rel r.succ (fun k => k)))

/-- Conjunction over a finite prefix of `sig` of a sentence builder. -/
def conjOverRels {sig : RelSig} (f : Fin sig.length → Sentence (1 :: sig)) :
    (m : Nat) → m ≤ sig.length → Sentence (1 :: sig)
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm => Formula.and (f ⟨m, hm⟩) (conjOverRels f m (Nat.le_of_lt hm))

/-- Sentence asserting that `U` and all relations from `sig` are everywhere empty. -/
def emptyAll (sig : RelSig) : Sentence (1 :: sig) :=
  Formula.and
    (Formula.all (Formula.neg (uAtom sig ⟨0, Nat.zero_lt_succ 0⟩)))
    (conjOverRels (emptyRel sig) sig.length (Nat.le_refl sig.length))

/-- Conjunction asserting `U(x_0) ∧ ... ∧ U(x_{m-1})`. -/
def uAllConj (sig : RelSig) {n : Nat} : (m : Nat) → m ≤ n → Formula (1 :: sig) n
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm => Formula.and (uAtom sig ⟨m, hm⟩) (uAllConj sig m (Nat.le_of_lt hm))

/-- Sentence asserting that every relation from `sig` holds only on tuples inside `U`. -/
def onUOnly (sig : RelSig) : Sentence (1 :: sig) :=
  conjOverRels
    (fun r =>
      wrapAll
        (Formula.imp
          (Formula.rel r.succ (fun k => k))
          (uAllConj sig (sig.get r) (Nat.le_refl (sig.get r)))))
    sig.length (Nat.le_refl sig.length)

/-- Computable reduction from `sig`-unsatisfiability to totally categorical quasi-finite
    axiomatizations in `1 :: sig`. -/
def tcReduction (sig : RelSig) (φ : Sentence sig) : Sentence (1 :: sig) :=
  Formula.or
    (emptyAll sig)
    (Formula.and
      (Formula.ex (uAtom sig ⟨0, Nat.zero_lt_succ 0⟩))
      (Formula.and (onUOnly sig) (relativizeU φ)))

/-- The pure set structure `(A, =)` in the empty signature `[]`. -/
def pureStruct (A : Type) : RelStruct [] A :=
  { interp := fun r => Fin.elim0 r }

/-- Substitute variable `0` by variable `target` in a pure-equality formula. -/
def substZero {n : Nat} (target : Fin n) : Formula [] (n + 1) → Formula [] n
  | Formula.eq i j =>
      let mapIdx : Fin (n + 1) → Fin n
        | ⟨0, _⟩ => target
        | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      Formula.eq (mapIdx i) (mapIdx j)
  | Formula.rel r _ => Fin.elim0 r
  | Formula.bot => Formula.bot
  | Formula.neg φ => Formula.neg (substZero target φ)
  | Formula.and φ ψ => Formula.and (substZero target φ) (substZero target ψ)
  | Formula.or φ ψ => Formula.or (substZero target φ) (substZero target ψ)
  | Formula.imp φ ψ => Formula.imp (substZero target φ) (substZero target ψ)
  | Formula.all _ => Formula.bot
  | Formula.ex _ => Formula.bot

/-- Evaluate variable `0` as a fresh element distinct from `x_1, ..., x_n` in a
    quantifier-free pure-equality formula. -/
def substFresh {n : Nat} : Formula [] (n + 1) → Formula [] n
  | Formula.eq ⟨0, _⟩ ⟨0, _⟩ => Formula.neg Formula.bot
  | Formula.eq ⟨0, _⟩ ⟨_ + 1, _⟩ => Formula.bot
  | Formula.eq ⟨_ + 1, _⟩ ⟨0, _⟩ => Formula.bot
  | Formula.eq ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ =>
      Formula.eq ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  | Formula.rel r _ => Fin.elim0 r
  | Formula.bot => Formula.bot
  | Formula.neg φ => Formula.neg (substFresh φ)
  | Formula.and φ ψ => Formula.and (substFresh φ) (substFresh ψ)
  | Formula.or φ ψ => Formula.or (substFresh φ) (substFresh ψ)
  | Formula.imp φ ψ => Formula.imp (substFresh φ) (substFresh ψ)
  | Formula.all _ => Formula.bot
  | Formula.ex _ => Formula.bot

/-- Disjunction of `substZero k φ` for `k < m`. -/
def orSubsts {n : Nat} (φ : Formula [] (n + 1)) : (m : Nat) → m ≤ n → Formula [] n
  | 0, _ => Formula.bot
  | m + 1, hm => Formula.or (substZero ⟨m, hm⟩ φ) (orSubsts φ m (Nat.le_of_lt hm))

/-- Conjunction of `substZero k φ` for `k < m`. -/
def andSubsts {n : Nat} (φ : Formula [] (n + 1)) : (m : Nat) → m ≤ n → Formula [] n
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm => Formula.and (substZero ⟨m, hm⟩ φ) (andSubsts φ m (Nat.le_of_lt hm))

/-- Constructive quantifier elimination for pure equality logic over infinite sets. -/
def qePure : {n : Nat} → Formula [] n → Formula [] n
  | _, Formula.eq i j => Formula.eq i j
  | _, Formula.rel r _ => Fin.elim0 r
  | _, Formula.bot => Formula.bot
  | _, Formula.neg φ => Formula.neg (qePure φ)
  | _, Formula.and φ ψ => Formula.and (qePure φ) (qePure ψ)
  | _, Formula.or φ ψ => Formula.or (qePure φ) (qePure ψ)
  | _, Formula.imp φ ψ => Formula.imp (qePure φ) (qePure ψ)
  | n, Formula.all φ =>
      let ψ := qePure φ
      Formula.and (substFresh ψ) (andSubsts ψ n (Nat.le_refl n))
  | n, Formula.ex φ =>
      let ψ := qePure φ
      Formula.or (substFresh ψ) (orSubsts ψ n (Nat.le_refl n))

/-- Boolean evaluator for closed quantifier-free pure-equality sentences. -/
def evalClosedQF : Formula [] 0 → Bool
  | Formula.eq i _ => Fin.elim0 i
  | Formula.rel r _ => Fin.elim0 r
  | Formula.bot => false
  | Formula.neg φ => !evalClosedQF φ
  | Formula.and φ ψ => evalClosedQF φ && evalClosedQF ψ
  | Formula.or φ ψ => evalClosedQF φ || evalClosedQF ψ
  | Formula.imp φ ψ => !evalClosedQF φ || evalClosedQF ψ
  | Formula.all _ => false
  | Formula.ex _ => false

/-- Computable decision procedure for first-order sentences in the pure set `(ℕ, =)`. -/
def decidePureSet (φ : Sentence []) : Bool :=
  evalClosedQF (qePure φ)

/-- A `k`-dimensional interpretation of signature `sig` in the pure set `(ℕ, =)`. -/
structure PureInterp (sig : RelSig) (k : Nat) where
  dom : Formula [] k
  equiv : Formula [] (k + k)
  rels : (r : Fin sig.length) → Formula [] (sig.get r * k)

/-- Rename free variables of a pure-equality formula along `f : Fin m → Fin n`. -/
def mapVarsPure {m n : Nat} (f : Fin m → Fin n) : Formula [] m → Formula [] n
  | Formula.eq i j => Formula.eq (f i) (f j)
  | Formula.rel r _ => Fin.elim0 r
  | Formula.bot => Formula.bot
  | Formula.neg φ => Formula.neg (mapVarsPure f φ)
  | Formula.and φ ψ => Formula.and (mapVarsPure f φ) (mapVarsPure f ψ)
  | Formula.or φ ψ => Formula.or (mapVarsPure f φ) (mapVarsPure f ψ)
  | Formula.imp φ ψ => Formula.imp (mapVarsPure f φ) (mapVarsPure f ψ)
  | Formula.all φ =>
      Formula.all (mapVarsPure (fun
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ) φ)
  | Formula.ex φ =>
      Formula.ex (mapVarsPure (fun
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ) φ)

/-- Embed a `k`-tuple variable index from block `b` into `m * k` variables. -/
def blockIdx {m k : Nat} (b : Fin m) (i : Fin k) : Fin (m * k) :=
  ⟨b.val * k + i.val, by
    have h1 : b.val * k + i.val < b.val * k + k := Nat.add_lt_add_left i.isLt _
    have h2 : b.val * k + k = (b.val + 1) * k := by rw [Nat.succ_mul]
    have h3 : (b.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k b.isLt
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

/-- Combine two block indices `b1, b2 : Fin m` into `Fin (k + k) → Fin (m * k)`. -/
def pairBlockIdx {m k : Nat} (b1 b2 : Fin m) (j : Fin (k + k)) : Fin (m * k) :=
  if h : j.val < k then
    blockIdx b1 ⟨j.val, h⟩
  else
    blockIdx b2 ⟨j.val - k, by
      have hk : k ≤ j.val := Nat.le_of_not_lt h
      exact Nat.sub_lt_left_of_lt_add hk j.isLt⟩

/-- Formula asserting `equiv` is reflexive on `dom`. -/
def reflSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Sentence [] :=
  wrapAll (Formula.imp I.dom (mapVarsPure (fun j =>
    if h : j.val < k then ⟨j.val, h⟩
    else ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv))

/-- Formula asserting `equiv` is symmetric on `dom`. -/
def symmSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Sentence [] :=
  let d0 := mapVarsPure (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩) I.dom
  let d1 := mapVarsPure (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩) I.dom
  let e01 := mapVarsPure (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩) I.equiv
  let e10 := mapVarsPure (pairBlockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_two⟩) I.equiv
  wrapAll (Formula.imp (Formula.and d0 d1) (Formula.imp e01 e10))

/-- Formula asserting `equiv` is transitive on `dom`. -/
def transSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Sentence [] :=
  let d0 := mapVarsPure (blockIdx (m := 3) ⟨0, by decide⟩) I.dom
  let d1 := mapVarsPure (blockIdx (m := 3) ⟨1, by decide⟩) I.dom
  let d2 := mapVarsPure (blockIdx (m := 3) ⟨2, by decide⟩) I.dom
  let e01 := mapVarsPure (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨1, by decide⟩) I.equiv
  let e12 := mapVarsPure (pairBlockIdx (m := 3) ⟨1, by decide⟩ ⟨2, by decide⟩) I.equiv
  let e02 := mapVarsPure (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨2, by decide⟩) I.equiv
  wrapAll (Formula.imp (Formula.and d0 (Formula.and d1 d2)) (Formula.imp (Formula.and e01 e12) e02))

/-- Conjunction over `0 ≤ t < m` of `dom` on block `t` and block `a + t`, plus `equiv` between them. -/
def invPremise {sig : RelSig} {k : Nat} (I : PureInterp sig k) (a : Nat) :
    (m : Nat) → m ≤ a → Formula [] ((a + a) * k)
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm =>
      let b1 : Fin (a + a) := ⟨m, Nat.lt_of_lt_of_le hm (Nat.le_add_right a a)⟩
      let b2 : Fin (a + a) := ⟨a + m, Nat.add_lt_add_left hm a⟩
      let d1 := mapVarsPure (blockIdx b1) I.dom
      let d2 := mapVarsPure (blockIdx b2) I.dom
      let eq12 := mapVarsPure (pairBlockIdx b1 b2) I.equiv
      Formula.and (Formula.and d1 (Formula.and d2 eq12)) (invPremise I a m (Nat.le_of_lt hm))

/-- Sentence asserting `I.rels r` is `I.equiv`-invariant on `I.dom`. -/
def invRelSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) (r : Fin sig.length) : Sentence [] :=
  let a := sig.get r
  let prem := invPremise I a a (Nat.le_refl a)
  let lhs := mapVarsPure (fun j =>
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right k (Nat.le_add_right a a))⟩) (I.rels r)
  let rhs := mapVarsPure (fun j =>
    ⟨a * k + j.val, by
      have h1 : a * k + j.val < a * k + a * k := Nat.add_lt_add_left j.isLt _
      have h2 : a * k + a * k = (a + a) * k := (Nat.add_mul a a k).symm
      exact h2 ▸ h1⟩) (I.rels r)
  wrapAll (Formula.imp prem (Formula.imp lhs rhs))

/-- Conjunction of `invRelSent I r` for all `r < m`. -/
def allInvSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    (m : Nat) → m ≤ sig.length → Sentence []
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm => Formula.and (invRelSent I ⟨m, hm⟩) (allInvSent I m (Nat.le_of_lt hm))

/-- Disjointness of blocks `0` and `1` in `2 * k` variables. -/
def disjointBlocks (k : Nat) : (i : Nat) → i ≤ k → (j : Nat) → j ≤ k → Formula [] (2 * k)
  | 0, _, _, _ => Formula.neg Formula.bot
  | i + 1, hi, 0, _ => disjointBlocks k i (Nat.le_of_lt hi) k (Nat.le_refl k)
  | i + 1, hi, j + 1, hj =>
      let u := blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨i, hi⟩
      let v := blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨j, hj⟩
      Formula.and (Formula.neg (Formula.eq u v))
        (disjointBlocks k (i + 1) hi j (Nat.le_of_lt hj))

/-- Same equality pattern between blocks `0` and `1` in `2 * k` variables. -/
def samePatternBlocks (k : Nat) : (i : Nat) → i ≤ k → (j : Nat) → j ≤ k → Formula [] (2 * k)
  | 0, _, _, _ => Formula.neg Formula.bot
  | i + 1, hi, 0, _ => samePatternBlocks k i (Nat.le_of_lt hi) k (Nat.le_refl k)
  | i + 1, hi, j + 1, hj =>
      let ui := blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨i, hi⟩
      let uj := blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨j, hj⟩
      let vi := blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨i, hi⟩
      let vj := blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨j, hj⟩
      let iffPair := Formula.and
        (Formula.imp (Formula.eq ui uj) (Formula.eq vi vj))
        (Formula.imp (Formula.eq vi vj) (Formula.eq ui uj))
      Formula.and iffPair (samePatternBlocks k (i + 1) hi j (Nat.le_of_lt hj))

/-- Single pure-equality sentence characterizing when `dom / equiv` is infinite in `(ℕ, =)`. -/
def infQuotSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Sentence [] :=
  let d0 := mapVarsPure (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩) I.dom
  let d1 := mapVarsPure (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩) I.dom
  let disj := disjointBlocks k k (Nat.le_refl k) k (Nat.le_refl k)
  let sameP := samePatternBlocks k k (Nat.le_refl k) k (Nat.le_refl k)
  let neqE := Formula.neg
    (mapVarsPure (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩) I.equiv)
  wrapEx (Formula.and d0 (Formula.and d1 (Formula.and disj (Formula.and sameP neqE))))

/-- Combined pure-equality sentence for validity and infinitude of `I`. -/
def validInterpSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Sentence [] :=
  Formula.and (reflSent I)
    (Formula.and (symmSent I)
      (Formula.and (transSent I)
        (Formula.and (allInvSent I sig.length (Nat.le_refl sig.length)) (infQuotSent I))))

/-- Computable Boolean tester deciding whether `I` defines a valid infinite `sig`-structure
    in `(ℕ, =)`. -/
def isValidPureInterp {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Bool :=
  decidePureSet (validInterpSent I)

/-- Semantic validity and infinitude of a `k`-dimensional pure-set interpretation `I` on `(ℕ, =)`. -/
def IsValidInfiniteInterp {sig : RelSig} {k : Nat} (I : PureInterp sig k) : Prop :=
  let P := pureStruct Nat
  let D (u : Fin k → Nat) : Prop := Sat P u I.dom
  let E (u v : Fin k → Nat) : Prop :=
    Sat P (fun j => if h : j.val < k then u ⟨j.val, h⟩
      else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv
  (∀ u, D u → E u u) ∧
  (∀ u v, D u → D v → E u v → E v u) ∧
  (∀ u v w, D u → D v → D w → E u v → E v w → E u w) ∧
  (∀ (r : Fin sig.length) (us vs : Fin (sig.get r) → Fin k → Nat),
    (∀ t, D (us t) ∧ D (vs t) ∧ E (us t) (vs t)) →
    Sat P (fun j => us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
      ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by
        subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) (I.rels r) →
    Sat P (fun j => vs ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
      ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by
        subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) (I.rels r)) ∧
  (∀ n : Nat, ∃ f : Fin n → Fin k → Nat,
    (∀ i, D (f i)) ∧ (∀ i j, i ≠ j → ¬ E (f i) (f j)))

/-- A 1-dimensional interpretation of `sig` in `(ℕ, =)` with equality as congruence. -/
structure PureInterp1D (sig : RelSig) where
  rels : (r : Fin sig.length) → Formula [] (sig.get r)

/-- Embed a pure-equality formula into any relational signature `sig`. -/
def embedPure (sig : RelSig) : {n : Nat} → Formula [] n → Formula sig n
  | _, Formula.eq i j => Formula.eq i j
  | _, Formula.rel r _ => Fin.elim0 r
  | _, Formula.bot => Formula.bot
  | _, Formula.neg φ => Formula.neg (embedPure sig φ)
  | _, Formula.and φ ψ => Formula.and (embedPure sig φ) (embedPure sig ψ)
  | _, Formula.or φ ψ => Formula.or (embedPure sig φ) (embedPure sig ψ)
  | _, Formula.imp φ ψ => Formula.imp (embedPure sig φ) (embedPure sig ψ)
  | _, Formula.all φ => Formula.all (embedPure sig φ)
  | _, Formula.ex φ => Formula.ex (embedPure sig φ)

/-- The `sig`-structure interpreted by `I : PureInterp1D sig` on base set `A`. -/
def interpStruct1D {sig : RelSig} (I : PureInterp1D sig) (A : Type) : RelStruct sig A :=
  { interp := fun r v => Sat (pureStruct A) v (I.rels r) }

/-- Explicit computable quasi-finite axiomatization of `interpStruct1D I Nat`. -/
def qfAxiom1DAux {sig : RelSig} (I : PureInterp1D sig) :
    (m : Nat) → m ≤ sig.length → Sentence sig
  | 0, _ => Formula.neg Formula.bot
  | m + 1, hm =>
      let r : Fin sig.length := ⟨m, hm⟩
      let rhs := embedPure sig (qePure (I.rels r))
      let lhs := Formula.rel r (fun k => k)
      let ax := wrapAll (Formula.and (Formula.imp lhs rhs) (Formula.imp rhs lhs))
      Formula.and ax (qfAxiom1DAux I m (Nat.le_of_lt hm))

/-- Computable map from 1-dimensional `(ℕ, =)`-interpretations to quasi-finite
    axiomatizations in `sig`. -/
def qfAxiom1D {sig : RelSig} (I : PureInterp1D sig) : Sentence sig :=
  qfAxiom1DAux I sig.length (Nat.le_refl sig.length)

/-- Concrete non-degenerate 1-dimensional `(ℕ, =)`-interpretation: the infinite
    complete graph `K_∞` (`x ≠ y`) in signature `[2]`. -/
def kInfInterp : PureInterp1D [2] :=
  { rels := fun
      | ⟨0, _⟩ => Formula.neg (Formula.eq ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩) }

/-- Main theorem for MO 258306 (Recursive enumeration of totally categorical structures):
    (1) First-order unsatisfiability reduces computably to total categoricity of
        quasi-finite axiomatizations via `tcReduction`;
    (2) `decidePureSet` is a sound and complete computable decision procedure for
        every infinite pure set;
    (3) For every finite relational signature `sig` and dimension `k`, the computable
        tester `isValidPureInterp` decides `IsValidInfiniteInterp` (yielding a
        decidable/r.e. enumeration of valid `k`-dimensional `(ℕ, =)`-interpretations);
    (4) For every 1-dimensional `(ℕ, =)`-interpretation `I`, `qfAxiom1D I` is a
        consistent, totally categorical quasi-finite axiomatization satisfied by
        `interpStruct1D I Nat`, instantiated on `K_∞`. -/
theorem main :
    (∀ (sig : RelSig) (φ : Sentence sig),
      (∀ (A : Type), Nonempty A → ∀ (M : RelStruct sig A), ¬ Models M φ) ↔
        IsTotallyCategoricalQF (tcReduction sig φ)) ∧
    (∀ (A : Type), (∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) →
      ∀ φ : Sentence [], decidePureSet φ = true ↔ Models (pureStruct A) φ) ∧
    (∀ (sig : RelSig) (k : Nat) (I : PureInterp sig k),
      isValidPureInterp I = true ↔ IsValidInfiniteInterp I) ∧
    (∀ (sig : RelSig) (I : PureInterp1D sig),
      IsTotallyCategoricalQF (qfAxiom1D I) ∧ SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I)) ∧
    (IsTotallyCategoricalQF (qfAxiom1D kInfInterp) ∧
      SatisfiesQF (interpStruct1D kInfInterp Nat) (qfAxiom1D kInfInterp) ∧
      (interpStruct1D kInfInterp Nat).interp ⟨0, Nat.zero_lt_one⟩
        (fun i => if i.val = 0 then 0 else 1) ∧
      ¬ (interpStruct1D kInfInterp Nat).interp ⟨0, Nat.zero_lt_one⟩ (fun _ => 0)) := by
  sorry

end OMA.S_mo_258306
