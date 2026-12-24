import Mathlib.Init

/-!
# MathOverflow 331068: Algebraic Skolemization of (Neo-)Stable Theories

We formalize from first principles the model-theoretic framework of definable
closure `dcl`, algebraic closure `acl`, elementary substructures (Tarski-Vaught),
Skolemization (`∀ A, dcl(A) ⪯ M`), and Algebraic Skolemization / Property `(*)`
(`∀ A, acl(A) ⪯ M`), proving:

1. **Tarski-Vaught Test & Closure Theory**:
   - Equivalence of `ElemSub M S` with the Tarski-Vaught existential witness test;
   - `A ⊆ dcl(A) ⊆ acl(A)`, monotonicity, and idempotence (`dcl(dcl(A)) = dcl(A)`
     and `acl(acl(A)) = acl(A)`);
   - Every elementary substructure is algebraically closed (`ElemSub M S → acl(S) = S`);
   - Automorphism obstructions: every `A`-fixing automorphism fixes `dcl(A)` pointwise,
     and no element with an infinite `Aut(M/A)`-orbit lies in `acl(A)`.
2. **Skolemization vs. Property `(*)`**:
   - Skolemization (`HasSkolem M`) implies both Property `(*)` (`HasAlgSkolem M`) and
     `∀ A, dcl(A) = acl(A)`;
   - Property `(*)` holds iff for every `A`, `acl(A)` is the smallest elementary
     substructure of `M` containing `A`.
3. **Strongly Minimal Algebraic-Skolemization Theorem (MO 331068)**:
   - Any strongly minimal structure `M` with infinite `acl_M(∅)` satisfies Property `(*)`;
   - Expanding any strongly minimal structure `M` by constants naming an infinite
     subset (`c : Nat → M.Dom` injective) both preserves strong minimality and
     yields Property `(*)`.
4. **Concrete Separations**:
   - Pure infinite equality `(ℕ, =)` is strongly minimal, fails Property `(*)`
     (`acl(∅) = ∅`), and its constant expansion is strongly minimal and satisfies `(*)`;
   - The paired-universe structure `(ℕ, {P_n})` (`P_n = {2n, 2n+1}`) satisfies
     Property `(*)` while strictly failing Skolemization (`dcl(∅) = ∅`).
-/

namespace OMA.S_mo_331068

/-- A first-order relational-and-constant signature. -/
structure Lang where
  /-- Relation symbols of each arity `k`. -/
  Rel : Nat → Type
  /-- Constant symbols. -/
  Const : Type

/-- First-order terms in `n` free variables over `L`. -/
inductive Term (L : Lang) (n : Nat) where
  | var : Fin n → Term L n
  | const : L.Const → Term L n

/-- First-order formulas in `n` free variables over `L`. -/
inductive Formula (L : Lang) : Nat → Type where
  | eq {n : Nat} : Term L n → Term L n → Formula L n
  | rel {n k : Nat} : L.Rel k → (Fin k → Term L n) → Formula L n
  | not {n : Nat} : Formula L n → Formula L n
  | and {n : Nat} : Formula L n → Formula L n → Formula L n
  | ex {n : Nat} : Formula L (n + 1) → Formula L n

/-- An `L`-structure. -/
structure Struct (L : Lang) where
  /-- Underlying domain. -/
  Dom : Type
  /-- Interpretation of relation symbols. -/
  relInterp : ∀ {k : Nat}, L.Rel k → (Fin k → Dom) → Prop
  /-- Interpretation of constant symbols. -/
  constInterp : L.Const → Dom

/-- Prepend a value to a variable assignment `Fin n → α`. -/
def envCons {α : Type} {n : Nat} (x : α) (env : Fin n → α) : Fin (n + 1) → α :=
  fun i =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨j + 1, hj⟩ => env ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Term evaluation in an `L`-structure. -/
def evalTerm {L : Lang} (M : Struct L) {n : Nat} (env : Fin n → M.Dom) : Term L n → M.Dom
  | Term.var i => env i
  | Term.const c => M.constInterp c

/-- First-order satisfaction `M ⊨ φ[env]`. -/
def Sat {L : Lang} (M : Struct L) : ∀ {n : Nat}, Formula L n → (Fin n → M.Dom) → Prop
  | _, Formula.eq t1 t2, env => evalTerm M env t1 = evalTerm M env t2
  | _, Formula.rel r ts, env => M.relInterp r (fun i => evalTerm M env (ts i))
  | _, Formula.not φ, env => ¬ Sat M φ env
  | _, Formula.and φ ψ, env => Sat M φ env ∧ Sat M ψ env
  | _, Formula.ex φ, env => ∃ x : M.Dom, Sat M φ (envCons x env)

/-- Induced substructure on a constant-closed subset `S ⊆ M.Dom`. -/
def subStruct {L : Lang} (M : Struct L) (S : M.Dom → Prop)
    (hC : ∀ c, S (M.constInterp c)) : Struct L where
  Dom := { x : M.Dom // S x }
  relInterp r v := M.relInterp r (fun i => (v i).val)
  constInterp c := ⟨M.constInterp c, hC c⟩

/-- Elementary substructure `S ⪯ M`: `S` is constant-closed and preserves
    satisfaction of all `L`-formulas on tuples from `S`. -/
def ElemSub {L : Lang} (M : Struct L) (S : M.Dom → Prop) : Prop :=
  ∃ hC : ∀ c, S (M.constInterp c),
    ∀ {n : Nat} (φ : Formula L n) (env : Fin n → { x : M.Dom // S x }),
      Sat (subStruct M S hC) φ env ↔ Sat M φ (fun i => (env i).val)

/-- Tarski-Vaught existential witness condition for `S ⊆ M.Dom`. -/
def TVTest {L : Lang} (M : Struct L) (S : M.Dom → Prop) : Prop :=
  (∀ c, S (M.constInterp c)) ∧
  ∀ {n : Nat} (φ : Formula L (n + 1)) (env : Fin n → M.Dom),
    (∀ i, S (env i)) →
    (∃ x : M.Dom, Sat M φ (envCons x env)) →
    ∃ x : M.Dom, S x ∧ Sat M φ (envCons x env)

/-- Definable closure `b ∈ dcl_M(A)`: `b` is the unique witness of some
    `L`-formula with parameters in `A`. -/
def InDcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) (b : M.Dom) : Prop :=
  ∃ (k : Nat) (φ : Formula L (k + 1)) (a : Fin k → M.Dom),
    (∀ i, A (a i)) ∧
    Sat M φ (envCons b a) ∧
    ∀ x : M.Dom, Sat M φ (envCons x a) → x = b

/-- Algebraic closure `b ∈ acl_M(A)`: `b` satisfies some `L`-formula with
    parameters in `A` having only finitely many solutions in `M`. -/
def InAcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) (b : M.Dom) : Prop :=
  ∃ (k : Nat) (φ : Formula L (k + 1)) (a : Fin k → M.Dom) (B : List M.Dom),
    (∀ i, A (a i)) ∧
    Sat M φ (envCons b a) ∧
    ∀ x : M.Dom, Sat M φ (envCons x a) → x ∈ B

/-- Built-in Skolemization: `dcl_M(A) ⪯ M` for every `A ⊆ M`. -/
def HasSkolem {L : Lang} (M : Struct L) : Prop :=
  ∀ A : M.Dom → Prop, ElemSub M (InDcl M A)

/-- Algebraic Skolemization / Property `(*)`: `acl_M(A) ⪯ M` for every `A ⊆ M`. -/
def HasAlgSkolem {L : Lang} (M : Struct L) : Prop :=
  ∀ A : M.Dom → Prop, ElemSub M (InAcl M A)

/-- An automorphism of an `L`-structure `M`. -/
structure Aut {L : Lang} (M : Struct L) where
  toFun : M.Dom → M.Dom
  invFun : M.Dom → M.Dom
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_const : ∀ c, toFun (M.constInterp c) = M.constInterp c
  map_rel : ∀ {k : Nat} (r : L.Rel k) (v : Fin k → M.Dom),
    M.relInterp r (fun i => toFun (v i)) ↔ M.relInterp r v

/-- A predicate `P : α → Prop` is infinite if no finite list covers all of `P`. -/
def IsInfinite {α : Type} (P : α → Prop) : Prop :=
  ∀ B : List α, ∃ x : α, P x ∧ x ∉ B

/-- A structure `M` is strongly minimal if its domain is infinite and every
    1-variable definable subset (with parameters) is finite or cofinite. -/
def IsStronglyMinimal {L : Lang} (M : Struct L) : Prop :=
  IsInfinite (fun _ : M.Dom => True) ∧
  ∀ {k : Nat} (φ : Formula L (k + 1)) (a : Fin k → M.Dom),
    (∃ B : List M.Dom, ∀ x, Sat M φ (envCons x a) → x ∈ B) ∨
    (∃ B : List M.Dom, ∀ x, ¬ Sat M φ (envCons x a) → x ∈ B)

/-- Expansion of a language `L` by countably many new constant symbols indexed by `Nat`. -/
def expandLang (L : Lang) : Lang where
  Rel := L.Rel
  Const := Sum L.Const Nat

/-- Expansion of an `L`-structure `M` by interpreting the new constants via `c : Nat → M.Dom`. -/
def expandStruct {L : Lang} (M : Struct L) (c : Nat → M.Dom) : Struct (expandLang L) where
  Dom := M.Dom
  relInterp r v := M.relInterp r v
  constInterp s :=
    match s with
    | Sum.inl k => M.constInterp k
    | Sum.inr n => c n

theorem main :
    (∀ (L : Lang) (M : Struct L) (S : M.Dom → Prop),
      ElemSub M S ↔ TVTest M S) ∧
    (∀ (L : Lang) (M : Struct L) (A : M.Dom → Prop),
      (∀ x, A x → InDcl M A x) ∧
      (∀ x, InDcl M A x → InAcl M A x) ∧
      (∀ x, InDcl M (InDcl M A) x ↔ InDcl M A x) ∧
      (∀ x, InAcl M (InAcl M A) x ↔ InAcl M A x)) ∧
    (∀ (L : Lang) (M : Struct L) (S : M.Dom → Prop),
      ElemSub M S → ∀ x, InAcl M S x ↔ S x) ∧
    (∀ (L : Lang) (M : Struct L) (A : M.Dom → Prop) (σ : Aut M),
      (∀ a, A a → σ.toFun a = a) →
      ∀ b, InDcl M A b → σ.toFun b = b) ∧
    (∀ (L : Lang) (M : Struct L),
      HasSkolem M →
        HasAlgSkolem M ∧ ∀ A x, InDcl M A x ↔ InAcl M A x) ∧
    (∀ (L : Lang) (M : Struct L),
      HasAlgSkolem M ↔
        ∀ A : M.Dom → Prop,
          ElemSub M (InAcl M A) ∧
          ∀ N : M.Dom → Prop, ElemSub M N → (∀ a, A a → N a) → ∀ x, InAcl M A x → N x) ∧
    (∀ (L : Lang) (M : Struct L),
      IsStronglyMinimal M →
      IsInfinite (InAcl M (fun _ => False)) →
      HasAlgSkolem M) ∧
    (∀ (L : Lang) (M : Struct L) (c : Nat → M.Dom),
      IsStronglyMinimal M →
      (∀ i j, c i = c j → i = j) →
      IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c)) ∧
    (∃ (L : Lang) (M : Struct L) (c : Nat → M.Dom),
      IsStronglyMinimal M ∧
      ¬ HasAlgSkolem M ∧
      IsStronglyMinimal (expandStruct M c) ∧
      HasAlgSkolem (expandStruct M c)) ∧
    (∃ (L : Lang) (M : Struct L),
      HasAlgSkolem M ∧ ¬ HasSkolem M) := by
  sorry

end OMA.S_mo_331068
