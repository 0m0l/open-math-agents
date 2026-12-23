import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 370412: Godel's System T, its rank hierarchy T_n, and primitive recursive functions

Godel's System T (1958) extends simply typed lambda calculus over Nat with higher-type
primitive recursors R_sigma : sigma -> (Nat -> sigma -> sigma) -> Nat -> sigma.
The rank of a type is defined by:
  rank(Nat) = 0,   rank(sigma -> tau) = max(rank(sigma) + 1, rank(tau)),
and the fragment T_n restricts recursors R_sigma to types sigma of rank <= n.

We formalize intrinsically typed System T from first principles and prove:
1. Total denotational semantics, beta/iota soundness of R_sigma at every type rank,
   and monotonicity of the hierarchy T_n <= T_m (n <= m).
2. Explicit T_0-definability (rank 0) of basic primitive recursive arithmetic
   (addition, multiplication, exponentiation).
3. Explicit T_1-definability (rank 1) of the Ackermann function ack(m, n) and its
   diagonal ack(n, n) using R_{Nat -> Nat} of rank 1.
4. Full k-ary primitive recursive functions PrimRec: every k-ary primitive recursive
   function is majorized by ack(m, sum_i v_i) for some m, whence the T_1-definable
   diagonal function n |-> ack(n, n) is not primitive recursive (strict separation
   between PrimRec / T_0 and T_1).
-/

namespace OMA.S_mo_370412

/-- Simple types of Godel's System T. -/
inductive Ty : Type
  | nat : Ty
  | arr : Ty → Ty → Ty

/-- Type rank: rank(Nat) = 0, rank(a -> b) = max(rank(a) + 1, rank(b)). -/
def tyRank : Ty → Nat
  | .nat => 0
  | .arr a b => max (tyRank a + 1) (tyRank b)

/-- De Bruijn index into a typing context. -/
inductive Var : List Ty → Ty → Type
  | vz {ctx : List Ty} {a : Ty} : Var (a :: ctx) a
  | vs {ctx : List Ty} {a b : Ty} : Var ctx a → Var (b :: ctx) a

/-- Intrinsically typed terms of Godel's System T. -/
inductive Term : List Ty → Ty → Type
  | var {ctx : List Ty} {a : Ty} : Var ctx a → Term ctx a
  | zero {ctx : List Ty} : Term ctx .nat
  | succ {ctx : List Ty} : Term ctx .nat → Term ctx .nat
  | lam {ctx : List Ty} {a b : Ty} : Term (a :: ctx) b → Term ctx (.arr a b)
  | app {ctx : List Ty} {a b : Ty} : Term ctx (.arr a b) → Term ctx a → Term ctx b
  | recT {ctx : List Ty} (σ : Ty) :
      Term ctx σ → Term ctx (.arr .nat (.arr σ σ)) → Term ctx .nat → Term ctx σ

/-- Fragment T_n: every recursor R_sigma occurring in the term has tyRank sigma <= n. -/
def InFragment : Nat → {ctx : List Ty} → {a : Ty} → Term ctx a → Prop
  | _, _, _, .var _ => True
  | _, _, _, .zero => True
  | n, _, _, .succ t => InFragment n t
  | n, _, _, .lam body => InFragment n body
  | n, _, _, .app f x => InFragment n f ∧ InFragment n x
  | n, _, _, .recT σ z s k =>
      tyRank σ ≤ n ∧ InFragment n z ∧ InFragment n s ∧ InFragment n k

/-- Standard set-theoretic interpretation of System T types. -/
abbrev interp : Ty → Type
  | .nat => Nat
  | .arr a b => interp a → interp b

/-- Typing-context environments for denotational semantics. -/
inductive Env : List Ty → Type
  | nil : Env []
  | cons {ctx : List Ty} {a : Ty} : interp a → Env ctx → Env (a :: ctx)

/-- Environment lookup for de Bruijn variables. -/
def lookupEnv : {ctx : List Ty} → {a : Ty} → Var ctx a → Env ctx → interp a
  | _, _, .vz, .cons x _ => x
  | _, _, .vs v, .cons _ env => lookupEnv v env

/-- Primitive recursion operator at arbitrary higher type interp sigma. -/
def natRec {α : Type} (z : α) (s : Nat → α → α) : Nat → α
  | 0 => z
  | k + 1 => s k (natRec z s k)

/-- Total denotational semantics of Godel's System T. -/
def eval : {ctx : List Ty} → {a : Ty} → Term ctx a → Env ctx → interp a
  | _, _, .var v, env => lookupEnv v env
  | _, _, .zero, _ => 0
  | _, _, .succ t, env => eval t env + 1
  | _, _, .lam body, env => fun x => eval body (.cons x env)
  | _, _, .app f x, env => (eval f env) (eval x env)
  | _, _, .recT _ z s k, env => natRec (eval z env) (eval s env) (eval k env)

/-- The Ackermann-Peter function. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

/-- Prepend a coordinate to a Fin k -> Nat tuple. -/
def consTuple {k : Nat} (x : Nat) (v : Fin k → Nat) : Fin (k + 1) → Nat
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => v ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Tail of a Fin (k + 1) -> Nat tuple. -/
def tailTuple {k : Nat} (v : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Sum of coordinates of a Fin k -> Nat tuple. -/
def sumTuple : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, v => v ⟨0, Nat.zero_lt_succ _⟩ + sumTuple (tailTuple v)

/-- Primitive recursion combinator on k-ary tuples (recursing on coordinate 0). -/
def primRecAux {k : Nat} (f : (Fin k → Nat) → Nat) (g : (Fin (k + 2) → Nat) → Nat)
    (v : Fin k → Nat) : Nat → Nat
  | 0 => f v
  | y + 1 => g (consTuple y (consTuple (primRecAux f g v y) v))

/-- Full Kleene-Godel inductive class of k-ary primitive recursive functions. -/
inductive PrimRec : (k : Nat) → ((Fin k → Nat) → Nat) → Prop
  | zero : PrimRec 0 (fun _ => 0)
  | succ : PrimRec 1 (fun v => v ⟨0, Nat.zero_lt_succ 0⟩ + 1)
  | proj (k : Nat) (i : Fin k) : PrimRec k (fun v => v i)
  | comp {k m : Nat} {g : (Fin m → Nat) → Nat} {fs : Fin m → (Fin k → Nat) → Nat} :
      PrimRec m g → (∀ j : Fin m, PrimRec k (fs j)) →
      PrimRec k (fun v => g (fun j => fs j v))
  | prec {k : Nat} {f : (Fin k → Nat) → Nat} {g : (Fin (k + 2) → Nat) → Nat} :
      PrimRec k f → PrimRec (k + 2) g →
      PrimRec (k + 1) (fun v => primRecAux f g (tailTuple v) (v ⟨0, Nat.zero_lt_succ k⟩))

/-- Main theorem for MO 370412:
1. Hierarchy monotonicity and beta/iota soundness of Godel's System T at arbitrary rank.
2. T_0-definability (rank 0) of addition, multiplication, and exponentiation.
3. T_1-definability (rank 1) of the Ackermann function ack(m, n) and its diagonal ack(n, n).
4. Ackermann majorization of all k-ary primitive recursive functions PrimRec, yielding
   strict separation: the T_1-definable diagonal function n |-> ack(n, n) is not in PrimRec. -/
theorem main :
    ((∀ {ctx : List Ty} {a : Ty} {n m : Nat} (t : Term ctx a),
        InFragment n t → n ≤ m → InFragment m t) ∧
     (∀ {ctx : List Ty} {a b : Ty} (body : Term (a :: ctx) b) (arg : Term ctx a) (env : Env ctx),
        eval (.app (.lam body) arg) env = eval body (.cons (eval arg env) env)) ∧
     (∀ {ctx : List Ty} (σ : Ty) (z : Term ctx σ) (s : Term ctx (.arr .nat (.arr σ σ)))
        (k : Term ctx .nat) (env : Env ctx),
        eval (.recT σ z s .zero) env = eval z env ∧
        eval (.recT σ z s (.succ k)) env = eval s env (eval k env) (eval (.recT σ z s k) env))) ∧
    ((∃ tAdd : Term [] (.arr .nat (.arr .nat .nat)),
        InFragment 0 tAdd ∧ ∀ x y : Nat, eval tAdd .nil x y = x + y) ∧
     (∃ tMul : Term [] (.arr .nat (.arr .nat .nat)),
        InFragment 0 tMul ∧ ∀ x y : Nat, eval tMul .nil x y = x * y) ∧
     (∃ tPow : Term [] (.arr .nat (.arr .nat .nat)),
        InFragment 0 tPow ∧ ∀ x y : Nat, eval tPow .nil x y = x ^ y)) ∧
    ((∃ tAck : Term [] (.arr .nat (.arr .nat .nat)),
        InFragment 1 tAck ∧ ∀ m n : Nat, eval tAck .nil m n = ack m n) ∧
     (∃ tDiag : Term [] (.arr .nat .nat),
        InFragment 1 tDiag ∧ ∀ n : Nat, eval tDiag .nil n = ack n n)) ∧
    ((∀ (k : Nat) (h : (Fin k → Nat) → Nat),
        PrimRec k h → ∃ m : Nat, ∀ v : Fin k → Nat, h v < ack m (sumTuple v)) ∧
     (∃ tDiag : Term [] (.arr .nat .nat),
        InFragment 1 tDiag ∧
        ¬ PrimRec 1 (fun v => eval tDiag .nil (v ⟨0, Nat.zero_lt_succ 0⟩)))) := by
  sorry

end OMA.S_mo_370412
