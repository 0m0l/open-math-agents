import Mathlib.Init

/-!
# MathOverflow 491809: Simple True Π⁰₁ Statements Independent of Weak Arithmetics

We formalize from first principles the computability-theoretic and proof-theoretic foundations
underlying simple true `Π⁰₁` statements independent of weak arithmetics such as `EFA`
(Elementary Function Arithmetic) and `PRA` (Primitive Recursive Arithmetic):

1. **Kalmár Elementary Functions vs. Superexponential Tower (EFA Boundary)**:
   Using an explicit inductive syntax `ElemExpr` for Kalmár elementary functions (closed under
   zero, successor, projections, addition, truncated subtraction, multiplication, composition,
   bounded sums, and bounded products), every Kalmár elementary function is strictly bounded by
   a fixed-height exponential tower `tower h (vecMax xs + 2)`. Consequently, the diagonal
   superexponential function `n ↦ tower n (n + 2)` eventually strictly dominates every unary
   Kalmár elementary function.
2. **Primitive Recursive Functions vs. Ackermann Function (PRA Boundary)**:
   Using an explicit inductive syntax `PrimRecExpr` for primitive recursive functions, we prove
   that `tower` itself is primitive recursive (witnessing the strict separation `EFA < PRA`),
   while every primitive recursive function is strictly bounded by a fixed Ackermann row
   `ack m (vecSum xs)`. Consequently, the diagonal Ackermann function `n ↦ ack n n` eventually
   strictly dominates every unary primitive recursive function.
3. **First-Principles `Π⁰₁` Machine Non-Halting Independence (Gödel–Kleene–Turing)**:
   For any universal step-indexed machine evaluator `U : Nat → Nat → Nat → Bool` and any
   `Π⁰₁`-sound proof checker `Prv` and `Σ⁰₁`-sound refutation checker `Ref` where `Prv` is
   representable as a proof-searching machine in `U`, the self-referential proof-search machine
   yields a concrete `Π⁰₁` non-halting statement `∀ t, U e e t = false` that is true, unprovable
   by `Prv`, and unrefutable by `Ref`.
4. **Non-Degenerate Concrete Instantiation**:
   We exhibit an explicit, concrete, non-degenerate triple `(U, Prv, Ref)` satisfying all
   hypotheses of Part 3—where `Prv` proves true non-halting statements and `Ref` refutes
   infinitely many halting machines—along with its explicit true independent `Π⁰₁` machine.
-/

namespace OMA.S_mo_491809

/-- Prepend a natural number to a `Fin k`-indexed tuple. -/
def vecCons {k : Nat} (a : Nat) (xs : Fin k → Nat) : Fin (k + 1) → Nat :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨j + 1, h⟩ => xs ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Two-element tuple `(a, b) : Fin 2 → Nat`. -/
def pairVec (a b : Nat) : Fin 2 → Nat :=
  vecCons a (vecCons b (fun i => nomatch i))

/-- Maximum entry of a `Fin k`-indexed tuple of natural numbers (0 for `k = 0`). -/
def vecMax : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, xs => max (xs ⟨0, Nat.zero_lt_succ _⟩) (vecMax (fun i => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Sum of entries of a `Fin k`-indexed tuple of natural numbers. -/
def vecSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, xs => xs ⟨0, Nat.zero_lt_succ _⟩ + vecSum (fun i => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Bounded sum `∑_{y < b} f y`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => natSum f b + f b

/-- Bounded product `∏_{y < b} f y`. -/
def natProd (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | b + 1 => natProd f b * f b

/-- Base-2 exponential tower of height `h` starting from `n`. -/
def tower : Nat → Nat → Nat
  | 0, n => n
  | h + 1, n => 2 ^ tower h n

/-- The Ackermann–Péter function. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)

/-- Inductive syntax of `k`-ary Kalmár elementary functions (the provably total functions of EFA). -/
inductive ElemExpr : Nat → Type
  | zero (k : Nat) : ElemExpr k
  | succ : ElemExpr 1
  | proj {k : Nat} (i : Fin k) : ElemExpr k
  | add : ElemExpr 2
  | sub : ElemExpr 2
  | mul : ElemExpr 2
  | comp {m k : Nat} (g : ElemExpr m) (fs : Fin m → ElemExpr k) : ElemExpr k
  | bsum {k : Nat} (bound : ElemExpr k) (body : ElemExpr (k + 1)) : ElemExpr k
  | bprod {k : Nat} (bound : ElemExpr k) (body : ElemExpr (k + 1)) : ElemExpr k

/-- Denotational semantics of Kalmár elementary expressions. -/
def evalElem : {k : Nat} → ElemExpr k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .succ, xs => xs ⟨0, Nat.zero_lt_succ 0⟩ + 1
  | _, .proj i, xs => xs i
  | _, .add, xs => xs ⟨0, by decide⟩ + xs ⟨1, by decide⟩
  | _, .sub, xs => xs ⟨0, by decide⟩ - xs ⟨1, by decide⟩
  | _, .mul, xs => xs ⟨0, by decide⟩ * xs ⟨1, by decide⟩
  | _, .comp g fs, xs => evalElem g (fun i => evalElem (fs i) xs)
  | _, .bsum bound body, xs => natSum (fun y => evalElem body (vecCons y xs)) (evalElem bound xs)
  | _, .bprod bound body, xs => natProd (fun y => evalElem body (vecCons y xs)) (evalElem bound xs)

/-- Inductive syntax of `k`-ary primitive recursive functions (the provably total functions of PRA). -/
inductive PrimRecExpr : Nat → Type
  | zero (k : Nat) : PrimRecExpr k
  | succ : PrimRecExpr 1
  | proj {k : Nat} (i : Fin k) : PrimRecExpr k
  | comp {m k : Nat} (g : PrimRecExpr m) (fs : Fin m → PrimRecExpr k) : PrimRecExpr k
  | prec {k : Nat} (base : PrimRecExpr k) (step : PrimRecExpr (k + 2)) : PrimRecExpr (k + 1)

/-- Primitive recursion iterator on the leading argument. -/
def precLoop (baseVal : Nat) (stepFn : Nat → Nat → Nat) : Nat → Nat
  | 0 => baseVal
  | y + 1 => stepFn y (precLoop baseVal stepFn y)

/-- Denotational semantics of primitive recursive expressions. -/
def evalPR : {k : Nat} → PrimRecExpr k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .succ, xs => xs ⟨0, Nat.zero_lt_succ 0⟩ + 1
  | _, .proj i, xs => xs i
  | _, .comp g fs, xs => evalPR g (fun i => evalPR (fs i) xs)
  | _, .prec base step, xs =>
    let tail : Fin _ → Nat := fun i => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    precLoop (evalPR base tail) (fun y r => evalPR step (vecCons y (vecCons r tail)))
      (xs ⟨0, Nat.zero_lt_succ _⟩)

theorem main :
    -- Part 1: Every Kalmár elementary function is bounded by a fixed-height exponential tower,
    -- and the diagonal tower function eventually strictly dominates every unary elementary function.
    ((∀ (k : Nat) (e : ElemExpr k),
        ∃ h : Nat, ∀ xs : Fin k → Nat, evalElem e xs < tower h (vecMax xs + 2)) ∧
      (∀ e : ElemExpr 1,
        ∃ N : Nat, ∀ n : Nat, N ≤ n → evalElem e (fun _ => n) < tower n (n + 2))) ∧
    -- Part 2: `tower` is primitive recursive, every primitive recursive function is bounded by
    -- a fixed Ackermann row, and `n ↦ ack n n` eventually dominates every unary primitive recursive function.
    ((∃ e : PrimRecExpr 2, ∀ k n : Nat, evalPR e (pairVec k n) = tower k n) ∧
      (∀ (k : Nat) (e : PrimRecExpr k),
        ∃ m : Nat, ∀ xs : Fin k → Nat, evalPR e xs < ack m (vecSum xs)) ∧
      (∀ e : PrimRecExpr 1,
        ∃ N : Nat, ∀ n : Nat, N ≤ n → evalPR e (fun _ => n) < ack n n)) ∧
    -- Part 3: First-principles Π⁰₁ machine non-halting independence for any sound proof system
    -- whose proof checker is representable in the universal step-indexed machine evaluator.
    (∀ (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool),
      (∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false) →
      (∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true) →
      (∃ e : Nat, ∀ x t : Nat, U e x t = Prv t x) →
      ∃ e : Nat,
        (∀ t : Nat, U e e t = false) ∧
        (∀ p : Nat, Prv p e = false) ∧
        (∀ p : Nat, Ref p e = false)) ∧
    -- Part 4: Concrete non-degenerate instantiation witnessing soundness, nontrivial provability
    -- and refutability, representability, and an explicit true independent Π⁰₁ machine.
    (∃ (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool) (e : Nat),
      (∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false) ∧
      (∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true) ∧
      (∃ p c : Nat, Prv p c = true) ∧
      (∀ n : Nat, ∃ p c : Nat, n ≤ c ∧ Ref p c = true) ∧
      (∀ x t : Nat, U e x t = Prv t x) ∧
      (∀ t : Nat, U e e t = false) ∧
      (∀ p : Nat, Prv p e = false) ∧
      (∀ p : Nat, Ref p e = false)) := by
  sorry

end OMA.S_mo_491809
