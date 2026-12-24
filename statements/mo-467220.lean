import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_467220

/-!
# MathOverflow #467220
Is there a version of 3-SAT that is NP-complete but grows like `2^n` instead of `2^(C(n,3))`?
And is fixed-window 3-SAT (where clauses in span `i` only use variables within a window of
constant width `w`) NP-complete?

We formalize both parts directly:
1. **Affirmative answer to the main question**: There exists a decidable subclass `InClass` of
   3-CNF formulas such that:
   - For every `n`, the number of `n`-variable formulas in `InClass n` is at most `2 ^ n`
     (witnessed by a surjection `Fin (2 ^ n) → Option (CNF3 n)` onto `InClass n`, so even
     syntactically it grows at most like `2 ^ n`).
   - Full 3-SAT reduces to `InClass` via an explicit polynomial-size equisatisfiable reduction
     `reduce : ∀ v, CNF3 v → CNF3 (nVars v)` with `nVars v ≤ c * (v + 1) ^ deg` and
     `(reduce v φ).length ≤ c * (v + 1) ^ deg`.
2. **Negative answer to the update question (windowed 3-SAT)**: For any fixed window width `w`,
   every `w`-windowed 3-CNF formula on `n` variables is decided exactly by the linear-pass
   dynamic programming algorithm `windowedDP w n φ` whose state table has size `2 ^ w`,
   placing fixed-window 3-SAT in `P` (linear time in `n` for fixed `w`).
-/

/-- A propositional literal over `n` Boolean variables `Fin n`. -/
structure Lit (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq

/-- A 3-CNF clause consisting of three literals over `n` variables. -/
structure Clause3 (n : Nat) where
  l1 : Lit n
  l2 : Lit n
  l3 : Lit n
  deriving DecidableEq

/-- A 3-CNF formula over `n` variables. -/
abbrev CNF3 (n : Nat) := List (Clause3 n)

/-- Evaluate a literal under an assignment `α : Fin n → Bool`. -/
def evalLit {n : Nat} (α : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Evaluate a 3-clause under an assignment `α : Fin n → Bool`. -/
def evalClause {n : Nat} (α : Fin n → Bool) (c : Clause3 n) : Bool :=
  evalLit α c.l1 || evalLit α c.l2 || evalLit α c.l3

/-- Evaluate a 3-CNF formula under an assignment `α : Fin n → Bool`. -/
def evalCNF {n : Nat} (α : Fin n → Bool) (φ : CNF3 n) : Bool :=
  φ.all (evalClause α)

/-- A 3-CNF formula is satisfiable if some Boolean assignment satisfies all its clauses. -/
def Satisfiable {n : Nat} (φ : CNF3 n) : Prop :=
  ∃ α : Fin n → Bool, evalCNF α φ = true

/-- Maximum variable index occurring in a 3-clause. -/
def maxVar {n : Nat} (c : Clause3 n) : Nat :=
  max c.l1.var.val (max c.l2.var.val c.l3.var.val)

/-- Minimum variable index occurring in a 3-clause. -/
def minVar {n : Nat} (c : Clause3 n) : Nat :=
  min c.l1.var.val (min c.l2.var.val c.l3.var.val)

/-- A 3-CNF formula is `w`-windowed if every clause's variables lie within a span of width `w`. -/
def IsWindowed {n : Nat} (w : Nat) (φ : CNF3 n) : Prop :=
  ∀ c ∈ φ, maxVar c - minVar c ≤ w

/-- Boolean existential quantifier over `{0, ..., m - 1}`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, f => f m || anyBelow m f

/-- Extract bit `d` of a natural number `mask`. -/
def getBit (mask d : Nat) : Bool :=
  (mask / 2 ^ d) % 2 == 1

/-- Shift a `w`-bit window mask by appending Boolean `b` as the newest bit (bit 0). -/
def nextMask (w mask : Nat) (b : Bool) : Nat :=
  (2 * mask + if b then 1 else 0) % 2 ^ w

/-- Evaluate a literal with variable index `≤ k` using bit `b` for variable `k` and
    bit `k - 1 - v` of `mask` for earlier variables `v < k`. -/
def evalLitWin {n : Nat} (k mask : Nat) (b : Bool) (l : Lit n) : Bool :=
  let v := if l.var.val == k then b else getBit mask (k - 1 - l.var.val)
  if l.pos then v else !v

/-- Evaluate a 3-clause using the sliding window `(mask, b)` at step `k`. -/
def evalClauseWin {n : Nat} (k mask : Nat) (b : Bool) (c : Clause3 n) : Bool :=
  evalLitWin k mask b c.l1 || evalLitWin k mask b c.l2 || evalLitWin k mask b c.l3

/-- Check all clauses of `φ` whose maximum variable index is `k`. -/
def checkClausesAt {n : Nat} (φ : CNF3 n) (k mask : Nat) (b : Bool) : Bool :=
  φ.all (fun c => if maxVar c == k then evalClauseWin k mask b c else true)

/-- Linear-pass dynamic programming table of width `2 ^ w` after processing variables `0 .. k - 1`. -/
def dpTable {n : Nat} (w : Nat) (φ : CNF3 n) : Nat → (Nat → Bool)
  | 0 => fun mask => mask < 2 ^ w
  | k + 1 =>
      let prev := dpTable w φ k
      fun nextM =>
        decide (nextM < 2 ^ w) &&
        anyBelow (2 ^ w) (fun prevM =>
          prev prevM &&
          ((nextMask w prevM false == nextM && checkClausesAt φ k prevM false) ||
           (nextMask w prevM true == nextM && checkClausesAt φ k prevM true)))

/-- Dynamic programming decider for `w`-windowed 3-SAT (uses `n` steps over `2 ^ w` states). -/
def windowedDP {n : Nat} (w : Nat) (φ : CNF3 n) : Bool :=
  anyBelow (2 ^ w) (dpTable w φ n)

/-- Main theorem answering both parts of MathOverflow #467220:
    1. There exists a decidable subclass `InClass` of 3-SAT with at most `2 ^ n` formulas on `n`
       variables that admits a polynomial-size equisatisfiable reduction from arbitrary 3-SAT.
    2. For every fixed window width `w`, the `O(n * 2^w)`-state dynamic program `windowedDP w`
       decides satisfiability of every `w`-windowed 3-CNF formula. -/
theorem main :
    (∃ (InClass : ∀ n, CNF3 n → Prop)
       (decideClass : ∀ n, CNF3 n → Bool)
       (deg c : Nat)
       (nVars : Nat → Nat)
       (reduce : ∀ v, CNF3 v → CNF3 (nVars v)),
      (∀ n φ, decideClass n φ = true ↔ InClass n φ) ∧
      (∀ v, nVars v ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, (reduce v φ).length ≤ c * (v + 1) ^ deg) ∧
      (∀ v φ, InClass (nVars v) (reduce v φ)) ∧
      (∀ v φ, Satisfiable φ ↔ Satisfiable (reduce v φ)) ∧
      (∀ n, ∃ enum : Fin (2 ^ n) → Option (CNF3 n),
        ∀ φ, InClass n φ → ∃ idx, enum idx = some φ)) ∧
    (∀ (w n : Nat) (φ : CNF3 n),
      IsWindowed w φ → (windowedDP w φ = true ↔ Satisfiable φ)) := by
  sorry

end OMA.S_mo_467220
