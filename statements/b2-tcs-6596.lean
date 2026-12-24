import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Orthogonal Vectors Hypothesis

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @592pmp4wyd-dot

The machine model below is the one spelled out in the source statement: a
uniform randomized classical word-RAM program. A program is a finite list of
instructions over finitely many word registers and random-access memory
addressed by single words. Words have `w = lambda * ceil(log2 (n + d + 2))`
bits for a fixed `lambda >= 2`; arithmetic is modulo `2^w`, shifts discard
overflow, and a fresh uniform random `w`-bit word costs one step. The input
headers `n, d` and the two lists of binary vectors, packed least significant
bit first into `ceil (d / w)` words each, start in memory; all other memory
and the registers start at zero. There is no advice or oracle: the program is
a finite list, fixed before `n` grows, though it and `lambda` may depend on
the fixed constants `c` and `eps`. Quotient and remainder by zero, which the
source excludes, are given the harmless value zero here; a program can test
the divisor first, so this adds no power. Halting is by a halt instruction
carrying the decision bit, which a program reaches by branching on its
computed answer. Correctness probability is the exact probability over the
finite tree of uniform random words, computed by recursion on a step budget;
the time bound is worst-case over inputs and random choices.
-/

namespace OMA.S_b2_tcs_6596

/-- Binary word operations, each one step. -/
inductive BinOp where
  | add | sub | mul | div | mod | and | or | xor | shl | shr

/-- Evaluate a binary operation on `w`-bit words. -/
def BinOp.eval (w : ℕ) : BinOp → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % 2 ^ w
  | .sub, x, y => (x + 2 ^ w - y % 2 ^ w) % 2 ^ w
  | .mul, x, y => (x * y) % 2 ^ w
  | .div, x, y => if y = 0 then 0 else (x / y) % 2 ^ w
  | .mod, x, y => if y = 0 then 0 else (x % y) % 2 ^ w
  | .and, x, y => Nat.land x y % 2 ^ w
  | .or, x, y => Nat.lor x y % 2 ^ w
  | .xor, x, y => Nat.xor x y % 2 ^ w
  | .shl, x, y => (x * 2 ^ y) % 2 ^ w
  | .shr, x, y => (x / 2 ^ y) % 2 ^ w

/-- One word-RAM instruction over `R` registers. -/
inductive Instr (R : ℕ) where
  | const (r : Fin R) (k : ℕ)
  | copy (dst src : Fin R)
  | load (dst addr : Fin R)
  | store (addr src : Fin R)
  | binop (op : BinOp) (dst a b : Fin R)
  | not (dst src : Fin R)
  | rand (r : Fin R)
  | jump (target : ℕ)
  | branchLt (a b : Fin R) (target : ℕ)
  | branchEq (a b : Fin R) (target : ℕ)
  | halt (answer : Bool)

/-- A uniform randomized word-RAM program: finite, fixed before `n` grows. -/
structure Alg where
  regs : ℕ
  prog : List (Instr regs)
  lambda : ℕ
  lambda_ge : 2 ≤ lambda

/-- Machine configuration: program counter, registers, memory. -/
structure Config (R : ℕ) where
  pc : ℕ
  regs : Fin R → ℕ
  mem : ℕ → ℕ

/-- Execute one non-random, non-halting instruction (identity otherwise). -/
def exec {R : ℕ} (w : ℕ) (cfg : Config R) : Instr R → Config R
  | .const r k => ⟨cfg.pc + 1, Function.update cfg.regs r (k % 2 ^ w), cfg.mem⟩
  | .copy dst src => ⟨cfg.pc + 1, Function.update cfg.regs dst (cfg.regs src), cfg.mem⟩
  | .load dst addr =>
      ⟨cfg.pc + 1,
        Function.update cfg.regs dst (cfg.mem (cfg.regs addr % 2 ^ w) % 2 ^ w), cfg.mem⟩
  | .store addr src =>
      ⟨cfg.pc + 1, cfg.regs,
        Function.update cfg.mem (cfg.regs addr % 2 ^ w) (cfg.regs src % 2 ^ w)⟩
  | .binop op dst a b =>
      ⟨cfg.pc + 1, Function.update cfg.regs dst (op.eval w (cfg.regs a) (cfg.regs b)), cfg.mem⟩
  | .not dst src =>
      ⟨cfg.pc + 1, Function.update cfg.regs dst ((2 ^ w - 1) - cfg.regs src % 2 ^ w), cfg.mem⟩
  | .jump target => ⟨target, cfg.regs, cfg.mem⟩
  | .branchLt a b target =>
      ⟨if cfg.regs a < cfg.regs b then target else cfg.pc + 1, cfg.regs, cfg.mem⟩
  | .branchEq a b target =>
      ⟨if cfg.regs a = cfg.regs b then target else cfg.pc + 1, cfg.regs, cfg.mem⟩
  | .rand _ => cfg
  | .halt _ => cfg

/-- The configuration after drawing random word `v` into register `r`. -/
def afterRand {R : ℕ} (cfg : Config R) (r : Fin R) (v : ℕ) : Config R :=
  ⟨cfg.pc + 1, Function.update cfg.regs r v, cfg.mem⟩

/-- Whether every random execution halts within the step budget. -/
def haltsWithin {R : ℕ} (w : ℕ) (prog : List (Instr R)) : ℕ → Config R → Bool
  | 0, cfg =>
      match prog[cfg.pc]? with
      | some (.halt _) => true
      | _ => false
  | fuel + 1, cfg =>
      match prog[cfg.pc]? with
      | some (.halt _) => true
      | some (.rand r) =>
          (List.range (2 ^ w)).all fun v => haltsWithin w prog fuel (afterRand cfg r v)
      | some instr => haltsWithin w prog fuel (exec w cfg instr)
      | none => false

/-- Exact probability that a random execution halts with `answer`
within the step budget, over independent uniform random words. -/
noncomputable def probCorrect {R : ℕ} (w : ℕ) (prog : List (Instr R)) (answer : Bool) :
    ℕ → Config R → ℝ
  | 0, cfg =>
      match prog[cfg.pc]? with
      | some (.halt b) => if b = answer then 1 else 0
      | _ => 0
  | fuel + 1, cfg =>
      match prog[cfg.pc]? with
      | some (.halt b) => if b = answer then 1 else 0
      | some (.rand r) =>
          (∑ v ∈ Finset.range (2 ^ w), probCorrect w prog answer fuel (afterRand cfg r v))
            / 2 ^ w
      | some instr => probCorrect w prog answer fuel (exec w cfg instr)
      | none => 0

/-- Ceiling of the binary logarithm. -/
def clog2 (m : ℕ) : ℕ := if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

/-- Dimension `d = ceil (c * log2 n)`. -/
noncomputable def dim (c n : ℕ) : ℕ := Nat.ceil (c * Real.logb 2 n)

/-- Word size `w = lambda * ceil (log2 (n + d + 2))`. -/
def wordSize (lambda n d : ℕ) : ℕ := lambda * clog2 (n + d + 2)

/-- Pack one binary vector into `ceil (d / w)` words, least significant
coordinate first, unused final bits zero. -/
def pack {d : ℕ} (w : ℕ) (v : Fin d → Bool) : List ℕ :=
  (List.range ((d + w - 1) / w)).map fun i =>
    ∑ j ∈ Finset.range w,
      if h : i * w + j < d then (if v ⟨i * w + j, h⟩ then 2 ^ j else 0) else 0

/-- The decision predicate: some vector from the first list is orthogonal
(disjoint supports, ordinary integer inner product zero) to some vector
from the second list. -/
def answer {n d : ℕ} (A B : Fin n → Fin d → Bool) : Bool :=
  decide (∃ r s : Fin n, ∀ j : Fin d, A r j = false ∨ B s j = false)

/-- Initial configuration: headers `n, d`, then the packed lists, in memory
from address zero; registers zero; program counter zero. -/
def initConfig (alg : Alg) (_c n : ℕ) {d : ℕ} (A B : Fin n → Fin d → Bool) :
    Config alg.regs :=
  let w := wordSize alg.lambda n d
  let words := [n, d] ++ (List.finRange n).flatMap (fun r => pack w (A r))
    ++ (List.finRange n).flatMap (fun s => pack w (B s))
  { pc := 0, regs := fun _ => 0, mem := fun addr => words.getD addr 0 }

/-- The program solves bichromatic Orthogonal Vectors at dimension constant
`c` in worst-case time `O (n ^ (2 - eps))`: it halts on every input and
every random execution, answers correctly with probability at least `2 / 3`
on every input of every size `n >= 2`, and for some real `K > 0` and
`n0 >= 2` every execution on inputs of size `n >= n0` takes at most
`K * n ^ (2 - eps)` steps. -/
def Solves (alg : Alg) (c : ℕ) (eps : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ A B : Fin n → Fin (dim c n) → Bool,
    ∃ T : ℕ,
      haltsWithin (wordSize alg.lambda n (dim c n)) alg.prog T
          (initConfig alg c n A B) = true ∧
        2 / 3 ≤ probCorrect (wordSize alg.lambda n (dim c n)) alg.prog
          (answer A B) T (initConfig alg c n A B)) ∧
  ∃ K : ℝ, 0 < K ∧ ∃ n0 : ℕ, 2 ≤ n0 ∧
    ∀ n : ℕ, n0 ≤ n → ∀ A B : Fin n → Fin (dim c n) → Bool,
      ∃ T : ℕ, (T : ℝ) ≤ K * (n : ℝ) ^ (2 - eps) ∧
        haltsWithin (wordSize alg.lambda n (dim c n)) alg.prog T
          (initConfig alg c n A B) = true

theorem main :
    ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ c : ℕ, 0 < c ∧ ∀ alg : Alg, ¬ Solves alg c eps := by
  sorry

end OMA.S_b2_tcs_6596
