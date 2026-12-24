import Mathlib.Algebra.Polynomial.Roots

/-!
# Shub–Smale τ-conjecture

Source: https://zenodo.org/records/22035884
Credit: @592pmp4wyd-dot

Is there a constant `C` such that every nonzero integer polynomial `f` in one
variable has at most `(1 + τ(f)) ^ C` distinct integer roots, where `τ(f)` is
the size of the smallest straight-line program from `1` and `x` using `+`, `-`,
`×`?

A straight-line program here is a list of instructions. The values available
before any instruction runs are `1` and `X` (indices `0` and `1`); each
instruction applies one of `+`, `-`, `×` to two values computed earlier and
appends the result. The size of a program is its number of instructions, so
`1` and `X` themselves have `τ = 0`. A program computes `f` when `f` is among
its values (the initial two included). Every integer polynomial is computed by
some such program (build each coefficient from `1` by additions/subtractions,
then use Horner's rule), so `τ f`, defined below as the least length of a
valid program computing `f`, is the size of the smallest such program.
Distinct integer roots of `f` are counted by `f.roots.toFinset.card`.
-/

namespace OMA.S_tau_conjecture

open Polynomial

/-- The operations allowed in a straight-line program: `+`, `-`, `×`. -/
inductive Op where
  | add
  | sub
  | mul
deriving DecidableEq

/-- One instruction of a straight-line program: apply `op` to the values at
indices `i` and `j` among those computed so far. -/
structure Instr where
  op : Op
  i : ℕ
  j : ℕ
deriving DecidableEq

/-- Evaluate one instruction against the list of values computed so far.
Indices outside the list read as `0`; validity (below) rules that out. -/
noncomputable def Instr.eval (vals : List ℤ[X]) (ins : Instr) : ℤ[X] :=
  match ins.op with
  | .add => vals.getD ins.i 0 + vals.getD ins.j 0
  | .sub => vals.getD ins.i 0 - vals.getD ins.j 0
  | .mul => vals.getD ins.i 0 * vals.getD ins.j 0

/-- The list of values a program computes, starting from `[1, X]` and
appending each instruction's result in order. -/
noncomputable def run (prog : List Instr) : List ℤ[X] :=
  prog.foldl (fun vals ins => vals ++ [ins.eval vals]) [1, X]

/-- A program is valid when every instruction refers only to values already
computed: before instruction `k` there are `k + 2` values (the initial `1`
and `X`, plus one per earlier instruction). -/
def Valid (prog : List Instr) : Prop :=
  ∀ k (h : k < prog.length), prog[k].i < k + 2 ∧ prog[k].j < k + 2

/-- A program computes `f` when it is valid and `f` is among its values. -/
def Computes (prog : List Instr) (f : ℤ[X]) : Prop :=
  Valid prog ∧ f ∈ run prog

/-- `τ f`: the size (number of instructions) of the smallest straight-line
program from `1` and `X` using `+`, `-`, `×` that computes `f`. -/
noncomputable def tau (f : ℤ[X]) : ℕ :=
  sInf {n | ∃ prog : List Instr, prog.length = n ∧ Computes prog f}

/-- The Shub–Smale τ-conjecture: some constant `C` bounds the number of
distinct integer roots of every nonzero integer polynomial `f` by
`(1 + τ f) ^ C`. -/
theorem main :
    ∃ C : ℕ, ∀ f : ℤ[X], f ≠ 0 →
      f.roots.toFinset.card ≤ (1 + tau f) ^ C := by
  sorry

end OMA.S_tau_conjecture
