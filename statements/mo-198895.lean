import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Select distinct three-dimensional vectors subject to three lower bounds

Source: https://mathoverflow.net/questions/198895 (Jean Lille).
Credit: @MortisQAQ

The input consists of indexed vectors, so equal vectors at different indices can be
selected separately. The author asks for an algorithm for general selection size
and specifies a subquintic time requirement for size five. We interpret running
time in a random-access machine with unit-cost real addition, subtraction and
comparison. Integer addresses and counters support addition and truncated
subtraction. One step executes one instruction of a fixed finite program.
-/

namespace OMA.S_mo_198895

open Filter
open scoped Asymptotics BigOperators

abbrev Vector := Fin 3 → ℝ

/-- Only the first `k` indices of the input are available. -/
def Valid (k n : ℕ) (v : ℕ → Vector) (target : Vector) (f : Fin n → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, f i < k) ∧
    ∀ c, target c ≤ ∑ i, v (f i) c

/-- Natural and real registers have separate address spaces. The operands of
    indirect loads and stores are natural registers containing addresses. -/
inductive Instruction where
  | natConst (dst value : ℕ)
  | natAdd (dst x y : ℕ)
  | natSub (dst x y : ℕ)
  | natLoad (dst addr : ℕ)
  | natStore (addr src : ℕ)
  | realAdd (dst x y : ℕ)
  | realSub (dst x y : ℕ)
  | realLoad (dst addr : ℕ)
  | realStore (addr src : ℕ)
  | readPoint (dst index : ℕ) (axis : Fin 3)
  | readTarget (dst : ℕ) (axis : Fin 3)
  | output (slot src : ℕ)
  | jump (line : ℕ)
  | ifNatLE (x y yes no : ℕ)
  | ifRealLE (x y yes no : ℕ)
  | accept | reject

structure State where
  pc : ℕ
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ
  result : ℕ → ℕ

/-- At entry, natural registers zero and one contain the input length and the
    requested number of indices. All other registers start at zero. -/
def start (k n : ℕ) : State :=
  ⟨0, fun i => if i = 0 then k else if i = 1 then n else 0, fun _ => 0, fun _ => 0⟩

def State.putNat (s : State) (dst value : ℕ) : State :=
  { s with pc := s.pc + 1, natReg := Function.update s.natReg dst value }

def State.putReal (s : State) (dst : ℕ) (value : ℝ) : State :=
  { s with pc := s.pc + 1, realReg := Function.update s.realReg dst value }

/-- Out-of-range input reads return zero. Halting and an invalid program
    counter are absorbing. Only explicit accept and reject count as answers. -/
noncomputable def step (prog : List Instruction) (k : ℕ) (v : ℕ → Vector)
    (target : Vector) (s : State) : State :=
  match prog[s.pc]? with
  | some (.natConst d a) => s.putNat d a
  | some (.natAdd d a b) => s.putNat d (s.natReg a + s.natReg b)
  | some (.natSub d a b) => s.putNat d (s.natReg a - s.natReg b)
  | some (.natLoad d a) => s.putNat d (s.natReg (s.natReg a))
  | some (.natStore a b) => s.putNat (s.natReg a) (s.natReg b)
  | some (.realAdd d a b) => s.putReal d (s.realReg a + s.realReg b)
  | some (.realSub d a b) => s.putReal d (s.realReg a - s.realReg b)
  | some (.realLoad d a) => s.putReal d (s.realReg (s.natReg a))
  | some (.realStore a b) => s.putReal (s.natReg a) (s.realReg b)
  | some (.readPoint d i c) => s.putReal d (if s.natReg i < k then v (s.natReg i) c else 0)
  | some (.readTarget d c) => s.putReal d (target c)
  | some (.output a b) =>
    { s with pc := s.pc + 1, result := Function.update s.result (s.natReg a) (s.natReg b) }
  | some (.jump j) => { s with pc := j }
  | some (.ifNatLE a b j l) => { s with pc := if s.natReg a ≤ s.natReg b then j else l }
  | some (.ifRealLE a b j l) => { s with pc := if s.realReg a ≤ s.realReg b then j else l }
  | _ => s

def CorrectAnswer (prog : List Instruction) (k n : ℕ) (v : ℕ → Vector)
    (target : Vector) (s : State) : Prop :=
  match prog[s.pc]? with
  | some .accept => Valid k n v target (fun i => s.result i.val)
  | some .reject => ¬ ∃ f, Valid k n v target f
  | _ => False

/-- A uniform search algorithm with a worst-case running time strictly
    below order `k^5` when selecting five vectors. -/
theorem main :
    ∃ (prog : List Instruction) (g : ℕ → ℕ),
      (fun k : ℕ => (g k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ 5) ∧
      ∀ (k n : ℕ) (v : ℕ → Vector) (target : Vector), ∃ t : ℕ,
        (n = 5 → t ≤ g k) ∧
        CorrectAnswer prog k n v target ((step prog k v target)^[t] (start k n)) := by
  sorry

end OMA.S_mo_198895
