import Mathlib

/-!
# Deterministic linear-time static dictionaries

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv (TCS-6586, problem 94)
Credit: @TheBeems

The deterministic word RAM below follows the conventions of TCS500 at
b8c7c680650176a0e5b4a613c7f16a5b1df24065, Atlas500/GroupA/RAM.lean and
Atlas500/GroupD/StaticData.lean (TCS500.Full.D.staticDictionary).
Register numbers, literals and branch destinations occur in finite code.
Addresses concatenate a fixed list of registers, most significant first.
Single-register addresses are the special case of singleton lists.
The two halves of a product are available separately, as in the reference.
Computing both takes two instructions, absorbed by the existential constant.
-/

namespace OMA.S_b2_tcs_6586

inductive Arithmetic where
  | plus | minus | low | high | quotient | remainder
  | andBits | orBits | xorBits | leftShift | rightShift

def calculate {w : ℕ} (op : Arithmetic) (x y : BitVec w) : Option (BitVec w) :=
  match op with
  | .plus => some (x + y)
  | .minus => some (x - y)
  | .low => some (x * y)
  | .high => some (BitVec.ofNat w ((x.toNat * y.toNat) / (2 ^ w)))
  | .quotient => if y = 0 then none else some (x.udiv y)
  | .remainder => if y = 0 then none else some (x.umod y)
  | .andBits => some (x &&& y)
  | .orBits => some (x ||| y)
  | .xorBits => some (x ^^^ y)
  | .leftShift => some (if y.toNat < w then x.shiftLeft y.toNat else 0)
  | .rightShift => some (if y.toNat < w then x.ushiftRight y.toNat else 0)

inductive Instruction where
  | constantWord (dst value : ℕ)
  | moveWord (dst src : ℕ)
  | complement (dst src : ℕ)
  | compute (op : Arithmetic) (dst a b : ℕ)
  | readCell (dst : ℕ) (indices : List ℕ)
  | writeCell (indices : List ℕ) (src : ℕ)
  | gotoLabel (target : ℕ)
  | jumpEqual (a b target : ℕ)
  | jumpLess (a b target : ℕ)
  | outputWord (src : ℕ)
  | stop

structure Machine (w : ℕ) where
  pc : ℕ
  registers : ℕ → BitVec w
  cells : ℕ → BitVec w
  output : List ℕ

def startState (w : ℕ) (args : List ℕ) (mem : ℕ → BitVec w) : Machine w :=
  ⟨0, fun i => BitVec.ofNat w (args.getD i 0), mem, []⟩

/-- Each instruction, including stop, costs one step. Invalid accesses,
division by zero, missing instructions and exhausted budgets fail. -/
def execute {w : ℕ} (code : List Instruction) (capacity : ℕ) :
    ℕ → Machine w → Option (Machine w)
  | 0, _ => none
  | fuel + 1, s =>
    let reg := s.registers
    let advance := { s with pc := s.pc + 1 }
    let put (i : ℕ) (v : BitVec w) :=
      { advance with registers := Function.update reg i v }
    let address (digits : List ℕ) :=
      digits.foldl (fun (acc : ℕ) i => acc * 2 ^ w + (reg i).toNat) 0
    let jumpTo (t : ℕ) := { s with pc := t }
    match code[s.pc]? with
    | none => none
    | some .stop => some s
    | some instr =>
      let result : Option (Machine w) :=
        match instr with
        | .constantWord i k => some (put i (BitVec.ofNat w k))
        | .moveWord i j => some (put i (reg j))
        | .complement i j => some (put i (~~~(reg j)))
        | .compute op i a b => (calculate op (reg a) (reg b)).map (put i)
        | .readCell i js =>
          if address js < capacity then some (put i (s.cells (address js))) else none
        | .writeCell js i =>
          if address js < capacity then
            some { advance with cells := Function.update s.cells (address js) (reg i) }
          else none
        | .gotoLabel t => some (jumpTo t)
        | .jumpEqual i j t => some (if reg i = reg j then jumpTo t else advance)
        | .jumpLess i j t =>
          some (if (reg i).toNat < (reg j).toNat then jumpTo t else advance)
        | .outputWord i => some { advance with output := (reg i).toNat :: s.output }
        | .stop => none
      match result with
      | none => none
      | some u => execute code capacity fuel u

/-- The input occupies the first 2n cells. Only the resulting memory persists.
Every query has fresh registers and output, and any writes are local to that
query. The output list is accumulated in reverse order. -/
def serves (build ask : List Instruction) (C n w : ℕ)
    (rows : List (Fin (2 ^ w) × Fin (2 ^ w))) : Prop :=
  let raw := rows.flatMap (fun r => [r.1.val, r.2.val])
  let initial := startState w [n, w] (fun i => BitVec.ofNat w (raw.getD i 0))
  2 * n ≤ C * n ∧
  ∃ built, execute build (C * n) (C * n) initial = some built ∧
    ∀ key : Fin (2 ^ w),
      let expected : List ℕ :=
        match rows.find? (fun r => r.1 == key) with
        | none => [0, 0]
        | some r => [1, r.2.val]
      ∃ answer, execute ask (C * n) C (startState w [n, w, key.val] built.cells) =
        some answer ∧ answer.output.reverse = expected

/-- For n positive, floor(log₂ n) + 1 equals ceil(log₂ (n + 1)).
Both programs and the common resource constant depend only on d. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (build ask : List Instruction) (C : ℕ), 1 ≤ C ∧
        ∀ n : ℕ, 2 ≤ n → ∀ w : ℕ, n.log2 + 1 ≤ w → w ≤ d * (n.log2 + 1) →
          ∀ rows : List (Fin (2 ^ w) × Fin (2 ^ w)), rows.length = n →
            (rows.map Prod.fst).Nodup → serves build ask C n w rows := by
  sorry

end OMA.S_b2_tcs_6586
