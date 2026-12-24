import Mathlib

/-!
# Directed reachability in simultaneous polynomial time and polylogarithmic space

Source: https://doi.org/10.1137/S0097539793283151
Specification: TCS500, TCS-6817, https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @TheBeems

We specialize the multitape model used in the AM versus NP statement to a
deterministic decider with endmarkers and no output tape. The representation
of instances follows TCS500, Atlas500/GroupA/Finite.lean at
b8c7c680650176a0e5b4a613c7f16a5b1df24065.
-/

namespace OMA.S_e_reach_sc

abbrev Bits := List Bool

def vertexField {n : ℕ} (v : Fin n) : Bits :=
  (List.range (n.log2 + 1)).reverse.map (fun i => (v.val + 1).testBit i)

def encodeGraph {n : ℕ} (g : Fin n → Fin n → Bool) (s t : Fin n) : Bits :=
  List.replicate n true ++ [false] ++ (List.ofFn (fun i => List.ofFn (g i))).flatten ++
    vertexField s ++ vertexField t

/-- Only valid encodings can be accepted. A path may have zero edges. -/
def yesInstance (x : Bits) : Prop :=
  ∃ (n : ℕ) (g : Fin n → Fin n → Bool) (s t : Fin n),
    x = encodeGraph g s t ∧ Relation.ReflTransGen (fun i j => g i j = true) s t

inductive Direction where
  | back | stay | forward

def moved (i : ℤ) : Direction → ℤ
  | .back => i - 1
  | .stay => i
  | .forward => i + 1

inductive InputSymbol where
  | beforeInput | afterInput | digit (b : Bool)

def readInput (x : Bits) (i : ℤ) : InputSymbol :=
  if i ≤ 0 then .beforeInput
  else match x[i.toNat - 1]? with
    | none => .afterInput
    | some b => .digit b

inductive Action (s a k : ℕ) where
  | finish (yes : Bool)
  | proceed (nextState : Fin (s + 1)) (inputMove : Direction)
      (symbols : Fin k → Fin (a + 1)) (moves : Fin k → Direction)

/-- Finite control, work alphabet with blank zero, and a fixed number of tapes. -/
structure Machine where
  s : ℕ
  a : ℕ
  k : ℕ
  table : Fin (s + 1) → InputSymbol → (Fin k → Fin (a + 1)) → Action s a k

structure Position (M : Machine) where
  state : Fin (M.s + 1)
  inputPos : ℤ
  heads : Fin M.k → ℤ
  cells : Fin M.k → ℤ → Fin (M.a + 1)
  low : Fin M.k → ℤ
  high : Fin M.k → ℤ

/-- Unit moves visit every cell between the two extrema on each work tape.
The extrema are accounting data inaccessible to the transition table. -/
def workBits (M : Machine) (z : Position M) : ℕ :=
  (M.a.log2 + 1) * (List.ofFn (fun j => (z.high j - z.low j + 1).toNat)).sum

def runFor (M : Machine) (x : Bits) : ℕ → Position M → Option (Bool × ℕ)
  | 0, _ => none
  | fuel + 1, z =>
    match M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
    | .finish answer => some (answer, workBits M z)
    | .proceed q dir write shift =>
      let nextHead := fun j => moved (z.heads j) (shift j)
      let inputHead := max 0 (min ((x.length + 1 : ℕ) : ℤ) (moved z.inputPos dir))
      runFor M x fuel
        ⟨q, inputHead, nextHead,
          fun j i => if i = z.heads j then write j else z.cells j i,
          fun j => min (z.low j) (nextHead j), fun j => max (z.high j) (nextHead j)⟩

def run (M : Machine) (x : Bits) (fuel : ℕ) : Option (Bool × ℕ) :=
  runFor M x fuel ⟨0, 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

/-- One machine and fixed positive constants for all input strings.
For bit length N, floor(log₂(N+1)) + 1 equals ceil(log₂(N+2)). -/
theorem main :
    ∃ (M : Machine) (a k c : ℕ), ∀ x : Bits, ∃ (b : Bool) (space : ℕ),
      run M x ((c + 1) * (x.length + 2) ^ (a + 1)) = some (b, space) ∧
      space ≤ (c + 1) * ((x.length + 1).log2 + 1) ^ (k + 1) ∧
      (b = true ↔ yesInstance x) := by
  sorry

end OMA.S_e_reach_sc
