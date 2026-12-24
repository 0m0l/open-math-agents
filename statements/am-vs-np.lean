import Mathlib

/-!
# AM versus NP

Source: https://doi.org/10.1007/s00037-025-00279-2
Specification: TCS500, TCS-6699, https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @TheBeems

We use the two-message public-coin characterization in problem 120.
The machine conventions follow Atlas500/GroupA/Computation.lean and
Atlas500/GroupC/Machines.lean at b8c7c680650176a0e5b4a613c7f16a5b1df24065.
Only deterministic transitions are needed. The input is read-only, work
tapes are two-way infinite and initially blank, and emitted bits go to
a write-only output. Every machine has one fixed finite transition table.
-/

namespace OMA.S_am_vs_np

abbrev BitString := List Bool

inductive Direction where
  | back | stay | forward

def moved (i : ℤ) : Direction → ℤ
  | .back => i - 1
  | .stay => i
  | .forward => i + 1

inductive InputSymbol where
  | beforeInput | afterInput | digit (b : Bool)

def readInput (x : BitString) (i : ℤ) : InputSymbol :=
  if i ≤ 0 then .beforeInput
  else match x[i.toNat - 1]? with
    | none => .afterInput
    | some b => .digit b

inductive Action (s a k : ℕ) where
  | finish (yes : Bool)
  | proceed (nextState : Fin (s + 1)) (inputMove : Direction)
      (symbols : Fin k → Fin (a + 1)) (moves : Fin k → Direction)
      (outputBit : Option Bool)

structure Verifier where
  s : ℕ
  a : ℕ
  k : ℕ
  table : Fin (s + 1) → InputSymbol → (Fin k → Fin (a + 1)) → Action s a k

structure Position (M : Verifier) where
  state : Fin (M.s + 1)
  inputPos : ℤ
  heads : Fin M.k → ℤ
  cells : Fin M.k → ℤ → Fin (M.a + 1)
  reversed : BitString

def runFor (M : Verifier) (x : BitString) : ℕ → Position M → Option (Bool × BitString)
  | 0, _ => none
  | t + 1, z =>
    match M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
    | .finish answer => some (answer, z.reversed.reverse)
    | .proceed q dir write shift emit =>
      let out := match emit with
        | none => z.reversed
        | some b => b :: z.reversed
      runFor M x t
        ⟨q, moved z.inputPos dir, fun j => moved (z.heads j) (shift j),
          fun j i => if i = z.heads j then write j else z.cells j i, out⟩

def run (M : Verifier) (x : BitString) (t : ℕ) : Option (Bool × BitString) :=
  runFor M x t ⟨0, 0, fun _ => 0, fun _ _ => 0, []⟩

def bound (c d n : ℕ) : ℕ := (c + 1) * (n + 1) ^ d

/-- One deterministic polynomial-time decider, total on binary inputs. -/
def polyDecision (D : BitString → Prop) : Prop :=
  ∃ (M : Verifier) (c d : ℕ), ∀ x : BitString,
    ∃ (b : Bool) (out : BitString),
      run M x (bound c d x.length) = some (b, out) ∧ (b = true ↔ D x)

def binaryDigits (n : ℕ) : BitString :=
  (List.range (n.log2 + 1)).reverse.map (fun i => n.testBit i)

/-- A polynomial bound and a uniform computation from unary input to binary output. -/
def legalLength (p : ℕ → ℕ) : Prop :=
  (∃ c d : ℕ, ∀ n, p n ≤ bound c d n) ∧
  ∃ (M : Verifier) (c d : ℕ), ∀ n : ℕ, ∃ b : Bool,
    run M (List.replicate n true) (bound c d n) = some (b, binaryDigits (p n))

/-- Self-delimiting encoding of a string by a unary length and its contents. -/
def framed (x : BitString) : BitString :=
  List.replicate x.length true ++ [false] ++ x

/-- Count challenges, with a separate existential reply for each challenge. -/
noncomputable def goodChallenges (D : BitString → Prop) (x : BitString) (p q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r : Fin p → Bool =>
    ∃ y : Fin q → Bool, D (framed x ++ framed (List.ofFn r) ++ framed (List.ofFn y)))).card

def inAM (L : BitString → Prop) : Prop :=
  ∃ (D : BitString → Prop) (p q : ℕ → ℕ),
    polyDecision D ∧ legalLength p ∧ legalLength q ∧
    ∀ x : BitString,
      let wins := goodChallenges D x (p x.length) (q x.length)
      (L x → 2 * 2 ^ (p x.length) ≤ 3 * wins) ∧
      (¬ L x → 3 * wins ≤ 2 ^ (p x.length))

def inNP (L : BitString → Prop) : Prop :=
  ∃ (D : BitString → Prop) (s : ℕ → ℕ),
    polyDecision D ∧ legalLength s ∧
    ∀ x : BitString, L x ↔ ∃ z : Fin (s x.length) → Bool,
      D (framed x ++ List.ofFn z)

theorem main : ∀ L : BitString → Prop, inAM L → inNP L := by
  sorry

end OMA.S_am_vs_np
