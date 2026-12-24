import Mathlib

/-!
# Public-key encryption from one-way functions

Source: https://vaclavrozhon.github.io/TCS500/
Formal specification: Atlas500.B.tcs6545 in Atlas500/GroupB/Circuits.lean
and its computational model in Atlas500/GroupB/Models.lean, revision
b8c7c680650176a0e5b4a613c7f16a5b1df24065.
Credit: @drdedge

This independent formulation specialises both security games to uniform algorithms.
The deterministic machine reads its randomness as explicit input when implementing
a sampler. The empty advice string still occupies its own framed slot.
-/

namespace OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct

noncomputable section
open Classical

abbrev Bits := List Bool

def ones (size : ℕ) : Bits := List.replicate size true

def pack (parts : List Bits) : Bits :=
  parts.foldr (fun w rest => ones w.length ++ (false :: (w ++ rest))) []

structure Budget where
  scale : ℕ
  degree : ℕ

def Budget.atSize (b : Budget) (n : ℕ) : ℕ := b.scale * (n + 1) ^ b.degree

/-- A transition can halt or replace the scanned symbols, move the heads
by offsets in {-1,0,1}, and append zero or one bit. -/
structure Program where
  states : ℕ
  extraTapes : ℕ
  extraSymbols : ℕ
  instruction : Fin (states + 1) →
    (Fin (extraTapes + 1) → Fin (extraSymbols + 3)) →
    Option (Fin (states + 1) ×
      (Fin (extraTapes + 1) → Fin (extraSymbols + 3) × Fin 3) × Option Bool)

structure Snapshot (p : Program) where
  state : Fin (p.states + 1)
  pos : Fin (p.extraTapes + 1) → ℤ
  tape : Fin (p.extraTapes + 1) → ℤ → Fin (p.extraSymbols + 3)
  written : Bits

def load (p : Program) (input : Bits) : Snapshot p where
  state := 0
  pos := fun _ => 0
  written := []
  tape := fun i z =>
    if i = 0 ∧ 0 ≤ z then
      match input[z.toNat]? with
      | some true => 2
      | some false => 1
      | none => 0
    else 0

def execute (p : Program) : ℕ → Snapshot p → Option Bits
  | 0, _ => none
  | t + 1, s =>
    match p.instruction s.state (fun i => s.tape i (s.pos i)) with
    | none => some s.written
    | some (q, action, bit) =>
      execute p t {
        state := q
        pos := fun i => s.pos i + ((action i).2.val : ℤ) - 1
        tape := fun i z => if z = s.pos i then (action i).1 else s.tape i z
        written := s.written ++ bit.toList
      }

def polynomialTime (f : Bits → Bits) : Prop :=
  ∃ (p : Program) (b : Budget), ∀ w : Bits,
    execute p (b.atSize w.length) (load p w) = some (f w)

structure Draw (X Y : Type) where
  coins : Budget
  run : X → Bits → Y

def feasible {X Y : Type} (d : Draw X Y) (input : X → Bits) (output : Y → Bits) : Prop :=
  ∃ f, polynomialTime f ∧ ∀ x (r : Bits),
    r.length = d.coins.atSize (input x).length →
      f (pack [input x, r]) = output (d.run x r)

def uniformMean (k : ℕ) (value : Bits → ℝ) : ℝ :=
  (∑ x : Fin k → Bool, value (List.ofFn x)) / (2 : ℝ) ^ k

def expected {X Y : Type} (d : Draw X Y) (input : X → Bits) (x : X) (value : Y → ℝ) : ℝ :=
  uniformMean (d.coins.atSize (input x).length) (fun r => value (d.run x r))

def negligible (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ cutoff : ℕ, ∀ n ≥ cutoff, a n ≤ 1 / (n : ℝ) ^ k

def uniformAdvice (a : ℕ → Bits) : Prop :=
  (∃ b : Budget, ∀ n, (a n).length ≤ b.atSize n) ∧ ∀ n, a n = []

def oneWay (f : Bits → Bits) : Prop :=
  polynomialTime f ∧
  ∀ d : Draw Bits Bits, feasible d id id →
    ∀ a, uniformAdvice a → negligible (fun n =>
      uniformMean n (fun w =>
        expected d id (pack [ones n, f w, a n]) (fun z =>
          if z.length = n ∧ f z = f w then 1 else 0)))

abbrev Plain := ℕ × Bits × Bool
abbrev Cipher := ℕ × Bits × Bits

def encodePlain (x : Plain) := pack [ones x.1, x.2.1, [x.2.2]]
def encodeCipher (x : Cipher) := pack [ones x.1, x.2.1, x.2.2]

structure Scheme where
  generate : Draw ℕ (Bits × Bits)
  encrypt : Draw Plain Bits
  decrypt : Cipher → Option Bool

def experiment (s : Scheme) (n : ℕ) (b : Bool) (test : Bits → Bits → Bits → ℝ) : ℝ :=
  expected s.generate ones n (fun pair =>
    expected s.encrypt encodePlain (n, pair.1, b) (test pair.1 pair.2))

def acceptance (s : Scheme) (d : Draw Bits Bool) (a : ℕ → Bits) (n : ℕ) (b : Bool) : ℝ :=
  experiment s n b (fun pk _ c =>
    expected d id (pack [encodeCipher (n, pk, c), a n]) (fun bit => if bit then 1 else 0))

def secure (s : Scheme) : Prop :=
  feasible s.generate ones (fun pair => pack [pair.1, pair.2]) ∧
  feasible s.encrypt encodePlain id ∧
  (∃ f, polynomialTime f ∧ ∀ x, f (encodeCipher x) = (s.decrypt x).toList) ∧
  (∀ b, negligible (fun n =>
    experiment s n b (fun _ sk c => if s.decrypt (n, sk, c) = some b then 0 else 1))) ∧
  ∀ d : Draw Bits Bool, feasible d id (fun bit => [bit]) →
    ∀ a, uniformAdvice a → negligible (fun n =>
      |acceptance s d a n true - acceptance s d a n false|)

theorem main : (∃ f, oneWay f) → ∃ s, secure s := by
  sorry

end
end OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct
