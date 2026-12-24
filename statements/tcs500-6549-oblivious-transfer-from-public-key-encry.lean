import Mathlib

/-!
# Oblivious transfer from public-key encryption

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @drdedge

The specification follows Atlas500.B.tcs6549 in Atlas500/GroupB/Protocols.lean
and the conventions in Models.lean, Circuits.lean and Crypto.lean at TCS500
revision b8c7c680650176a0e5b4a613c7f16a5b1df24065.

The machine is deterministic because the sampler receives its coins as input.
The two privacy games allow arbitrary polynomial-length advice. Decryption
draws independent coins. The simulators are fixed before the input sequences.
-/

namespace OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry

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

def allowedAdvice (a : ℕ → Bits) : Prop :=
  ∃ b : Budget, ∀ n, (a n).length ≤ b.atSize n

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


def privateEncryption (s : Scheme) (dec : Draw Cipher (Option Bool)) : Prop :=
  feasible s.generate ones (fun pair => pack [pair.1, pair.2]) ∧
  feasible s.encrypt encodePlain id ∧
  feasible dec encodeCipher (fun z => z.toList) ∧
  (∀ b, negligible (fun n =>
    experiment s n b (fun _ sk c =>
      expected dec encodeCipher (n, sk, c) (fun result => if result = some b then 0 else 1)))) ∧
  ∀ d : Draw Bits Bool, feasible d id (fun bit => [bit]) →
    ∀ a, allowedAdvice a → negligible (fun n =>
      |acceptance s d a n true - acceptance s d a n false|)

structure Protocol where
  sendA : Bits → Bits
  sendB : Bits → Bits
  finishA : Bits → Bits
  finishB : Bits → Bits
  coins : ℕ → ℕ
  turns : ℕ → ℕ
  limit : ℕ → ℕ

def fastSize (g : ℕ → ℕ) : Prop :=
  ∃ f, polynomialTime f ∧ ∀ n, f (ones n) = ones (g n)

def efficientProtocol (p : Protocol) : Prop :=
  polynomialTime p.sendA ∧ polynomialTime p.sendB ∧
  polynomialTime p.finishA ∧ polynomialTime p.finishB ∧
  fastSize p.coins ∧ fastSize p.turns ∧
  ∃ b : Budget, ∀ n, p.limit n ≤ b.atSize n

def request (n : ℕ) (input seed : Bits) (history : List Bits) : Bits :=
  pack [ones n, input, seed, pack history]

def historyAt (p : Protocol) (n : ℕ) (x y a b : Bits) : ℕ → List Bits
  | 0 => []
  | t+1 =>
    let h := historyAt p n x y a b t
    let msg := if t % 2 = 0 then p.sendA (request n x a h) else p.sendB (request n y b h)
    h ++ [msg]

structure Result where
  transcript : Bits
  alice : Bits
  bob : Bits

def interaction (p : Protocol) (n : ℕ) (x y a b : Bits) : Result :=
  let h := historyAt p n x y a b (p.turns n)
  ⟨pack h, p.finishA (request n x a h), p.finishB (request n y b h)⟩

def wellFormed (p : Protocol) : Prop :=
  ∀ (n : ℕ) (x y z : Bool) (a b : Fin (p.coins n) → Bool),
    let r := interaction p n [x, y] [z] (List.ofFn a) (List.ofFn b)
    r.transcript.length ≤ p.limit n ∧ r.alice = [] ∧
      (r.bob = [] ∨ ∃ bit : Bool, r.bob = [bit])

def averageRun (p : Protocol) (n : ℕ) (x y : Bits)
    (score : Bits → Bits → Result → ℝ) : ℝ :=
  uniformMean (p.coins n) fun a =>
    uniformMean (p.coins n) fun b =>
      score a b (interaction p n x y a b)

abbrev Law := ℕ → (Bits → ℝ) → ℝ

def indistinguishable (real ideal : Law) : Prop :=
  ∀ test : Draw Bits Bool, feasible test id (fun b => [b]) →
    ∀ advice, allowedAdvice advice → negligible (fun n =>
      let accept := fun w => expected test id (pack [ones n, advice n, w])
        (fun yes => if yes then 1 else 0)
      |real n accept - ideal n accept|)

def transfer (p : Protocol) (sender receiver : Draw Bits Bits) : Prop :=
  ∀ x y z : ℕ → Bool,
    let left := fun n => [x n, y n]
    let right := fun n => [z n]
    let chosen := fun n => [if z n then y n else x n]
    negligible (fun n => averageRun p n (left n) (right n)
      (fun _ _ r => if r.bob = chosen n then 0 else 1)) ∧
    indistinguishable
      (fun n f => averageRun p n (left n) (right n) (fun a _ r =>
        f (pack [ones n, left n, a, r.transcript, r.alice])))
      (fun n f => expected sender id (pack [ones n, left n]) f) ∧
    indistinguishable
      (fun n f => averageRun p n (left n) (right n) (fun _ b r =>
        f (pack [ones n, right n, b, r.transcript, r.bob])))
      (fun n f => expected receiver id (pack [ones n, right n, chosen n]) f)

theorem main : (∃ s dec, privateEncryption s dec) →
    ∃ (p : Protocol) (sender receiver : Draw Bits Bits),
      efficientProtocol p ∧ feasible sender id id ∧ feasible receiver id id ∧
      wellFormed p ∧ transfer p sender receiver := by
  sorry

end
end OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry
