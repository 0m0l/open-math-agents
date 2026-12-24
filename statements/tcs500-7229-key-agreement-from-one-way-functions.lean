import Mathlib

/-!
Key agreement from one-way functions. Credit: @drdedge
Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Conventions follow Atlas500.B.tcs7229, TCS500 b8c7c680650176a0e5b4a613c7f16a5b1df24065,
GroupB/{Protocols,Crypto,Circuits,Models}.lean. All finite experiments use exact
rational averages. Empty advice and the two empty private inputs are explicit.
-/
namespace OMA.S_tcs500_7229_key_agreement_from_one_way_functions

abbrev Bits := List Bool
def ones (n : Nat) := List.replicate n true
def pack (xs : List Bits) : Bits :=
  xs.flatMap fun x => ones x.length ++ (false :: x)

structure Program where
  q : Nat
  t : Nat
  s : Nat
  step : Fin (q+1) → (Fin (t+1) → Fin (s+3)) →
    Option (Fin (q+1) × (Fin (t+1) → Fin (s+3)) × (Fin (t+1) → Fin 3) × Option Bool)

def execute (p : Program) (state : Fin (p.q+1)) (pos : Fin (p.t+1) → Int)
    (mem : Fin (p.t+1) → Int → Fin (p.s+3)) (output : Bits) : Nat → Option Bits
  | 0 => none
  | fuel+1 =>
    match p.step state (fun i => mem i (pos i)) with
    | none => some output
    | some (next, write, dir, emit) =>
      execute p next (fun i => pos i + ((dir i).val : Int) - 1)
        (fun i j => if j = pos i then write i else mem i j) (output ++ emit.toList) fuel

def runOn (p : Program) (x : Bits) (fuel : Nat) :=
  execute p 0 (fun _ => 0) (fun i j =>
    if i = 0 ∧ j ≥ 0 then
      match x[j.toNat]? with
      | some true => 2
      | some false => 1
      | none => 0
    else 0) [] fuel

def bound (c d n : Nat) := c * (n+1)^d

def polytime (f : Bits → Bits) : Prop :=
  ∃ (p : Program) (c d : Nat), ∀ x, runOn p x (bound c d x.length) = some (f x)

def fastSize (g : Nat → Nat) : Prop :=
  ∃ f, polytime f ∧ ∀ n, f (ones n) = ones (g n)

def average : Nat → (Bits → Rat) → Rat
  | 0, f => f []
  | n+1, f => average n (fun xs => (f (true :: xs) + f (false :: xs)) / 2)

def negligibleRate (r : Nat → Rat) : Prop :=
  ∀ d : Nat, d ≥ 1 → ∃ m : Nat, ∀ n ≥ m, r n ≤ 1 / (n : Rat)^d

structure Randomised (α : Type) where
  c : Nat
  d : Nat
  sample : Bits → Bits → α

def draws {α : Type} (a : Randomised α) (x : Bits) :=
  bound a.c a.d x.length

def efficient {α : Type} (encode : α → Bits) (a : Randomised α) : Prop :=
  ∃ f, polytime f ∧ ∀ x (seed : Bits), seed.length = draws a x →
    f (pack [x,seed]) = encode (a.sample x seed)

def expectation {α : Type} (a : Randomised α) (x : Bits) (f : α → Rat) :=
  average (draws a x) (fun seed => f (a.sample x seed))

def oneWayFunction (f : Bits → Bits) : Prop :=
  polytime f ∧ ∀ a : Randomised Bits, efficient id a →
    negligibleRate (fun n => average n fun x =>
      expectation a (pack [ones n, f x, []]) fun z =>
        if z.length = n ∧ f z = f x then 1 else 0)

structure Protocol where
  sendA : Bits → Bits
  sendB : Bits → Bits
  keyA : Bits → Bits
  keyB : Bits → Bits
  coins : Nat → Nat
  turns : Nat → Nat

def localView (n : Nat) (seed : Bits) (history : List Bits) :=
  pack [ones n, [], seed, pack history]

def historyAt (p : Protocol) (n : Nat) (a b : Bits) : Nat → List Bits
  | 0 => []
  | t+1 =>
    let h := historyAt p n a b t
    let msg := if t % 2 = 0 then p.sendA (localView n a h) else p.sendB (localView n b h)
    h ++ [msg]

structure Result where
  transcript : Bits
  alice : Bits
  bob : Bits

def interaction (p : Protocol) (n : Nat) (a b : Bits) : Result :=
  let h := historyAt p n a b (p.turns n)
  ⟨pack h, p.keyA (localView n a h), p.keyB (localView n b h)⟩

def feasible (p : Protocol) : Prop :=
  polytime p.sendA ∧ polytime p.sendB ∧ polytime p.keyA ∧ polytime p.keyB ∧
  fastSize p.coins ∧ fastSize p.turns ∧
  ∃ c d : Nat, ∀ (n : Nat) (a b : Bits), a.length = p.coins n → b.length = p.coins n →
    let r := interaction p n a b
    r.transcript.length ≤ bound c d n ∧ r.alice.length = n ∧ r.bob.length = n

def experiment (p : Protocol) (n : Nat) (score : Result → Rat) :=
  average (p.coins n) fun a => average (p.coins n) fun b => score (interaction p n a b)

def realOrUniform (p : Protocol) (test : Randomised Bool) (n : Nat) (realKey : Bool) :=
  experiment p n fun r =>
    let accept := fun k => expectation test (pack [ones n, [], pack [r.transcript,k]])
      (fun yes => if yes then 1 else 0)
    if realKey then accept r.alice else average n accept

def secure (p : Protocol) : Prop :=
  negligibleRate (fun n => experiment p n (fun r => if r.alice = r.bob then 0 else 1)) ∧
  ∀ test : Randomised Bool, efficient (fun b => [b]) test →
    negligibleRate (fun n =>
      let diff := realOrUniform p test n true - realOrUniform p test n false
      if diff < 0 then -diff else diff)

theorem main : (∃ f, oneWayFunction f) → ∃ p, feasible p ∧ secure p := by
  sorry

end OMA.S_tcs500_7229_key_agreement_from_one_way_functions
