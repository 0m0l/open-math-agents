import Mathlib

/-!
# Sublinear communication for perfectly secure two-party computation
Source: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/ProtocolExtensions.lean#L99
Credit: @drdedge

Independent encoding of the deterministic machine, circuit and protocol conventions
in GroupB Models, Circuits, Crypto and ProtocolExtensions. Only one output wire is
represented, since the question is restricted to that case.
-/

namespace OMA.S_tcs500_5013_sublinear_communication_for_perfectly_se

abbrev Bits := List Bool
abbrev Draw (n : ℕ) := Fin n → Bool

def pack (xs : List Bits) : Bits :=
  xs.flatMap fun w => List.replicate w.length true ++ (false :: w)

def numeral (i : ℕ) : Bits :=
  pack [((List.range ((i+1).log2 + 1)).reverse.map fun j => (i+1).testBit j)]

/-- A deterministic transition either halts or specifies the state, writes,
head displacements and optional output bit. -/
structure Machine where
  states : ℕ
  extra : ℕ
  work : ℕ
  step : Fin (states+1) → (Fin (work+1) → Fin (extra+3)) →
    Option (Fin (states+1) × (Fin (work+1) → Fin (extra+3) × Fin 3) × Option Bool)

abbrev Heads (m : Machine) := Fin (m.work+1) → ℤ
abbrev Memory (m : Machine) := Fin (m.work+1) → ℤ → Fin (m.extra+3)

def compute (m : Machine) : ℕ → Fin (m.states+1) → Heads m → Memory m → Bits → Option Bits
  | 0, _, _, _, _ => none
  | t+1, q, h, a, w =>
    match m.step q (fun i => a i (h i)) with
    | none => some w
    | some (r,cmd,b) =>
      compute m t r (fun i => h i + ((cmd i).2.val : ℤ) - 1)
        (fun i j => if j = h i then (cmd i).1 else a i j) (w ++ b.toList)

def loadTape (m : Machine) (w : Bits) : Memory m := fun i z =>
  if i ≠ 0 ∨ z < 0 then 0 else
    match w[z.toNat]? with
    | none => 0
    | some b => if b then 2 else 1

def fast (f : Bits → Bits) : Prop :=
  ∃ (m : Machine) (a d : ℕ), ∀ w : Bits,
    compute m (a*(w.length+1)^d) 0 (fun _ => 0) (loadTape m w) [] = some (f w)

inductive Node
  | literal (b : Bool)
  | negate (i : ℕ)
  | binary (isOr : Bool) (i j : ℕ)

def args : Node → List ℕ
  | .literal _ => []
  | .negate i => [i]
  | .binary _ i j => [i,j]

def opcode : Node → ℕ
  | .literal b => if b then 1 else 0
  | .negate _ => 2
  | .binary b _ _ => if b then 4 else 3

def appendWire (w : Bits) (g : Node) : Bits :=
  let read (i : ℕ) := w[i]?.getD false
  let bit := match g with
    | .literal b => b
    | .negate i => !(read i)
    | .binary b i j => if b then read i || read j else read i && read j
  w ++ [bit]

def publicData (k : ℕ) (gs : List Node) (out : ℕ) : Bits :=
  List.replicate k true ++ [false] ++ numeral k ++ numeral gs.length ++
    gs.flatMap (fun g => (opcode g :: args g).flatMap numeral) ++ numeral 1 ++ numeral out

structure Scheme where
  turn : Bits → Bits
  emit : Bits → Bits
  result : Bits → Bits
  setup : Bits → Bits → Bits × Bits
  scale : ℕ
  power : ℕ

def coins (p : Scheme) (c : Bits) := p.scale * (c.length+1)^p.power

def efficient (p : Scheme) : Prop :=
  fast p.turn ∧ fast p.emit ∧ fast p.result ∧
  ∃ f, fast f ∧ ∀ c r : Bits, r.length = coins p c →
    f (pack [c,r]) = pack [(p.setup c r).1,(p.setup c r).2]

def talk (p : Scheme) (c x y : Bits) (seeds : Bits × Bits) :
    ℕ → Bits → Option (Bits × Bits × Bits)
  | 0, _ => none
  | t+1, h =>
    let view (b : Bool) := pack [c,[b],if b then y else x,if b then seeds.2 else seeds.1,h]
    match p.turn (pack [c,h]) with
    | [] => some (h,p.result (view false),p.result (view true))
    | [b] =>
      match p.emit (view b) with
      | [v] => talk p c x y seeds t (h ++ [v])
      | _ => none
    | _ => none

/-- Uniform samples with a common denominator allow exact comparison by counts. -/
def frequency (p : Scheme) (c : Bits) (t : ℕ) (side : Bool)
    (own other event : Bits) : ℕ :=
  (Finset.univ.filter fun r : Draw (coins p c) =>
    let z := p.setup c (List.ofFn r)
    let x := if side then other else own
    let y := if side then own else other
    (talk p c x y z t []).map (fun o =>
      pack [c,own,if side then z.2 else z.1,o.1,if side then o.2.2 else o.2.1]) =
        some event).card

theorem main :
    ∃ (p : Scheme) (g : ℕ → ℝ) (K q : ℕ),
    efficient p ∧ (∀ s, 1 ≤ g s) ∧ 1 ≤ K ∧ 1 ≤ q ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ s ≥ N, g s / (s : ℝ) ≤ ε) ∧
    ∀ (n : ℕ) (gs : List Node) (out : ℕ),
    (∀ i : Fin gs.length, ∀ j ∈ args gs[i], j < 2*n+i.val) →
    out < 2*n+gs.length →
    let c := publicData (2*n) gs out
    let s := 2*n+gs.length
    let t := K*(n+s+1)^q+1
    (∀ (a b : Draw n) (r : Draw (coins p c)),
      let x := List.ofFn a
      let y := List.ofFn b
      ∃ (h : Bits) (u v : Bool),
        talk p c x y (p.setup c (List.ofFn r)) t [] = some (h,[u],[v]) ∧
        (h.length : ℝ) ≤ K*((n : ℝ)+g s) ∧
        (gs.foldl appendWire (x ++ y))[out]?.getD false = xor u v) ∧
    ∀ (a b d : Draw n) (side : Bool) (event : Bits),
      frequency p c t side (List.ofFn a) (List.ofFn b) event =
      frequency p c t side (List.ofFn a) (List.ofFn d) event := by
  sorry

end OMA.S_tcs500_5013_sublinear_communication_for_perfectly_se
