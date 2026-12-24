import Mathlib

/-!
# Verifiable random functions from one-way functions alone
Source: https://vaclavrozhon.github.io/TCS500/
Credit: @drdedge
TCS-7455, ProtocolExtensions.tcs7455 at b8c7c680650176a0e5b4a613c7f16a5b1df24065.
Only the deterministic machine transition is needed, since all random bits
are explicit input tapes encoded together with the ordinary input.
-/

namespace OMA.S_tcs500_7455_verifiable_random_functions_from_one_way
noncomputable section
open scoped Classical

abbrev Bits := List Bool
abbrev MapBits := Bits → Bits
abbrev Draw (size : ℕ) := Fin size → Bool
def marks (m : ℕ) := List.replicate m true
def pack (fields : List Bits) : Bits :=
  fields.flatMap fun w => marks w.length ++ (false :: w)
def budget (c d m : ℕ) := c * (m + 1) ^ d

-- A missing transition halts. Directions 0, 1 and 2 move left, stay and move right.
structure Device where
  q : ℕ
  a : ℕ
  t : ℕ
  transition : Fin (q+1) → (Fin (t+1) → Fin (a+3)) →
    Option (Fin (q+1) × (Fin (t+1) → Fin (a+3) × Fin 3) × Option Bool)

def compute (D : Device) : ℕ → Fin (D.q+1) → (Fin (D.t+1) → ℤ) →
    (Fin (D.t+1) → ℤ → Fin (D.a+3)) → Bits → Option Bits
  | 0, _, _, _, _ => none
  | fuel+1, state, pos, mem, out =>
    match D.transition state (fun i => mem i (pos i)) with
    | none => some out
    | some (s, actions, bit) =>
      compute D fuel s
        (fun i => pos i + ((actions i).2.val : ℤ) - 1)
        (fun i j => if j = pos i then (actions i).1 else mem i j)
        (out ++ bit.toList)

def fast (f : MapBits) : Prop :=
  ∃ (D : Device) (c d : ℕ), ∀ w : Bits,
    let start : Fin (D.t+1) → ℤ → Fin (D.a+3) := fun i z =>
      if i = 0 ∧ 0 ≤ z then
        match w[z.toNat]? with
        | some true => 2
        | some false => 1
        | none => 0
      else 0
    compute D (budget c d w.length) 0 (fun _ => 0) start [] = some (f w)

structure Coins (X Y : Type) where
  c : ℕ
  d : ℕ
  run : X → Bits → Y

def width {X Y : Type} (p : Coins X Y) (encode : X → Bits) (x : X) :=
  budget p.c p.d (encode x).length

def feasible {X Y : Type} (p : Coins X Y) (input : X → Bits) (output : Y → Bits) : Prop :=
  ∃ g, fast g ∧ ∀ x (r : Bits), r.length = width p input x →
    g (pack [input x, r]) = output (p.run x r)

def average (n : ℕ) (v : Draw n → ℝ) : ℝ := (∑ r, v r) / 2^n
def toss {X Y : Type} (p : Coins X Y) (input : X → Bits) (x : X) (v : Y → ℝ) :=
  average (width p input x) fun r => v (p.run x (List.ofFn r))
def small (v : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ m ≥ k, v m ≤ 1 / (m : ℝ)^d
def shortAdvice (a : ℕ → Bits) : Prop :=
  ∃ c d, ∀ m, (a m).length ≤ budget c d m

def premise : Prop :=
  ∃ f, fast f ∧
    (∀ p : Coins Bits Bits, feasible p id id → ∀ a, shortAdvice a →
      small fun m => average m fun r =>
        let y := f (List.ofFn r)
        toss p id (pack [marks m, y, a m]) fun z =>
          if z.length = m ∧ f z = y then 1 else 0) ∧
    ∃ (l : ℕ → ℕ) (g : MapBits), fast g ∧ (∀ n, g (marks n) = marks (l n)) ∧
      ∀ w, (f w).length = l w.length

structure Scheme where
  gen : Coins ℕ (Bits × Bits)
  value : MapBits
  certify : Coins Bits Bits
  check : MapBits

structure Strategy where
  first : MapBits
  selectInput : MapBits
  second : MapBits
  finalBit : MapBits
  c : ℕ
  d : ℕ

abbrev Logbook := List (Bits × Bits)
def pairCode (p : Bits × Bits) := pack [p.1, p.2]
def encoded (h : Logbook) := pack (h.map pairCode)
abbrev Reply := Bits → (Bits → ℝ) → ℝ

def conversation (nextQuery : MapBits) (reply : Reply) (info tape : Bits) (cap : ℕ)
    (finish : Logbook → ℝ) : ℕ → Logbook → ℝ
  | 0, h => finish h
  | fuel+1, h =>
    match nextQuery (pack [info, tape, encoded h]) with
    | true :: tail =>
      let x := tail.take cap
      reply x fun answer =>
        conversation nextQuery reply info tape cap finish fuel (h ++ [(x, answer)])
    | _ => finish h

def probability (s : Scheme) (a : Strategy) (ad : ℕ → Bits) (n : ℕ) (ideal : Bool) : ℝ :=
  toss s.gen marks n fun keys =>
    let t := budget a.c a.d n
    average t fun coins =>
      let tape := List.ofFn coins
      let publicData := pack [marks n, keys.1, ad n]
      let secretData := fun x => pack [marks n, keys.2, x]
      let answer : Reply := fun x useAnswer =>
        if x.length = n then
          toss s.certify id (secretData x) fun cert =>
            useAnswer (pack [s.value (secretData x), cert])
        else useAnswer []
      let challenge : Logbook → ℝ := fun history =>
        let view := pack [publicData, tape, encoded history]
        let x := a.selectInput view
        if x.length ≠ n ∨ x ∈ history.map Prod.fst then 1 / 2 else
          average n fun u =>
            let y := if ideal then List.ofFn u else s.value (secretData x)
            let view' := pack [view, x, y]
            let restricted : Reply := fun q k => if q = x then k [] else answer q k
            let score : Logbook → ℝ := fun h =>
              if a.finalBit (pack [view', encoded h]) = [true] then 1 else 0
            conversation a.second restricted view' tape t score t []
      conversation a.first answer publicData tape t challenge t []

def valid (s : Scheme) : Prop :=
  ∀ n ≥ 1, ∀ bits : Draw (width s.gen marks n), ∀ input : Draw n,
    let keys := s.gen.run n (List.ofFn bits)
    let x := List.ofFn input
    let w := pack [marks n, keys.2, x]
    let y := s.value w
    y.length = n ∧ ∀ r : Draw (width s.certify id w),
      s.check (pack [marks n, keys.1, x, y, s.certify.run w (List.ofFn r)]) = [true]

def uniqueOutput (s : Scheme) : Prop :=
  ∀ n ≥ 1, ∀ pk (r : Draw n) y z c d,
    s.check (pack [marks n, pk, List.ofFn r, y, c]) = [true] →
    s.check (pack [marks n, pk, List.ofFn r, z, d]) = [true] → y = z

theorem main : premise → ∃ s : Scheme,
    feasible s.gen marks pairCode ∧ fast s.value ∧ feasible s.certify id id ∧
    fast s.check ∧ valid s ∧ uniqueOutput s ∧
    ∀ a : Strategy, fast a.first → fast a.selectInput → fast a.second → fast a.finalBit →
      ∀ ad, shortAdvice ad →
        small (fun n => |probability s a ad n true - probability s a ad n false|) := by
  sorry

end
end OMA.S_tcs500_7455_verifiable_random_functions_from_one_way
