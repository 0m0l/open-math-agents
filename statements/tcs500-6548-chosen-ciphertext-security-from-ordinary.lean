import Mathlib

/-!
# Chosen-ciphertext security from ordinary public-key encryption
Source: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/ProtocolExtensions.lean#L49
Credit: @drdedge

Independent formulation of TCS-6548. Deterministic machines need only the
zero-coin transitions. The two oracles return deterministic replies, so the
transcript can be computed before taking the next expectation.
-/
namespace OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary
noncomputable section
open scoped Classical

abbrev Bits := List Bool
abbrev Proc := Bits → Bits
def ones (n : ℕ) : Bits := List.replicate n true
def pack (xs : List Bits) : Bits :=
  xs.flatMap fun x => ones x.length ++ (false :: x)
def bound (c e n : ℕ) := c * (n + 1)^e

structure Device where
  states : ℕ
  tracks : ℕ
  extra : ℕ
  transition : Fin (states + 1) → (Fin (tracks + 1) → Fin (extra + 3)) →
    Option (Fin (states + 1) × (Fin (tracks + 1) → Fin (extra + 3)) ×
      (Fin (tracks + 1) → Fin 3) × Option Bool)

def execute (m : Device) : ℕ → Fin (m.states + 1) →
    (Fin (m.tracks + 1) → ℤ) →
    (Fin (m.tracks + 1) → ℤ → Fin (m.extra + 3)) → Bits → Option Bits
  | 0, _, _, _, _ => none
  | t+1, q, h, mem, out =>
    match m.transition q (fun i => mem i (h i)) with
    | none => some out
    | some (q', w, dir, b) =>
      execute m t q' (fun i => h i + ((dir i).val : ℤ) - 1)
        (fun i j => if h i = j then w i else mem i j) (out ++ b.toList)

def fast (f : Proc) : Prop :=
  ∃ (m : Device) (c e : ℕ), ∀ x : Bits,
    execute m (bound c e x.length) 0 (fun _ => 0)
      (fun i j => if i = 0 ∧ 0 ≤ j then
        match x[j.toNat]? with
        | some true => 2
        | some false => 1
        | none => 0
        else 0) [] = some (f x)

def tiny (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ t : ℕ, ∀ n ≥ t, f n ≤ 1 / (n : ℝ)^k

def avg (t : ℕ) (f : Bits → ℝ) : ℝ :=
  (∑ x : Fin t → Bool, f (List.ofFn x)) / (2 : ℝ)^t

structure Draw (X Y : Type) where
  c : ℕ
  e : ℕ
  run : X → Bits → Y

variable {X Y : Type}
def expectation (s : Draw X Y) (code : X → Bits) (x : X) (f : Y → ℝ) :=
  avg (bound s.c s.e (code x).length) (fun r => f (s.run x r))

def feasible (s : Draw X Y) (input : X → Bits) (output : Y → Bits) : Prop :=
  ∃ f : Proc, fast f ∧ ∀ x r, List.length r = bound s.c s.e (input x).length →
    f (pack [input x,r]) = output (s.run x r)

abbrev Args := ℕ × Bits × Bits
def triple (z : Args) := pack [ones z.1,z.2.1,z.2.2]
def pairCode (z : Bits × Bits) := pack [z.1,z.2]
def tagged : Option Bits → Bits
  | some x => true :: x
  | none => [false]

structure Scheme where
  keys : Draw ℕ (Bits × Bits)
  encrypt : Draw Args Bits
  decrypt : Args → Option Bits

def valid (s : Scheme) : Prop :=
  feasible s.keys ones pairCode ∧ feasible s.encrypt triple id ∧
  (∃ f : Proc, fast f ∧ ∀ x, f (triple x) = tagged (s.decrypt x)) ∧
  ∀ c e : ℕ, ∃ err : ℕ → ℝ, tiny err ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ w : Bits, w.length ≤ bound c e n →
      expectation s.keys ones n (fun k =>
        expectation s.encrypt triple (n,k.1,w) fun y =>
          if s.decrypt (n,k.2,y) = some w then 0 else 1) ≤ err n

abbrev Log := List (Bits × Bits)
def serial (h : Log) := pack (h.map pairCode)
def session (ask reply : Proc) (pub coins : Bits) (cap : ℕ) : ℕ → Log → Log
  | 0, h => h
  | j+1, h =>
    match ask (pack [pub,coins,serial h]) with
    | true :: tail =>
      let x := tail.take cap
      session ask reply pub coins cap j (h ++ [(x,reply x)])
    | _ => h

structure Strategy where
  first : Proc
  auxiliary : Proc
  second : Proc
  finalBit : Proc
  c : ℕ
  e : ℕ

def probability (s : Scheme) (a : Strategy) (select : Bits → Bits × Bits)
    (advice : ℕ → Bits) (online side : Bool) (n : ℕ) : ℝ :=
  let t := bound a.c a.e n
  expectation s.keys ones n fun k => avg t fun r =>
    let pub := pack [ones n,k.1,advice n]
    let respond := fun x => if online then tagged (s.decrypt (n,k.2,x)) else []
    let h := session a.first respond pub r t t []
    let v := pack [pub,r,serial h]
    let z := select v
    if z.1.length = z.2.length then
      expectation s.encrypt triple (n,k.1,if side then z.2 else z.1) fun y =>
        let data := pack [v,y]
        let restricted := fun x => if online = true ∧ x = y then tagged none else respond x
        let log₂ := session a.second restricted data r t t []
        if a.finalBit (pack [data,serial log₂]) = [true] then 1 else 0
    else 1 / 2

def protectedBy (s : Scheme) (online : Bool) : Prop :=
  valid s ∧ ∀ (a : Strategy) (select : Bits → Bits × Bits),
    (fast a.first ∧ fast a.auxiliary ∧ fast a.second ∧ fast a.finalBit) →
    (∃ f : Proc, fast f ∧ ∀ x, f x = pairCode (select x)) →
    ∀ advice : ℕ → Bits, (∃ c e : ℕ, ∀ n, (advice n).length ≤ bound c e n) →
      tiny (fun n => |probability s a select advice online true n -
        probability s a select advice online false n| / 2)

theorem main : (∃ s : Scheme, protectedBy s false) → ∃ s : Scheme, protectedBy s true := by
  sorry

end
end OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary
