import Mathlib

namespace OMA.S_mo_284880
namespace RelTime

-- Binary integers (zero has length zero). A query is a triple encoded
-- by two Cantor-style square pairings. Its price in bits is equivalent
-- up to constant factors and an additive constant to ordinary bit length.
abbrev Lang := ℕ → Bool
def pack (a b c : ℕ) := Nat.pair a (Nat.pair b c)
def price (q : ℕ) :=
  max q.unpair.1.size (max q.unpair.2.unpair.1.size q.unpair.2.unpair.2.size)

def poly (k n : ℕ) := (n+2)^(k+1)
def expo (k n : ℕ) := 2^(poly k n) + 2^n + k
-- e encodes both a program and its clock exponent.
def budget (e x : ℕ) := expo e.unpair.2 x.size
def pad (e x : ℕ) := max (budget e x) (max e x)

-- A finite program is a nested list of paired natural numbers.
-- Binary push, pop, zero and parity branches, copy and oracle read.
-- A fixed program mentions only finitely many registers. Each step
-- increases maximum register length by at most one (or loads a constant).
abbrev State := ℕ × (ℕ → ℕ)
def instr : ℕ → ℕ → ℕ
  | p, 0 => p.unpair.1
  | p, i+1 => instr p.unpair.2 i

def step (p : ℕ) (s : State) (b : Bool) : State :=
  let i := instr p s.1
  let j := i.unpair.2.unpair.1
  let a := i.unpair.2.unpair.2.unpair.1
  let d := i.unpair.2.unpair.2.unpair.2
  let r := s.2
  let put := fun v => (a, Function.update r j v)
  match i.unpair.1 with
  | 0 => s
  | 1 => put (2*r j)
  | 2 => put (2*r j+1)
  | 3 => put (r j/2)
  | 4 => (if r j = 0 then a else d, r)
  | 5 => (if r j % 2 = 0 then a else d, r)
  | 6 => put (r d)
  | 7 => put b.toNat
  | _ => put d

-- Program 0 and odd programs are convenience macros for single queries.
-- The price cutoff is applied before materializing padding (compute
-- powers with saturation at the clock). Both macros thus cost at most
-- polynomial overhead in the time bound. Positive even programs run
-- the general machine with query register 0 and result register 1.
def query (p x w : ℕ) (s : State) :=
  if p = 0 then pack 0 x (w % 2^x.size)
  else if p % 2 = 1 then pack (2^pad (p/2) x) (p/2) x
  else s.2 0

def advance (p : ℕ) (s : State) (b : Bool) : State :=
  if p = 0 ∨ p % 2 = 1 then (0, fun _ => b.toNat)
  else step (p/2) s b

def readBit (B : Lang) (t q : ℕ) := if price q ≤ t then B q else false

def run (B : Lang) (p x w t : ℕ) : ℕ → State
  | 0 => (0, fun i => if i = 1 then x else if i = 2 then w else 0)
  | i+1 =>
    let s := run B p x w t i
    advance p s (readBit B t (query p x w s))

def out (B : Lang) (p x w t : ℕ) := (run B p x w t t).2 1
def det (B : Lang) (p x t : ℕ) := decide (out B p x 0 t ≠ 0)
noncomputable def nondet (B : Lang) (p x t : ℕ) : Bool := by
  classical
  -- The low bit enables guessing. With guessing off the witness is zero.
  exact if p % 2 = 0 then det B (p/2) x t else
    decide (∃ w : ℕ, w.size ≤ t ∧ out B (p/2) x w t ≠ 0)

def cls (clock : ℕ → ℕ → ℕ) (eval : Lang → ℕ → ℕ → ℕ → Bool)
    (B : Lang) : Set Lang :=
  {L | ∃ p k : ℕ, ∀ x : ℕ, L x = eval B p x (clock k x.size)}

def reduces (L B : Lang) :=
  ∃ p k : ℕ, ∀ x : ℕ, L x = B (out (fun _ => false) p x 0 (poly k x.size))
def completeFor (B : Lang) (C : Set Lang) := B ∈ C ∧ ∀ L ∈ C, reduces L B
end RelTime

open RelTime
theorem main : ∃ (C : Set Lang) (B : Lang), completeFor B C ∧
    cls expo det B = cls expo nondet B ∧ cls poly det B ≠ cls poly nondet B := by sorry
end OMA.S_mo_284880
