import Mathlib.Init
/-!
A local-weight state sum given a symplectic system of oriented
simple graph cycles. Use the spin/dimer correspondence of
Cimasoni–Reshetikhin cited in the question. Its value on a simple
cycle C is 1+nᴷ(C)+ℓ_D(C) mod 2: count edges opposing K, and
vertices where the matched dart leaves to the left. At a vertex the
left sector is the open counterclockwise interval from the outgoing
dart to the reverse of the arriving dart. The inequalities below
include the case where this interval crosses the cut of the cyclic list.

For each handle choose two bits indicating selected cycles. Contract
local edge and dimer signs on selected cycles, with a factor −1 per
selected loop and another −1 when both are selected. The four-state
sum, multiplied over handles, is 2^g times the Arf sign. Thus only
the local rotation, oriented darts and actual matching are queried by
the weights. The initial choice of symplectic cycles is global; this
is not an assertion that an unmarked vertex count alone suffices.
-/
namespace OMA.S_mo_165140

structure Corner (V : Type) where
  vertex : V
  incoming : Nat
  outgoing : Nat

structure Data (V : Type) where
  along : V → Nat → Bool
  matched : V → Nat

variable {V : Type}

def leftSector (o i d : Nat) : Bool :=
  if o < i then decide (o < d ∧ d < i)
  else decide (o < d ∨ d < i)

def opposing (D : Data V) (a : Corner V) := !(D.along a.vertex a.outgoing)
def leaves (D : Data V) (a : Corner V) :=
  leftSector a.outgoing a.incoming (D.matched a.vertex)

abbrev Loop (V : Type) := List (Corner V)
abbrev Basis (V : Type) := List (Loop V × Loop V)

def parity (f : Corner V → Bool) : Loop V → Bool
  | [] => false
  | a::t => xor (f a) (parity f t)

def q (D : Data V) (c : Loop V) := xor true (xor (parity (opposing D) c) (parity (leaves D) c))

def arf (D : Data V) : Basis V → Bool
  | [] => false
  | (a,b)::t => xor (q D a && q D b) (arf D t)

def sign (b : Bool) : Int := if b then -1 else 1

def localProduct (D : Data V) : Loop V → Int
  | [] => 1
  | a::t => sign (opposing D a) * sign (leaves D a) * localProduct D t

def stateSum (D : Data V) : Basis V → Int
  | [] => 1
  | (a,b)::t =>
    (1 - localProduct D a - localProduct D b - localProduct D a * localProduct D b) * stateSum D t

theorem main : ∀ {V : Type} (D : Data V) (cycles : Basis V),
    stateSum D cycles = sign (arf D cycles) * (2:Int)^cycles.length := by
  sorry
end OMA.S_mo_165140
