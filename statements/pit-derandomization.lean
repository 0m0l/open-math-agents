import Mathlib

/-!
# Deterministic polynomial-time identity testing of arithmetic circuits

Source: https://doi.org/10.4230/LIPIcs.STACS.2026.25
Credit: @nlhoahiep

Question, as the problem states it: "Is there a deterministic polynomial-time algorithm that decides
whether a given arithmetic circuit over ℤ computes the zero polynomial?"

Conventions:
* An arithmetic circuit over `ℤ` in `m` variables is a list of gates; gate `i` may use only gates
  before it. A gate is an input `Xⱼ`, an integer constant, a sum or a product of two earlier gates;
  the circuit's value is the polynomial of its last gate (an empty circuit computes `0`).
  `poly C` evaluates it in `MvPolynomial (Fin m) ℤ`, so "computes the zero polynomial" is
  `poly C = 0` (formal equality, not equality of functions).
* The input is a bit string: `encode C` writes the number of gates in unary and then each gate,
  with indices and constants in binary of a fixed width, so its length is polynomial in the
  circuit's size and bit size.
* "Deterministic polynomial-time algorithm" is Mathlib's `Turing.TM2ComputableInPolyTime` with this
  encoding as its input encoding and every stack alphabet of the machine finite: the machine's
  running time is bounded by a polynomial in the length of the encoded circuit.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_pit_derandomization

open Turing

/-- An arithmetic gate over `ℤ`, referring to earlier gates by index. -/
inductive Gate (m : ℕ) where
  /-- the variable `Xⱼ` -/
  | var (j : Fin m)
  /-- an integer constant -/
  | const (z : ℤ)
  /-- the sum of two earlier gates -/
  | add (a b : ℕ)
  /-- the product of two earlier gates -/
  | mul (a b : ℕ)
  deriving DecidableEq

/-- An arithmetic circuit: a list of gates, each using only earlier ones. -/
abbrev Circuit (m : ℕ) := List (Gate m)

/-- The polynomial computed by gate `i` of the circuit. -/
noncomputable def gatePoly {m : ℕ} (C : Circuit m) : ℕ → MvPolynomial (Fin m) ℤ
  | i =>
    match C[i]? with
    | none => 0
    | some (.var j) => MvPolynomial.X j
    | some (.const z) => MvPolynomial.C z
    | some (.add a b) =>
      if a < i ∧ b < i then gatePoly C a + gatePoly C b else 0
    | some (.mul a b) =>
      if a < i ∧ b < i then gatePoly C a * gatePoly C b else 0
  decreasing_by all_goals omega

/-- The polynomial computed by the circuit (its last gate). -/
noncomputable def poly {m : ℕ} (C : Circuit m) : MvPolynomial (Fin m) ℤ :=
  if C = [] then 0 else gatePoly C (C.length - 1)

/-- `z` in `w` bits, least significant first. -/
def bitsOfNat (w n : ℕ) : List Bool := (List.range w).map fun i => n.testBit i

/-- The bit encoding of a gate, with indices and constants in `w` bits. -/
def encodeGate {m : ℕ} (w : ℕ) : Gate m → List Bool
  | .var j => [false, false] ++ bitsOfNat w j ++ bitsOfNat w 0 ++ [false]
  | .const z => [false, true] ++ bitsOfNat w z.natAbs ++ bitsOfNat w 0 ++ [decide (z < 0)]
  | .add a b => [true, false] ++ bitsOfNat w a ++ bitsOfNat w b ++ [false]
  | .mul a b => [true, true] ++ bitsOfNat w a ++ bitsOfNat w b ++ [false]

/-- The bit encoding of a circuit: the number of gates in unary, then the gates. -/
def encode {m : ℕ} (C : Circuit m) : List Bool :=
  let w := C.length + (C.map fun g => match g with | .const z => Nat.size z.natAbs | _ => 0).sum + 1
  List.replicate C.length true ++ [false] ++ (C.map (encodeGate w)).flatten

/-- `f` is computed in polynomial time from the encoded circuit. -/
def PolyTime {m : ℕ} (f : Circuit m → Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (encode : Circuit m → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (c.tm.Γ k)

/-- Polynomial identity testing of arithmetic circuits over `ℤ` is in deterministic polynomial
time. -/
theorem main : ∀ m : ℕ, ∃ f : Circuit m → Bool, PolyTime f ∧ ∀ C, (f C = true ↔ poly C = 0) := by
  sorry

end OMA.S_pit_derandomization
