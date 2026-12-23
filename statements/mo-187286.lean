import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.List.Basic

/-!
# Repeated bounded splitting queries for fixed integer polynomials

Source: https://mathoverflow.net/questions/187286
Credit: @syominnikita

The problem fixes integer polynomials f and g, then supplies a signed integer B.
Only its magnitude occurs in the question. A binary input below consists of the
most significant bit first of the magnitude. Leading zeroes, including empty
input for zero, are harmless. The separately read sign costs one additional bit.

Splitting over the integers means a constant times a product of monic factors
X-r with integral r, the convention of Polynomial.Splits.
A finite-state transducer reads each bit once and returns the polynomial
label of its final state, or failure. Each transducer is fixed for the pair
f,g. Its output labels have bounded bit size independently of B, so the cost
of copying a label is a fixed constant. An ordinary Turing machine can compile
all transitions into its finite control. No uniformity of this compilation
in the fixed parameters follows from the transducer-existence assertion.
The accompanying proof also gives a terminating preprocessing algorithm, and
formally verifies its three algebraic lemmas. Preprocessing time may depend
arbitrarily on f and g.
-/

namespace OMA.S_mo_187286

open Polynomial

def BoundedWitness (f g : ℤ[X]) (B : ℕ) (h : ℤ[X]) : Prop :=
  (∀ i : ℕ, (h.coeff i).natAbs ≤ B) ∧ (f+g*h).degree = f.degree ∧ (f+g*h).Splits

def magnitude (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | bit :: tail => magnitude (2*acc+bit.toNat) tail

structure Transducer where
  states : ℕ
  start : Fin states
  step : Fin states → Bool → Fin states
  output : Fin states → Option ℤ[X]

def Transducer.runFrom (A : Transducer) (s : Fin A.states) :
    List Bool → Option ℤ[X] × ℕ
  | [] => (A.output s, 0)
  | bit :: tail =>
    let z := A.runFrom (A.step s bit) tail
    (z.1, z.2+1)

theorem main : ∀ (f g : ℤ[X]), g.degree < f.degree → ∃ A : Transducer,
    ∀ bits : List Bool,
      (A.runFrom A.start bits).2 = bits.length ∧
      (∀ h, (A.runFrom A.start bits).1 = some h → BoundedWitness f g (magnitude 0 bits) h) ∧
      ((A.runFrom A.start bits).1 = none ↔ ¬ ∃ h, BoundedWitness f g (magnitude 0 bits) h) := by
  sorry

end OMA.S_mo_187286
