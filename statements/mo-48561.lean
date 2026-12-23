import Mathlib

/-!
# How many square-root tests suffice for Tunnell's criterion?

For a positive squarefree input n, Tunnell compares the numbers of integral
representations by two positive ternary quadratic forms. We give an explicit
running bound for those counts. A pair probe fixes signed x and z, computes one
integer square root for y and checks at most two signs. The bound counts these
probes, with integer square root as an operation. For d input bits it is a
bound in the numerical value n, which may be exponential in d.

The obstruction uses Tunnell's necessary implication. A decision for both
answers uses the converse supplied by BSD for the congruent-number curve.
These implications are stated explicitly as premises around the computational
result. Bach and Ryan gave faster asymptotic algorithms using different methods.

Source: https://mathoverflow.net/questions/48561
Reference: E. Bach and N. C. Ryan, Efficient verification of Tunnell's criterion.
Formalization: @manolosake
-/

namespace OMA.S_mo_48561

abbrev Triple := ℤ × ℤ × ℤ

/-- The positive diagonal quadratic form on signed integers. -/
def energy (a b c : ℕ) (x y z : ℤ) : ℕ :=
  a*x.natAbs^2 + b*y.natAbs^2 + c*z.natAbs^2

def representations (n a b c : ℕ) : Set Triple :=
  {t | energy a b c t.1 t.2.1 t.2.2 = n}

def shift (s : ℕ) : ℕ ↪ ℤ :=
  ⟨fun i => (i : ℤ) - s, by intro i j eq; simpa using eq⟩

def axis (n : ℕ) : Finset ℤ := (Finset.range (2*n.sqrt+1)).map (shift n.sqrt)

def pairs (n : ℕ) : Finset (ℤ × ℤ) := axis n ×ˢ axis n

/-- Candidate ordinates for one fixed signed pair. The finset counts zero once. -/
def ordinates (n a b c : ℕ) (p : ℤ × ℤ) : Finset ℤ :=
  let s : ℤ := ((n - (a*p.1.natAbs^2 + c*p.2.natAbs^2)) / b).sqrt
  ({s, -s} : Finset ℤ).filter fun y => energy a b c p.1 y p.2 = n

def count (n a b c : ℕ) : ℕ := ∑ p ∈ pairs n, (ordinates n a b c p).card

def test (n : ℕ) : Bool :=
  if n % 2 = 1 then decide (2 * count n 2 1 32 = count n 2 1 8)
  else decide (2 * count n 8 2 64 = count n 8 2 16)

def criterion (n : ℕ) : Prop :=
  if n % 2 = 1 then 2 * (representations n 2 1 32).ncard = (representations n 2 1 8).ncard
  else 2 * (representations n 8 2 64).ncard = (representations n 8 2 16).ncard

def congruent (n : ℕ) : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2+y^2=z^2 ∧ x*y=2*(n:ℚ)

theorem main :
    (∀ n a b c, 0 < a → 0 < b → 0 < c →
      count n a b c = (representations n a b c).ncard) ∧
    (∀ n : ℕ, 0 < n → 2 * (pairs n).card ≤ 18*n) ∧
    (∀ n : ℕ, test n = true ↔ criterion n) ∧
    (∀ n : ℕ, Squarefree n → (congruent n → criterion n) →
      test n = false → ¬ congruent n) ∧
    (∀ n : ℕ, Squarefree n → (congruent n ↔ criterion n) →
      (test n = true ↔ congruent n)) := by
  sorry

end OMA.S_mo_48561
