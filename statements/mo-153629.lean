import Mathlib

/-!
# Sign changes of Li(n) − π(n) up to a finite cutoff

Source: https://mathoverflow.net/questions/153629 (Hamed)
Credit: @samuelkahessay

We count sign changes after deleting zero terms. An integer cutoff C covers any
real cutoff by taking its floor. The logarithmic integral is singular at 1, so
we allow any assigned value a there. For n ≥ 2 use the ordinary integral from
2 plus any normalization constant b. Thus b = 0 gives the offset convention
and setting b to the principal value at 2 includes the other usual convention.

The first formula is an exact finite answer in terms of the primes up to C,
their immediate predecessors and the first and last nonzero signs. The two
inequalities give upper bounds from prime counts and from elementary functions
of the cutoff alone. The split point T in the second bound is arbitrary.
The asymptotic bound has leading coefficient 2, uniformly in both conventions.
-/

namespace OMA.S_mo_153629

open Real Finset
noncomputable section

def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / log t

def difference (a b : ℝ) (n : ℕ) : ℝ :=
  if n < 2 then a else b + li n - (Nat.primeCounting n : ℝ)

def lastValue (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if f (n+1) = 0 then lastValue f n else f (n+1)

def firstValue (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if firstValue f n = 0 then f (n+1) else firstValue f n

def changes (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => changes f n + if lastValue f n * f (n+1) < 0 then 1 else 0

def posFlag (x : ℝ) : ℕ := if 0 < x then 1 else 0

/-- A zero immediately before a downward jump can transmit a positive sign
only when the jump is at 3 and the value at 1 is positive. -/
def drops (f : ℕ → ℝ) (C : ℕ) : Finset ℕ :=
  C.primesLE.filter fun p =>
    f p < 0 ∧ (0 < f (p-1) ∨ (p = 3 ∧ f 2 = 0 ∧ 0 < f 1))

theorem main :
    (∀ (a b : ℝ) (C : ℕ), let f := difference a b
      changes f C + posFlag (firstValue f C) =
        2 * (drops f C).card + posFlag (lastValue f C) ∧
      changes f C ≤ 2 * Nat.primeCounting C + 1 ∧
      ∀ T : ℝ, 2 ≤ T → T ≤ (C : ℝ) →
        (changes f C : ℝ) ≤ 2 * ((T-2) / log 2 + ((C:ℝ)-T) / log T) + 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ C : ℕ, N ≤ C → ∀ a b : ℝ,
      (changes (difference a b) C : ℝ) ≤ (2+ε) * C / log C) := by
  sorry

end
end OMA.S_mo_153629
