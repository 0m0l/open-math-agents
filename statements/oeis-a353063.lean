import Mathlib

/-!
In A353063 Thomas Scheuerle claims that a paired expression in the
partial-fraction coefficients of the shortcut Collatz iterates is the
previous iterate at an interior position. This gives his sufficient
criterion for the Collatz conjecture.

Our row parameter m is the OEIS row index minus one, and L = 2^m is the
width of each coefficient block. The offset in the comment is read as L,
as in the worked partial-fraction examples. The row predicate comes from
clearing denominators in the generating function of the difference of
successive iterates. In detail, if D(X) is that generating function,
the two numerator polynomials F(X) and G(X) have coefficients at
degrees 1 through L and satisfy
(1 + X^L)^2 (4 D(X) - X/(1-X)) = (1 + X^L) F(X) + 2 G(X).
The predicate compares coefficients at the first two degrees of each
positive residue class and requires all later coefficients to vanish.
We prove such rows exist, establish the claimed value for every such
row, and prove the conditional Collatz implication.
-/
namespace OMA.S_oeis_a353063

def step (k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else (3 * k + 1) / 2

def orbit (m k : ℕ) : ℕ :=
  (step^[m]) k

def centeredDifference (m k : ℕ) : ℤ :=
  4 * ((orbit (m + 1) k : ℤ) - orbit m k) - 1

def IsRow (m : ℕ) (first second : ℕ → ℤ) : Prop :=
  let L := 2 ^ m
  ∀ k : ℕ, 0 < k → k ≤ L →
    centeredDifference m k = first k + 2 * second k ∧
    centeredDifference m (k + L) + 2 * centeredDifference m k = first k ∧
    ∀ t : ℕ, centeredDifference m (k + L * (t + 2)) +
      2 * centeredDifference m (k + L * (t + 1)) +
      centeredDifference m (k + L * t) = 0

def pairedValue (first second : ℕ → ℤ) (k : ℕ) : ℚ :=
  (|second k| : ℚ) - ((|first k| : ℚ) + 1) / 2

theorem main :
    (∀ m : ℕ, ∃ first second, IsRow m first second) ∧
    (∀ (m : ℕ) (first second : ℕ → ℤ), IsRow m first second →
      ∀ k : ℕ, 0 < k → k < 2 ^ m → pairedValue first second k = (orbit m k : ℚ)) ∧
    ((∀ k : ℕ, 0 < k →
      ∃ (m : ℕ) (first second : ℕ → ℤ),
        IsRow m first second ∧ k < 2 ^ m ∧ pairedValue first second k ≤ 2) →
      ∀ k : ℕ, 0 < k → ∃ m : ℕ, orbit m k = 1) := by
  sorry

end OMA.S_oeis_a353063
