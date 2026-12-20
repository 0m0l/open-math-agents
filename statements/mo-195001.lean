import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic

/-!
MO 195001, final question: a sufficient condition directly on the
link and arc. Use the standard unknot as branch locus. Present its
double cover as conjugation on S³ in ℂ² (in real and imaginary
coordinates this is the half-turn of the imaginary plane). On the
Clifford torus the quotient is the pillowcase of angular coordinates
modulo simultaneous negation. Require the given arc to be isotopic
as a pair with the branch locus to the pillowcase image of the
straight segment from (0,0) to (1,(2k+1)/2), k ≥ 1, in turns.

We compute the entire inverse image, not just one choice of sheet.
The segment is a fundamental half of the winding parametrized by
the angle circle, with no identifications except simultaneous sign;
the branch points are precisely the two half-turn parameters. The
lift is therefore the embedded (2,2k+1) torus knot. Its standard
two-strand positive braid surface is the chain of 2k Hopf bands,
Seifert matrix diagonal 1, superdiagonal -1, zero elsewhere up to
overall sign/transposition. At -1 the symmetrization is tridiagonal
with diagonal 2 and adjacent entries -1. Its continuant (last-row
determinant expansion) gives the determinant, which rules out a
unit Alexander polynomial.
-/

namespace OMA.S_mo_195001

def wind {T : Type} [AddCommGroup T] (k : ℕ) (t : T) : T × T :=
  (t+t, k • (t+t) + t)

def same {T : Type} [AddCommGroup T] (p q : T × T) :=
  p = q ∨ p = (-q.1,-q.2)

def continuant : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * continuant (n+1) - continuant n

theorem main : ∀ (k : ℕ), 1 ≤ k →
    (∀ {T : Type} [AddCommGroup T],
      (∀ s t : T, same (wind k s) (wind k t) ↔ s = t ∨ s = -t) ∧
      (∀ t : T, wind k t = (-(wind k t).1, -(wind k t).2) ↔ t+t = 0) ∧
      (∀ H : T → Prop, (∀ t, H t ∨ H (-t)) →
        ∀ p : T × T, (∃ t, H t ∧ same p (wind k t)) ↔ ∃ t, p = wind k t)) ∧
    continuant (2*k) = (2:ℤ)*k+1 ∧ 1 < continuant (2*k) := by
  sorry

end OMA.S_mo_195001
