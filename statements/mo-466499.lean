import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Real.Basic

/-!
# Which spherical eigenvalues occur for harmonic polynomial self-maps?

Source: https://mathoverflow.net/questions/466499
Formalization: accorneroluca with Codex.

For every positive sphere dimension m and positive degree l the eigenvalue is
l(l+m-1). The left side specifies exactly the homogeneous harmonic polynomial
self-maps in the question. Homogeneity extends the unit-sphere identity to
all of Euclidean space by scaling. The right side characterizes the admissible
pairs by a finite test. The unknowns are the coefficients of m+1 homogeneous
forms of degree l. Harmonicity is linear and the grid equations are quadratic.
-/
namespace OMA.S_mo_466499

open MvPolynomial

abbrev Form (m : ℕ) := MvPolynomial (Fin (m+1)) ℝ

def harmonicOfDegree (m l : ℕ) (p : Form m) : Prop :=
  p.IsHomogeneous l ∧ (∑ i, pderiv i (pderiv i p)) = 0

def preservesRadius (m l : ℕ) (p : Fin (m+1) → Form m) (x : Fin (m+1) → ℝ) : Prop :=
  (∑ j, (eval x (p j))^2) = (∑ i, (x i)^2)^l

def admissible (m l : ℕ) : Prop :=
  ∃ p : Fin (m+1) → Form m, (∀ j, harmonicOfDegree m l (p j)) ∧ ∀ x, preservesRadius m l p x

theorem main : ∀ (m l : ℕ), 0 < m → 0 < l →
    (admissible m l ↔ ∃ p : Fin (m+1) → Form m, (∀ j, harmonicOfDegree m l (p j)) ∧
      ∀ a : Fin (m+1) → Fin (2*l+1), preservesRadius m l p (fun i => (a i : ℕ))) := by
  sorry

end OMA.S_mo_466499
