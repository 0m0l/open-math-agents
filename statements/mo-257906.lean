import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/257906
Credit: @Kay0k1

A simultaneous prime-to-p cohomological obstruction to realization by a
complex manifold of finite CW type. Index L by primes other than p and
write b l i for the mod l Betti numbers. Fix candidate integral free ranks
r (read off at almost all primes). The universal coefficient formula has
one contribution from torsion in degree i and one from degree i+1.
Represent integral data by the counts of cyclic primary summands; their
exponents are invisible over prime fields. Torsion in degree zero vanishes.

For profiles supported in degrees 0 through N we give an exact criterion
for a simultaneous finite integral profile, recover its unique torsion
counts, and prove that Poincare symmetry forces reflected torsion counts
with the degree shift. Thus the middle Betti jump in even dimension is
twice a torsion count. This concerns the UCT obstruction only, not
realization of full homotopy types or an example of a scheme violating it.
-/
namespace OMA.S_mo_257906

variable {L : Type}

def jump (b : L → ℕ → ℕ) (r : ℕ → ℕ) (l : L) : ℕ → ℤ
  | 0 => 0
  | i+1 => (b l i : ℤ) - r i - jump b r l i

def IntegralData (N : ℕ) (b : L → ℕ → ℕ) (r : ℕ → ℕ) (t : L → ℕ → ℕ) : Prop :=
  {l | ∃ i, t l i ≠ 0}.Finite ∧
  ∀ l, t l 0 = 0 ∧ t l (N+1) = 0 ∧ ∀ i, b l i = r i + t l i + t l (i+1)

theorem main :
    ∀ (L : Type) (N : ℕ) (b : L → ℕ → ℕ) (r : ℕ → ℕ),
      (∀ l i, N < i → b l i = 0) →
      ((∃! t, IntegralData N b r t) ↔
        {l | ∃ i, b l i ≠ r i}.Finite ∧
        ∀ l, jump b r l (N+1) = 0 ∧ ∀ i, 0 ≤ jump b r l i) ∧
      (∀ t, IntegralData N b r t → ∀ l i, N < i → r i = 0 ∧ t l i = 0) ∧
      (∀ t, IntegralData N b r t →
        (∀ i ≤ N, r i = r (N-i)) → (∀ l i, i ≤ N → b l i = b l (N-i)) →
        (∀ l i, i ≤ N+1 → t l i = t l (N+1-i)) ∧
        ∀ l m, N = 2*m → b l m = r m + 2*t l m) := by
  sorry

end OMA.S_mo_257906
