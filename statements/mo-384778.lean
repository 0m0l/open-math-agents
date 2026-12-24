import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# A finite-field projector solver with exact counts
https://mathoverflow.net/questions/384778
Credit: @PianothShaveck

An answer to the main methods question, not an efficiency claim.
Use the classical finite-field indicator trick and linear algebra in
the algebra of polynomial functions (cf. Mathlib's MvPolynomial.indicator
and evalᵢ). No resultant or system-dependent Gröbner basis is needed.
The reduction simply wraps positive exponents into [1,q−1]. The operator
is multiplication by the simultaneous-zero projector followed by this
explicit reduction. Its rank counts solutions as a natural number even
if the characteristic divides that count.

The search tests reduced polynomials for being nonzero, keeping the
first viable value in any enumeration of the field. The initial test and
at most q tests per coordinate suffice. The coefficient space can still
have dimension q^n. No finiteness of the geometric zero set is needed.
-/
namespace OMA.S_mo_384778
noncomputable section
open scoped Classical
open MvPolynomial
variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

def wrap (q k : ℕ) := if k = 0 then 0 else (k-1) % (q-1) + 1

def normal (P : MvPolynomial I K) : MvPolynomial I K :=
  ∑ e ∈ P.support,
    monomial (e.mapRange (wrap (Fintype.card K)) (by simp [wrap])) (coeff e P)

def mask (P : MvPolynomial I K) := 1 - P ^ (Fintype.card K - 1)
def projector (F : J → MvPolynomial I K) := ∏ j, mask (F j)
def solves (F : J → MvPolynomial I K) (x : I → K) := ∀ j, eval x (F j) = 0

def step (P : MvPolynomial I K) (i : I) (a : K) :=
  normal (P * mask (X i - C a))

def greedy (vals : List K) : List I → MvPolynomial I K → (I → K)
  | [], _ => fun _ => 0
  | i :: is, P =>
    let a := (vals.find? fun b => decide (step P i b ≠ 0)).getD 0
    Function.update (greedy vals is (step P i a)) i a

def solve (vals : List K) (is : List I) (F : J → MvPolynomial I K) : Option (I → K) :=
  let P := normal (projector F)
  if P = 0 then none else some (greedy vals is P)

theorem main : ∀ (I J K : Type) [Field K] [Fintype K] [Fintype I] [Fintype J]
    (F : J → MvPolynomial I K) (vals : List K) (is : List I),
    (∀ a, a ∈ vals) → (∀ i, i ∈ is) →
    (solve vals is F = none ↔ ¬ ∃ x, solves F x) ∧
    (∀ x, solve vals is F = some x → solves F x) ∧
    ∃ L : R I K →ₗ[K] R I K,
      (∀ u, (L u).val = normal (projector F * u.val)) ∧
      Module.finrank K (LinearMap.range L) = Nat.card {x // solves F x} := by
  sorry
end
end OMA.S_mo_384778
