import Mathlib

/-!
# A confined rational recurrence without Laurentification

Source: https://mathoverflow.net/questions/324714

This answers the main existence question in the one-variable case permitted in
the post. We use the actual rational function field over the complex numbers
and the usual Laurent polynomial ring. A fixed multivariate rational function
is substituted into consecutive blocks of irreducible, pairwise coprime Laurent
polynomials. The block indices are shifted by one to start the sequence at zero.
-/

namespace OMA.S_mo_324714

noncomputable section

abbrev L := LaurentPolynomial ℂ

def intoRat : L →+* RatFunc ℂ :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

def step (x : RatFunc ℂ) : RatFunc ℂ := 2 * x / (1 - x ^ 2)

def orbit (n : ℕ) : RatFunc ℂ := step^[n] RatFunc.X

abbrev MultiRat (l : ℕ) := FractionRing (MvPolynomial (Fin l) ℂ)

/-- Substitution into a multivariate rational function at Laurent polynomials,
defined where its reduced denominator does not vanish identically. -/
def Substitutes {l : ℕ} (q : MultiRat l) (y : Fin l → L) (v : RatFunc ℂ) : Prop :=
  MvPolynomial.aeval y (IsFractionRing.den (MvPolynomial (Fin l) ℂ) q : MvPolynomial (Fin l) ℂ)
    ≠ 0 ∧
  v = intoRat (MvPolynomial.aeval y (IsFractionRing.num (MvPolynomial (Fin l) ℂ) q)) /
      intoRat (MvPolynomial.aeval y (IsFractionRing.den (MvPolynomial (Fin l) ℂ) q :
        MvPolynomial (Fin l) ℂ))

/-- A single rational function used on all sufficiently late consecutive blocks. -/
def HasLaurentification (x : ℕ → RatFunc ℂ) : Prop :=
  ∃ l N : ℕ, 0 < l ∧ 0 < N ∧
    ∃ q : MultiRat l, ∃ y : ℕ → L,
      (∀ j, Irreducible (y j)) ∧
      Pairwise (fun i j => IsRelPrime (y i) (y j)) ∧
      ∀ k ≥ N,
        Substitutes q (fun i => y ((k - 1) * l + i.val)) (x k)

theorem main :
  (orbit 1).denom.eval 1 = 0 ∧
  (∀ (z : ℂ) (n : ℕ), (orbit n).denom.eval z = 0 → (orbit (n + 1)).denom.eval z ≠ 0) ∧
  ¬ HasLaurentification orbit := by
  sorry

end

end OMA.S_mo_324714
