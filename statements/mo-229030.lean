import Mathlib

/-!
# Faa di Bruno formula

Source: https://mathoverflow.net/questions/229030
Credit: @zarnab222-dev

This states the cases n = 1, 2, 3 of the formula (*) of the source.
For smooth f, g from R to R the source writes the Faa di Bruno formula as
(g o f)^(n) / n! = sum_{1 <= r <= n} (g^(r) o f) / r! sum over (n_1,...,n_r) in (N*)^r with
n_1 + ... + n_r = n of prod_j f^(n_j) / n_j!.
Smooth means ContDiff of order infinity (not analytic); derivatives are iteratedDeriv, evaluated at
a point x; the compositions (n_1, ..., n_r) are the functions Fin r to N with values in [1, n] and
sum n, and factorials are cast to the reals.
-/

namespace OMA.S_mo_229030

/-- The compositions of n into r positive parts. -/
def comps (n r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Icc 1 n).filter (fun c => ∑ j, c j = n)

theorem main : ∀ n ∈ Finset.Icc 1 3, ∀ f g : ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ x : ℝ,
    iteratedDeriv n (g ∘ f) x / (Nat.factorial n : ℝ) =
      ∑ r ∈ Finset.Icc 1 n, iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) *
        ∑ c ∈ comps n r, ∏ j, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ) := by
  sorry

end OMA.S_mo_229030
