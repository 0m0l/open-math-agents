import Mathlib

/-!
# Positivity of the p-adic density of zeros (nonsingular unit solution)
Source: https://mathoverflow.net/questions/227342

For `f ∈ ℤ[x_1,…,x_n]` and a prime `p`, let `ν_t(p)` be the number of `x ∈ ((ℤ/p^t)^×)^n`
with `f(x) ≡ 0 (mod p^t)` and put
`density t = p^t ν_t(p) / φ(p^t)^n`, so that `μ(p) = lim_t density t`.
The asker wants to see why `μ(p) > 0` when `f = 0` has a non-singular solution in `(ℤ_p^×)^n`
(here non-singular means that some partial derivative `∂f/∂x_j` does not vanish at the solution,
a weaker hypothesis than non-vanishing modulo `p`).

The claim: under this hypothesis `density t` is bounded below by a positive constant for all
large `t` (so any limit, in particular `μ(p)`, is positive).  The proof is Hensel's lemma.
-/

namespace OMA.S_mo_227342

/-- The number of solutions `x ∈ ((ℤ/p^t)^×)^n` of `f(x) ≡ 0 (mod p^t)`. -/
noncomputable def nu (p t : ℕ) {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p ^ t) //
    (∀ i, IsUnit (x i)) ∧
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod (p ^ t))) f) = 0}

/-- `p^t ν_t(p) / φ(p^t)^n`. -/
noncomputable def density (p t : ℕ) {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : ℝ :=
  (p : ℝ) ^ t * (nu p t f : ℝ) / ((Nat.totient (p ^ t) : ℝ) ^ n)

theorem main : ∀ (n p : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ),
    (∃ a : Fin n → ℤ_[p], (∀ i, IsUnit (a i)) ∧ MvPolynomial.aeval a f = 0 ∧
      ∃ j, MvPolynomial.aeval a (MvPolynomial.pderiv j f) ≠ 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop, c ≤ density p t f) ∧
    ∀ L : ℝ, Filter.Tendsto (fun t : ℕ => density p t f) Filter.atTop (nhds L) → 0 < L := by
  sorry

end OMA.S_mo_227342
