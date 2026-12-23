import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-!
# `1 + X^2` is not a square in `ℝ(X)`

Suppose `1 + X₀ * X₀ = g * g` in the fraction field of `ℝ[X₀] = MvPolynomial (Fin 1) ℝ`.
Then `g` is integral over `ℝ[X₀]` (its square lies in `ℝ[X₀]`), and `ℝ[X₀]` is a unique
factorization domain, hence integrally closed, so `g` is a polynomial `h` with
`h * h = 1 + X₀ * X₀`. Sending `X₀` to `X` in `ℝ[X]` gives `q * q = 1 + X * X`. Comparing
degrees shows `q = a X + b`, and evaluating at `0`, `1` and `-1` gives `b² = 1`, `a b = 0`,
`a² = 1`, which is absurd.
-/

namespace OMAPfisterH2

open Polynomial

/-- No real polynomial squares to `1 + X * X`. -/
theorem no_poly_sq (q : ℝ[X]) (hq : q * q = 1 + X * X) : False := by
  have hdeg : q.natDegree ≤ 1 := by
    have h1 : (q * q).natDegree = 2 * q.natDegree := by
      rw [← pow_two, Polynomial.natDegree_pow]
    have h2 : (q * q).natDegree ≤ 2 := by
      rw [hq]
      compute_degree!
    omega
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  subst hab
  have hev : ∀ x : ℝ, (a * x + b) * (a * x + b) = 1 + x * x := by
    intro x
    have h := congrArg (Polynomial.eval x) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at h
    exact h
  have e0 := hev 0
  have e1 := hev 1
  have e2 := hev (-1)
  have hab : a * b = 0 := by linear_combination (e1 - e2) / 4
  have ha : a * a = 1 := by linear_combination (e1 + e2) / 2 - e0
  have hb : b * b = 1 := by linear_combination e0
  have key : (1 : ℝ) = 0 := by linear_combination (a * b) * hab - b * b * ha - hb
  exact one_ne_zero key

end OMAPfisterH2

/-- `1 + X₀ * X₀` is not a single square in `ℝ(X₀)`. -/
theorem OMA.solution :
    OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  rintro ⟨f, hf⟩
  have hg : algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
      (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i) = f 0 * f 0 := by
    rw [hf]
    exact Fin.sum_univ_one _
  have hint : IsIntegral (MvPolynomial (Fin 1) ℝ) (f 0 ^ 2) := by
    rw [pow_two, ← hg]
    exact isIntegral_algebraMap
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial (Fin 1) ℝ) (K := MvRatFunc (Fin 1) ℝ) (by norm_num) hint
  have hpoly : h * h = 1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i := by
    apply IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
    rw [map_mul, hh]
    exact hg.symm
  have hq := congrArg
    (MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))) hpoly
  rw [map_mul] at hq
  exact OMAPfisterH2.no_poly_sq _ (hq.trans (by simp))
