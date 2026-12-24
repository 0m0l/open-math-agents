import Mathlib

/-!
# Central second derivative of elliptic curve 234446.a1

Source: https://wstein.org/books/bsd/bsd/node8.html
(W. Stein, notes on the Birch and Swinnerton-Dyer conjecture, section on approximating the rank, curve (1.4.1)).
Problem text: https://lefttosolve.com/p/bsd-234446-second-derivative
Credit: @heitorefernandes

Let `E/ℚ` be the elliptic curve `y² + xy = x³ - x² - 79x + 289` (LMFDB label 234446.a1, conductor
`234446 = 2 * 117223`). For a prime `p ∉ {2, 117223}` put `a_p = p + 1 - #Ẽ(𝔽_p)`, where `Ẽ` is the reduction
mod `p` of this integral model and the count includes the point at infinity. In the arithmetic normalization
(centre `s = 1`), for `Re s > 3/2`,

  `L(E, s) = (1 + 2^(-s))⁻¹ * (1 - 117223^(-s))⁻¹ * ∏_{p ∉ {2, 117223}} (1 - a_p * p^(-s) + p^(1 - 2s))⁻¹`.

By the modularity theorem this function has a unique continuation to an entire function, again written
`L(E, s)`. The problem: prove that `L''(E, 1) = 0`.

Conventions of the Lean statement:
* `main` says that there is an entire function `L : ℂ → ℂ` that equals the Euler product on `Re s > 3/2` and
  has second complex derivative `0` at `s = 1`. By the identity theorem at most one entire function equals the
  Euler product on that half-plane, so `main` is the claim `L''(E, 1) = 0` about the continuation. The
  convergence of the product on `Re s > 3/2` (known, by the Hasse bound) and the existence of the continuation
  (known, by modularity) are part of what `main` asserts.
* The Euler product is written as one product over all primes: `localFactor` gives the two factors at `2` and
  `117223` and the factor with `a_p` at every other prime. `HasProd` is unconditional convergence of the
  product to `L s`.
* `x ^ (-s)` is `Complex.cpow`, that is `exp (-s * log x)` with the real logarithm of the prime `x`.
* The discriminant of the model is `2² * 117223`, so for a prime `p ∉ {2, 117223}` the reduced curve is
  nonsingular and `Point` (the point at infinity and the nonsingular affine points) is all of `Ẽ(𝔽_p)`.
  Mathlib uses the same formula for `a_p` in `WeierstrassCurve.localPolynomial`. The source defines `L(E, s)` by
  the displayed product for this model, so the product is stated directly here, not through
  `WeierstrassCurve.LSeries`.
-/

namespace OMA.S_bsd_234446_second_derivative

/-- The integral Weierstrass model `y² + xy = x³ - x² - 79x + 289`. -/
def E : WeierstrassCurve ℤ :=
  { a₁ := 1, a₂ := -1, a₃ := 0, a₄ := -79, a₆ := 289 }

/-- `a_p = p + 1 - #Ẽ(𝔽_p)`, where `Ẽ` is `E` with its coefficients reduced mod `p` and the count
includes the point at infinity. Used only for primes `p ∉ {2, 117223}`. -/
noncomputable def a (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

/-- The Euler factor of `L(E, s)` at the prime `p`. -/
noncomputable def localFactor (p : ℕ) (s : ℂ) : ℂ :=
  if p = 2 then (1 + (2 : ℂ) ^ (-s))⁻¹
  else if p = 117223 then (1 - (117223 : ℂ) ^ (-s))⁻¹
  else (1 - (a p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

theorem main :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes => localFactor p s) (L s)) ∧
      iteratedDeriv 2 L 1 = 0 := by
  sorry

end OMA.S_bsd_234446_second_derivative
