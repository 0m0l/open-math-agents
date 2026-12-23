import Mathlib

namespace OMA.S_mo_366787

/-- Conductor 37 means multiplicative reduction at 37 and good reduction at every other prime. -/
def HasConductor37 (E : WeierstrassCurve ℚ) : Prop :=
  ∀ p : Nat.Primes,
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    let W := (E.baseChange (Padic (p : ℕ))).minimal (PadicInt (p : ℕ))
    if (p : ℕ) = 37 then W.HasMultiplicativeReduction (PadicInt (p : ℕ))
    else W.HasGoodReduction (PadicInt (p : ℕ))

noncomputable def ellipticLocalPolynomial (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    Polynomial ℤ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))

/-- The rational curve's L-function coefficients from its local Euler polynomials. -/
noncomputable def ellipticCoefficients (E : WeierstrassCurve ℚ) : ArithmeticFunction ℤ :=
  ArithmeticFunction.eulerProduct fun p : Nat.Primes =>
    ArithmeticFunction.ofPowerSeries (p : ℕ)
      (PowerSeries.invOfUnit (ellipticLocalPolynomial E p) 1)

/-- The inverse Euler factor of the symmetric square at a prime p for conductor 37. -/
noncomputable def symmetricSquareLocalPolynomial (E : WeierstrassCurve ℚ) (p : Nat.Primes) :
    Polynomial ℤ :=
  let a := -(ellipticLocalPolynomial E p).coeff 1
  let q : ℤ := (p : ℕ)
  if (p : ℕ) = 37 then 1 - Polynomial.X
  else
    (1 - Polynomial.C q * Polynomial.X) *
      (1 - Polynomial.C (a ^ 2 - 2 * q) * Polynomial.X +
        Polynomial.C (q ^ 2) * Polynomial.X ^ 2)

/-- The symmetric-square L-function in its Euler-product normalization. -/
noncomputable def symmetricSquareCoefficients (E : WeierstrassCurve ℚ) :
    ArithmeticFunction ℤ :=
  ArithmeticFunction.eulerProduct fun p : Nat.Primes =>
    ArithmeticFunction.ofPowerSeries (p : ℕ)
      (PowerSeries.invOfUnit (symmetricSquareLocalPolynomial E p) 1)

noncomputable def fourierCoeff
    (f : CuspForm (CongruenceSubgroup.Gamma0 37) 2) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n

/--
Dianbin Bao, https://mathoverflow.net/questions/366787, asks for the
Rankin–Selberg identity expressing zeta(s−1) times the symmetric-square
L-function as (1 + 37^(1−s)) zeta(2s−2) times the Dirichlet series
of the squared Fourier coefficients of the corresponding weight-two form.

Bao clarifies that the factor comes from the primes of bad reduction and
works for the case N=37.
https://mathoverflow.net/questions/366787#comment926533_366787

Zagier and Gangl write immediately below the displayed identity that
the formula is for the N=37 case (p. 36).
https://www.maths.dur.ac.uk/users/herbert.gangl/banff.pdf

Over ℚ, conductor 37 specifies multiplicative reduction at 37 and good
reduction elsewhere. For the symmetric-square L-function named in the
question, the inverse Euler factor is 1−X at the multiplicative prime.
At a good prime the Frobenius roots satisfy α+β=a_p and αβ=p, so the
parameters of the inverse Euler factor are α², p and β².
https://magma.maths.usyd.edu.au/~watkins/papers/antsVII.pdf

The question takes f to be the form corresponding to E. Its q-expansion
uses period one at infinity, and the correspondence matches its
coefficients at every positive index with those of the curve's ordinary
L-function. The equality of the displayed series starting at n=1 is
stated on the half-plane of absolute convergence Re(s) > 2.

PARI/GP checks used the models with Weierstrass coefficients
(0,0,1,−1,0) and (0,1,1,−23,−50), both of conductor 37. The coefficients
of the two sides agreed at n = 1, 2, 3, 37, 74 and 1369, including the
first two powers of the multiplicative prime. At s = 3 and 4, the
symmetric-square L-values times zeta(s−1) agreed with the right side
truncated at 100000 terms within 1.6 × 10⁻⁵ and 7.6 × 10⁻¹¹, respectively.
-/
theorem main :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → HasConductor37 E →
    ∀ (f : CuspForm (CongruenceSubgroup.Gamma0 37) 2),
    (∀ n : ℕ, 0 < n → fourierCoeff f n = (ellipticCoefficients E n : ℂ)) →
    ∀ (s : ℂ), 2 < s.re →
    riemannZeta (s - 1) *
        LSeries (fun n => (symmetricSquareCoefficients E n : ℂ)) s =
      (1 + (37 : ℂ) ^ (1 - s)) * riemannZeta (2 * s - 2) *
        LSeries (fun n => fourierCoeff f n ^ 2) s := by
  sorry

end OMA.S_mo_366787
