import Mathlib

/-!
# Cut-and-join equations for double Hurwitz numbers with several completed cycles

Source: https://mathoverflow.net/questions/366918
Conventions and one-parameter case: https://arxiv.org/abs/1103.3120
(Shadrin, Spitz and Zvonkine, Definitions 2.2 and 2.5 and Theorems 5.2 and 5.3).

For any finite list of spins r_i, the disconnected generating series with the wedge insertion
exp(∑_i β_i F_{r_i+1}) satisfies ∂H/∂β_i = Q_{r_i+1} H for every i. Here Q acts on the
first ramification alphabet. There is one formal parameter for each list position, even if
two spins agree. The empty list gives no equations.

We use symmetric polynomials in two alphabets x and y, with d variables each in the
degree-d sector. The Frobenius Schur expansion gives the series as the sum over λ ⊢ d
of s_λ(x) s_λ(y) exp(∑_i β_i p_{r_i+1}(λ)/(r_i+1)!). For the post's wedge normalization,
the power sums of these alphabets represent p_j/h and q_j/h. The paper uses h = 1.
The equal-degree sectors comprise the whole series. No fixed genus is imposed on the
series, which sums over all completed-cycle multiplicities. For positive degree both
ramification profiles are nonempty. Degree zero also gives the constant vacuum term.

We represent s_λ by the alternant with exponents λ_j + d - j divided by the staircase
alternant, using one-based j. In these coordinates Q_k acts on a polynomial numerator
by the shifted Euler operator
  (∑_j (x_j ∂/∂x_j - d + 1/2)^k - ∑_j (-j + 1/2)^k) / k!,
then divides by the same staircase factors. This is the completed cut-and-join
operator of Theorem 5.2 in the Schur realization: multiplication by the completed
cycle has eigenvalue p_k(λ)/k! on the λ Schur component. The numerator operator below
is specified on all monomials independently of the series.

The formal derivative is stated coefficientwise. Its coefficient at multi-index a
is (a_i + 1) times the series coefficient at a with coordinate i increased by one.
-/

namespace OMA.S_mo_366918

open scoped BigOperators

abbrev Variables (d : ℕ) := Fin d ⊕ Fin d

abbrev Exponents (d : ℕ) := Variables d →₀ ℕ

abbrev Poly (d : ℕ) := MvPolynomial (Variables d) ℚ

/-- The entries of the alternant exponent vector, padded to d rows. -/
def partitionExponent {d : ℕ} (lam : Nat.Partition d) (j : Fin d) : ℕ :=
  ((lam.parts.sort (· ≥ ·))[j.val]?.getD 0) + (Fin.rev j).val

/-- The product of two alternants uses independently permuted versions of the same exponent vector. -/
noncomputable def pairExponent {d : ℕ} (e : Fin d → ℕ)
    (σ τ : Equiv.Perm (Fin d)) : Exponents d :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (e ∘ σ) (e ∘ τ))

noncomputable def pairAlternant {d : ℕ} (e : Fin d → ℕ) : Poly d :=
  ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
    MvPolynomial.monomial (pairExponent e σ τ)
      ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℚ)

noncomputable def staircaseDenominator (d : ℕ) : Poly d :=
  pairAlternant fun j => (Fin.rev j).val

/-- The shifted Euler weight, with the vacuum weight subtracted.
The exponent vector contains the staircase shift already. -/
def shiftedWeight {d : ℕ} (k : ℕ) (e : Fin d → ℕ) : ℚ :=
  ((∑ j : Fin d, ((e j : ℚ) - d + 1 / 2) ^ k) -
    ∑ j : Fin d, (-(j.val : ℚ) - 1 / 2) ^ k) / k.factorial

def completedCycleValue {d : ℕ} (k : ℕ) (lam : Nat.Partition d) : ℚ :=
  shiftedWeight k (partitionExponent lam)

/-- Cut-and-join on the polynomial after clearing the staircase denominators. -/
noncomputable def cutAndJoin {d : ℕ} (k : ℕ) : Poly d →ₗ[ℚ] Poly d :=
  (Finsupp.lsum ℚ fun e : Exponents d =>
    shiftedWeight k (fun j => e (Sum.inl j)) • (MvPolynomial.monomial e : ℚ →ₗ[ℚ] Poly d)).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- Coefficient of β^a after multiplication by the two staircase denominators. -/
noncomputable def seriesNumerator (d : ℕ) {m : ℕ} (r a : Fin m → ℕ) : Poly d :=
  ∑ lam : Nat.Partition d,
    (∏ j : Fin m, completedCycleValue (r j + 1) lam ^ a j / ((a j).factorial : ℚ)) •
      pairAlternant (partitionExponent lam)

noncomputable def divideStaircases {d : ℕ} (P : Poly d) : FractionRing (Poly d) :=
  algebraMap (Poly d) (FractionRing (Poly d)) P /
    algebraMap (Poly d) (FractionRing (Poly d)) (staircaseDenominator d)

theorem main :
  ∀ d : ℕ,
    staircaseDenominator d ≠ 0 ∧
    ∀ (m : ℕ) (r a : Fin m → ℕ) (i : Fin m),
      ((a i : ℚ) + 1) •
        divideStaircases (seriesNumerator d r (Function.update a i (a i + 1))) =
      divideStaircases (cutAndJoin (r i + 1) (seriesNumerator d r a)) := by
  sorry

end OMA.S_mo_366918
