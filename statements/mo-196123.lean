import Mathlib

/-!
# Power series which are $p$-adic modular forms for all $p$

Source: https://mathoverflow.net/questions/196123
Credit: @bufoproover

Let $k$ be an integer and let $f(q) \in \mathbb Q \otimes \mathbb Z[[q]]$.
Suppose that for every prime $p$, the series $f(q)$ is the $q$-expansion of a
$p$-adic modular form of weight $k$ and level $1$. The source calls the
space of these series $\mathcal M_k$ and their graded sum $\mathcal M$.
The holomorphic part of a nearly holomorphic modular form defined over
$\mathbb Q$ gives a quasimodular form whose expansion lies in $\mathcal M$.
Must every series in $\mathcal M_k$ arise in this way in weight $k$?

The tensor product is represented by rational formal power series with one
positive integer denominator clearing all coefficients, including the
constant coefficient. Level $1$ means the full modular group
$\mathrm{SL}_2(\mathbb Z)$, with $q=\exp(2\pi i\tau)$ at infinity.

For each prime $p$, including $2$, the $p$-adic condition is in the sense of
Serre: there is a sequence of rational $q$-expansions of classical
holomorphic level-one modular forms of integer weights $w_i$. For every
nonnegative precision $m$, eventually $w_i$ is congruent to $k$ modulo
$(p-1)p^m$, and the $p$-adic norm of the difference of coefficients is at
most $p^{-m}$ simultaneously for every exponent $n \ge 0$. Both the
sequence index and the coefficient index start at zero.

An affirmative answer means that $f$ is a rational polynomial in the
normalized series $E_2,E_4,E_6$, with every nonzero monomial of weighted
degree $k$ for weights $2,4,6$, respectively. Each series has constant
coefficient $1$, and for $n \ge 1$ its coefficient is respectively
$-24\sigma_1(n)$, $240\sigma_3(n)$, or $-504\sigma_5(n)$, where
$\sigma_j(n)$ sums the $j$th powers of the positive divisors of $n$.
The zero polynomial is allowed in every weight.
-/

namespace OMA.S_mo_196123

def HasCommonDenominator (f : PowerSeries ℚ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ z : ℤ,
    (D : ℚ) * PowerSeries.coeff n f = (z : ℚ)

def IsClassicalExpansion (w : ℤ) (g : PowerSeries ℚ) : Prop :=
  ∃ F : ModularForm
      (Matrix.SpecialLinearGroup.mapGL ℝ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →*
          Matrix.GeneralLinearGroup (Fin 2) ℝ).range w,
    PowerSeries.map (Rat.castHom ℂ) g =
      UpperHalfPlane.qExpansion 1 (F : UpperHalfPlane → ℂ)

def IsPadicModularExpansion (p : ℕ) (k : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∃ (w : ℕ → ℤ) (g : ℕ → PowerSeries ℚ),
    (∀ i : ℕ, IsClassicalExpansion (w i) (g i)) ∧
    ∀ m : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      Int.ModEq (((p - 1) * p ^ m : ℕ) : ℤ) (w i) k ∧
      ∀ n : ℕ,
        padicNorm p (PowerSeries.coeff n (g i) - PowerSeries.coeff n f) ≤
          ((p : ℚ) ^ m)⁻¹

noncomputable def eisensteinExpansion (j : ℕ) (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else c * ((ArithmeticFunction.sigma j) n : ℚ)

def IsQuasimodularExpansion (k : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℚ,
    MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℤ) P k ∧
    MvPolynomial.aeval
      (![eisensteinExpansion 1 (-24), eisensteinExpansion 3 240,
          eisensteinExpansion 5 (-504)] : Fin 3 → PowerSeries ℚ) P = f

theorem main :
    ∀ (k : ℤ) (f : PowerSeries ℚ),
      HasCommonDenominator f →
      (∀ p : ℕ, Nat.Prime p → IsPadicModularExpansion p k f) →
      IsQuasimodularExpansion k f := by
  sorry

end OMA.S_mo_196123
