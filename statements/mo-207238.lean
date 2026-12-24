import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.SlashActions

namespace OMA.S_mo_207238

open scoped ModularForm

/-- The congruence subgroup `Gamma_0(N)` embedded in `GL(2, R)`. -/
noncomputable def gamma0GL (N : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- The congruence subgroup `Gamma_1(N)` embedded in `GL(2, R)`. -/
noncomputable def gamma1GL (N : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- A weight-2 cusp form `f` on `Gamma_0(N)` is attached to an elliptic curve `E / Q` if
`N > 0` and the Fourier coefficients of `f` at infinity agree with the Hasse-Weil L-function
coefficients of `E` for all `n >= 1`. -/
def IsAttachedCuspForm (E : WeierstrassCurve ℚ) (N : ℕ)
    (f : CuspForm (gamma0GL N) 2) : Prop :=
  0 < N ∧ ∀ n : ℕ, 1 ≤ n →
    (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n = (E.LFunction n : ℂ)

/-- `f` is the normalized weight-2 newform of an elliptic curve `E / Q` of exact conductor `N`:
`f` is a weight-2 cusp form on `Gamma_0(N)` matching the Hasse-Weil L-function of `E`, and `N`
divides every level admitting such a cusp form. -/
def IsEllipticNewformOfConductor (E : WeierstrassCurve ℚ) (N : ℕ)
    (f : CuspForm (gamma0GL N) 2) : Prop :=
  IsAttachedCuspForm E N f ∧
    ∀ (M : ℕ) (g : CuspForm (gamma0GL M) 2), IsAttachedCuspForm E M g → N ∣ M

/-- An elliptic curve `E / Q` has potentially good reduction at a rational prime `p` if over
some number field `L` and some discrete valuation ring `R` with fraction field `L` whose
maximal ideal contains `p`, a minimal Weierstrass model of `E_L` over `R` has good reduction. -/
def HasPotentiallyGoodReductionAt (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : Algebra R L) (_ : IsFractionRing R L),
    (p : R) ∈ IsLocalRing.maximalIdeal R ∧
    ((E.baseChange L).minimal R).HasGoodReduction R

/-- A weight-2 cusp form `f` on `Gamma_0(N)` is `p`-minimal if it is not a twist away from `p`
of any weight-2 cusp form on `Gamma_1(M)` of level `M` dividing `N / p` by a Dirichlet
character of modulus `p`. -/
def IsPMinimal {N : ℕ} (f : CuspForm (gamma0GL N) 2) (p : ℕ) : Prop :=
  ¬ ∃ (M : ℕ) (g : CuspForm (gamma1GL M) 2) (χ : DirichletCharacter ℂ p),
      0 < M ∧ M ∣ N / p ∧
      ∀ n : ℕ, 1 ≤ n → Nat.Coprime n p →
        (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n =
          χ n * (UpperHalfPlane.qExpansion 1 (g : UpperHalfPlane → ℂ)).coeff n

/-- The width-1 cusp matrix `alpha = [[1, 0], [N / p, 1]]` in `SL(2, Z)`. -/
def widthOneCuspMatrix (N p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 0], ![((N / p : ℕ) : ℤ), 1]],
    (Matrix.det_fin_two_of (1 : ℤ) 0 ((N / p : ℕ) : ℤ) 1).trans
      ((sub_eq_self.mpr (zero_mul ((N / p : ℕ) : ℤ))).trans (mul_one (1 : ℤ)))⟩

/-- The first Fourier coefficient `a_1` of `f|[alpha]_2` in `f|[alpha](q) = sum_{n >= 1} a_n q^n`,
where `alpha = [[1, 0], [N / p, 1]]` and `q = exp(2 * pi * i * z)`. -/
noncomputable def firstCuspCoeff {N : ℕ} (f : CuspForm (gamma0GL N) 2) (p : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1
    ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] widthOneCuspMatrix N p)).coeff 1

/-- The `p`-th cyclotomic field `K = Q(zeta_p)` realized inside `C`. -/
noncomputable def cyclotomicSubfield (p : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))}

/-- A rational number `T` admits a prime factorization `T = p^k * prod_i q_i^{k_i}` with
each `q_i` prime and `q_i = 1 (mod p)` or `q_i = -1 (mod p)`. -/
def HasOnlyPAndPlusMinusOnePrimeFactors (p : ℕ) (T : ℚ) : Prop :=
  ∃ (k : ℤ) (m : ℕ) (q : Fin m → ℕ) (e : Fin m → ℤ),
    (∀ i : Fin m, Nat.Prime (q i) ∧
      ((q i : ℤ) ≡ 1 [ZMOD (p : ℤ)] ∨ (q i : ℤ) ≡ -1 [ZMOD (p : ℤ)])) ∧
    T = (p : ℚ) ^ k * ∏ i : Fin m, (q i : ℚ) ^ (e i)

/-
MathOverflow 207238 (Hao Chen):
Let E / Q be an elliptic curve of conductor N with associated weight-2 newform f, and let
p >= 5 be a prime with p^2 | N such that f is p-minimal and E has potentially good reduction
at p. For alpha = [[1, 0], [N / p, 1]], write f|[alpha](q) = sum_{n >= 1} a_n q^n, so
a_1 in K = Q(zeta_p), and set T = Norm_{K / Q}(a_1). Does T always have a factorization
T = p^k * prod_i q_i^{k_i} where every prime q_i satisfies q_i = +-1 (mod p)?
-/
theorem main :
    ∀ (E : WeierstrassCurve ℚ) (N : ℕ) (f : CuspForm (gamma0GL N) 2) (p : ℕ)
      (a₁ : cyclotomicSubfield p),
      E.IsElliptic →
      IsEllipticNewformOfConductor E N f →
      Nat.Prime p →
      5 ≤ p →
      p ^ 2 ∣ N →
      HasPotentiallyGoodReductionAt E p →
      IsPMinimal f p →
      (a₁ : ℂ) = firstCuspCoeff f p →
      HasOnlyPAndPlusMinusOnePrimeFactors p (Algebra.norm ℚ a₁) := by
  sorry

end OMA.S_mo_207238
