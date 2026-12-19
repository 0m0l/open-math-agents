import Mathlib

/-!
# Characteristic zero lifts of a mod 4 cusp form

Source: https://mathoverflow.net/questions/229101
Asker: N. Kumar

For every non-CM elliptic curve over the rationals with a cyclic rational 4-isogeny,
the general question asks for a characteristic-zero cuspidal eigenform of some
weight 2k with k > 1 and some level N′. Its coefficients should agree modulo 4
with those of the eigenform attached to the curve, for all indices coprime to
2NN′, where N is the conductor.

The opening sentence specifies the rational elliptic curve, its non-CM condition,
and its rational isogeny. The CM test uses the thirteen rational CM j-invariants.
See Table 1 of https://msp.org/ant/2017/11-5/ant-v11-n5-p02-p.pdf.
A cyclic subgroup of order four is rational exactly when the x-coordinate of a
generator is rational, since its two generators P and −P share that coordinate.

In the opening sentence, the eigenform corresponding to E at conductor N means
the normalized weight-two newform with the local Euler factors of E. We encode
newness by the absence of an eigenform with the same prime eigenvalues away from
both levels at a smaller level. By newform theory and strong multiplicity one,
the smallest level realizing that system of eigenvalues is the newform level.
Under modularity, the level of this attached newform is the conductor of E.

In the final sentence, cuspidal eigenform of level N′ means a normalized
simultaneous eigenform on Γ₀(N′) with trivial character. The Fourier coefficients
use q = exp(2πiz). The Hecke conditions use Tₚ when p does not divide the level
and Uₚ when p divides it, with their usual normalization on q-expansions.
In the displayed congruence, modulo 4 means divisibility by 4 in the ring of
algebraic integers, so the coefficient difference divided by 4 is integral over ℤ.

Not stated here: the fixed-weight-six question involving fE₄. Kumar singles out
the variable-weight question in the final comment.

For the numerical controls, we used the conductor-15 curve 15a7 and the
conductor-42 curve in Kumar's paper (https://arxiv.org/abs/1602.05745). We computed
the good-prime traces by counting points and used the Euler-factor recurrences
for composite indices. We compared these coefficients with the product expansion of the
weight-12, level-one discriminant modulo 4 at each eligible index through 200.
All 54 indices for conductor 15 and all 58 for conductor 42 agreed.
-/

namespace OMA.S_mo_229101

open UpperHalfPlane

abbrev LevelCuspForm (N : ℕ) (weight : ℤ) :=
  CuspForm (CongruenceSubgroup.Gamma0 N) weight

noncomputable def fourierCoefficient {N : ℕ} {weight : ℤ}
    (f : LevelCuspForm N weight) (n : ℕ) : ℂ :=
  (qExpansion 1 (f : ℍ → ℂ)).coeff n

def IsNormalizedEigenform {N : ℕ} {weight : ℤ} (f : LevelCuspForm N weight) : Prop :=
  fourierCoefficient f 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      fourierCoefficient f (p * n) +
        (if p ∣ n ∧ ¬ p ∣ N then (p : ℂ) ^ (weight - 1) *
          fourierCoefficient f (n / p) else 0) =
        fourierCoefficient f p * fourierCoefficient f n

def HasNoCM (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  E.j ∉ ([0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000, 16581375,
    -884736, -884736000, -147197952000, -262537412640768000] : List ℚ)

open scoped Classical in
def HasRationalCyclicFourIsogeny (E : WeierstrassCurve ℚ) : Prop :=
  let W := (E.baseChange (AlgebraicClosure ℚ)).toAffine
  ∃ (x : ℚ) (y : AlgebraicClosure ℚ) (h : W.Nonsingular (algebraMap ℚ _ x) y),
    addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h : W.Point) = 4

noncomputable def localEulerSeries (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    PowerSeries ℤ :=
  (E.baseChange ℚ_[p]).localPowerSeries ℤ_[p]

def IsAttachedEigenform (E : WeierstrassCurve ℚ) {N : ℕ}
    (f : LevelCuspForm N 2) : Prop :=
  0 < N ∧ IsNormalizedEigenform f ∧
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ),
      fourierCoefficient f (p ^ r) = ((localEulerSeries E p).coeff r : ℂ)) ∧
    ¬ ∃ (M : ℕ) (h : LevelCuspForm M 2),
      0 < M ∧ M < N ∧ IsNormalizedEigenform h ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ M * N → fourierCoefficient h p = fourierCoefficient f p

theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (f : LevelCuspForm N 2),
    HasNoCM E → HasRationalCyclicFourIsogeny E → IsAttachedEigenform E f →
    ∃ (k N' : ℕ) (g : LevelCuspForm N' (2 * (k : ℤ))),
      1 < k ∧ 0 < N' ∧ IsNormalizedEigenform g ∧
        ∀ n : ℕ, n.Coprime (2 * N * N') →
          IsIntegral ℤ ((fourierCoefficient g n - fourierCoefficient f n) / 4) := by
  sorry

end OMA.S_mo_229101
