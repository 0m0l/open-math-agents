import Mathlib
noncomputable section
namespace OMA.S_mo_122037
open WeierstrassCurve WeierstrassCurve.Affine
namespace MO122037
variable {K : Type} [Field K] {W : WeierstrassCurve.Affine K}
open PowerSeries

/-- In the parameter t = -x/y put v = t²x. The curve equation is
v²(v-1) + t * tailTerm W v = 0. -/
def tailTerm (W : WeierstrassCurve.Affine K) (v : PowerSeries K) :=
  (C W.a₁ + C W.a₂ * X) * v^2 +
  (C W.a₃ * X^2 + C W.a₄ * X^3) * v + C W.a₆ * X^5

def inc (K : Type) [Field K] : PowerSeries K →+* LaurentSeries K :=
  algebraMap _ _

def constL (K : Type) [Field K] : K →+* LaurentSeries K :=
  (inc K).comp C

def t (K : Type) [Field K] := inc K X

variable [DecidableEq K]
def ptIdeal (P : W.Point) : Ideal W.CoordinateRing :=
  match P with
  | .zero => 1
  | .some x y _ => CoordinateRing.XYIdeal W x (Polynomial.C y)

def num (P Q : W.Point) : W.CoordinateRing :=
  match P, Q with
  | .some a b _, .some c d _ =>
      if a = c ∧ b = W.negY c d then CoordinateRing.XClass W c
      else CoordinateRing.YClass W (linePolynomial a b (W.slope a c b d))
  | _, _ => 1

def den (P Q : W.Point) : W.CoordinateRing :=
  match P, Q with
  | .some a b _, .some c d _ =>
      if a = c ∧ b = W.negY c d then 1
      else CoordinateRing.XClass W (W.addX a c (W.slope a c b d))
  | _, _ => 1

def wt (P : W.Point) : ℕ :=
  match P with
  | .zero => 0
  | .some .. => 1

def vertical (v : PowerSeries K) (a : K) := v - C a * X^2

/-- Each factor with its pole at infinity removed. -/
def factor (v : PowerSeries K) (P Q : W.Point) : PowerSeries K :=
  match P, Q with
  | .some a b _, .some c d _ =>
      if a = c ∧ b = W.negY c d then vertical v c
      else
        let m := W.slope a c b d
        (-v - (C m * vertical v a * X + C b * X^3)) *
          (vertical v (W.addX a c m))⁻¹
  | _, _ => 1

def chain (g : W.Point → W.Point → W.CoordinateRing) (P : W.Point) (n : ℕ) :=
  ∏ i ∈ Finset.range n, g (i • P) P

def expansion (v : PowerSeries K) (P : W.Point) (n : ℕ) :=
  ∏ i ∈ Finset.range n, factor v (i • P) P

/-- Substitution on the affine coordinate ring. -/
def IsChart (v : PowerSeries K) (ρ : W.CoordinateRing →+* LaurentSeries K) : Prop :=
  ∀ p : Polynomial (Polynomial K), ρ (CoordinateRing.mk W p) =
    p.eval₂ (Polynomial.eval₂RingHom (constL K) (inc K v / t K ^ 2))
      (-inc K v / t K ^ 3)

end MO122037
open MO122037
/-- Valid over any field, with no restriction on reduction or the other torsion points.
The ideal equality records the affine divisor. The unit power series and exact
power of t record the order at the omitted point. The rational expression
is given with its denominator cleared, so it also specifies a regular affine
representative at points where intermediate lines vanish. -/
theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    [W.IsElliptic] (P : W.Point) (n : ℕ), n • P = 0 →
    ∃ (f : W.CoordinateRing) (v : PowerSeries K)
      (ρ : W.CoordinateRing →+* LaurentSeries K),
      chain den P n ≠ 0 ∧ chain den P n * f = chain num P n ∧
      ptIdeal P ^ n = Ideal.span {f} ∧
      PowerSeries.constantCoeff v = 1 ∧
      (∀ j : ℕ, PowerSeries.coeff (j+1) v =
        -PowerSeries.coeff j (tailTerm W v * (v⁻¹)^2)) ∧
      IsChart v ρ ∧ IsUnit (expansion v P n) ∧
      ρ f = inc K (expansion v P n) / t K ^ (n * wt P) := by sorry
end OMA.S_mo_122037
