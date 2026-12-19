import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2

-- Reduction EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1.R2.H2.R1 of step EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1.R2.H2
-- Credit: @rhadbangto

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

/-- **Weak Mordell–Weil** over `ℚ`: for every rational elliptic curve `E`, the quotient
`E(ℚ) / 5E(ℚ)` is finite. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Finite (E.toWeierstrass.Point ⧸
    LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point))

/-- **Bhargava–Shankar Theorem 1**: when rational elliptic curves are ordered by naïve height,
the asymptotic average of `|E(ℚ)/5E(ℚ)|` is at most `6 + ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H, (Nat.card (E.1.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ)) /
      (heightLE H).ncard ≤ 6 + ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1
