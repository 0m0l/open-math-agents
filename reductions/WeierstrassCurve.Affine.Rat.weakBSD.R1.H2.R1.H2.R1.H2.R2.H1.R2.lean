import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
Reduction `.R2` of the continuation step
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1`.

The parent step asks for a meromorphic continuation of the Hasse–Weil
`L`-function of every elliptic curve over `ℚ`.  The two hypotheses separate
modularity from analytic continuation:

* `H1` (modularity): every rational elliptic curve has a weight-two cusp form
  on some `Γ₀(N)` whose `q`-expansion coefficients match all `E.LFunction n`.
* `H2` (matching-form Hecke continuation): whenever such a matching cusp form
  exists, the Hasse–Weil `L`-function admits a meromorphic continuation.

The assembly combines the modular form supplied by `H1` with the continuation
statement `H2`; neither hypothesis alone yields the parent.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1
-- Builds on proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean (lefttosolve main).
-- Credit: @MBimrose

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2

open WeierstrassCurve.Affine UpperHalfPlane

/-- Modularity input: existence of a weight-two cusp form on `Γ₀(N)` matching
all Hasse–Weil coefficients of every rational elliptic curve. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (_ : 0 < N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      ∀ n : ℕ, 1 ≤ n →
        (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n = (E.LFunction n : ℂ)

/-- Matching-form Hecke-continuation input: a normalized matching cusp form
yields a meromorphic continuation of the Hasse–Weil `L`-function. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    0 < N →
    (∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n = (E.LFunction n : ℂ)) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Assembly of the continuation step from modularity and matching-form
Hecke continuation. -/
theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro hmod hcont E hE
  obtain ⟨N, hN, f, hcoeff⟩ := hmod E
  exact hcont E N f hN hcoeff

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2
