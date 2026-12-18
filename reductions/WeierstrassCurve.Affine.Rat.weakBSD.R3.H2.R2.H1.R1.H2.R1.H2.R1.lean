import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical NumberField
-- Gross–Zagier: the simple base-change zero gives a non-torsion Heegner point.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
  meromorphicOrderAt U 1 = 1 → ∃ P : (E.baseChange K).Point, ¬ IsOfFinAddOrder P

-- Quadratic Galois descent sends the trace of a point to the base field.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ∃ c : K ≃ₐ[ℚ] K,
    ∀ P : (E.baseChange K).Point, ∃ Q : E.Point,
      Affine.Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K) Q =
        Affine.Point.map (W' := E) c.toAlgHom P + P

-- exact-bsd:Theorem 2.3 in analytic rank zero.
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 → Finite E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1.H2 := by
  intro hgz htr hfin E _ K _ _ _ _ hd hi hs L U hL h0 hU h1
  obtain ⟨P,hP⟩ := hgz E K hd hi hs U hU h1
  obtain ⟨c,hc⟩ := htr E K hd
  obtain ⟨Q,hQ⟩ := hc P
  haveI := hfin E L hL h0
  refine ⟨c,P,hP,?_⟩
  rw [← hQ]
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite Q)
  let φ : E.Point →+ (E.baseChange K).Point := Affine.Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  exact (φ.map_nsmul n Q).symm.trans ((congrArg φ hz).trans φ.map_zero)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1
