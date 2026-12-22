import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits Selmer growth lower bound over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators WeierstrassCurve.Affine

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, (∀ j < k, iteratedDeriv j L 1 = 0) →
    ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^k)^n)

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
  HasseWeil.HasAnalyticContinuation E L →
  let X := fun n : ℕ ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∀ k : ℕ, (∀ j < k, iteratedDeriv j L 1 = 0) →
    ¬ Summable (fun n : ℕ ↦ (X n : ℝ) / ((2 : ℝ)^k)^n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H2 := by
  intro h1 h2 E _ L
  by_cases hj0 : E.j = 0
  · exact h1 E L (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E L (Or.inr hj1728)
  exact h2 E L hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1_H2_R1
