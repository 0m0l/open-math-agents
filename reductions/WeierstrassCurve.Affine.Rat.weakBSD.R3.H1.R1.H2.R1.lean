import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.H2.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil L-series summability for Re(s) > 3/2 into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve NumberField IsDedekindDomain
open scoped Topology BigOperators WeierstrassCurve.Affine NumberField

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
    (E.j = 0 ∨ E.j = 1728) → 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
    E.j ≠ 0 → E.j ≠ 1728 → 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 E _ s hs
  by_cases hj0 : E.j = 0
  · exact h1 E s (Or.inl hj0) hs
  by_cases hj1728 : E.j = 1728
  · exact h1 E s (Or.inr hj1728) hs
  exact h2 E s hj0 hj1728 hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R1_H2_R1
