import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order

/-! Use an entire representative to separate the known low analytic order case from
higher-order Taylor vanishing and nonvanishing. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H2
-- Credit: @theopavlove

open WeierstrassCurve Filter
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1

/-- Analytic continuation over the rationals, supplied classically by modularity. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], ∃ F : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E F

/-- The Gross–Zagier–Kolyvagin rank comparison in analytic orders zero and one. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F → analyticOrderAt F 1 < 2 →
    meromorphicOrderAt F 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

/-- In the high-order case, the Taylor coefficients below the point rank vanish. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F → 2 ≤ analyticOrderAt F 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
    ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j F 1 = 0

/-- Independently, some Taylor coefficient at or below the point rank is nonzero. -/
def H4 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F → 2 ≤ analyticOrderAt F 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
    ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point ∧ iteratedDeriv j F 1 ≠ 0

/-- Meromorphic continuation fixes the punctured germ, not the value at a removable singularity. -/
theorem order_eq_of_continuations {E : WeierstrassCurve ℚ} {L F : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hF : HasseWeil.HasAnalyticContinuation E F) :
    meromorphicOrderAt L 1 = meromorphicOrderAt F 1 := by
  have hd : Meromorphic (L - F) := hL.1.sub (fun z ↦ (hF.1 z).meromorphicAt)
  have hor : meromorphicOrderAt (L - F) (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hN : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), (3 / 2 : ℝ) < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr ((hL.2 z hz).trans (hF.2 z hz).symm)
  have hzero : meromorphicOrderAt (L - F) 1 = ⊤ := by
    by_contra hn
    exact (hd.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ (2 : ℂ)) hn) hor
  apply meromorphicOrderAt_congr
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzero] with z hz
  exact sub_eq_zero.mp hz

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1.H2 := by
  intro continuation low vanishes nonzero E _ L hL V hV
  obtain ⟨F, hF⟩ := continuation E
  rw [order_eq_of_continuations hL hF]
  by_cases h : analyticOrderAt F 1 < 2
  · exact low E F hF h
  have hz := vanishes E F hF (le_of_not_gt h) hV
  obtain ⟨j, hj, hn⟩ := nonzero E F hF (le_of_not_gt h) hV
  have hjr : j = Module.finrank ℤ E.Point :=
    eq_of_le_of_not_lt hj (fun hlt ↦ hn (hz j hlt))
  subst j
  have horder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF.1 1)).mpr ⟨hz, hn⟩
  rw [(hF.1 1).meromorphicOrderAt_eq, horder]
  rfl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1
