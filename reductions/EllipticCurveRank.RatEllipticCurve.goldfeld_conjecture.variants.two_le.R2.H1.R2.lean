import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2
import Mathlib

/-!
Step H1 of `two_le.R2` from Smith's 2-Selmer corank theorem.

[Smith2025] Theorem 1.1: 100% of the quadratic twists have `2^inf`-Selmer corank at most 1, and
the Mordell-Weil rank is at most that corank (equation (1.1) there). Hence the squarefree twists
of rank at least 2 have density 0. The two hypotheses below are that statement split by the sign
of the twist index: each follows from the sign-free form over all `d` by monotonicity, because
the squarefree indices of a single sign have density at most `1/2` among all indices `|d| <= H`.
Only the density-0 statement is needed, not the exact `1/2 + 1/2` split of the corank counts.
-/

open EllipticCurveRank Filter

open scoped Topology

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R2

/-- Smith's 2-Selmer corank bound, positive twists: the positive squarefree `d` whose
`2^inf`-Selmer corank (Mordell-Weil rank plus the corank of the 2-primary Tate-Shafarevich
group) is at least 2 have density 0. -/
def H1 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 0 < d ∧
      2 ≤ Module.finrank ℤ (E.quadraticTwist d).Point +
        Nat.log 2 (Nat.card {x : (E.quadraticTwist d).tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : (E.quadraticTwist d).tateShafarevich,
            (2 ^ j : ℕ) • y = x})}.ncard : ℝ) / (H : ℝ)) atTop (𝓝 0)

/-- Smith's 2-Selmer corank bound, negative twists: the negative squarefree `d` whose
`2^inf`-Selmer corank is at least 2 have density 0. -/
def H2 : Prop := ∀ E : RatEllipticCurve, Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ d < 0 ∧
      2 ≤ Module.finrank ℤ (E.quadraticTwist d).Point +
        Nat.log 2 (Nat.card {x : (E.quadraticTwist d).tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : (E.quadraticTwist d).tateShafarevich,
            (2 ^ j : ℕ) • y = x})}.ncard : ℝ) / (H : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2.H1 := by
  intro h1 h2 E
  let c : ℤ → ℕ := fun d ↦ Module.finrank ℤ (E.quadraticTwist d).Point +
    Nat.log 2 (Nat.card {x : (E.quadraticTwist d).tateShafarevich //
      (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : (E.quadraticTwist d).tateShafarevich,
        (2 ^ j : ℕ) • y = x})
  let P : ℕ → Set ℤ := fun H ↦ {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 0 < d ∧ 2 ≤ c d}
  let N : ℕ → Set ℤ := fun H ↦ {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ d < 0 ∧ 2 ≤ c d}
  let S : ℕ → Set ℤ := fun H ↦ {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ E.twistRank d}
  have hc : ∀ d : ℤ, E.twistRank d ≤ c d := fun d ↦ Nat.le_add_right _ _
  have hP : Tendsto (fun H : ℕ ↦ ((P H).ncard : ℝ) / (H : ℝ)) atTop (𝓝 0) := h1 E
  have hN : Tendsto (fun H : ℕ ↦ ((N H).ncard : ℝ) / (H : ℝ)) atTop (𝓝 0) := h2 E
  have hsum : Tendsto (fun H : ℕ ↦
      (((P H).ncard : ℝ) + ((N H).ncard : ℝ)) / (2 * (H : ℝ))) atTop (𝓝 0) := by
    have h := (hP.add hN).div_const 2
    simp only [add_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hH0 : (H : ℝ) ≠ 0 := by
      have : H ≠ 0 := by omega
      exact_mod_cast this
    field_simp <;> ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun H ↦ by positivity
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hfin : (RatEllipticCurve.twistIndexLE H).Finite :=
      (Set.finite_Icc (-(H : ℤ)) H).subset fun d hd ↦ abs_le.mp hd.2
    have hPA : (P H).Finite := hfin.subset fun d hd ↦ hd.1
    have hNA : (N H).Finite := hfin.subset fun d hd ↦ hd.1
    have hsub : S H ⊆ P H ∪ N H := by
      intro d hd
      obtain ⟨hmem, hsq, hge⟩ := hd
      have hge' : 2 ≤ c d := (hc d).trans' hge
      have habs := abs_le.mp hmem.2
      rcases lt_or_gt_of_ne hmem.1 with hlt | hgt
      · exact Or.inr ⟨hmem, hsq, hlt, hge'⟩
      · exact Or.inl ⟨hmem, hsq, hgt, hge'⟩
    have hcard : (S H).ncard ≤ (P H).ncard + (N H).ncard :=
      (Set.ncard_le_ncard hsub (hPA.union hNA)).trans (Set.ncard_union_le _ _)
    have hcast : ((S H).ncard : ℝ) ≤ ((P H).ncard : ℝ) + ((N H).ncard : ℝ) := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < 2 * (H : ℝ) := by positivity
    exact div_le_div_of_nonneg_right hcast hpos.le

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R2
