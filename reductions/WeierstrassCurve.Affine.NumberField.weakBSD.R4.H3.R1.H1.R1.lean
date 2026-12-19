import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H1
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The lower dyadic ratio bound: a non-vanishing statement plus one inequality

The step asks that `2 ^ rank * ‖L (z (n + 1))‖ / ‖L (z n)‖ ≥ 1 / 3` for infinitely many `n`, where
`z n = 1 + 2⁻ⁿ`. This hides two statements of a different nature.

* `H1`: the continuation `L` is not locally zero at `1`, that is, its order there is finite. This is
  analysis only: `L` agrees with the L-series for `Re s > 3 / 2`, that series converges absolutely
  there and is not identically zero, and the order of a meromorphic function on the connected plane
  is infinite either everywhere or nowhere.
* `H2`: if the order of `L` at `1` is the integer `m`, then `m ≤ rank + 1`. This is the arithmetic
  content (one half of the Birch and Swinnerton-Dyer equality, up to one unit).

Given both, the ratio tends to `2 ^ (rank - m) ≥ 1 / 2` by the lemma `ratio_limit` of the parent
reduction, so it is eventually at least `1 / 3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1

open Filter WeierstrassCurve
open scoped Topology

/-- A meromorphic continuation of the L-series is not locally zero at `1`. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

/-- The order of vanishing at `1` exceeds the rank by at most one. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (h1 K E L hL)
  have hle := h2 K E L hL m hm.symm
  have ht := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.ratio_limit (hL.1 1)
    hm.symm (Module.finrank ℤ E.Point)
  have hlow : (1 / 3 : ℝ) < (2 : ℝ) ^ ((Module.finrank ℤ E.Point : ℤ) - m) :=
    (by norm_num : (1 / 3 : ℝ) < (2 : ℝ) ^ (-1 : ℤ)).trans_le
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact ((ht.eventually_const_lt hlow).mono fun n hn => hn.le).frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1
