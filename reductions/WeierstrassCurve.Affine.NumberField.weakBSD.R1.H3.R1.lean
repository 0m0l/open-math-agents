import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3
-- Credit: @KimChi-1226

/-!
# Splitting analytic-rank vs 2^∞-Selmer corank over number fields via Euler normalization

Splits `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3` into three independent mathematical
inputs over `Type 0` number fields `K`:

* `H1`: Hasse-Weil analytic continuation (`HasAnalyticContinuation E L`).
* `H2`: absolute convergence of `E.LFunction` on `Re s > 3/2` (a classical theorem via Hasse's
  bound and Dedekind zeta convergence, independently closable without BSD).
* `H3`: Taylor-derivative order matches the eventual `2 ^ a` growth of `D n * s n` for every
  analytic continuation `L` and exact vanishing order `a : ℕ` at `s = 1`.

Inside `main`, we prove without `sorry`:
1. Unconditional multiplicativity of every local Euler factor `W.localEulerFactor R` (prime-power
   cardinality when `ResidueField R` is finite; `ofPowerSeries 0 = 1` when infinite), hence
   `E.LFunction 1 = 1` for every elliptic curve `E` over every number field `K`.
2. From `H1` and `H2`, `L (x : ℂ) → 1` as `x → +∞` via `LSeries.tendsto_atTop`, so `L ≠ 0`.
3. By the identity theorem for entire functions (`analyticOrderAt_eq_top_iff_eq_zero`), `L` has a
   finite natural order `a : ℕ` at `s = 1`, which gives both `meromorphicOrderAt L 1 = a` and the
   exact Taylor vanishing criteria feeding `H3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1

open Complex Filter
open scoped Topology

/-- Hasse-Weil analytic continuation over `Type 0` number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Absolute convergence of the Hasse-Weil L-series on `Re s > 3/2` over `Type 0` number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Exact Taylor-derivative order at `s = 1` matches the `2^∞`-Selmer growth exponent over
`Type 0` number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    ∀ a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j L 1 = 0) →
      iteratedDeriv a L 1 ≠ 0 →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hq _ hconst
  · have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hq0 : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hq0]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) =
        (1 : ArithmeticFunction ℤ) := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmult : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))
  exact hmult.map_one

lemma analytic_continuation_ne_zero {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation W L)
    (hconv : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s) :
    L ≠ 0 := by
  have hsum2 : LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) (2 : ℂ) :=
    hconv 2 (by norm_num)
  have habsc : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (W.LFunction n : ℂ)) < ⊤ :=
    lt_of_le_of_lt hsum2.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have htend_ser : Tendsto (fun x : ℝ ↦ LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) (x : ℂ))
      atTop (𝓝 ((W.LFunction 1 : ℂ))) := LSeries.tendsto_atTop habsc
  rw [LFunction_apply_one W, Int.cast_one] at htend_ser
  have htend_L : Tendsto (fun x : ℝ ↦ L (x : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    refine htend_ser.congr' ?_
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    exact (hL.2 (x : ℂ) (by simpa using hx)).symm
  intro hzero
  rw [hzero] at htend_L
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique tendsto_const_nhds htend_L
  exact zero_ne_one h01

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H3 := by
  intro hcont hconv hselmer K _ _ _ E _
  obtain ⟨L, hL⟩ := hcont K E
  have hne : L ≠ 0 := analytic_continuation_ne_zero E hL (hconv K E)
  have hord_ne_top : analyticOrderAt L 1 ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) hL.1).mp hne
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  have ha_eq : analyticOrderAt L 1 = (a : ℕ∞) := ha.symm
  obtain ⟨hlow, ha_ne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.1 1)).mp ha_eq
  have hmero : meromorphicOrderAt L 1 = (a : ℕ) := by
    rw [(hL.1 1).meromorphicOrderAt_eq, ha_eq]
    rfl
  obtain ⟨N, hN⟩ := hselmer K E L hL a hlow ha_ne
  exact ⟨L, a, hL.hasMeromorphicContinuation, hmero, N, hN⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1
