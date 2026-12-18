import OMAStatements.S_mo_267841

namespace OMA.P_mo_267841

open Filter Topology
open OMA.S_mo_267841
open scoped ENNReal

noncomputable section

private def coeff (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n)

private theorem qPoch_succ (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) :=
  Finset.prod_range_succ _ _

private theorem q_factors_ne_one {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : q * q ^ n ≠ 1 := by
  intro h
  have hn : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hl : ‖q‖ * ‖q‖ ^ n < 1 :=
    (mul_le_of_le_one_right (norm_nonneg q) hn).trans_lt hq
  simp only [← norm_pow, ← norm_mul, h, norm_one, lt_self_iff_false] at hl

private theorem coeff_recurrence {a b c q : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (n : ℕ) :
    (1 - c * q ^ n) * (1 - q * q ^ n) * coeff a b c q (n + 1) =
      (1 - a * q ^ n) * (1 - b * q ^ n) * coeff a b c q n := by
  simp only [coeff, qPoch_succ]
  rw [← mul_div_assoc]
  calc
    _ = ((1 - c * q ^ n) * (1 - q * q ^ n)) *
          ((1 - a * q ^ n) * (1 - b * q ^ n) * (qPoch a q n * qPoch b q n)) /
        (((1 - c * q ^ n) * (1 - q * q ^ n)) * (qPoch c q n * qPoch q q n)) := by ac_rfl
    _ = _ := by
      rw [mul_div_mul_left _ _
        (mul_ne_zero (sub_ne_zero.mpr (hc n).symm) (sub_ne_zero.mpr (q_factors_ne_one hq n).symm)),
        mul_div_assoc]

private theorem summable_q_factors (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
  simpa only [norm_neg, norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

private theorem qPoch_tendsto (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (qPoch a q) atTop (𝓝 (∏' n : ℕ, (1 - a * q ^ n))) := by
  change Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - a * q ^ i)) atTop _
  simpa only [← sub_eq_add_neg] using
    (multipliable_one_add_of_summable (summable_q_factors a hq)).tendsto_prod_tprod_nat

private theorem qPoch_limit_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ n : ℕ, a * q ^ n ≠ 1) : (∏' n : ℕ, (1 - a * q ^ n)) ≠ 0 := by
  simpa only [← sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable
      (fun i => show 1 + -(a * q ^ i) ≠ 0 from sub_ne_zero.mpr (ha i).symm)
      (summable_q_factors a hq)

private theorem phi_powerSeries {a b c q : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) :
    HasFPowerSeriesOnBall (phi21 a b c q)
      (FormalMultilinearSeries.ofScalars ℂ (coeff a b c q)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (coeff a b c q)
  have hlim := ((qPoch_tendsto a hq).mul (qPoch_tendsto b hq)).div
    ((qPoch_tendsto c hq).mul (qPoch_tendsto q hq))
    (mul_ne_zero (qPoch_limit_ne_zero hq hc) (qPoch_limit_ne_zero hq (q_factors_ne_one hq)))
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    simpa only [ENNReal.coe_one] using
      p.le_radius_of_tendsto (r := 1) (by
        simpa [p, coeff, FormalMultilinearSeries.ofScalars_norm] using hlim.norm)
  have heq : p.sum = phi21 a b c q := by
    funext z
    change FormalMultilinearSeries.ofScalarsSum (coeff a b c q) z = _
    simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, coeff, phi21]
  rw [← heq]
  exact ⟨hr, zero_lt_one, fun hz => by
    rw [zero_add]
    exact p.hasSum (lt_of_lt_of_le hz hr)⟩

private theorem mem_unit_eball {z : ℂ} (hz : ‖z‖ < 1) : z ∈ Metric.eball (0 : ℂ) 1 := by
  simpa only [Metric.mem_eball, ← ENNReal.ofReal_one, edist_lt_ofReal, dist_zero_right] using hz

private theorem phi_hasSum {a b c q z : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hz : ‖z‖ < 1) :
    HasSum (fun n => coeff a b c q n * z ^ n) (phi21 a b c q z) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    (phi_powerSeries (a := a) (b := b) hq hc).hasSum (mem_unit_eball hz)

private theorem norm_mul_q_lt_one {q w : ℂ} (hq : ‖q‖ ≤ 1) (hw : ‖w‖ < 1) :
    ‖q * w‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg w) hq).trans_lt hw

private theorem weighted_hasSum {a b c q z : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hz : ‖z‖ < 1) (d e f : ℂ) :
    HasSum (fun n => (d + e * q ^ n + f * (q ^ 2) ^ n) * coeff a b c q n * z ^ n)
      (d * phi21 a b c q z + e * phi21 a b c q (q * z) + f * phi21 a b c q (q ^ 2 * z)) := by
  have hqz := norm_mul_q_lt_one hq.le hz
  have hq2z : ‖q ^ 2 * z‖ < 1 := by
    simpa only [pow_two, mul_assoc] using norm_mul_q_lt_one hq.le hqz
  refine (((phi_hasSum (a := a) (b := b) hq hc hz).mul_left d).add
    ((phi_hasSum (a := a) (b := b) hq hc hqz).mul_left e) |>.add
    ((phi_hasSum (a := a) (b := b) hq hc hq2z).mul_left f)).congr_fun ?_
  intro n
  simp only [mul_pow]
  ring

/-- The coefficient recurrence gives a second-order q-difference equation. -/
private theorem phi_equation {a b c q z : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hz : ‖z‖ < 1) :
    q * (1 - z) * phi21 a b c q z =
      (q + c - q * (a + b) * z) * phi21 a b c q (q * z) +
        (q * a * b * z - c) * phi21 a b c q (q ^ 2 * z) := by
  let F := phi21 a b c q
  let u := coeff a b c q
  let L : ℕ → ℂ := fun n => (q + (-(q + c)) * q ^ n + c * (q ^ 2) ^ n) * u n * z ^ n
  have hL : HasSum L (q * F z + (-(q + c)) * F (q * z) + c * F (q ^ 2 * z)) :=
    weighted_hasSum hq hc hz q (-(q + c)) c
  have hR := (weighted_hasSum (a := a) (b := b) hq hc hz q (-(q * (a + b))) (q * a * b)).mul_left z
  have htail : HasSum (fun n => L (n + 1))
      (z * (q * F z + (-(q * (a + b))) * F (q * z) + q * a * b * F (q ^ 2 * z))) := by
    refine hR.congr_fun ?_
    intro n
    have hu := coeff_recurrence (a := a) (b := b) hq hc n
    dsimp only [L, u] at *
    simp only [mul_pow, pow_succ _ n, pow_two]
    linear_combination (q * z ^ n * z) * hu
  have hzero : L 0 = 0 := by
    simp [L]
  have htotal := htail.zero_add
  rw [hzero, zero_add] at htotal
  have h := hL.unique htotal
  change q * (1 - z) * F z =
    (q + c - q * (a + b) * z) * F (q * z) + (q * a * b * z - c) * F (q ^ 2 * z)
  linear_combination h

private def continueStep (a b c q : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((q + c - q * (a + b) * z) * F (q * z) + (q * a * b * z - c) * F (q ^ 2 * z)) /
    (q * (1 - z))

private def continuation (a b c q : ℂ) : ℕ → ℂ → ℂ
  | 0 => phi21 a b c q
  | n + 1 => continueStep a b c q (continuation a b c q n)

private theorem shift_dom {q z : ℂ} {n : ℕ} (h : ‖q ^ (n + 1) * z‖ < 1) :
    ‖q ^ n * (q * z)‖ < 1 := by
  simpa only [pow_succ, mul_assoc] using h

private theorem shift_dom₂ {q z : ℂ} {n : ℕ} (hq : ‖q‖ ≤ 1)
    (h : ‖q ^ (n + 1) * z‖ < 1) : ‖q ^ n * (q ^ 2 * z)‖ < 1 := by
  have heq : q ^ n * (q ^ 2 * z) = q * (q ^ (n + 1) * z) := by
    rw [pow_two, pow_succ q n]
    ac_rfl
  rw [heq]
  exact norm_mul_q_lt_one hq h

/-- Each continuation is meromorphic on the disc where its two inputs lie
in the preceding disc. -/
private theorem continuation_meromorphic {a b c q : ℂ} (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (n : ℕ) :
    ∀ z, ‖q ^ n * z‖ < 1 → MeromorphicAt (continuation a b c q n) z := by
  induction n with
  | zero =>
    intro z hz
    exact ((phi_powerSeries hq hc).analyticAt_of_mem
      (mem_unit_eball (by simpa only [pow_zero, one_mul] using hz))).meromorphicAt
  | succ n ih =>
    intro z hz
    have h₁ : MeromorphicAt (fun w => continuation a b c q n (q * w)) z :=
      (ih (q * z) (shift_dom hz)).comp_analyticAt (by fun_prop : AnalyticAt ℂ (fun w => q * w) z)
    have h₂ : MeromorphicAt (fun w => continuation a b c q n (q ^ 2 * w)) z :=
      (ih (q ^ 2 * z) (shift_dom₂ hq.le hz)).comp_analyticAt
        (by fun_prop : AnalyticAt ℂ (fun w => q ^ 2 * w) z)
    have hA : MeromorphicAt (fun w => q + c - q * (a + b) * w) z :=
      (show AnalyticAt ℂ _ z by fun_prop).meromorphicAt
    have hB : MeromorphicAt (fun w => q * a * b * w - c) z :=
      (show AnalyticAt ℂ _ z by fun_prop).meromorphicAt
    have hD : MeromorphicAt (fun w => q * (1 - w)) z :=
      (show AnalyticAt ℂ _ z by fun_prop).meromorphicAt
    exact ((hA.fun_mul h₁).fun_add (hB.fun_mul h₂)).fun_div hD

private theorem continuation_succ_eq {a b c q : ℂ} (hq₀ : 0 < ‖q‖) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (n : ℕ) :
    ∀ z, ‖q ^ n * z‖ < 1 → continuation a b c q (n + 1) z = continuation a b c q n z := by
  induction n with
  | zero =>
    intro z hz
    simp only [pow_zero, one_mul] at hz
    have hqne := norm_pos_iff.mp hq₀
    have hzne : z ≠ 1 := by
      intro h
      simp [h] at hz
    change continueStep a b c q (phi21 a b c q) z = phi21 a b c q z
    apply (div_eq_iff (mul_ne_zero hqne (sub_ne_zero.mpr hzne.symm))).2
    rw [mul_comm (phi21 a b c q z)]
    exact (phi_equation hq hc hz).symm
  | succ n ih =>
    intro z hz
    change continueStep a b c q (continuation a b c q (n + 1)) z =
      continueStep a b c q (continuation a b c q n) z
    unfold continueStep
    rw [ih (q * z) (shift_dom hz), ih (q ^ 2 * z) (shift_dom₂ hq.le hz)]

private theorem continuation_add_eq {a b c q : ℂ} (hq₀ : 0 < ‖q‖) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (n k : ℕ) {z : ℂ} (hz : ‖q ^ n * z‖ < 1) :
    continuation a b c q (n + k) z = continuation a b c q n z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : ‖q ^ (n + k) * z‖ < 1 := by
      rw [pow_add, mul_comm (q ^ n), mul_assoc]
      exact norm_mul_q_lt_one (by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le) hz
    exact (continuation_succ_eq hq₀ hq hc (n + k) z hk).trans ih

private theorem discs_cover {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) : ∃ n : ℕ, ‖q ^ n * z‖ < 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ n * z‖ < 1 := by
    apply h.norm.eventually_lt (tendsto_const_nhds (x := (1 : ℝ)))
    simp
  exact hev.exists

end

end OMA.P_mo_267841

open OMA.P_mo_267841 in
theorem OMA.solution : type_of% @OMA.S_mo_267841.main := by
  intro a b c q hq₀ hq hc
  classical
  let g : ℂ → ℂ := fun z => continuation a b c q (discs_cover hq z).choose z
  have hg (n : ℕ) (z : ℂ) (hz : ‖q ^ n * z‖ < 1) : g z = continuation a b c q n z := by
    let k := (discs_cover hq z).choose
    have hk : ‖q ^ k * z‖ < 1 := (discs_cover hq z).choose_spec
    change continuation a b c q k z = _
    calc
      _ = continuation a b c q (k + n) z := (continuation_add_eq hq₀ hq hc k n hk).symm
      _ = _ := by rw [Nat.add_comm]; exact continuation_add_eq hq₀ hq hc n k hz
  refine ⟨g, ?_, fun z hz => hg 0 z (by simpa only [pow_zero, one_mul] using hz)⟩
  intro z
  obtain ⟨n, hn⟩ := discs_cover hq z
  have hopen : IsOpen {w : ℂ | ‖q ^ n * w‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  apply (continuation_meromorphic hq hc n z hn).congr
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hopen.mem_nhds hn] with w hw
  exact (hg n w hw).symm
