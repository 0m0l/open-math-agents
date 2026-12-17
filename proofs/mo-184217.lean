import OMAStatements.S_mo_184217
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
open OMA.S_mo_184217

namespace LowerOrder

/-- A monotone ratio of a cumulative mass to its density vanishes at the lower
endpoint of the full support. This does not require a positive endpoint density. -/
private theorem virtual_cost_tendsto_zero
    (a b : ℝ) (hab : a < b) (F f : ℝ → ℝ)
    (hF : Monotone F) (hf : Integrable f)
    (hIntegral : ∀ x ∈ Icc a b, F x = ∫ z in a..x, f z)
    (hmass : ∀ x ∈ Ioo a b, 0 < F x)
    (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
    (hMon : MonotoneOn (fun x ↦ F x / f x) (Icc a b)) :
    Tendsto (fun x ↦ F x / f x) (𝓝[Icc a b] a) (𝓝 0) := by
  have hFa : F a = 0 := by
    rw [hIntegral a ⟨le_rfl, hab.le⟩, intervalIntegral.integral_same]
  have hLow : ∀ x ∈ Icc a b, 0 ≤ F x / f x := by
    intro x hx
    simpa [hFa] using hMon ⟨le_rfl, hab.le⟩ hx hx.1
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ Ioo a b, F x / f x < ε := by
    by_contra! hlarge
    let x := (a + min b (a + ε)) / 2
    have hax : a < x := by
      have hmin : a < min b (a + ε) := lt_min hab (lt_add_of_pos_right _ hε)
      dsimp [x]
      linarith
    have hxmin : x < min b (a + ε) := by
      have hmin : a < min b (a + ε) := lt_min hab (lt_add_of_pos_right _ hε)
      dsimp [x]
      linarith
    have hxb : x < b := hxmin.trans_le (min_le_left _ _)
    have hxε : x - a < ε := by linarith [hxmin.trans_le (min_le_right b (a + ε))]
    have hxF := hmass x ⟨hax, hxb⟩
    have hbound : F x ≤ (x - a) * (F x / ε) := by
      calc
        _ = ∫ z in a..x, f z := hIntegral x ⟨hax.le, hxb.le⟩
        _ ≤ ∫ _ in a..x, F x / ε := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hax.le hf.intervalIntegrable
            (continuous_const.intervalIntegrable _ _)
          intro z hz
          have hz' : z ∈ Ioo a b := ⟨hz.1, hz.2.trans hxb⟩
          have hprod := (le_div_iff₀ (hfpos z hz')).mp (hlarge z hz')
          exact (le_div_iff₀ hε).2 (by linarith [hF hz.2.le])
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstrict := mul_lt_mul_of_pos_right hxε (div_pos hxF hε)
    rw [mul_div_cancel₀ _ hε.ne'] at hstrict
    exact (not_lt_of_ge hbound) hstrict
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hu.trans_le (hLow x hx)
  · intro ε hε
    obtain ⟨s, hs, hratio⟩ := hSmall ε hε
    have hNear : ∀ᶠ x in 𝓝[Icc a b] a, x < s :=
      nhdsWithin_le_nhds (Iio_mem_nhds hs.1)
    filter_upwards [self_mem_nhdsWithin, hNear] with x hx hxs
    exact (hMon hx ⟨hs.1.le, hs.2.le⟩ hxs.le).trans_lt hratio

private theorem pairedPayoff_diag (θ u : ℝ) (hθ : θ < 1) (hu : 0 ≤ u) :
    pairedPayoff θ u u = u ^ 2 := by
  have hpos : 0 ≤ u - θ * u := by nlinarith [mul_nonneg (sub_nonneg.mpr hθ.le) hu]
  rw [pairedPayoff, max_eq_left hpos]
  have hden : 1 - θ ≠ 0 := by linarith
  field_simp
  ring

private theorem pairedPayoff_excess (θ u v : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hv : 0 ≤ v) (hvu : v ≤ u) :
    (u ^ 2 + v ^ 2) / 2 ≤ pairedPayoff θ u v := by
  by_cases h : θ * u ≤ v
  · rw [pairedPayoff, max_eq_left (sub_nonneg.mpr h)]
    have hden : 0 < 2 * (1 - θ) := by positivity
    have hEq : (1 + θ) * u ^ 2 / 2 + (v - θ * u) ^ 2 / (2 * (1 - θ)) =
        (u ^ 2 + v ^ 2) / 2 + θ * (u - v) ^ 2 / (2 * (1 - θ)) := by
      have hne : 1 - θ ≠ 0 := by linarith
      field_simp
      ring
    rw [hEq]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hθ0 (sq_nonneg _)) hden.le)
  · have hneg : v - θ * u ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
    rw [pairedPayoff, max_eq_right hneg, zero_pow (by norm_num), zero_div, add_zero]
    have hsq : v * v ≤ θ * u * u :=
      mul_le_mul (le_of_not_ge h) hvu hv (mul_nonneg hθ0 (hv.trans hvu))
    nlinarith

private theorem subsetMax_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (S : Finset ℕ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    Measurable (fun w ↦ subsetMax a S (X · w)) := by
  by_cases hS : S.Nonempty
  · have h := Finset.measurable_sup' hS (fun i _ ↦ hX i)
    convert h using 1
    ext w
    rw [subsetMax, dif_pos hS, Finset.sup'_apply]
  · simpa only [subsetMax, dif_neg hS] using (measurable_const (a := a))

private theorem lowerOrderStatistic_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) (k n : ℕ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    Measurable (fun w ↦ lowerOrderStatistic a k n (X · w)) := by
  by_cases hS : ((Finset.range n).powersetCard k).Nonempty
  · have h := Finset.measurable_sup' hS (fun S _ ↦ (subsetMax_measurable a S X hX).neg)
    convert h.neg using 1
    ext w
    rw [lowerOrderStatistic, dif_pos hS]
    change _ = -(((Finset.range n).powersetCard k).sup' hS
      (fun S w ↦ -subsetMax a S (X · w)) w)
    rw [Finset.sup'_apply]
  · simpa only [lowerOrderStatistic, dif_neg hS] using (measurable_const (a := a))

private theorem subsetMax_mem_interval (a b : ℝ) (hab : a ≤ b) (S : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ S, x i ∈ Icc a b) :
    subsetMax a S x ∈ Icc a b := by
  by_cases hS : S.Nonempty
  · rw [subsetMax, dif_pos hS]
    obtain ⟨i, hi⟩ := hS
    exact ⟨(hx i hi).1.trans (Finset.le_sup' _ hi),
      (Finset.sup'_le_iff ⟨i, hi⟩ x).mpr fun j hj ↦ (hx j hj).2⟩
  · rw [subsetMax, dif_neg hS]
    exact ⟨le_rfl, hab⟩

private theorem lowerOrderStatistic_mem_interval (a b : ℝ) (hab : a ≤ b) (k n : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, x i ∈ Icc a b) :
    lowerOrderStatistic a k n x ∈ Icc a b := by
  let T := (Finset.range n).powersetCard k
  by_cases hT : T.Nonempty
  · rw [lowerOrderStatistic, dif_pos hT]
    change (-(T.sup' hT (fun S ↦ -subsetMax a S x))) ∈ Icc a b
    obtain ⟨S, hS⟩ := hT
    constructor
    · apply le_neg.mpr
      exact (Finset.sup'_le_iff ⟨S, hS⟩ _).mpr fun R _ ↦
        neg_le_neg (subsetMax_mem_interval a b hab R x (fun i _ ↦ hx i)).1
    · apply neg_le.mpr
      exact (neg_le_neg (subsetMax_mem_interval a b hab S x (fun i _ ↦ hx i)).2).trans
        (Finset.le_sup' (fun R ↦ -subsetMax a R x) hS)
  · have h : ¬((Finset.range n).powersetCard k).Nonempty := hT
    simp [lowerOrderStatistic, h, hab]

private theorem lowerOrderStatistic_le_of_enough_draws (a z : ℝ) (haz : a ≤ z)
    (k n : ℕ) (x : ℕ → ℝ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) (hCard : S.card = k) (hLow : ∀ i ∈ S, x i ≤ z) :
    lowerOrderStatistic a k n x ≤ z := by
  have hST : S ∈ (Finset.range n).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨hS, hCard⟩
  rw [lowerOrderStatistic, dif_pos (show ((Finset.range n).powersetCard k).Nonempty from ⟨S, hST⟩)]
  apply neg_le.mpr
  have hMax : subsetMax a S x ≤ z := by
    by_cases h : S.Nonempty
    · rw [subsetMax, dif_pos h]
      exact (Finset.sup'_le_iff h x).mpr hLow
    · simpa [subsetMax, h] using haz
  exact (neg_le_neg hMax).trans (Finset.le_sup' (fun R ↦ -subsetMax a R x) hST)

private theorem exists_prefix_with_hits (p : ℕ → Prop)
    (h : ∀ N : ℕ, ∃ i ≥ N, p i) (k : ℕ) :
    ∃ n : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧ ∀ i ∈ S, p i := by
  induction k with
  | zero => exact ⟨0, ∅, by simp, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨n, S, hs, hCard, hp⟩ := ih
    obtain ⟨j, hj, hpj⟩ := h n
    have hNew : j ∉ S := fun hjS ↦ (not_lt_of_ge hj) (Finset.mem_range.mp (hs hjS))
    refine ⟨j + 1, insert j S, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp
      · have := Finset.mem_range.mp (hs hiS)
        exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_insert_of_notMem hNew, hCard]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hpj
      · exact hp i hiS

/-- A positive chance of a low independent draw forces arbitrarily late low draws
almost surely. The argument bounds a tail with no successes by finite intersections. -/
private theorem iid_low_draws_arbitrarily_late {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (z p : ℝ) (hp : 0 < p)
    (hCDF : ∀ i, μ (X i ⁻¹' Iic z) = ENNReal.ofReal p) :
    ∀ᵐ w ∂μ, ∀ N : ℕ, ∃ i ≥ N, X i w ≤ z := by
  rw [ae_all_iff]
  intro N
  rw [ae_iff]
  let q : ℝ≥0∞ := 1 - ENNReal.ofReal p
  have hq : q < 1 := by
    dsimp [q]
    exact ENNReal.sub_lt_self (by simp) (by simp) (ENNReal.ofReal_pos.mpr hp).ne'
  have hHigh (i : ℕ) : μ (X i ⁻¹' Ioi z) = q := by
    rw [← Set.compl_Iic, Set.preimage_compl,
      measure_compl (hMeas i measurableSet_Iic) (measure_ne_top _ _), measure_univ, hCDF]
  have hBound (k : ℕ) : μ {w | ¬∃ i ≥ N, X i w ≤ z} ≤ q ^ k := by
    let S := Finset.Ico N (N + k)
    have hFactor : μ (⋂ i ∈ S, X i ⁻¹' Ioi z) = q ^ k := by
      rw [hInd.meas_biInter (S := S)
        (fun i _ ↦ ⟨Ioi z, measurableSet_Ioi, rfl⟩)]
      simp [hHigh, S, Nat.card_Ico]
    rw [← hFactor]
    apply measure_mono
    intro w hw
    simp only [mem_iInter, mem_preimage, mem_Ioi]
    intro i hi
    exact lt_of_not_ge fun hlo ↦ hw ⟨i, (Finset.mem_Ico.mp hi).1, hlo⟩
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact le_antisymm (ge_of_tendsto' hlim hBound) bot_le

/-- Every fixed lower order statistic of iid draws converges to the lower endpoint
of the full support almost surely. -/
private theorem lowerOrderStatistic_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hCDF : ∀ i z, μ (X i ⁻¹' Iic z) = ENNReal.ofReal (F z))
    (hCDFpos : ∀ z ∈ Ioo a b, 0 < F z)
    (hRange : ∀ i, ∀ᵐ w ∂μ, X i w ∈ Icc a b) :
    ∀ᵐ w ∂μ, ∀ k : ℕ,
      Tendsto (fun n ↦ lowerOrderStatistic a k n (X · w)) atTop (𝓝[Icc a b] a) := by
  let z : ℕ → ℝ := fun m ↦ a + (b - a) / ((m : ℝ) + 2)
  have hzI (m : ℕ) : z m ∈ Ioo a b := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hden : (1 : ℝ) < m + 2 := by linarith
    constructor
    · dsimp [z]
      linarith [div_pos (sub_pos.mpr hab) (zero_lt_one.trans hden)]
    · have : (b - a) / ((m : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hden
      dsimp [z]
      linarith
  have hz : Tendsto z atTop (𝓝 a) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp
      (tendsto_add_atTop_nat 2)).const_add a
    simpa [z, Function.comp_def, Nat.cast_add] using h
  have hLow : ∀ᵐ w ∂μ, ∀ m N : ℕ, ∃ i ≥ N, X i w ≤ z m := by
    rw [ae_all_iff]
    intro m
    exact iid_low_draws_arbitrarily_late μ X hMeas hInd (z m) (F (z m))
      (hCDFpos _ (hzI m)) (fun i ↦ hCDF i (z m))
  filter_upwards [ae_all_iff.2 hRange, hLow] with w hwR hwL
  intro k
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
    lowerOrderStatistic_mem_interval a b hab.le k n (X · w) hwR⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    exact Eventually.of_forall fun n ↦ hy.trans_le
      (lowerOrderStatistic_mem_interval a b hab.le k n (X · w) hwR).1
  · intro y hy
    have hEvent : ∀ᶠ m in atTop, z m < y := hz.eventually (Iio_mem_nhds hy)
    obtain ⟨m, hm⟩ := hEvent.exists
    obtain ⟨N, S, hS, hk, hSlo⟩ := exists_prefix_with_hits (fun i ↦ X i w ≤ z m)
      (hwL m) k
    filter_upwards [eventually_ge_atTop N] with n hn
    exact lt_of_le_of_lt
      (lowerOrderStatistic_le_of_enough_draws a (z m) (hzI m).1.le k n (X · w) S
        (hS.trans (Finset.range_mono hn)) hk hSlo) hm

private theorem virtualValue_eq (F f : ℝ → ℝ) (r x : ℝ) :
    virtualValue F f r x = 1 - (x + F x / f x) / r := by
  simp only [virtualValue, add_div, div_div, mul_comm (f x) r]
  ring

private theorem pairedPayoff_bounds (θ u v : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    pairedPayoff θ u v ∈ Icc 0 (1 + 1 / (2 * (1 - θ))) := by
  have hden : 0 < 2 * (1 - θ) := by positivity
  have hmax : max (v - θ * u) 0 ≤ 1 := max_le ((sub_le_self _ (mul_nonneg hθ0 hu.1)).trans hv.2) zero_le_one
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hmax2 : max (v - θ * u) 0 ^ 2 ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) hmax
  constructor
  · unfold pairedPayoff
    positivity
  · unfold pairedPayoff
    have hA : (1 + θ) * u ^ 2 ≤ 2 := by
      calc
        _ ≤ (1 + θ) * 1 := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ ≤ 2 := by linarith
    exact add_le_add ((div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).2 (by linarith))
      (div_le_div_of_nonneg_right hmax2 hden.le)

/-- For the original two payoff functions, the expected gap tends to zero and the
ratio of expectations tends to one as the iid sample grows. -/
private theorem expected_payoffs_coalesce
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) (hInd : iIndepFun C μ)
    (a b r θ : ℝ) (ha : 0 < a) (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (F f : ℝ → ℝ) (hF : Monotone F) (hfMeas : Measurable f) (hf : Integrable f)
    (hIntegral : ∀ x ∈ Icc a b, F x = ∫ z in a..x, f z)
    (hmass : ∀ x ∈ Ioo a b, 0 < F x)
    (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
    (hMon : MonotoneOn (fun x ↦ F x / f x) (Icc a b))
    (hr : b + F b / f b < r)
    (hCDF : ∀ i z, μ (C i ⁻¹' Iic z) = ENNReal.ofReal (F z))
    (hRange : ∀ i, ∀ᵐ w ∂μ, C i w ∈ Icc a b) :
    let X := firstPayoffSequence a r C
    let Y := secondPayoffSequence a r θ F f C
    let l := (1 - a / r) ^ 2
    (∀ᵐ w ∂μ, Tendsto (fun n ↦ X n w) atTop (𝓝 l) ∧
      Tendsto (fun n ↦ Y n w) atTop (𝓝 l)) ∧
    Tendsto (fun n ↦ ∫ w, X n w ∂μ) atTop (𝓝 l) ∧
    Tendsto (fun n ↦ ∫ w, Y n w ∂μ) atTop (𝓝 l) ∧
    Tendsto (fun n ↦ ∫ w, Y n w - X n w ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (∫ w, Y n w ∂μ) / (∫ w, X n w ∂μ)) atTop (𝓝 1) := by
  dsimp only
  let X := firstPayoffSequence a r C
  let Y := secondPayoffSequence a r θ F f C
  let s := 1 - a / r
  have hFa : F a = 0 := by rw [hIntegral _ ⟨le_rfl, hab.le⟩, intervalIntegral.integral_same]
  have hvr (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ F x / f x ∧ F x / f x ≤ F b / f b :=
    ⟨by simpa [hFa] using hMon ⟨le_rfl, hab.le⟩ hx hx.1,
      hMon hx ⟨hab.le, le_rfl⟩ hx.2⟩
  have hB : b < r := lt_of_le_of_lt (le_add_of_nonneg_right (hvr b ⟨hab.le, le_rfl⟩).1) hr
  have hr0 : 0 < r := ha.trans (hab.trans hB)
  have hs : 0 < s := sub_pos.mpr ((div_lt_one₀ hr0).2 (hab.trans hB))
  have hVal (x : ℝ) (hx : x ∈ Icc a b) : virtualValue F f r x ∈ Icc 0 1 := by
    rw [virtualValue_eq]
    obtain ⟨hlo, hhi⟩ := hvr x hx
    have hxr : x + F x / f x < r := (add_le_add hx.2 hhi).trans_lt hr
    exact ⟨sub_nonneg.mpr ((div_le_one₀ hr0).2 hxr.le),
      sub_le_self _ (div_nonneg (add_nonneg (ha.le.trans hx.1) hlo) hr0.le)⟩
  have hThird (x : ℝ) (hx : x ∈ Icc a b) : thirdPayoff r x ∈ Icc 0 1 := by
    have he : 1 - x / r ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr ((div_le_one₀ hr0).2 (hx.2.trans hB.le)),
        sub_le_self _ (div_nonneg (ha.le.trans hx.1) hr0.le)⟩
    exact ⟨sq_nonneg _, pow_le_one₀ he.1 he.2⟩
  have hBoth : ∀ᵐ w ∂μ, Tendsto (fun n ↦ X n w) atTop (𝓝 (s ^ 2)) ∧
      Tendsto (fun n ↦ Y n w) atTop (𝓝 (s ^ 2)) := by
    have hRatio := virtual_cost_tendsto_zero a b hab F f hF hf hIntegral hmass hfpos hMon
    filter_upwards [lowerOrderStatistic_ae_tendsto μ C hC hInd a b hab F hCDF hmass hRange]
      with w hw
    have hReal (k : ℕ) := (hw k).mono_right nhdsWithin_le_nhds
    have hVirtual (k : ℕ) : Tendsto
        (fun n ↦ virtualValue F f r (lowerOrderStatistic a k n (C · w))) atTop (𝓝 s) := by
      have hv := hRatio.comp (hw k)
      simp only [Function.comp_def] at hv
      simpa only [virtualValue_eq, s, add_zero] using
        tendsto_const_nhds.sub (((hReal k).add hv).div_const r)
    constructor
    · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hReal 3).div_const r)).pow 2
      simpa [X, firstPayoffSequence, thirdPayoff, s] using h
    · have hCont : Continuous fun p : ℝ × ℝ ↦ pairedPayoff θ p.1 p.2 := by
        unfold pairedPayoff
        fun_prop
      have h := (hCont.continuousAt (x := (s, s))).tendsto.comp
        ((hVirtual 1).prodMk_nhds (hVirtual 2))
      simpa [Y, secondPayoffSequence, Function.comp_def, pairedPayoff_diag θ s hθ1 hs.le] using h
  have hXMeas (n : ℕ) : Measurable (X n) := by
    have hCont : Continuous (thirdPayoff r) := by unfold thirdPayoff; fun_prop
    exact hCont.measurable.comp (lowerOrderStatistic_measurable a 3 n C hC)
  have hYMeas (n : ℕ) : Measurable (Y n) := by
    have hS (k : ℕ) : Measurable fun w ↦ virtualValue F f r (lowerOrderStatistic a k n (C · w)) := by
      have hV : Measurable (virtualValue F f r) := by
        change Measurable fun x ↦ virtualValue F f r x
        simp_rw [virtualValue_eq]
        exact measurable_const.sub ((measurable_id.add (hF.measurable.div hfMeas)).div_const r)
      exact hV.comp (lowerOrderStatistic_measurable a k n C hC)
    have hP : Continuous fun p : ℝ × ℝ ↦ pairedPayoff θ p.1 p.2 := by
      unfold pairedPayoff
      fun_prop
    exact hP.measurable.comp ((hS 1).prodMk (hS 2))
  have hXBound (n : ℕ) : ∀ᵐ w ∂μ, ‖X n w‖ ≤ 1 := by
    filter_upwards [ae_all_iff.2 hRange] with w hw
    have hx := hThird _ (lowerOrderStatistic_mem_interval a b hab.le 3 n (C · w) hw)
    change ‖thirdPayoff r _‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  let M := 1 + 1 / (2 * (1 - θ))
  have hYBound (n : ℕ) : ∀ᵐ w ∂μ, ‖Y n w‖ ≤ M := by
    filter_upwards [ae_all_iff.2 hRange] with w hw
    have hV (k : ℕ) := hVal _ (lowerOrderStatistic_mem_interval a b hab.le k n (C · w) hw)
    have hy := pairedPayoff_bounds θ _ _ hθ0.le hθ1 (hV 1) (hV 2)
    change ‖pairedPayoff θ _ _‖ ≤ M
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  have hEX : Tendsto (fun n ↦ ∫ w, X n w ∂μ) atTop (𝓝 (s ^ 2)) := by
    have h := tendsto_integral_of_dominated_convergence (F := X) (f := fun _ ↦ s ^ 2)
      (fun _ ↦ 1) (fun n ↦ (hXMeas n).aestronglyMeasurable)
      (integrable_const _) hXBound (hBoth.mono fun _ h ↦ h.1)
    simpa using h
  have hEY : Tendsto (fun n ↦ ∫ w, Y n w ∂μ) atTop (𝓝 (s ^ 2)) := by
    have h := tendsto_integral_of_dominated_convergence (F := Y) (f := fun _ ↦ s ^ 2)
      (fun _ ↦ M) (fun n ↦ (hYMeas n).aestronglyMeasurable)
      (integrable_const _) hYBound (hBoth.mono fun _ h ↦ h.2)
    simpa using h
  refine ⟨hBoth, hEX, hEY, ?_, ?_⟩
  · have hIntX (n : ℕ) : Integrable (X n) μ :=
      (integrable_const (1 : ℝ)).mono' (hXMeas n).aestronglyMeasurable (hXBound n)
    have hIntY (n : ℕ) : Integrable (Y n) μ :=
      (integrable_const M).mono' (hYMeas n).aestronglyMeasurable (hYBound n)
    change Tendsto (fun n ↦ ∫ w, Y n w - X n w ∂μ) atTop (𝓝 0)
    have hID (n : ℕ) : (∫ w, Y n w - X n w ∂μ) =
        (∫ w, Y n w ∂μ) - ∫ w, X n w ∂μ := integral_sub (hIntY n) (hIntX n)
    simp_rw [hID]
    simpa only [sub_self, Pi.sub_apply] using hEY.sub hEX
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
    have h := hEY.div hEX hs2
    change Tendsto (fun n ↦ (∫ w, Y n w ∂μ) / (∫ w, X n w ∂μ))
      atTop (𝓝 (s ^ 2 / s ^ 2)) at h
    rw [div_self hs2] at h
    exact h

/-- Averaging the derivative of the quantile-weighted mass returns the quantile
at the endpoint of the averaging interval. -/
private theorem quantile_average (q dq : ℝ → ℝ) (u : ℝ)
    (hq : Continuous q) (hdq : Continuous dq)
    (hDeriv : ∀ z, HasDerivAt q (dq z) z) :
    ∫ z in 0..u, q z + z * dq z = u * q u := by
  have hCont : Continuous fun z ↦ q z + z * dq z := hq.add (continuous_id.mul hdq)
  have hD (z : ℝ) : HasDerivAt (fun x ↦ x * q x) (q z + z * dq z) z := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id z).fun_mul (hDeriv z)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hD z)
    (hCont.intervalIntegrable 0 u)
  simpa using h

/-- The centered second moment of the virtual quantile separates into an
endpoint square and the integrated squared virtual-cost term. For a uniform
draw below the endpoint this yields its exact conditional variance. -/
private theorem quantile_centered_square (q dq : ℝ → ℝ) (u m : ℝ)
    (hq : Continuous q) (hdq : Continuous dq)
    (hDeriv : ∀ z, HasDerivAt q (dq z) z) :
    ∫ z in 0..u, (q z + z * dq z - m) ^ 2 =
      u * (q u - m) ^ 2 + ∫ z in 0..u, (z * dq z) ^ 2 := by
  let j : ℝ → ℝ := fun z ↦ (q z - m) ^ 2 + z * (2 * (q z - m) * dq z)
  let k : ℝ → ℝ := fun z ↦ (z * dq z) ^ 2
  have hj : Continuous j := by dsimp [j]; fun_prop
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hD (z : ℝ) : HasDerivAt (fun x ↦ x * (q x - m) ^ 2) (j z) z := by
    have hp : HasDerivAt (fun x ↦ (q x - m) ^ 2) (2 * (q z - m) * dq z) z := by
      simpa using ((hDeriv z).sub_const m).fun_pow 2
    simpa only [j, one_mul, id_eq] using (hasDerivAt_id z).fun_mul hp
  have hjInt : ∫ z in 0..u, j z = u * (q u - m) ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hD z)
      (hj.intervalIntegrable 0 u)
    simpa using h
  rw [← hjInt, ← intervalIntegral.integral_add (hj.intervalIntegrable 0 u)
    (hk.intervalIntegrable 0 u)]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp [j, k]
  ring

/-- At fixed spread, the excess over the average square increases with the level
of the two virtual values until the positive-part threshold becomes inactive in
this centered representation. -/
private theorem pairedPayoff_centered_identity (θ d y : ℝ) (hθ : θ < 1) :
    pairedPayoff θ (y + d) y - ((y + d) ^ 2 + y ^ 2) / 2 =
      θ * d ^ 2 / (2 * (1 - θ)) -
        (max (θ * d - (1 - θ) * y) 0) ^ 2 / (2 * (1 - θ)) := by
  have hEq : y - θ * (y + d) = -(θ * d - (1 - θ) * y) := by ring
  have hden : 1 - θ ≠ 0 := by linarith
  rw [pairedPayoff, hEq]
  by_cases h : 0 ≤ θ * d - (1 - θ) * y
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow (by norm_num), zero_div, add_zero]
    field_simp
    ring
  · have h' : θ * d - (1 - θ) * y ≤ 0 := le_of_not_ge h
    rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_pow (by norm_num), zero_div, sub_zero]
    field_simp
    ring

private theorem pairedPayoff_centered_mono (θ d : ℝ) (hθ : θ < 1) :
    Monotone fun y ↦ pairedPayoff θ (y + d) y - ((y + d) ^ 2 + y ^ 2) / 2 := by
  intro y z hyz
  simp only [pairedPayoff_centered_identity _ _ _ hθ]
  have hden : 0 < 2 * (1 - θ) := by positivity
  have hLoss : max (θ * d - (1 - θ) * z) 0 ≤ max (θ * d - (1 - θ) * y) 0 := by
    have h := mul_le_mul_of_nonneg_left hyz (sub_nonneg.mpr hθ.le)
    exact max_le_max (sub_le_sub_left h _) le_rfl
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _) hLoss _) hden.le) _

private theorem pairedPayoff_centered_strict (θ d y z : ℝ) (hθ : θ < 1) (hyz : y < z)
    (hActive : 0 < θ * d - (1 - θ) * y) :
    pairedPayoff θ (y + d) y - ((y + d) ^ 2 + y ^ 2) / 2 <
      pairedPayoff θ (z + d) z - ((z + d) ^ 2 + z ^ 2) / 2 := by
  rw [pairedPayoff_centered_identity _ _ _ hθ, pairedPayoff_centered_identity _ _ _ hθ]
  have hden : 0 < 2 * (1 - θ) := by positivity
  have hLoss : max (θ * d - (1 - θ) * z) 0 < max (θ * d - (1 - θ) * y) 0 := by
    rw [max_eq_left hActive.le, max_lt_iff]
    exact ⟨sub_lt_sub_left (mul_lt_mul_of_pos_left hyz (sub_pos.mpr hθ)) _, hActive⟩
  exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right hden).2
    (pow_lt_pow_left₀ hLoss (le_max_right _ _) (by norm_num))) _

end LowerOrder

open LowerOrder in
theorem OMA.solution : type_of% @OMA.S_mo_184217.main := by
  refine ⟨@expected_payoffs_coalesce, ?_, ?_⟩
  · intro q dq u m hq hdq hDeriv
    exact ⟨quantile_average q dq u hq hdq hDeriv,
      quantile_centered_square q dq u m hq hdq hDeriv⟩
  · intro θ d hθ
    exact ⟨pairedPayoff_centered_mono θ d hθ,
      fun y z hyz h ↦ pairedPayoff_centered_strict θ d y z hθ hyz h⟩
