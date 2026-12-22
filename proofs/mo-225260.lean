import OMAStatements.S_mo_225260
import Mathlib
-- ID: mo-225260
-- UTC: 2026-12-22T20:42:34Z
-- SHA: 5f962ea369841fb819926a52af852bac7e8fefd5
-- Model: GPT-6

open OMA.S_mo_225260 MeasureTheory Filter Topology Set

set_option maxHeartbeats 1800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225260.main) := by
  classical
  intro h
  let X := ∀ k : ℕ, ZMod (4^k)
  let K : TopologicalSpace.PositiveCompacts X :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure X := Measure.addHaarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := K)⟩
  let T : X → X := fun x => 1 + x
  have ht : MeasurePreserving T μ μ := measurePreserving_add_left μ 1
  -- One spike per cycle. Translations permute its possible locations.
  let g (k : ℕ) (z : ZMod (4^k)) (x : X) : ℝ := if x k = z then 3^k else 0
  have gm (k : ℕ) (z : ZMod (4^k)) : MeasurableSet {x : X | x k = z} :=
    (measurableSet_singleton z).preimage (show Measurable (fun x : X => x k) from measurable_pi_apply k)
  have gi (k : ℕ) (z : ZMod (4^k)) : Integrable (g k z) μ := by
    have e : g k z = {x : X | x k = z}.indicator (fun _ => (3 : ℝ)^k) := by
      funext x
      simp [g, Set.indicator]
    rw [e]
    exact (integrable_const (μ := μ) ((3 : ℝ)^k)).indicator (gm k z)
  have avg (k : ℕ) : (∫ x, g k 0 x ∂μ) = (3/4 : ℝ)^k := by
    have same (z : ZMod (4^k)) : (∫ x, g k z x ∂μ) = ∫ x, g k 0 x ∂μ := by
      rw [← integral_add_left_eq_self (g k z) (Pi.single k z : X)]
      have shift (x : X) : (Pi.single k z + x : X) k = z + x k := by
        change (Pi.single k z : X) k + x k = _
        rw [Pi.single_eq_same]
      simp [g, shift]
    have total (x : X) : ∑ z, g k z x = 3^k := by simp [g]
    have e := integral_finsetSum (μ := μ) Finset.univ (f := g k) (fun z _ => gi k z)
    simp only [total, same, integral_const, probReal_univ, one_smul,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at e
    rw [div_pow, eq_div_iff (by positivity), mul_comm]
    push_cast at e
    exact e.symm
  let F (x : X) := ∑' k, ENNReal.ofReal (g k 0 x)
  have mg (k : ℕ) : Measurable (fun x => ENNReal.ofReal (g k 0 x)) := by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (gm k 0) measurable_const measurable_const
  have mf : Measurable F := Measurable.tsum mg
  have finite : (∫⁻ x, F x ∂μ) ≠ ⊤ := by
    have ev (k : ℕ) : (∫⁻ x, ENNReal.ofReal (g k 0 x) ∂μ) =
        ENNReal.ofReal ((3/4 : ℝ)^k) := by
      rw [← avg, ofReal_integral_eq_lintegral_ofReal (gi k 0)]
      exact ae_of_all _ fun x => by change 0 ≤ g k 0 x; unfold g; split <;> positivity
    unfold F
    rw [lintegral_tsum (fun k => (mg k).aemeasurable)]
    simp_rw [ev]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  let f (x : X) := (F x).toReal
  have hf : MemLp f (ENNReal.ofReal 1) μ := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact integrable_toReal_of_lintegral_ne_top mf.aemeasurable finite
  have good : ∀ᵐ x ∂μ, ∀ n : ℕ, F (T^[n] x) < ⊤ :=
    ae_all_iff.mpr fun n => (ht.iterate n).quasiMeasurePreserving.ae (ae_lt_top mf finite)
  obtain ⟨x, hx, l, hl⟩ := (good.and (h 1 le_rfl X μ T ht 1 1 f f hf hf)).exists
  obtain ⟨B,hB⟩ := hl.bddAbove_range
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 9/4)).eventually (eventually_gt_atTop B)).exists
  -- In the first full period there is a visit to the zero coordinate.
  let n := (-1 - x k).val + 1
  have hn : n ∈ Finset.Icc 1 (4^k) :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt _⟩
  have hit : (T^[n] x) k = 0 := by
    unfold T
    rw [add_left_iterate]
    change n • (1 : ZMod (4^k)) + x k = 0
    simp only [nsmul_eq_mul, mul_one,
      n, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    abel
  have high : (3 : ℝ)^k ≤ f (T^[n] x) := by
    have e := ENNReal.toReal_mono (hx n).ne
      (ENNReal.le_tsum (f := fun i => ENNReal.ofReal (g i 0 (T^[n] x))) k)
    simpa only [g, hit, if_true, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3^k)]
      using e
  change B < (9/4 : ℝ)^k at hk
  apply hk.not_ge
  refine le_trans ?_ (hB (mem_range_self (4^k)))
  unfold doubleAverage
  simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, div_eq_inv_mul, one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (f := fun m => f (T^[m] x) * f (T^[m] x))
    (fun m _ => mul_self_nonneg _) hn)
  rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
  exact mul_self_le_mul_self (by positivity) high
