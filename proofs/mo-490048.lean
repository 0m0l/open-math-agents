import OMAStatements.S_mo_490048
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
Disproof of `OMA.S_mo_490048.main`.

Take `N = 2`, `p = 2`, and `Ω = (0, 1)²` (bounded, open, convex, nonempty, hence connected and Lipschitz).
Let `G ⊂ (0, 1)` be an open dense subset of `(0, 1)` of 1D Lebesgue measure `≤ 1/4`, and set
  `U := (G × (0, 1)) ∪ ((0, 1) × G)`,
  `v(x, y) := 1/2` if `(x, y) ∈ U`, and `v(x, y) := 1` otherwise.
Then `v ∈ L²(Ω)` is strictly positive (`1/2 ≤ v ≤ 1`), and `Ω \ U = ((0, 1) \ G)²` has measure `≥ 9/16 > 0`.

Suppose `w ∈ W^{1,2}(Ω)` has weak gradient `(g₀, g₁)` with `√(g₀² + g₁²) = v` a.e. on `Ω`.
For any nonnegative `ψ ∈ C_c^∞(0, 1)`, cross-partial integration by parts (`∂_y ∂_x w = ∂_x ∂_y w`)
shows that `h(y) := ∫_0^1 g₀(x, y) ψ(x) dx` has weak derivative `k(y) := -∫_0^1 g₁(x, y) ψ'(x) dx ∈ L¹(0, 1)`.
By the 1D Du Bois–Reymond lemma, `h` agrees in distribution with the continuous function
`y ↦ ∫_{1/2}^y k(t) dt + C`. On the open set `G`, `|g₀| ≤ 1/2` a.e. forces `|H(y) + C| ≤ (1/2) ∫ ψ`;
since `G` is dense in `(0, 1)` and `H + C` is continuous, this bound holds for all `y ∈ (0, 1)`.
Thus `|∫ g₀(x, y) ψ(x) χ(y)| ≤ (1/2) (∫ ψ)(∫ χ)` for all nonnegative `ψ, χ ∈ C_c^∞(0, 1)`.
Approximating closed squares by smooth bumps and applying the Lebesgue differentiation theorem
(`IsUnifLocDoublingMeasure.ae_tendsto_average`) yields `|g₀| ≤ 1/2` a.e. on `Ω`.
By coordinate symmetry, `|g₁| ≤ 1/2` a.e. on `Ω`, so `√(g₀² + g₁²) ≤ √(1/2) < 1` a.e. on `Ω`,
contradicting `v = 1` on `Ω \ U` (which has positive measure).
-/

namespace OMA.P_mo_490048

open OMA.S_mo_490048
open MeasureTheory Filter Topology
open scoped ContDiff

-- ============================================================================
-- Section 1: 1D smooth bump helpers and `ContDiff ℝ ∞` of primitives
-- ============================================================================

private lemma contDiff_primitive_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) (f y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 y)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 y)) hf.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (hderiv y).differentiableAt, ?_⟩
  have hdeq : deriv (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) = f := funext (fun y => (hderiv y).deriv)
  rw [hdeq]
  exact hf

private lemma exists_unit_bump {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo a b ∧
      (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 := by
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  let B : ContDiffBump m := ⟨r / 2, r, by linarith, by linarith⟩
  have hB_sm : ContDiff ℝ ∞ (B : ℝ → ℝ) := B.contDiff
  have hB_cs : HasCompactSupport (B : ℝ → ℝ) := B.hasCompactSupport
  have hB_int : Integrable (B : ℝ → ℝ) volume := hB_sm.continuous.integrable_of_hasCompactSupport hB_cs
  have hB_tsupp : tsupport (B : ℝ → ℝ) ⊆ Set.Ioo a b := by
    rw [B.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -r ≤ x - m ∧ x - m ≤ r at hx
    dsimp [m, r] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hI_pos : 0 < ∫ x, (B : ℝ → ℝ) x := by
    have hsub : Set.Icc (m - r / 2) (m + r / 2) ⊆ Metric.closedBall m (r / 2) := by
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : ∫ x in Set.Icc (m - r / 2) (m + r / 2), (1 : ℝ) ≤
        ∫ x in Set.Icc (m - r / 2) (m + r / 2), (B : ℝ → ℝ) x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hB_int.integrableOn measurableSet_Icc ?_
      intro x hx
      rw [B.one_of_mem_closedBall (hsub hx)]
    have h2 : ∫ x in Set.Icc (m - r / 2) (m + r / 2), (B : ℝ → ℝ) x ≤ ∫ x, (B : ℝ → ℝ) x :=
      setIntegral_le_integral hB_int (Eventually.of_forall (fun x => B.nonneg' x))
    have hval : ∫ x in Set.Icc (m - r / 2) (m + r / 2), (1 : ℝ) = r := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  let I := ∫ x, (B : ℝ → ℝ) x
  refine ⟨fun x => I⁻¹ * B x, contDiff_const.mul hB_sm, hB_cs.mul_left, ?_, ?_, ?_⟩
  · exact Set.Subset.trans tsupport_mul_subset_right hB_tsupp
  · intro x; exact mul_nonneg (inv_pos.mpr hI_pos).le (B.nonneg' x)
  · rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']

-- ============================================================================
-- Section 2: Open dense set `G ⊂ (0, 1)` with `volume G ≤ 1 / 4`
-- ============================================================================

private lemma exists_open_dense_small_measure :
    ∃ G : Set ℝ, IsOpen G ∧ G ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ y ∈ G, y ∈ Set.Ioo a b) ∧
      volume G ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
  rcases TopologicalSpace.exists_dense_seq ℝ with ⟨seq, hseq⟩
  let U : ℕ → Set ℝ := fun n => Set.Ioo (seq n - (1 / 16 : ℝ) * (1 / 2) ^ n) (seq n + (1 / 16 : ℝ) * (1 / 2) ^ n)
  let G : Set ℝ := (⋃ n : ℕ, U n) ∩ Set.Ioo (0 : ℝ) 1
  refine ⟨G, (isOpen_iUnion (fun _ => isOpen_Ioo)).inter isOpen_Ioo, Set.inter_subset_right, ?_, ?_⟩
  · intro a b ha hab hb
    have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by linarith, by linarith⟩
    rcases hseq.exists_mem_open isOpen_Ioo hne with ⟨n, hn⟩
    refine ⟨seq n, ⟨Set.mem_iUnion.mpr ⟨n, ?_⟩, ⟨lt_of_le_of_lt ha hn.1, lt_of_lt_of_le hn.2 hb⟩⟩, hn⟩
    have hpos : (0 : ℝ) < (1 / 16 : ℝ) * (1 / 2) ^ n := by positivity
    exact ⟨by linarith, by linarith⟩
  · calc volume G ≤ volume (⋃ n : ℕ, U n) := measure_mono Set.inter_subset_left
      _ ≤ ∑' n : ℕ, volume (U n) := measure_iUnion_le U
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 2) ^ n) := by
          congr 1; ext n
          dsimp [U]
          rw [Real.volume_Ioo]
          congr 1; ring
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 8 : ℝ) * (1 / 2) ^ n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            ((summable_geometric_two).mul_left (1 / 8 : ℝ))]
      _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          congr 1
          rw [tsum_mul_left, tsum_geometric_two]
          norm_num

-- ============================================================================
-- Section 3: 1D Du Bois–Reymond lemma on `(0, 1)`
-- ============================================================================

private lemma compact_tsupport_Ioo_bounds {χ : ℝ → ℝ}
    (hcs : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧ tsupport χ ⊆ Set.Ioo a b := by
  let K := tsupport χ ∪ {1 / 2}
  have hK_comp : IsCompact K := hcs.union isCompact_singleton
  have hK_ne : K.Nonempty := ⟨1 / 2, Or.inr rfl⟩
  have hK_sub : K ⊆ Set.Ioo (0 : ℝ) 1 := by
    rintro y (hy | rfl)
    · exact hsupp hy
    · norm_num
  rcases hK_comp.exists_isMinOn hK_ne continuousOn_id with ⟨a₀, ha₀_mem, ha₀_min⟩
  rcases hK_comp.exists_isMaxOn hK_ne continuousOn_id with ⟨b₀, hb₀_mem, hb₀_max⟩
  have ha₀_pos : 0 < a₀ := (hK_sub ha₀_mem).1
  have hb₀_lt : b₀ < 1 := (hK_sub hb₀_mem).2
  have ha₀_le : a₀ ≤ 1 / 2 := ha₀_min (Or.inr rfl)
  have hb₀_ge : 1 / 2 ≤ b₀ := hb₀_max (Or.inr rfl)
  refine ⟨a₀ / 2, (b₀ + 1) / 2, by linarith, by linarith, by linarith, by linarith, fun y hy => ?_⟩
  have h1 : a₀ ≤ y := ha₀_min (Or.inl hy)
  have h2 : y ≤ b₀ := hb₀_max (Or.inl hy)
  exact ⟨by linarith, by linarith⟩

private lemma du_bois_reymond_1d {h k : ℝ → ℝ}
    (hh_int : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume)
    (hk_int : IntegrableOn k (Set.Ioo (0 : ℝ) 1) volume)
    (hweak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ y in Set.Ioo (0 : ℝ) 1, h y * deriv χ y = -∫ y in Set.Ioo (0 : ℝ) 1, k y * χ y) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Set.Ioo (0 : ℝ) 1) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ y in Set.Ioo (0 : ℝ) 1, h y * φ y = ∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y := by
  let H₀ : ℝ → ℝ := fun y => ∫ t in (1 / 2 : ℝ)..y, k t
  have hH₀_cont : ContinuousOn H₀ (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    let a := min (y / 2) (1 / 4 : ℝ)
    let b := max ((y + 1) / 2) (3 / 4 : ℝ)
    have ha0 : 0 < a := lt_min (by linarith [hy.1]) (by norm_num)
    have hb1 : b < 1 := max_lt (by linarith [hy.2]) (by norm_num)
    have hab : a ≤ b := le_trans (min_le_right _ _) (le_trans (by norm_num) (le_max_right _ _))
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact ⟨le_trans (min_le_right _ _) (by norm_num), le_trans (by norm_num) (le_max_right _ _)⟩
    have hint_ab : IntervalIntegrable k volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hk_int.mono_set hIcc_sub
    have hcont_ab := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hint_ab hhalf_mem
    have hy_in : y ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [hy.1]),
      lt_of_lt_of_le (by linarith [hy.2]) (le_max_left _ _)⟩
    have hnhds : Set.uIcc a b ∈ 𝓝 y := by
      rw [Set.uIcc_of_le hab]
      exact Icc_mem_nhds hy_in.1 hy_in.2
    exact (hcont_ab.continuousAt hnhds).continuousWithinAt
  -- Integration by parts for `H₀`: `∫_{Ioo 0 1} H₀ * deriv χ = -∫_{Ioo 0 1} k * χ`.
  have hH₀_ibp : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ y in Set.Ioo (0 : ℝ) 1, H₀ y * deriv χ y = -∫ y in Set.Ioo (0 : ℝ) 1, k y * χ y := by
    intro χ hχ_sm hχ_cs hχ_supp
    rcases compact_tsupport_Ioo_bounds hχ_cs hχ_supp with ⟨a, b, ha0, ha_half, hb_half, hb1, hsub_ab⟩
    have hab : a ≤ b := by linarith
    have hIoc_sub : Set.Ioc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hχ_a : χ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsub_ab h).1.ne rfl)
    have hχ_b : χ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsub_ab h).2.ne rfl)
    have hχ'_sub : tsupport (deriv χ) ⊆ Set.Ioo a b := Set.Subset.trans tsupport_deriv_subset hsub_ab
    have hLHS_eq : ∫ y in Set.Ioo (0 : ℝ) 1, H₀ y * deriv χ y = ∫ y in Set.Ioc a b, H₀ y * deriv χ y := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoc_sub (fun y hy => ?_)
      have hnot : y ∉ tsupport (deriv χ) := fun h => hy.2 ⟨(hχ'_sub h).1, (hχ'_sub h).2.le⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hRHS_eq : ∫ y in Set.Ioo (0 : ℝ) 1, k y * χ y = ∫ y in Set.Ioc a b, k y * χ y := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoc_sub (fun y hy => ?_)
      have hnot : y ∉ tsupport χ := fun h => hy.2 ⟨(hsub_ab h).1, (hsub_ab h).2.le⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [hLHS_eq, hRHS_eq]
    -- Rewrite `H₀ y = (∫ t in a..y, k t) - (∫ t in a..(1/2), k t)`.
    have hk_ab : IntegrableOn k (Set.Icc a b) volume := hk_int.mono_set hIcc_sub
    have hH₀_split : ∀ y ∈ Set.Ioc a b, H₀ y = (∫ t in a..y, k t) - (∫ t in a..(1 / 2 : ℝ), k t) := by
      intro y hy
      have h1 : IntervalIntegrable k volume a (1 / 2 : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha_half.le).mpr
          (hk_ab.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
      have h2 : IntervalIntegrable k volume (1 / 2 : ℝ) y := by
        rcases le_total (1 / 2 : ℝ) y with hle | hle
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
            (hk_ab.mono_set (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩))
        · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
            (hk_ab.mono_set (fun t ht => ⟨by linarith [ht.1, hy.1], by linarith [ht.2]⟩))).symm
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2
      dsimp [H₀]; linarith
    have hχ'_c : Continuous (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_sm).2.continuous
    have hconst_zero : ∫ y in Set.Ioc a b, (∫ t in a..(1 / 2 : ℝ), k t) * deriv χ y = 0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hχ_sm.differentiable (by decide)).differentiableAt.hasDerivAt)
        (hχ'_c.intervalIntegrable a b)
      rw [hftc, hχ_a, hχ_b, sub_self, mul_zero]
    -- Swap order of integration on `Set.Ioc a b ×ˢ Set.Ioc a b`.
    let F : ℝ × ℝ → ℝ := fun q => if q.2 ≤ q.1 then k q.2 * deriv χ q.1 else 0
    have hF_int : Integrable F ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
      rcases (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hχ'_c.continuousOn with ⟨M, hM⟩
      have hmeas_cond : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} := isClosed_le continuous_snd continuous_fst |>.measurableSet
      have hprod_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => k q.2 * deriv χ q.1)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
        have hk_m : AEStronglyMeasurable k (volume.restrict (Set.Ioc a b)) :=
          (hk_ab.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
        exact (hk_m.comp_snd).mul (hχ'_c.aestronglyMeasurable.comp_fst)
      have hF_meas : AEStronglyMeasurable F
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
        hprod_meas.indicator hmeas_cond |>.congr (Eventually.of_forall (fun q => by
          simp only [F, Set.indicator_apply, Set.mem_setOf_eq]))
      have hdom : Integrable (fun q : ℝ × ℝ => ‖k q.2‖ * M)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
        have h1 : Integrable (fun _ : ℝ => M) (volume.restrict (Set.Ioc a b)) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun t : ℝ => ‖k t‖) (volume.restrict (Set.Ioc a b)) :=
          (hk_ab.mono_set Set.Ioc_subset_Icc_self).norm
        simpa [mul_comm] using h1.mul_prod h2
      refine hdom.mono' hF_meas ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      by_cases hle : q.2 ≤ q.1
      · simp only [F, if_pos hle, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM q.1 ⟨hq.1.1.le, hq.1.2⟩) (norm_nonneg _)
      · simp only [F, if_neg hle, norm_zero]
        have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM q.1 ⟨hq.1.1.le, hq.1.2⟩)
        exact mul_nonneg (norm_nonneg _) hM_nn
    have hswap := MeasureTheory.integral_integral_swap (f := fun y t => F (y, t)) hF_int
    have hF_lhs : (∫ y in Set.Ioc a b, ∫ t in Set.Ioc a b, F (y, t)) =
        ∫ y in Set.Ioc a b, (∫ t in a..y, k t) * deriv χ y := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      rw [intervalIntegral.integral_of_le hy.1.le, ← integral_mul_const]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases h1 : t ∈ Set.Ioc a b
      · by_cases h2 : t ≤ y
        · have ht : t ∈ Set.Ioc a y := ⟨h1.1, h2⟩
          simp [F, h1, h2, ht]
        · have ht : t ∉ Set.Ioc a y := fun h => h2 h.2
          simp [F, h1, h2, ht]
      · have ht : t ∉ Set.Ioc a y := fun h => h1 ⟨h.1, le_trans h.2 hy.2⟩
        simp [h1, ht]
    have hF_rhs : (∫ t in Set.Ioc a b, ∫ y in Set.Ioc a b, F (y, t)) =
        -∫ t in Set.Ioc a b, k t * χ t := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      have hinner : ∫ y in Set.Ioc a b, F (y, t) = ∫ y in Set.Ioc t b, k t * deriv χ y := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        have h1 : ∀ y : ℝ, y ≠ t →
            (Set.Ioc a b).indicator (fun y => F (y, t)) y =
              (Set.Ioc t b).indicator (fun y => k t * deriv χ y) y := by
          intro y hne
          by_cases hyb : y ∈ Set.Ioc a b
          · by_cases hty : t ≤ y
            · have hlt : t < y := lt_of_le_of_ne hty (Ne.symm hne)
              have hmem : y ∈ Set.Ioc t b := ⟨hlt, hyb.2⟩
              simp [F, hyb, hty, hmem]
            · have hmem : y ∉ Set.Ioc t b := fun h => hty h.1.le
              simp [F, hyb, hty, hmem]
          · have hmem : y ∉ Set.Ioc t b := fun h => hyb ⟨lt_trans ht.1 h.1, h.2⟩
            simp [hyb, hmem]
        refine integral_congr_ae ?_
        have hne_ae : ∀ᵐ y : ℝ ∂volume, y ≠ t := by rw [ae_iff]; simp
        filter_upwards [hne_ae] with y hy
        exact h1 y hy
      rw [hinner, integral_const_mul, ← intervalIntegral.integral_of_le ht.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hχ_sm.differentiable (by decide)).differentiableAt.hasDerivAt)
        (hχ'_c.intervalIntegrable t b)
      rw [hftc, hχ_b, zero_sub, mul_neg]
    have hH₀_int : IntegrableOn (fun y => (∫ t in a..y, k t) * deriv χ y) (Set.Ioc a b) volume := by
      have hc : ContinuousOn (fun y => (∫ t in a..y, k t) * deriv χ y) (Set.Icc a b) := by
        have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk_ab)
          (Set.left_mem_uIcc (a := a) (b := b))
        rw [Set.uIcc_of_le hab] at hp
        exact hp.mul hχ'_c.continuousOn
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hconst_int : IntegrableOn (fun y => (∫ t in a..(1 / 2 : ℝ), k t) * deriv χ y) (Set.Ioc a b) volume :=
      ((continuous_const.mul hχ'_c).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have heq_int : ∫ y in Set.Ioc a b, H₀ y * deriv χ y =
        (∫ y in Set.Ioc a b, (∫ t in a..y, k t) * deriv χ y) -
        ∫ y in Set.Ioc a b, (∫ t in a..(1 / 2 : ℝ), k t) * deriv χ y := by
      rw [← integral_sub hH₀_int hconst_int]
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      rw [hH₀_split y hy]; ring
    rw [heq_int, hconst_zero, sub_zero, ← hF_lhs, hswap, hF_rhs]
  -- Now Du Bois–Reymond: fix a unit bump `η` on `(0, 1)` and set `C := ∫_{Ioo 0 1} (h - H₀) * η`.
  rcases exists_unit_bump (show (0 : ℝ) < 1 by norm_num) with ⟨η, hη_sm, hη_cs, hη_supp, _, hη_int⟩
  have hH₀_mul_int : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
      IntegrableOn (fun y => H₀ y * φ y) (Set.Ioo (0 : ℝ) 1) volume := by
    intro φ hφ_sm hφ_cs hφ_supp
    rcases compact_tsupport_Ioo_bounds hφ_cs hφ_supp with ⟨a, b, ha0, _, _, hb1, hsub_ab⟩
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint_ab : IntegrableOn (fun y => H₀ y * φ y) (Set.Icc a b) volume :=
      ((hH₀_cont.mono hIcc_sub).mul hφ_sm.continuous.continuousOn).integrableOn_compact isCompact_Icc
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have hEq : (Set.Ioo (0 : ℝ) 1).indicator (fun y => H₀ y * φ y) =
        (Set.Icc a b).indicator (fun y => H₀ y * φ y) := by
      ext y
      by_cases h1 : y ∈ Set.Icc a b
      · simp [h1, hIcc_sub h1]
      · have hnot : y ∉ tsupport φ := fun h => h1 ⟨(hsub_ab h).1.le, (hsub_ab h).2.le⟩
        simp [h1, image_eq_zero_of_notMem_tsupport hnot]
    rw [hEq, integrable_indicator_iff measurableSet_Icc]
    exact hint_ab
  have hh_mul_int : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      IntegrableOn (fun y => h y * φ y) (Set.Ioo (0 : ℝ) 1) volume := by
    intro φ hφ_sm hφ_cs
    rcases hφ_cs.exists_bound_of_continuous hφ_sm.continuous with ⟨M, hM⟩
    refine (hh_int.norm.mul_const M).mono' (hh_int.aestronglyMeasurable.mul hφ_sm.continuous.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)
  let C : ℝ := ∫ y in Set.Ioo (0 : ℝ) 1, (h y - H₀ y) * η y
  refine ⟨fun y => H₀ y + C, hH₀_cont.add continuousOn_const, fun φ hφ_sm hφ_cs hφ_supp => ?_⟩
  let Iφ : ℝ := ∫ t, φ t
  let g : ℝ → ℝ := fun t => φ t - Iφ * η t
  have hg_sm : ContDiff ℝ ∞ g := hφ_sm.sub (contDiff_const.mul hη_sm)
  have hg_cs : HasCompactSupport g := hφ_cs.sub hη_cs.mul_left
  have hg_supp : tsupport g ⊆ Set.Ioo (0 : ℝ) 1 := by
    refine Set.Subset.trans (tsupport_sub φ (fun t => Iφ * η t))
      (Set.union_subset hφ_supp (Set.Subset.trans tsupport_mul_subset_right hη_supp))
  rcases compact_tsupport_Ioo_bounds hg_cs hg_supp with ⟨a, b, ha0, _, _, hb1, hg_ab⟩
  let χ : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g t
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_primitive_of_contDiff hg_sm
  have hχ_deriv : deriv χ = g := funext (fun y =>
    (intervalIntegral.integral_hasDerivAt_right (hg_sm.continuous.intervalIntegrable 0 y)
      (hg_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 y)) hg_sm.continuous.continuousAt).deriv)
  -- `∫ t in 0..1, g t = 0`.
  have hg_int_zero : ∫ t, g t = 0 := by
    have hφ_int : Integrable φ volume := hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs
    have hη_int' : Integrable η volume := hη_sm.continuous.integrable_of_hasCompactSupport hη_cs
    dsimp [g, Iφ]
    rw [integral_sub hφ_int (hη_int'.const_mul _), integral_const_mul, hη_int, mul_one, sub_self]
  have hχ_zero_out : ∀ y, y ∉ Set.Icc a b → χ y = 0 := by
    intro y hy
    rcases not_and_or.mp hy with hlt | hgt
    · push Not at hlt
      dsimp [χ]
      have hcongr : ∫ t in (0 : ℝ)..y, g t = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.mem_uIcc] at ht
        have hnot : t ∉ tsupport g := fun h => by
          have hta := (hg_ab h).1
          rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
        exact image_eq_zero_of_notMem_tsupport hnot
      rw [hcongr, intervalIntegral.integral_zero]
    · push Not at hgt
      have h1 : χ y = ∫ t, g t := by
        dsimp [χ]
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
        have hnot : t ∉ tsupport g := fun h => ht ⟨by linarith [(hg_ab h).1], by linarith [(hg_ab h).2]⟩
        exact image_eq_zero_of_notMem_tsupport hnot
      rw [h1, hg_int_zero]
  have hχ_supp : tsupport χ ⊆ Set.Icc a b :=
    closure_minimal (fun y hy => by by_contra h; exact hy (hχ_zero_out y h)) isClosed_Icc
  have hχ_cs : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχ_supp
  have hχ_Ioo : tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Subset.trans hχ_supp (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h1 := hweak χ hχ_sm hχ_cs hχ_Ioo
  have h2 := hH₀_ibp χ hχ_sm hχ_cs hχ_Ioo
  rw [hχ_deriv] at h1 h2
  have hdiff_zero : ∫ y in Set.Ioo (0 : ℝ) 1, (h y - H₀ y) * g y = 0 := by
    have hrew : (fun y => (h y - H₀ y) * g y) = fun y => h y * g y - H₀ y * g y := by ext y; ring
    rw [hrew, integral_sub (hh_mul_int g hg_sm hg_cs) (hH₀_mul_int g hg_sm hg_cs hg_supp)]
    linarith
  have hsplit_g : (fun y => (h y - H₀ y) * g y) =
      fun y => (h y - H₀ y) * φ y - Iφ * ((h y - H₀ y) * η y) := by ext y; dsimp [g]; ring
  rw [hsplit_g] at hdiff_zero
  have hint_φ : IntegrableOn (fun y => (h y - H₀ y) * φ y) (Set.Ioo (0 : ℝ) 1) volume := by
    have hrew : (fun y => (h y - H₀ y) * φ y) = fun y => h y * φ y - H₀ y * φ y := by ext y; ring
    rw [hrew]; exact (hh_mul_int φ hφ_sm hφ_cs).sub (hH₀_mul_int φ hφ_sm hφ_cs hφ_supp)
  have hint_η : IntegrableOn (fun y => (h y - H₀ y) * η y) (Set.Ioo (0 : ℝ) 1) volume := by
    have hrew : (fun y => (h y - H₀ y) * η y) = fun y => h y * η y - H₀ y * η y := by ext y; ring
    rw [hrew]; exact (hh_mul_int η hη_sm hη_cs).sub (hH₀_mul_int η hη_sm hη_cs hη_supp)
  rw [integral_sub hint_φ (hint_η.const_mul Iφ), integral_const_mul] at hdiff_zero
  have hIφ_eq : Iφ = ∫ y in Set.Ioo (0 : ℝ) 1, φ y := by
    dsimp [Iφ]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)).symm
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_supp h))
  have hadd_C : ∫ y in Set.Ioo (0 : ℝ) 1, (H₀ y + C) * φ y =
      (∫ y in Set.Ioo (0 : ℝ) 1, H₀ y * φ y) + C * Iφ := by
    have hrew : (fun y => (H₀ y + C) * φ y) = fun y => H₀ y * φ y + C * φ y := by ext y; ring
    rw [hrew, integral_add (hH₀_mul_int φ hφ_sm hφ_cs hφ_supp)
      ((hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn.const_mul C),
      integral_const_mul, hIφ_eq]
  have hsub_φ : ∫ y in Set.Ioo (0 : ℝ) 1, (h y - H₀ y) * φ y =
      (∫ y in Set.Ioo (0 : ℝ) 1, h y * φ y) - ∫ y in Set.Ioo (0 : ℝ) 1, H₀ y * φ y := by
    have hrew : (fun y => (h y - H₀ y) * φ y) = fun y => h y * φ y - H₀ y * φ y := by ext y; ring
    rw [hrew, integral_sub (hh_mul_int φ hφ_sm hφ_cs) (hH₀_mul_int φ hφ_sm hφ_cs hφ_supp)]
  dsimp [C] at hadd_C
  linarith

-- ============================================================================
-- Section 4: Key 2D Sobolev Lemma — `|g₀| ≤ 1/2` on `(0, 1) × G` implies `|g₀| ≤ 1/2` a.e.
-- ============================================================================

private lemma ae_le_half_of_weak_prod
    {G : Set ℝ} (hG_open : IsOpen G) (hG_sub : G ⊆ Set.Ioo (0 : ℝ) 1)
    (hG_dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ y ∈ G, y ∈ Set.Ioo a b)
    {w g₀ g₁ : ℝ × ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume)
    (hg₀_int : IntegrableOn g₀ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume)
    (hg₁_int : IntegrableOn g₁ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume)
    (hweak0 : ∀ ψ χ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, w p * (deriv ψ p.1 * χ p.2) =
        -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g₀ p * (ψ p.1 * χ p.2))
    (hweak1 : ∀ ψ χ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, w p * (ψ p.1 * deriv χ p.2) =
        -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g₁ p * (ψ p.1 * χ p.2))
    (hg₀_G : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ G)), |g₀ p| ≤ 1 / 2) :
    ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)), |g₀ p| ≤ 1 / 2 := by
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  -- Step 1: For all nonnegative `ψ, χ ∈ C_c^∞(0, 1)`, `|∫_Q g₀ (ψ ⊗ χ)| ≤ (1/2) (∫ ψ)(∫ χ)`.
  have hprod_bound : ∀ ψ χ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 → (∀ x, 0 ≤ ψ x) →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 → (∀ y, 0 ≤ χ y) →
      |∫ p in Q, g₀ p * (ψ p.1 * χ p.2)| ≤ (1 / 2) * (∫ x, ψ x) * (∫ y, χ y) := by
    intro ψ χ hψ_sm hψ_cs hψ_supp hψ_nn hχ_sm hχ_cs hχ_supp hχ_nn
    let h : ℝ → ℝ := fun y => ∫ x in Set.Ioo (0 : ℝ) 1, g₀ (x, y) * ψ x
    let k : ℝ → ℝ := fun y => -∫ x in Set.Ioo (0 : ℝ) 1, g₁ (x, y) * deriv ψ x
    have hψ_bdd : ∃ M : ℝ, ∀ x, ‖ψ x‖ ≤ M := hψ_cs.exists_bound_of_continuous hψ_sm.continuous
    have hψ'_sm : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_sm).2
    have hψ'_cs : HasCompactSupport (deriv ψ) := hψ_cs.deriv
    have hψ'_supp : tsupport (deriv ψ) ⊆ Set.Ioo (0 : ℝ) 1 := Set.Subset.trans tsupport_deriv_subset hψ_supp
    have hψ'_bdd : ∃ M : ℝ, ∀ x, ‖deriv ψ x‖ ≤ M := hψ'_cs.exists_bound_of_continuous hψ'_sm.continuous
    have hg0ψ_int : Integrable (fun p : ℝ × ℝ => g₀ p * ψ p.1)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rcases hψ_bdd with ⟨M, hM⟩
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (hg₀_int.norm.mul_const M).mono'
        (hg₀_int.aestronglyMeasurable.mul (hψ_sm.continuous.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards with p
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM p.1) (norm_nonneg _)
    have hg1ψ'_int : Integrable (fun p : ℝ × ℝ => g₁ p * deriv ψ p.1)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rcases hψ'_bdd with ⟨M, hM⟩
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (hg₁_int.norm.mul_const M).mono'
        (hg₁_int.aestronglyMeasurable.mul (hψ'_sm.continuous.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards with p
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM p.1) (norm_nonneg _)
    have hh_int : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume := hg0ψ_int.integral_prod_right
    have hk_int : IntegrableOn k (Set.Ioo (0 : ℝ) 1) volume := hg1ψ'_int.integral_prod_right.neg
    -- Verify weak derivative relation `∫ h * φ' = -∫ k * φ` via `hweak0` and `hweak1`.
    have hweak_hk : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ y in Set.Ioo (0 : ℝ) 1, h y * deriv φ y = -∫ y in Set.Ioo (0 : ℝ) 1, k y * φ y := by
      intro φ hφ_sm hφ_cs hφ_supp
      have hφ'_sm : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_sm).2
      have hφ'_cs : HasCompactSupport (deriv φ) := hφ_cs.deriv
      have hφ'_supp : tsupport (deriv φ) ⊆ Set.Ioo (0 : ℝ) 1 := Set.Subset.trans tsupport_deriv_subset hφ_supp
      have heq0 := hweak0 ψ (deriv φ) hψ_sm hψ_cs hψ_supp hφ'_sm hφ'_cs hφ'_supp
      have heq1 := hweak1 (deriv ψ) φ hψ'_sm hψ'_cs hψ'_supp hφ_sm hφ_cs hφ_supp
      have hcross : ∫ p in Q, g₀ p * (ψ p.1 * deriv φ p.2) = ∫ p in Q, g₁ p * (deriv ψ p.1 * φ p.2) := by
        linarith
      -- Rewrite both sides as iterated integrals in `y` then `x`.
      have hL : ∫ y in Set.Ioo (0 : ℝ) 1, h y * deriv φ y = ∫ p in Q, g₀ p * (ψ p.1 * deriv φ p.2) := by
        have hint : Integrable (fun p : ℝ × ℝ => g₀ p * (ψ p.1 * deriv φ p.2))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rcases hφ'_cs.exists_bound_of_continuous hφ'_sm.continuous with ⟨M, hM⟩
          refine (hg0ψ_int.norm.mul_const M).mono'
            ((hg0ψ_int.aestronglyMeasurable.mul (hφ'_sm.continuous.aestronglyMeasurable.comp_snd)).congr
              (Eventually.of_forall (fun p => by simp [mul_assoc]))) ?_
          filter_upwards with p
          rw [← mul_assoc, norm_mul]
          exact mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        rw [MeasureTheory.integral_prod_symm _ hint]
        refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
        dsimp [h]
        rw [← integral_mul_const]
        congr 1; ext x; ring
      have hR : -∫ y in Set.Ioo (0 : ℝ) 1, k y * φ y = ∫ p in Q, g₁ p * (deriv ψ p.1 * φ p.2) := by
        have hint : Integrable (fun p : ℝ × ℝ => g₁ p * (deriv ψ p.1 * φ p.2))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
          rcases hφ_cs.exists_bound_of_continuous hφ_sm.continuous with ⟨M, hM⟩
          refine (hg1ψ'_int.norm.mul_const M).mono'
            ((hg1ψ'_int.aestronglyMeasurable.mul (hφ_sm.continuous.aestronglyMeasurable.comp_snd)).congr
              (Eventually.of_forall (fun p => by simp [mul_assoc]))) ?_
          filter_upwards with p
          rw [← mul_assoc, norm_mul]
          exact mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        rw [MeasureTheory.integral_prod_symm _ hint, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
        dsimp [k]
        rw [neg_mul, neg_neg, ← integral_mul_const]
        congr 1; ext x; ring
      rw [hL, hR, hcross]
    -- Apply 1D Du Bois–Reymond to get a continuous representative `H` of `h` on `(0, 1)`.
    rcases du_bois_reymond_1d hh_int hk_int hweak_hk with ⟨H, hH_cont, hH_eq⟩
    -- Helper: for any `φ ∈ C_c^∞(0, 1)`, `∫_Q g₀ (ψ ⊗ φ) = ∫_{Ioo 0 1} H * φ`.
    have hQ_eq_H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ p in Q, g₀ p * (ψ p.1 * φ p.2) = ∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y := by
      intro φ hφ_sm hφ_cs hφ_supp
      rw [← hH_eq φ hφ_sm hφ_cs hφ_supp]
      have hint : Integrable (fun p : ℝ × ℝ => g₀ p * (ψ p.1 * φ p.2))
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
        rcases hφ_cs.exists_bound_of_continuous hφ_sm.continuous with ⟨M, hM⟩
        refine (hg0ψ_int.norm.mul_const M).mono'
          ((hg0ψ_int.aestronglyMeasurable.mul (hφ_sm.continuous.aestronglyMeasurable.comp_snd)).congr
            (Eventually.of_forall (fun p => by simp [mul_assoc]))) ?_
        filter_upwards with p
        rw [← mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      dsimp [h]
      rw [← integral_mul_const]
      congr 1; ext x; ring
    -- Bound `|H y₀| ≤ (1 / 2) * ∫ ψ` for every `y₀ ∈ G`.
    have hH_on_G : ∀ y₀ ∈ G, |H y₀| ≤ (1 / 2) * ∫ x, ψ x := by
      intro y₀ hy₀
      by_contra hgt
      push_neg at hgt
      let ε := (|H y₀| - (1 / 2) * ∫ x, ψ x) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hcont_at : ContinuousAt H y₀ := hH_cont.continuousAt (isOpen_Ioo.mem_nhds (hG_sub hy₀))
      rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ₁, hδ₁, hclose⟩
      rcases Metric.isOpen_iff.mp hG_open y₀ hy₀ with ⟨δ₂, hδ₂, hball⟩
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      rcases exists_unit_bump (show y₀ - δ < y₀ + δ by linarith) with
        ⟨φ, hφ_sm, hφ_cs, hφ_supp, hφ_nn, hφ_int⟩
      have hφ_in_G : tsupport φ ⊆ G := by
        intro y hy
        have hmem := hφ_supp hy
        exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hmem.1, min_le_right δ₁ δ₂], by linarith [hmem.2, min_le_right δ₁ δ₂]⟩)
      have hφ_in_Ioo : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 := Set.Subset.trans hφ_in_G hG_sub
      -- Upper bound: `|∫ H φ| = |∫_Q g₀ (ψ ⊗ φ)| ≤ (1/2) * ∫ ψ`.
      have hub : |∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y| ≤ (1 / 2) * ∫ x, ψ x := by
        rw [← hQ_eq_H φ hφ_sm hφ_cs hφ_in_Ioo]
        have hQ_to_G : ∫ p in Q, g₀ p * (ψ p.1 * φ p.2) =
            ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ G, g₀ p * (ψ p.1 * φ p.2) := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ_meas
            (Set.prod_mono Set.Subset.rfl hG_sub) (fun p hp => ?_)
          have hnot : p.2 ∉ tsupport φ := fun h => hp.2 ⟨hp.1.1, hφ_in_G h⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
        rw [hQ_to_G]
        have hnorm_le : ‖∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ G, g₀ p * (ψ p.1 * φ p.2)‖ ≤
            ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ G, (1 / 2) * (ψ p.1 * φ p.2) := by
          have hint_rhs : IntegrableOn (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (ψ p.1 * φ p.2))
              (Set.Ioo (0 : ℝ) 1 ×ˢ G) volume := by
            have h1 : Integrable (fun p : ℝ × ℝ => ψ p.1 * φ p.2) volume := by
              rw [Measure.volume_eq_prod]
              exact (hψ_sm.continuous.integrable_of_hasCompactSupport hψ_cs).mul_prod
                (hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs)
            exact (h1.const_mul (1 / 2 : ℝ)).integrableOn
          refine le_trans (norm_integral_le_integral_norm _) ?_
          refine integral_mono_ae ?_ hint_rhs ?_
          · have hsub_int : IntegrableOn (fun p : ℝ × ℝ => g₀ p * (ψ p.1 * φ p.2))
                (Set.Ioo (0 : ℝ) 1 ×ˢ G) volume := by
              have hq : IntegrableOn (fun p : ℝ × ℝ => g₀ p * (ψ p.1 * φ p.2)) Q volume := by
                rcases hφ_cs.exists_bound_of_continuous hφ_sm.continuous with ⟨M, hM⟩
                rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
                refine (hg0ψ_int.norm.mul_const M).mono'
                  ((hg0ψ_int.aestronglyMeasurable.mul (hφ_sm.continuous.aestronglyMeasurable.comp_snd)).congr
                    (Eventually.of_forall (fun p => by simp [mul_assoc]))) ?_
                filter_upwards with p
                rw [← mul_assoc, norm_mul]
                exact mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
              exact hq.mono_set (Set.prod_mono Set.Subset.rfl hG_sub)
            exact hsub_int.norm
          · filter_upwards [hg₀_G] with p hp
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hψ_nn p.1) (hφ_nn p.2))]
            exact mul_le_mul_of_nonneg_right hp (mul_nonneg (hψ_nn p.1) (hφ_nn p.2))
        have hrhs_eq : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ G, (1 / 2 : ℝ) * (ψ p.1 * φ p.2) =
            (1 / 2 : ℝ) * ∫ x, ψ x := by
          rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
            MeasureTheory.integral_prod_mul]
          have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, ψ x = ∫ x, ψ x :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
              image_eq_zero_of_notMem_tsupport (fun h => hx (hψ_supp h)))
          have h2 : ∫ y in G, φ y = ∫ y, φ y :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
              image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_in_G h)))
          rw [h1, h2, hφ_int, mul_one]
        rw [← Real.norm_eq_abs]
        linarith
      -- Lower bound: `|∫ H φ - H y₀| ≤ ε`, so `|∫ H φ| ≥ |H y₀| - ε > (1/2) ∫ ψ`.
      have hφ_Ioo_int : ∫ y in Set.Ioo (0 : ℝ) 1, φ y = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
          image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_in_Ioo h))), hφ_int]
      have hdiff_le : |(∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y) - H y₀| ≤ ε := by
        have hrew : (∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y) - H y₀ =
            ∫ y in Set.Ioo (0 : ℝ) 1, (H y - H y₀) * φ y := by
          have hintH : IntegrableOn (fun y => H y * φ y) (Set.Ioo (0 : ℝ) 1) volume := by
            rcases compact_tsupport_Ioo_bounds hφ_cs hφ_in_Ioo with ⟨a, b, ha0, _, _, hb1, hsub_ab⟩
            have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have h1 : IntegrableOn (fun y => H y * φ y) (Set.Icc a b) volume :=
              ((hH_cont.mono hIcc_sub).mul hφ_sm.continuous.continuousOn).integrableOn_compact isCompact_Icc
            rw [← integrable_indicator_iff measurableSet_Ioo]
            have heq : (Set.Ioo (0 : ℝ) 1).indicator (fun y => H y * φ y) =
                (Set.Icc a b).indicator (fun y => H y * φ y) := by
              ext y
              by_cases hy : y ∈ Set.Icc a b
              · simp [hy, hIcc_sub hy]
              · simp [hy, image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(hsub_ab h).1.le, (hsub_ab h).2.le⟩)]
            rw [heq, integrable_indicator_iff measurableSet_Icc]; exact h1
          have hintC : IntegrableOn (fun y => H y₀ * φ y) (Set.Ioo (0 : ℝ) 1) volume :=
            ((hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn.const_mul (H y₀))
          have hsub := integral_sub hintH hintC
          rw [integral_const_mul, hφ_Ioo_int, mul_one] at hsub
          rw [← hsub]
          congr 1; ext y; ring
        rw [hrew, ← Real.norm_eq_abs]
        refine le_trans (norm_integral_le_integral_norm _) ?_
        have hpt : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ‖(H y - H y₀) * φ y‖ ≤ ε * φ y := by
          intro y _
          by_cases hmem : y ∈ tsupport φ
          · have hdist : dist y y₀ < δ₁ := by
              have h1 := hφ_supp hmem
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [h1.1, min_le_left δ₁ δ₂], by linarith [h1.2, min_le_left δ₁ δ₂]⟩
            have hHcl : |H y - H y₀| < ε := by simpa [Real.dist_eq] using hclose hdist
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn y)]
            exact mul_le_mul_of_nonneg_right hHcl.le (hφ_nn y)
          · rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero, mul_zero, norm_zero]
        have hint_lhs : IntegrableOn (fun y => ‖(H y - H y₀) * φ y‖) (Set.Ioo (0 : ℝ) 1) volume := by
          have hint_rhs : IntegrableOn (fun y => ε * φ y) (Set.Ioo (0 : ℝ) 1) volume :=
            (hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn.const_mul ε
          refine hint_rhs.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy => by
            rw [norm_norm]; exact hpt y hy))
          rcases compact_tsupport_Ioo_bounds hφ_cs hφ_in_Ioo with ⟨a, b, ha0, _, _, hb1, hsub_ab⟩
          have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have h1 : IntegrableOn (fun y => (H y - H y₀) * φ y) (Set.Icc a b) volume :=
            (((hH_cont.mono hIcc_sub).sub continuousOn_const).mul hφ_sm.continuous.continuousOn).integrableOn_compact
              isCompact_Icc
          have h2 : IntegrableOn (fun y => (H y - H y₀) * φ y) (Set.Ioo (0 : ℝ) 1) volume := by
            rw [← integrable_indicator_iff measurableSet_Ioo]
            have heq : (Set.Ioo (0 : ℝ) 1).indicator (fun y => (H y - H y₀) * φ y) =
                (Set.Icc a b).indicator (fun y => (H y - H y₀) * φ y) := by
              ext y
              by_cases hy : y ∈ Set.Icc a b
              · simp [hy, hIcc_sub hy]
              · simp [hy, image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(hsub_ab h).1.le, (hsub_ab h).2.le⟩)]
            rw [heq, integrable_indicator_iff measurableSet_Icc]; exact h1
          exact h2.norm.aestronglyMeasurable
        have hle := setIntegral_mono_on hint_lhs
          ((hφ_sm.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn.const_mul ε)
          measurableSet_Ioo hpt
        rw [integral_const_mul, hφ_Ioo_int, mul_one] at hle
        exact hle
      have htri : |H y₀| - |∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y| ≤
          |(∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y) - H y₀| := by
        have := abs_sub_abs_le_abs_sub (H y₀) (∫ y in Set.Ioo (0 : ℝ) 1, H y * φ y)
        rw [abs_sub_comm] at this
        exact this
      dsimp [ε] at hdiff_le
      linarith
    -- By continuity of `H` and density of `G` in `(0, 1)`, `|H y| ≤ (1/2) ∫ ψ` for ALL `y ∈ (0, 1)`.
    have hH_all : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |H y| ≤ (1 / 2) * ∫ x, ψ x := by
      intro y hy
      by_contra hgt
      push_neg at hgt
      let ε := |H y| - (1 / 2) * ∫ x, ψ x
      have hε : 0 < ε := by dsimp [ε]; linarith
      rcases Metric.continuousAt_iff.mp (hH_cont.continuousAt (isOpen_Ioo.mem_nhds hy)) ε hε with ⟨δ, hδ, hclose⟩
      let a := max 0 (y - δ)
      let b := min 1 (y + δ)
      have hab : a < b := lt_min (max_lt zero_lt_one (by linarith [hy.2])) (max_lt (by linarith [hy.1]) (by linarith))
      rcases hG_dense a b (le_max_left _ _) hab (min_le_left _ _) with ⟨y₀, hy₀_G, hy₀_ab⟩
      have hdist : dist y₀ y < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy₀_ab.1, le_max_right (0 : ℝ) (y - δ)],
               by linarith [hy₀_ab.2, min_le_right (1 : ℝ) (y + δ)]⟩
      have hcl : |H y₀ - H y| < ε := by simpa [Real.dist_eq] using hclose hdist
      have hGbd := hH_on_G y₀ hy₀_G
      have htri : |H y| - |H y₀| ≤ |H y₀ - H y| := by
        have := abs_sub_abs_le_abs_sub (H y) (H y₀)
        rw [abs_sub_comm] at this; exact this
      dsimp [ε] at hcl
      linarith
    -- Conclude for `χ`: `|∫_Q g₀ (ψ ⊗ χ)| = |∫_{Ioo 0 1} H χ| ≤ (1/2) (∫ ψ) (∫ χ)`.
    rw [hQ_eq_H χ hχ_sm hχ_cs hχ_supp, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hint_Hχ : IntegrableOn (fun y => ‖H y * χ y‖) (Set.Ioo (0 : ℝ) 1) volume := by
      rcases compact_tsupport_Ioo_bounds hχ_cs hχ_supp with ⟨a, b, ha0, _, _, hb1, hsub_ab⟩
      have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1 : IntegrableOn (fun y => H y * χ y) (Set.Icc a b) volume :=
        ((hH_cont.mono hIcc_sub).mul hχ_sm.continuous.continuousOn).integrableOn_compact isCompact_Icc
      have h2 : IntegrableOn (fun y => H y * χ y) (Set.Ioo (0 : ℝ) 1) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have heq : (Set.Ioo (0 : ℝ) 1).indicator (fun y => H y * χ y) =
            (Set.Icc a b).indicator (fun y => H y * χ y) := by
          ext y
          by_cases hy : y ∈ Set.Icc a b
          · simp [hy, hIcc_sub hy]
          · simp [hy, image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(hsub_ab h).1.le, (hsub_ab h).2.le⟩)]
        rw [heq, integrable_indicator_iff measurableSet_Icc]; exact h1
      exact h2.norm
    have hle := setIntegral_mono_on hint_Hχ
      ((hχ_sm.continuous.integrable_of_hasCompactSupport hχ_cs).integrableOn.const_mul ((1 / 2) * ∫ x, ψ x))
      measurableSet_Ioo (fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn y)]
        exact mul_le_mul_of_nonneg_right (hH_all y hy) (hχ_nn y))
    have hχ_Ioo : ∫ y in Set.Ioo (0 : ℝ) 1, χ y = ∫ y, χ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
        image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_supp h)))
    rw [integral_const_mul, hχ_Ioo] at hle
    exact hle
  -- Step 2: Approximate any closed square `Metric.closedBall p₀ δ ⊂ Q` by smooth bumps + DCT.
  have hball_bound : ∀ p₀ ∈ Q, ∀ δ : ℝ, 0 < δ → Metric.closedBall p₀ δ ⊆ Q →
      |∫ p in Metric.closedBall p₀ δ, g₀ p| ≤ (1 / 2) * (2 * δ) ^ 2 := by
    intro p₀ hp₀ δ hδ hsub
    have h1 : 0 < p₀.1 - δ := (hsub (a := (p₀.1 - δ, p₀.2)) (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hδ, hδ.le])).1.1
    have h2 : p₀.1 + δ < 1 := (hsub (a := (p₀.1 + δ, p₀.2)) (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hδ, hδ.le])).1.2
    have h3 : 0 < p₀.2 - δ := (hsub (a := (p₀.1, p₀.2 - δ)) (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hδ, hδ.le])).2.1
    have h4 : p₀.2 + δ < 1 := (hsub (a := (p₀.1, p₀.2 + δ)) (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hδ, hδ.le])).2.2
    let m : ℝ := min (min (p₀.1 - δ) (1 - (p₀.1 + δ))) (min (p₀.2 - δ) (1 - (p₀.2 + δ)))
    have hm : 0 < m := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    let ε : ℕ → ℝ := fun n => m / (2 * ((n : ℝ) + 1))
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => div_pos hm (by positivity)
    have hε_lt : ∀ n : ℕ, ε n < m := fun n => by
      dsimp [ε]
      have hden : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_self hm hden
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    let bx : ℕ → ContDiffBump p₀.1 := fun n => ⟨δ, δ + ε n, hδ, by linarith [hε_pos n]⟩
    let by_ : ℕ → ContDiffBump p₀.2 := fun n => ⟨δ, δ + ε n, hδ, by linarith [hε_pos n]⟩
    have hbx_supp : ∀ n, tsupport (bx n : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := fun n x hx => by
      rw [(bx n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      have he : ε n < m := hε_lt n
      have hm1 : m ≤ p₀.1 - δ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hm2 : m ≤ 1 - (p₀.1 + δ) := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hby_supp : ∀ n, tsupport (by_ n : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := fun n y hy => by
      rw [(by_ n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
      have he : ε n < m := hε_lt n
      have hm3 : m ≤ p₀.2 - δ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm4 : m ≤ 1 - (p₀.2 + δ) := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hn_bound : ∀ n : ℕ,
        |∫ p in Q, g₀ p * ((bx n : ℝ → ℝ) p.1 * (by_ n : ℝ → ℝ) p.2)| ≤
          (1 / 2) * (2 * (δ + ε n)) ^ 2 := by
      intro n
      have h1 := hprod_bound (bx n) (by_ n) (bx n).contDiff (bx n).hasCompactSupport (hbx_supp n)
        (fun x => (bx n).nonneg' x) (by_ n).contDiff (by_ n).hasCompactSupport (hby_supp n)
        (fun y => (by_ n).nonneg' y)
      have hix : ∫ x, (bx n : ℝ → ℝ) x ≤ 2 * (δ + ε n) := by
        have heq : ∫ x, (bx n : ℝ → ℝ) x = ∫ x in Set.Icc (p₀.1 - (δ + ε n)) (p₀.1 + (δ + ε n)), (bx n : ℝ → ℝ) x := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
          refine image_eq_zero_of_notMem_tsupport (fun h => hx ?_)
          rw [(bx n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [heq]
        have hle : ∫ x in Set.Icc (p₀.1 - (δ + ε n)) (p₀.1 + (δ + ε n)), (bx n : ℝ → ℝ) x ≤
            ∫ _ in Set.Icc (p₀.1 - (δ + ε n)) (p₀.1 + (δ + ε n)), (1 : ℝ) :=
          setIntegral_mono_on
            ((bx n).continuous.integrable_of_hasCompactSupport (bx n).hasCompactSupport).integrableOn
            (continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc (fun x _ => (bx n).le_one)
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [hε_pos n])] at hle
        linarith
      have hiy : ∫ y, (by_ n : ℝ → ℝ) y ≤ 2 * (δ + ε n) := by
        have heq : ∫ y, (by_ n : ℝ → ℝ) y = ∫ y in Set.Icc (p₀.2 - (δ + ε n)) (p₀.2 + (δ + ε n)), (by_ n : ℝ → ℝ) y := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
          refine image_eq_zero_of_notMem_tsupport (fun h => hy ?_)
          rw [(by_ n).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [heq]
        have hle : ∫ y in Set.Icc (p₀.2 - (δ + ε n)) (p₀.2 + (δ + ε n)), (by_ n : ℝ → ℝ) y ≤
            ∫ _ in Set.Icc (p₀.2 - (δ + ε n)) (p₀.2 + (δ + ε n)), (1 : ℝ) :=
          setIntegral_mono_on
            ((by_ n).continuous.integrable_of_hasCompactSupport (by_ n).hasCompactSupport).integrableOn
            (continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc (fun y _ => (by_ n).le_one)
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [hε_pos n])] at hle
        linarith
      have hix_nn : 0 ≤ ∫ x, (bx n : ℝ → ℝ) x := integral_nonneg (fun x => (bx n).nonneg' x)
      have hiy_nn : 0 ≤ ∫ y, (by_ n : ℝ → ℝ) y := integral_nonneg (fun y => (by_ n).nonneg' y)
      nlinarith
    -- Pass to the limit as `n → ∞` via Dominated Convergence on `Q`.
    have hlhs_tend : Tendsto (fun n : ℕ => ∫ p in Q, g₀ p * ((bx n : ℝ → ℝ) p.1 * (by_ n : ℝ → ℝ) p.2))
        atTop (𝓝 (∫ p in Metric.closedBall p₀ δ, g₀ p)) := by
      have hlim_eq : ∫ p in Metric.closedBall p₀ δ, g₀ p =
          ∫ p in Q, (Metric.closedBall p₀ δ).indicator g₀ p := by
        rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet, Set.inter_eq_right.mpr hsub]
      rw [hlim_eq]
      refine tendsto_integral_of_dominated_convergence (fun p => ‖g₀ p‖) ?_ hg₀_int.norm ?_ ?_
      · intro n
        exact hg₀_int.aestronglyMeasurable.mul
          ((((bx n).continuous.comp continuous_fst).mul
            ((by_ n).continuous.comp continuous_snd)).aestronglyMeasurable)
      · intro n
        filter_upwards with p
        have hle1 : (bx n : ℝ → ℝ) p.1 * (by_ n : ℝ → ℝ) p.2 ≤ 1 := by
          nlinarith [(bx n).nonneg' p.1, (bx n).le_one (x := p.1), (by_ n).nonneg' p.2, (by_ n).le_one (x := p.2)]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg ((bx n).nonneg' p.1) ((by_ n).nonneg' p.2))]
        exact mul_le_of_le_one_right (abs_nonneg _) hle1
      · filter_upwards with p
        by_cases hp : p ∈ Metric.closedBall p₀ δ
        · rw [Set.indicator_of_mem hp]
          refine tendsto_const_nhds.congr (fun n => ?_)
          rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
          have h1 : (bx n : ℝ → ℝ) p.1 = 1 := (bx n).one_of_mem_closedBall hp.1
          have h2 : (by_ n : ℝ → ℝ) p.2 = 1 := (by_ n).one_of_mem_closedBall hp.2
          rw [h1, h2, mul_one, mul_one]
        · rw [Set.indicator_of_notMem hp]
          rw [Metric.mem_closedBall, Prod.dist_eq, not_le, lt_max_iff] at hp
          refine tendsto_const_nhds.congr' ?_
          rcases hp with hgt1 | hgt2
          · have hev : ∀ᶠ n in atTop, ε n < dist p.1 p₀.1 - δ :=
              hε_tend.eventually (gt_mem_nhds (by linarith))
            filter_upwards [hev] with n hn
            have hnot : p.1 ∉ tsupport (bx n : ℝ → ℝ) := by
              rw [(bx n).tsupport_eq, Metric.mem_closedBall]; linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, mul_zero]
          · have hev : ∀ᶠ n in atTop, ε n < dist p.2 p₀.2 - δ :=
              hε_tend.eventually (gt_mem_nhds (by linarith))
            filter_upwards [hev] with n hn
            have hnot : p.2 ∉ tsupport (by_ n : ℝ → ℝ) := by
              rw [(by_ n).tsupport_eq, Metric.mem_closedBall]; linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
    have hrhs_tend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (2 * (δ + ε n)) ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * (2 * δ) ^ 2)) := by
      have h1 : Tendsto (fun n => δ + ε n) atTop (𝓝 (δ + 0)) := tendsto_const_nhds.add hε_tend
      rw [add_zero] at h1
      exact ((h1.const_mul 2).pow 2).const_mul (1 / 2 : ℝ)
    exact le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlhs_tend) hrhs_tend
      (Eventually.of_forall hn_bound)
  -- Step 3: Lebesgue differentiation theorem (`IsUnifLocDoublingMeasure.ae_tendsto_average`) on `ℝ × ℝ`.
  let g₀_ext : ℝ × ℝ → ℝ := Q.indicator g₀
  have hg₀_ext_int : Integrable g₀_ext volume := (integrable_indicator_iff hQ_meas).mpr hg₀_int
  have hldt := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (ℝ × ℝ)))
    hg₀_ext_int.locallyIntegrable 1
  have hldt_Q : ∀ᵐ p₀ ∂(volume.restrict Q),
      Tendsto (fun n : ℕ => ⨍ p in Metric.closedBall p₀ (1 / ((n : ℝ) + 1)), g₀_ext p ∂volume)
        atTop (𝓝 (g₀_ext p₀)) := by
    filter_upwards [ae_restrict_of_ae hldt] with p₀ hp₀
    have hδ_t : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
         Eventually.of_forall (fun n => by show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity)⟩
    exact hp₀ (fun _ : ℕ => p₀) (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) hδ_t
      (Eventually.of_forall (fun n => by
        rw [one_mul]; exact Metric.mem_closedBall_self (by positivity)))
  filter_upwards [ae_restrict_mem hQ_meas, hldt_Q] with p₀ hp₀ htend
  have hgp₀ : g₀_ext p₀ = g₀ p₀ := Set.indicator_of_mem hp₀ g₀
  rw [hgp₀] at htend
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  rcases Metric.isOpen_iff.mp hQ_open p₀ hp₀ with ⟨r, hr_pos, hr_sub⟩
  have havg_le : ∀ᶠ n : ℕ in atTop,
      |⨍ p in Metric.closedBall p₀ (1 / ((n : ℝ) + 1)), g₀_ext p ∂volume| ≤ 1 / 2 := by
    have hδ_lt : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < r / 2 :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
        (gt_mem_nhds (by linarith))
    filter_upwards [hδ_lt] with n hn
    let δ := (1 : ℝ) / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hball_sub : Metric.closedBall p₀ δ ⊆ Q := fun p hp =>
      hr_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (lt_trans hn (half_lt_self hr_pos))))
    have hcb_eq : Metric.closedBall p₀ δ = Set.Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Set.Icc (p₀.2 - δ) (p₀.2 + δ) := by
      ext p
      simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, Set.mem_prod, Set.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hvol : (volume (Metric.closedBall p₀ δ)).toReal = (2 * δ) ^ 2 := by
      rw [hcb_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
      ring
    have hint_eq : ∫ p in Metric.closedBall p₀ δ, g₀_ext p ∂volume = ∫ p in Metric.closedBall p₀ δ, g₀ p ∂volume :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet (fun p hp => Set.indicator_of_mem (hball_sub hp) _)
    rw [MeasureTheory.setAverage_eq, hint_eq, smul_eq_mul, Measure.real, hvol,
      abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hbd := hball_bound p₀ hp₀ δ hδ_pos hball_sub
    have hpos2 : 0 < (2 * δ) ^ 2 := by positivity
    rw [inv_mul_le_iff₀ hpos2]
    linarith
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend) havg_le

-- ============================================================================
-- ============================================================================
-- Section 5: Disproof of `OMA.S_mo_490048.main` (PR #116333 statement)
-- ============================================================================

private noncomputable def mkOrthIso (a b c d : ℝ)
    (h1 : a ^ 2 + c ^ 2 = 1) (h2 : b ^ 2 + d ^ 2 = 1) (h3 : a * b + c * d = 0)
    (h4 : a ^ 2 + b ^ 2 = 1) (h5 : c ^ 2 + d ^ 2 = 1) (h6 : a * c + b * d = 0) :
    Space 1 ≃ₗᵢ[ℝ] Space 1 :=
  { toFun := fun x => WithLp.toLp 2 ![a * x 0 + b * x 1, c * x 0 + d * x 1]
    invFun := fun y => WithLp.toLp 2 ![a * y 0 + c * y 1, b * y 0 + d * y 1]
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun x => by
      ext i
      fin_cases i
      · change a * (a * x 0 + b * x 1) + c * (c * x 0 + d * x 1) = x 0
        linear_combination (x 0) * h1 + (x 1) * h3
      · change b * (a * x 0 + b * x 1) + d * (c * x 0 + d * x 1) = x 1
        linear_combination (x 0) * h3 + (x 1) * h2
    right_inv := fun y => by
      ext i
      fin_cases i
      · change a * (a * y 0 + c * y 1) + b * (b * y 0 + d * y 1) = y 0
        linear_combination (y 0) * h4 + (y 1) * h6
      · change c * (a * y 0 + c * y 1) + d * (b * y 0 + d * y 1) = y 1
        linear_combination (y 0) * h6 + (y 1) * h5
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      congr 1
      change ‖a * x 0 + b * x 1‖ ^ 2 + ‖c * x 0 + d * x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
      linear_combination (x 0) ^ 2 * h1 + 2 * (x 0) * (x 1) * h3 + (x 1) ^ 2 * h2 }

private lemma lipschitzWith_one_sub_abs (c d : ℝ) :
    LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin 1) => c - |u 0 + d|) := by
  refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |(c - |u 0 + d|) - (c - |v 0 + d|)| = |(|v 0 + d| - |u 0 + d|)| := by
    congr 1; ring
  rw [h1]
  calc |(|v 0 + d| - |u 0 + d|)| ≤ |(v 0 + d) - (u 0 + d)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(v 0 - u 0)| := by congr 1; ring
    _ = |u 0 - v 0| := abs_sub_comm _ _
    _ = ‖(u - v) 0‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
    _ = dist u v := (dist_eq_norm u v).symm

private lemma square_hasLipschitzBoundary :
    HasLipschitzBoundary ({x : Space 1 | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}) := by
  let Ω : Set (Space 1) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hcl_sub : closure Ω ⊆ {x : Space 1 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
    refine closure_minimal (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩) ?_
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hball_coord : ∀ (y x : Space 1) (r : ℝ), x ∈ Metric.ball y r →
      |x 0 - y 0| < r ∧ |x 1 - y 1| < r := fun y x r hx => by
    have hd : ‖x - y‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    exact ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0) hd,
           lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1) hd⟩
  intro y hy
  have hy_cl : y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1 := hcl_sub hy.1
  have hy_not : ¬(y 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ y 1 ∈ Set.Ioo (0 : ℝ) 1) := by
    have hy2 := hy.2
    rwa [hΩ_open.interior_eq] at hy2
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs_sqrt2 : Real.sqrt 2 * s = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
  -- Split into 4 corners and 4 open edges.
  by_cases hy0_0 : y 0 = 0
  · by_cases hy1_0 : y 1 = 0
    · -- Corner (0, 0)
      let iso := mkOrthIso (-s) s (-s) (-s) (by linarith) (by linarith) (by ring)
        (by linarith) (by linarith) (by ring)
      refine ⟨1 / 2, iso.toAffineIsometryEquiv, 1, fun u => 0 - |u 0 + 0|, by norm_num,
        lipschitzWith_one_sub_abs 0 0, fun x hx => ?_⟩
      rcases hball_coord y x (1 / 2) hx with ⟨h0, h1⟩
      rw [hy0_0, sub_zero, abs_lt] at h0
      rw [hy1_0, sub_zero, abs_lt] at h1
      change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔
        -s * x 0 + -s * x 1 < 0 - |-s * x 0 + s * x 1 + 0|
      have hiff : -s * x 0 + -s * x 1 < 0 - |-s * x 0 + s * x 1 + 0| ↔
          -(x 0 + x 1) < -|x 1 - x 0| := by
        have hL : -s * x 0 + -s * x 1 = s * -(x 0 + x 1) := by ring
        have hR : 0 - |-s * x 0 + s * x 1 + 0| = s * -|x 1 - x 0| := by
          have : -s * x 0 + s * x 1 + 0 = s * (x 1 - x 0) := by ring
          rw [this, abs_mul, abs_of_pos hs_pos]; ring
        rw [hL, hR, mul_lt_mul_iff_right₀ hs_pos]
      rw [hiff]
      rcases le_total (x 0) (x 1) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · by_cases hy1_1 : y 1 = 1
      · -- Corner (0, 1)
        let iso := mkOrthIso (-s) (-s) (-s) s (by linarith) (by linarith) (by ring)
          (by linarith) (by linarith) (by ring)
        refine ⟨1 / 2, iso.toAffineIsometryEquiv, 1, fun u => s - |u 0 + s|, by norm_num,
          lipschitzWith_one_sub_abs s s, fun x hx => ?_⟩
        rcases hball_coord y x (1 / 2) hx with ⟨h0, h1⟩
        rw [hy0_0, sub_zero, abs_lt] at h0
        rw [hy1_1, abs_lt] at h1
        change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔
          -s * x 0 + s * x 1 < s - |-s * x 0 + -s * x 1 + s|
        have hiff : -s * x 0 + s * x 1 < s - |-s * x 0 + -s * x 1 + s| ↔
            -x 0 + x 1 < 1 - |-x 0 - x 1 + 1| := by
          have hL : -s * x 0 + s * x 1 = s * (-x 0 + x 1) := by ring
          have hR : s - |-s * x 0 + -s * x 1 + s| = s * (1 - |-x 0 - x 1 + 1|) := by
            have : -s * x 0 + -s * x 1 + s = s * (-x 0 - x 1 + 1) := by ring
            rw [this, abs_mul, abs_of_pos hs_pos]; ring
          rw [hL, hR, mul_lt_mul_iff_right₀ hs_pos]
        rw [hiff]
        rcases le_total (x 0 + x 1) 1 with hle | hle
        · rw [abs_of_nonneg (by linarith : 0 ≤ -x 0 - x 1 + 1)]
          exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
        · rw [abs_of_nonpos (by linarith : -x 0 - x 1 + 1 ≤ 0)]
          exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      · -- Left open edge (y 0 = 0, 0 < y 1 < 1)
        have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy_cl.2.1 (Ne.symm hy1_0)
        have hy1_lt1 : y 1 < 1 := lt_of_le_of_ne hy_cl.2.2 hy1_1
        let r := min (min (y 1) (1 - y 1)) (1 / 2 : ℝ)
        have hr : 0 < r := lt_min (lt_min hy1_pos (by linarith)) (by norm_num)
        let iso := mkOrthIso 0 (-1) (-1) 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        refine ⟨r, iso.toAffineIsometryEquiv, 0, fun _ => 0, hr, LipschitzWith.const 0, fun x hx => ?_⟩
        rcases hball_coord y x r hx with ⟨h0, h1⟩
        rw [hy0_0, sub_zero, abs_lt] at h0
        rw [abs_lt] at h1
        have hr1 : r ≤ y 1 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hr2 : r ≤ 1 - y 1 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr3 : r ≤ 1 / 2 := min_le_right _ _
        change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ -1 * x 0 + 0 * x 1 < 0
        constructor <;> intro h <;> try linarith
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · by_cases hy0_1 : y 0 = 1
    · by_cases hy1_0 : y 1 = 0
      · -- Corner (1, 0)
        let iso := mkOrthIso s s s (-s) (by linarith) (by linarith) (by ring)
          (by linarith) (by linarith) (by ring)
        refine ⟨1 / 2, iso.toAffineIsometryEquiv, 1, fun u => s - |u 0 + (-s)|, by norm_num,
          lipschitzWith_one_sub_abs s (-s), fun x hx => ?_⟩
        rcases hball_coord y x (1 / 2) hx with ⟨h0, h1⟩
        rw [hy0_1, abs_lt] at h0
        rw [hy1_0, sub_zero, abs_lt] at h1
        change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔
          s * x 0 + -s * x 1 < s - |s * x 0 + s * x 1 + -s|
        have hiff : s * x 0 + -s * x 1 < s - |s * x 0 + s * x 1 + -s| ↔
            x 0 - x 1 < 1 - |x 0 + x 1 - 1| := by
          have hL : s * x 0 + -s * x 1 = s * (x 0 - x 1) := by ring
          have hR : s - |s * x 0 + s * x 1 + -s| = s * (1 - |x 0 + x 1 - 1|) := by
            have : s * x 0 + s * x 1 + -s = s * (x 0 + x 1 - 1) := by ring
            rw [this, abs_mul, abs_of_pos hs_pos]; ring
          rw [hL, hR, mul_lt_mul_iff_right₀ hs_pos]
        rw [hiff]
        rcases le_total 1 (x 0 + x 1) with hle | hle
        · rw [abs_of_nonneg (by linarith : 0 ≤ x 0 + x 1 - 1)]
          exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
        · rw [abs_of_nonpos (by linarith : x 0 + x 1 - 1 ≤ 0)]
          exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      · by_cases hy1_1 : y 1 = 1
        · -- Corner (1, 1)
          let iso := mkOrthIso s (-s) s s (by linarith) (by linarith) (by ring)
            (by linarith) (by linarith) (by ring)
          refine ⟨1 / 2, iso.toAffineIsometryEquiv, 1, fun u => Real.sqrt 2 - |u 0 + 0|, by norm_num,
            lipschitzWith_one_sub_abs (Real.sqrt 2) 0, fun x hx => ?_⟩
          rcases hball_coord y x (1 / 2) hx with ⟨h0, h1⟩
          rw [hy0_1, abs_lt] at h0
          rw [hy1_1, abs_lt] at h1
          change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔
            s * x 0 + s * x 1 < Real.sqrt 2 - |s * x 0 + -s * x 1 + 0|
          have hiff : s * x 0 + s * x 1 < Real.sqrt 2 - |s * x 0 + -s * x 1 + 0| ↔
              x 0 + x 1 < 2 - |x 0 - x 1| := by
            have hL : s * x 0 + s * x 1 = s * (x 0 + x 1) := by ring
            have hR : Real.sqrt 2 - |s * x 0 + -s * x 1 + 0| = s * (2 - |x 0 - x 1|) := by
              have h2s : Real.sqrt 2 = s * 2 := by
                have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
                calc Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2 * s) := by rw [hs_sqrt2, mul_one]
                  _ = s * (Real.sqrt 2 ^ 2) := by ring
                  _ = s * 2 := by rw [hsq]
              have : s * x 0 + -s * x 1 + 0 = s * (x 0 - x 1) := by ring
              rw [this, abs_mul, abs_of_pos hs_pos, h2s]; ring
            rw [hL, hR, mul_lt_mul_iff_right₀ hs_pos]
          rw [hiff]
          rcases le_total (x 1) (x 0) with hle | hle
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            exact ⟨fun h => by linarith, fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
        · -- Right open edge (y 0 = 1, 0 < y 1 < 1)
          have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy_cl.2.1 (Ne.symm hy1_0)
          have hy1_lt1 : y 1 < 1 := lt_of_le_of_ne hy_cl.2.2 hy1_1
          let r := min (min (y 1) (1 - y 1)) (1 / 2 : ℝ)
          have hr : 0 < r := lt_min (lt_min hy1_pos (by linarith)) (by norm_num)
          let iso := mkOrthIso 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          refine ⟨r, iso.toAffineIsometryEquiv, 0, fun _ => 1, hr, LipschitzWith.const 1, fun x hx => ?_⟩
          rcases hball_coord y x r hx with ⟨h0, h1⟩
          rw [hy0_1, abs_lt] at h0
          rw [abs_lt] at h1
          have hr1 : r ≤ y 1 := le_trans (min_le_left _ _) (min_le_left _ _)
          have hr2 : r ≤ 1 - y 1 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hr3 : r ≤ 1 / 2 := min_le_right _ _
          change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ 1 * x 0 + 0 * x 1 < 1
          constructor <;> intro h <;> try linarith
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · -- `0 < y 0 < 1`, so `y 1 = 0` or `y 1 = 1`
      have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy_cl.1.1 (Ne.symm hy0_0)
      have hy0_lt1 : y 0 < 1 := lt_of_le_of_ne hy_cl.1.2 hy0_1
      have hy1_bd : y 1 = 0 ∨ y 1 = 1 := by
        by_contra h
        push Not at h
        exact hy_not ⟨⟨hy0_pos, hy0_lt1⟩, ⟨lt_of_le_of_ne hy_cl.2.1 (Ne.symm h.1), lt_of_le_of_ne hy_cl.2.2 h.2⟩⟩
      let r := min (min (y 0) (1 - y 0)) (1 / 2 : ℝ)
      have hr : 0 < r := lt_min (lt_min hy0_pos (by linarith)) (by norm_num)
      have hr1 : r ≤ y 0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr2 : r ≤ 1 - y 0 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr3 : r ≤ 1 / 2 := min_le_right _ _
      rcases hy1_bd with hy1_0 | hy1_1
      · -- Bottom open edge (y 1 = 0, 0 < y 0 < 1)
        let iso := mkOrthIso (-1) 0 0 (-1) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        refine ⟨r, iso.toAffineIsometryEquiv, 0, fun _ => 0, hr, LipschitzWith.const 0, fun x hx => ?_⟩
        rcases hball_coord y x r hx with ⟨h0, h1⟩
        rw [abs_lt] at h0
        rw [hy1_0, sub_zero, abs_lt] at h1
        change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ 0 * x 0 + -1 * x 1 < 0
        constructor <;> intro h <;> try linarith
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · -- Top open edge (y 1 = 1, 0 < y 0 < 1)
        let iso := mkOrthIso 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        refine ⟨r, iso.toAffineIsometryEquiv, 0, fun _ => 1, hr, LipschitzWith.const 1, fun x hx => ?_⟩
        rcases hball_coord y x r hx with ⟨h0, h1⟩
        rw [abs_lt] at h0
        rw [hy1_1, abs_lt] at h1
        change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ 0 * x 0 + 1 * x 1 < 1
        constructor <;> intro h <;> try linarith
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

open Classical in
private lemma disproof_core : ¬ (type_of% @OMA.S_mo_490048.main) := by
  intro hmain
  rcases exists_open_dense_small_measure with ⟨G, hG_open, hG_sub, hG_dense, hG_vol⟩
  let Ω : Set (Space 1) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  let U : Set (Space 1) := {x | x 0 ∈ G ∨ x 1 ∈ G}
  let v : Space 1 → ℝ := fun x => if x ∈ U then (1 / 2 : ℝ) else 1
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_Ioo (0 : ℝ) 1 hx.1 hy.1 ha hb hab, convex_Ioo (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
  have hΩ_ne : Ω.Nonempty := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2], by norm_num, by norm_num⟩
  have hΩ_conn : IsConnected Ω := hΩ_conv.isConnected hΩ_ne
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_closedBall (x := (0 : Space 1)) (r := 2)).subset (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hΩ_lip : HasLipschitzBoundary Ω := square_hasLipschitzBoundary
  have hU_open : IsOpen U :=
    (hG_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).union
      (hG_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hv_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < v x :=
    Eventually.of_forall (fun x => by dsimp [v]; split_ifs <;> norm_num)
  -- Measure-preserving measurable equivalence `e : Space 1 ≃ᵐ ℝ × ℝ`.
  let e : Space 1 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hΩ_pre : Ω = e ⁻¹' Q := by ext x; rfl
  have hΩ_vol : volume Ω = 1 := by
    rw [hΩ_pre, he_mp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  have hv_Lp : MemLp v 2 (volume.restrict Ω) := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ, hΩ_vol]; exact ENNReal.one_lt_top⟩
    have hv_meas : Measurable v := measurable_const.ite hU_open.measurableSet measurable_const
    refine MemLp.of_bound hv_meas.aestronglyMeasurable 1 (Eventually.of_forall (fun x => ?_))
    dsimp [v]; split_ifs <;> norm_num
  rcases hmain 1 Ω hΩ_open hΩ_conn hΩ_bdd hΩ_lip 2 v (by norm_num) (by simp) hv_Lp hv_pos with
    ⟨w, g, hw_Lp, hg_Lp, hwg, hgrad_eq⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ, hΩ_vol]; exact ENNReal.one_lt_top⟩
  have hw_int_Ω : IntegrableOn w Ω volume := hw_Lp.integrable one_le_two
  have hg_int_Ω : IntegrableOn g Ω volume := hg_Lp.integrable one_le_two
  have hg0_int_Ω : IntegrableOn (fun x => g x 0) Ω volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp hg_int_Ω
  have hg1_int_Ω : IntegrableOn (fun x => g x 1) Ω volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp hg_int_Ω
  let w2 : ℝ × ℝ → ℝ := fun p => w (e.symm p)
  let g20 : ℝ × ℝ → ℝ := fun p => g (e.symm p) 0
  let g21 : ℝ × ℝ → ℝ := fun p => g (e.symm p) 1
  have he_symm_mp : MeasurePreserving e.symm volume volume := he_mp.symm
  have hQ_pre : e.symm ⁻¹' Ω = Q := by
    ext p; simp [Ω, Q, e, MeasurableEquiv.finTwoArrow]
  have hw2_int : IntegrableOn w2 Q volume := by
    rw [← hQ_pre]; exact (he_symm_mp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hw_int_Ω
  have hg20_int : IntegrableOn g20 Q volume := by
    rw [← hQ_pre]; exact (he_symm_mp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hg0_int_Ω
  have hg21_int : IntegrableOn g21 Q volume := by
    rw [← hQ_pre]; exact (he_symm_mp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hg1_int_Ω
  let hHomeo : Space 1 ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)
  have hHomeo_eq : (hHomeo : Space 1 → ℝ × ℝ) = e := by ext x <;> rfl
  have hweak_prod0 : ∀ ψ χ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ p in Q, w2 p * (deriv ψ p.1 * χ p.2) = -∫ p in Q, g20 p * (ψ p.1 * χ p.2) := by
    intro ψ χ hψ_sm hψ_cs hψ_supp hχ_sm hχ_cs hχ_supp
    let φ : Space 1 → ℝ := fun x => ψ (x 0) * χ (x 1)
    have hφ_sm : ContDiff ℝ ∞ φ :=
      (hψ_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (hχ_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    have hφ_supp : tsupport φ ⊆ e ⁻¹' (tsupport ψ ×ˢ tsupport χ) := by
      refine closure_minimal (fun x hx => ?_) (((isClosed_tsupport ψ).prod (isClosed_tsupport χ)).preimage
        (hHomeo_eq ▸ hHomeo.continuous))
      have hne := mul_ne_zero_iff.mp hx
      exact ⟨subset_tsupport ψ hne.1, subset_tsupport χ hne.2⟩
    have hφ_tsupp_Ω : tsupport φ ⊆ Ω := Set.Subset.trans hφ_supp (fun x hx => ⟨hψ_supp hx.1, hχ_supp hx.2⟩)
    have hφ_cs : HasCompactSupport φ := by
      have hcomp : IsCompact (e ⁻¹' (tsupport ψ ×ˢ tsupport χ)) := by
        rw [← hHomeo_eq]; exact hHomeo.isCompact_preimage.mpr (hψ_cs.prod hχ_cs)
      exact hcomp.of_isClosed_subset (isClosed_tsupport φ) hφ_supp
    have hfd0 : ∀ x : Space 1, fderiv ℝ φ x (PiLp.single 2 0 1) = deriv ψ (x 0) * χ (x 1) := by
      intro x
      have hd : DifferentiableAt ℝ φ x := (hφ_sm.differentiable (by decide)).differentiableAt
      have hline : HasDerivAt (fun t : ℝ => x + t • PiLp.single 2 (0 : Fin 2) (1 : ℝ)) (PiLp.single 2 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (PiLp.single 2 (0 : Fin 2) (1 : ℝ))).const_add x
      have hfd_at : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • PiLp.single 2 (0 : Fin 2) (1 : ℝ)) := by
        simpa using hd.hasFDerivAt
      have hcomp := hfd_at.comp_hasDerivAt 0 hline
      have hfun : (φ ∘ fun t : ℝ => x + t • PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = fun t => ψ (x 0 + t) * χ (x 1) := by
        ext t; simp [φ]
      rw [hfun] at hcomp
      have hdirect : HasDerivAt (fun t : ℝ => ψ (x 0 + t) * χ (x 1)) (deriv ψ (x 0) * χ (x 1)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ψ (x 0 + t)) (deriv ψ (x 0)) 0 := by
          have h := ((hψ_sm.differentiable (by decide)).differentiableAt.hasDerivAt).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
          simpa [Function.comp_def] using h
        exact h1.mul_const (χ (x 1))
      exact hcomp.unique hdirect
    have hwd := hwg 0 φ ⟨hφ_sm, hφ_cs, hφ_tsupp_Ω⟩
    simp_rw [hfd0] at hwd
    have hL : ∫ p in Q, w2 p * (deriv ψ p.1 * χ p.2) = ∫ x in Ω, w x * (deriv ψ (x 0) * χ (x 1)) := by
      rw [← hQ_pre]
      simpa [w2, e, MeasurableEquiv.finTwoArrow] using
        he_symm_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
          (fun x : Space 1 => w x * (deriv ψ (x 0) * χ (x 1))) Ω
    have hR : ∫ p in Q, g20 p * (ψ p.1 * χ p.2) = ∫ x in Ω, g x 0 * φ x := by
      rw [← hQ_pre]
      simpa [g20, φ, e, MeasurableEquiv.finTwoArrow] using
        he_symm_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
          (fun x : Space 1 => g x 0 * φ x) Ω
    rw [hL, hR, hwd]
  have hweak_prod1 : ∀ ψ χ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ p in Q, w2 p * (ψ p.1 * deriv χ p.2) = -∫ p in Q, g21 p * (ψ p.1 * χ p.2) := by
    intro ψ χ hψ_sm hψ_cs hψ_supp hχ_sm hχ_cs hχ_supp
    let φ : Space 1 → ℝ := fun x => ψ (x 0) * χ (x 1)
    have hφ_sm : ContDiff ℝ ∞ φ :=
      (hψ_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (hχ_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    have hφ_supp : tsupport φ ⊆ e ⁻¹' (tsupport ψ ×ˢ tsupport χ) := by
      refine closure_minimal (fun x hx => ?_) (((isClosed_tsupport ψ).prod (isClosed_tsupport χ)).preimage
        (hHomeo_eq ▸ hHomeo.continuous))
      have hne := mul_ne_zero_iff.mp hx
      exact ⟨subset_tsupport ψ hne.1, subset_tsupport χ hne.2⟩
    have hφ_tsupp_Ω : tsupport φ ⊆ Ω := Set.Subset.trans hφ_supp (fun x hx => ⟨hψ_supp hx.1, hχ_supp hx.2⟩)
    have hφ_cs : HasCompactSupport φ := by
      have hcomp : IsCompact (e ⁻¹' (tsupport ψ ×ˢ tsupport χ)) := by
        rw [← hHomeo_eq]; exact hHomeo.isCompact_preimage.mpr (hψ_cs.prod hχ_cs)
      exact hcomp.of_isClosed_subset (isClosed_tsupport φ) hφ_supp
    have hfd1 : ∀ x : Space 1, fderiv ℝ φ x (PiLp.single 2 1 1) = ψ (x 0) * deriv χ (x 1) := by
      intro x
      have hd : DifferentiableAt ℝ φ x := (hφ_sm.differentiable (by decide)).differentiableAt
      have hline : HasDerivAt (fun t : ℝ => x + t • PiLp.single 2 (1 : Fin 2) (1 : ℝ)) (PiLp.single 2 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (PiLp.single 2 (1 : Fin 2) (1 : ℝ))).const_add x
      have hfd_at : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ)) := by
        simpa using hd.hasFDerivAt
      have hcomp := hfd_at.comp_hasDerivAt 0 hline
      have hfun : (φ ∘ fun t : ℝ => x + t • PiLp.single 2 (1 : Fin 2) (1 : ℝ)) = fun t => ψ (x 0) * χ (x 1 + t) := by
        ext t; simp [φ]
      rw [hfun] at hcomp
      have hdirect : HasDerivAt (fun t : ℝ => ψ (x 0) * χ (x 1 + t)) (ψ (x 0) * deriv χ (x 1)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => χ (x 1 + t)) (deriv χ (x 1)) 0 := by
          have h := ((hχ_sm.differentiable (by decide)).differentiableAt.hasDerivAt).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
          simpa [Function.comp_def] using h
        exact h1.const_mul (ψ (x 0))
      exact hcomp.unique hdirect
    have hwd := hwg 1 φ ⟨hφ_sm, hφ_cs, hφ_tsupp_Ω⟩
    simp_rw [hfd1] at hwd
    have hL : ∫ p in Q, w2 p * (ψ p.1 * deriv χ p.2) = ∫ x in Ω, w x * (ψ (x 0) * deriv χ (x 1)) := by
      rw [← hQ_pre]
      simpa [w2, e, MeasurableEquiv.finTwoArrow] using
        he_symm_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
          (fun x : Space 1 => w x * (ψ (x 0) * deriv χ (x 1))) Ω
    have hR : ∫ p in Q, g21 p * (ψ p.1 * χ p.2) = ∫ x in Ω, g x 1 * φ x := by
      rw [← hQ_pre]
      simpa [g21, φ, e, MeasurableEquiv.finTwoArrow] using
        he_symm_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
          (fun x : Space 1 => g x 1 * φ x) Ω
    rw [hL, hR, hwd]
  have hgrad_Q : ∀ᵐ p ∂(volume.restrict Q),
      Real.sqrt (g20 p ^ 2 + g21 p ^ 2) = v (e.symm p) := by
    have hmp_res : MeasurePreserving e.symm (volume.restrict Q) (volume.restrict Ω) := by
      rw [← hQ_pre]
      exact he_symm_mp.restrict_preimage_emb e.symm.measurableEmbedding Ω
    filter_upwards [hmp_res.quasiMeasurePreserving.ae hgrad_eq] with p hp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hp
    simpa [g20, g21, Real.norm_eq_abs, sq_abs] using hp
  have hg20_G : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ G)), |g20 p| ≤ 1 / 2 := by
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ G ⊆ Q := Set.prod_mono Set.Subset.rfl hG_sub
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgrad_Q,
      ae_restrict_mem (measurableSet_Ioo.prod hG_open.measurableSet)] with p hp hmem
    have hU : e.symm p ∈ U := Or.inr (by simpa [e, MeasurableEquiv.finTwoArrow] using hmem.2)
    have hv_half : v (e.symm p) = 1 / 2 := if_pos hU
    rw [hv_half] at hp
    have hsq : g20 p ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : g20 p ^ 2 + g21 p ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [← hp, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (g21 p)]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (g20 p)]
  have hg20_le : ∀ᵐ p ∂(volume.restrict Q), |g20 p| ≤ 1 / 2 :=
    ae_le_half_of_weak_prod hG_open hG_sub hG_dense hw2_int hg20_int hg21_int hweak_prod0 hweak_prod1 hg20_G
  have hswap_mp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have hQ_swap : Prod.swap ⁻¹' Q = Q := by ext p; simp [Q]
  have hswap_res : MeasurePreserving Prod.swap (volume.restrict Q) (volume.restrict Q) := by
    have h1 := hswap_mp.restrict_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding Q
    rwa [hQ_swap] at h1
  have hg21_swap_G : ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ G)), |g21 (Prod.swap p)| ≤ 1 / 2 := by
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ G ⊆ Q := Set.prod_mono Set.Subset.rfl hG_sub
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hswap_res.quasiMeasurePreserving.ae hgrad_Q),
      ae_restrict_mem (measurableSet_Ioo.prod hG_open.measurableSet)] with p hp hmem
    have hU : e.symm (Prod.swap p) ∈ U := Or.inl (by simpa [e, MeasurableEquiv.finTwoArrow] using hmem.2)
    have hv_half : v (e.symm (Prod.swap p)) = 1 / 2 := if_pos hU
    rw [hv_half] at hp
    have hsq : g21 (Prod.swap p) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : g20 (Prod.swap p) ^ 2 + g21 (Prod.swap p) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [← hp, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (g20 (Prod.swap p))]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (g21 (Prod.swap p))]
  have hg21_swap_le : ∀ᵐ p ∂(volume.restrict Q), |g21 (Prod.swap p)| ≤ 1 / 2 := by
    refine ae_le_half_of_weak_prod (w := fun p => w2 p.swap) (g₁ := fun p => g20 p.swap)
      hG_open hG_sub hG_dense ?_ ?_ ?_ ?_ ?_ hg21_swap_G
    · change IntegrableOn (w2 ∘ Prod.swap) Q volume
      rw [← hQ_swap]; exact (hswap_mp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hw2_int
    · change IntegrableOn (g21 ∘ Prod.swap) Q volume
      rw [← hQ_swap]; exact (hswap_mp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hg21_int
    · change IntegrableOn (g20 ∘ Prod.swap) Q volume
      rw [← hQ_swap]; exact (hswap_mp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hg20_int
    · intro ψ χ hψ_sm hψ_cs hψ_supp hχ_sm hχ_cs hχ_supp
      have h1 := hweak_prod1 χ ψ hχ_sm hχ_cs hχ_supp hψ_sm hψ_cs hψ_supp
      have hL : ∫ p in Q, w2 (Prod.swap p) * (deriv ψ p.1 * χ p.2) =
          ∫ p in Q, w2 p * (χ p.1 * deriv ψ p.2) := by
        have h := hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : ℝ × ℝ => w2 p * (χ p.1 * deriv ψ p.2)) Q
        rw [hQ_swap] at h
        rw [← h]; congr 1; ext p; simp [mul_comm]
      have hR : ∫ p in Q, g21 (Prod.swap p) * (ψ p.1 * χ p.2) =
          ∫ p in Q, g21 p * (χ p.1 * ψ p.2) := by
        have h := hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : ℝ × ℝ => g21 p * (χ p.1 * ψ p.2)) Q
        rw [hQ_swap] at h
        rw [← h]; congr 1; ext p; simp [mul_comm]
      rw [hL, hR, h1]
    · intro ψ χ hψ_sm hψ_cs hψ_supp hχ_sm hχ_cs hχ_supp
      have h1 := hweak_prod0 χ ψ hχ_sm hχ_cs hχ_supp hψ_sm hψ_cs hψ_supp
      have hL : ∫ p in Q, w2 (Prod.swap p) * (ψ p.1 * deriv χ p.2) =
          ∫ p in Q, w2 p * (deriv χ p.1 * ψ p.2) := by
        have h := hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : ℝ × ℝ => w2 p * (deriv χ p.1 * ψ p.2)) Q
        rw [hQ_swap] at h
        rw [← h]; congr 1; ext p; simp [mul_comm]
      have hR : ∫ p in Q, g20 (Prod.swap p) * (ψ p.1 * χ p.2) =
          ∫ p in Q, g20 p * (χ p.1 * ψ p.2) := by
        have h := hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : ℝ × ℝ => g20 p * (χ p.1 * ψ p.2)) Q
        rw [hQ_swap] at h
        rw [← h]; congr 1; ext p; simp [mul_comm]
      rw [hL, hR, h1]
  have hg21_le : ∀ᵐ p ∂(volume.restrict Q), |g21 p| ≤ 1 / 2 := by
    filter_upwards [hswap_res.quasiMeasurePreserving.ae hg21_swap_le] with p hp
    simpa using hp
  let S : Set (ℝ × ℝ) := (Set.Ioo (0 : ℝ) 1 \ G) ×ˢ (Set.Ioo (0 : ℝ) 1 \ G)
  have hS_sub : S ⊆ Q := Set.prod_mono Set.sdiff_subset Set.sdiff_subset
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioo.diff hG_open.measurableSet).prod (measurableSet_Ioo.diff hG_open.measurableSet)
  have hS_pos : 0 < volume S := by
    have hdiff_pos : ENNReal.ofReal (3 / 4 : ℝ) ≤ volume (Set.Ioo (0 : ℝ) 1 \ G) := by
      have h1 : volume (Set.Ioo (0 : ℝ) 1) = volume (Set.Ioo (0 : ℝ) 1 \ G) + volume G := by
        rw [← measure_union disjoint_sdiff_self_left hG_open.measurableSet, Set.sdiff_union_of_subset hG_sub]
      rw [Real.volume_Ioo, sub_zero] at h1
      have hle : volume (Set.Ioo (0 : ℝ) 1 \ G) + ENNReal.ofReal (1 / 4 : ℝ) ≥ ENNReal.ofReal 1 := by
        calc ENNReal.ofReal 1 = volume (Set.Ioo (0 : ℝ) 1 \ G) + volume G := by simpa using h1
          _ ≤ volume (Set.Ioo (0 : ℝ) 1 \ G) + ENNReal.ofReal (1 / 4 : ℝ) := add_le_add_right hG_vol _
      have hfin : ENNReal.ofReal (1 / 4 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h34 : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [← h34] at hle
      exact (ENNReal.add_le_add_iff_right hfin).mp hle
    have h34_pos : (0 : ENNReal) < ENNReal.ofReal (3 / 4 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
    dsimp [S]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact lt_of_lt_of_le (ENNReal.mul_pos h34_pos.ne' h34_pos.ne') (mul_le_mul' hdiff_pos hdiff_pos)
  have hbad : ∀ᵐ p ∂(volume.restrict S), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub hgrad_Q,
      ae_restrict_of_ae_restrict_of_subset hS_sub hg20_le,
      ae_restrict_of_ae_restrict_of_subset hS_sub hg21_le,
      ae_restrict_mem hS_meas] with p hp h0 h1 hpS
    have hnotU : e.symm p ∉ U := by
      rintro (h | h)
      · exact hpS.1.2 (by simpa [e, MeasurableEquiv.finTwoArrow] using h)
      · exact hpS.2.2 (by simpa [e, MeasurableEquiv.finTwoArrow] using h)
    have hv1 : v (e.symm p) = 1 := if_neg hnotU
    rw [hv1] at hp
    have hsum_eq : g20 p ^ 2 + g21 p ^ 2 = 1 := by
      have h := congr_arg (fun t => t ^ 2) hp
      rw [Real.sq_sqrt (by positivity), one_pow] at h
      exact h
    have h0sq : g20 p ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (g20 p)]
    have h1sq : g21 p ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (g21 p)]
    linarith
  rw [ae_iff] at hbad
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hbad
  exact hS_pos.ne' hbad

end OMA.P_mo_490048

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490048.main) :=
  OMA.P_mo_490048.disproof_core
