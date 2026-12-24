import OMAStatements.S_mo_232456
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace MO232456

/-! ### Section 1: Ternary Cantor function, Stieltjes measure, and 1D Cantor trapezoids -/

noncomputable def cantorStep (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then (1 / 2) * f (3 * t)
  else if t ≤ 2 / 3 then 1 / 2
  else 1 / 2 + (1 / 2) * f (3 * t - 2)

noncomputable def cantorApprox : ℕ → ℝ → ℝ
  | 0 => fun t => max 0 (min 1 t)
  | m + 1 => cantorStep (cantorApprox m)

lemma cantorApprox_of_nonpos : ∀ (m : ℕ) {t : ℝ}, t ≤ 0 → cantorApprox m t = 0
  | 0, t, ht => by
    simp only [cantorApprox]
    rw [min_eq_right (by linarith), max_eq_left ht]
  | m + 1, t, ht => by
    simp only [cantorApprox, cantorStep, if_pos (show t ≤ 1 / 3 by linarith)]
    rw [cantorApprox_of_nonpos m (by linarith), mul_zero]

lemma cantorApprox_of_one_le : ∀ (m : ℕ) {t : ℝ}, 1 ≤ t → cantorApprox m t = 1
  | 0, t, ht => by
    simp only [cantorApprox]
    rw [min_eq_left ht, max_eq_right zero_le_one]
  | m + 1, t, ht => by
    simp only [cantorApprox, cantorStep, if_neg (show ¬ t ≤ 1 / 3 by linarith),
      if_neg (show ¬ t ≤ 2 / 3 by linarith)]
    rw [cantorApprox_of_one_le m (by linarith)]
    norm_num

lemma cantorApprox_mem_Icc : ∀ (m : ℕ) (t : ℝ), cantorApprox m t ∈ Icc (0 : ℝ) 1
  | 0, t => by
    refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  | m + 1, t => by
    simp only [cantorApprox, cantorStep]
    split_ifs
    · obtain ⟨h0, h1⟩ := cantorApprox_mem_Icc m (3 * t)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
    · obtain ⟨h0, h1⟩ := cantorApprox_mem_Icc m (3 * t - 2)
      exact ⟨by linarith, by linarith⟩

lemma cantorApprox_monotone : ∀ m : ℕ, Monotone (cantorApprox m)
  | 0 => fun a b hab => max_le_max_left 0 (min_le_min_left 1 hab)
  | m + 1 => by
    intro a b hab
    have ih := cantorApprox_monotone m
    simp only [cantorApprox, cantorStep]
    by_cases ha1 : a ≤ 1 / 3
    · rw [if_pos ha1]
      by_cases hb1 : b ≤ 1 / 3
      · rw [if_pos hb1]
        have := ih (show 3 * a ≤ 3 * b by linarith)
        linarith
      · rw [if_neg hb1]
        have ha_hi := (cantorApprox_mem_Icc m (3 * a)).2
        split_ifs
        · linarith
        · have hb_lo := (cantorApprox_mem_Icc m (3 * b - 2)).1
          linarith
    · rw [if_neg ha1, if_neg (show ¬ b ≤ 1 / 3 by linarith)]
      by_cases ha2 : a ≤ 2 / 3
      · rw [if_pos ha2]
        split_ifs
        · exact le_rfl
        · have hb_lo := (cantorApprox_mem_Icc m (3 * b - 2)).1
          linarith
      · rw [if_neg ha2, if_neg (show ¬ b ≤ 2 / 3 by linarith)]
        have := ih (show 3 * a - 2 ≤ 3 * b - 2 by linarith)
        linarith

lemma cantorApprox_continuous : ∀ m : ℕ, Continuous (cantorApprox m)
  | 0 => continuous_const.max (continuous_const.min continuous_id)
  | m + 1 => by
    have ih := cantorApprox_continuous m
    have hlow : Continuous (fun t : ℝ =>
        if t ≤ 2 / 3 then (1 / 2 : ℝ) else 1 / 2 + (1 / 2) * cantorApprox m (3 * t - 2)) := by
      refine Continuous.if_le continuous_const
        (continuous_const.add (continuous_const.mul
          (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))))
        continuous_id continuous_const ?_
      intro t ht
      rw [ht, show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num,
        cantorApprox_of_nonpos m le_rfl]
      norm_num
    change Continuous (fun t : ℝ =>
      if t ≤ 1 / 3 then (1 / 2) * cantorApprox m (3 * t)
      else if t ≤ 2 / 3 then 1 / 2 else 1 / 2 + (1 / 2) * cantorApprox m (3 * t - 2))
    refine Continuous.if_le
      (continuous_const.mul (ih.comp (continuous_const.mul continuous_id)))
      hlow continuous_id continuous_const ?_
    intro t ht
    rw [ht, if_pos (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num),
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, cantorApprox_of_one_le m le_rfl]
    norm_num

lemma cantorStep_sub_le {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s : ℝ, |f s - g s| ≤ B) (t : ℝ) :
    |cantorStep f t - cantorStep g t| ≤ (1 / 2) * B := by
  simp only [cantorStep]
  split_ifs
  · rw [show (1 / 2) * f (3 * t) - (1 / 2) * g (3 * t) =
        (1 / 2) * (f (3 * t) - g (3 * t)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (h (3 * t)) (by norm_num)
  · rw [sub_self, abs_zero]
    linarith
  · rw [show (1 / 2 + (1 / 2) * f (3 * t - 2)) - (1 / 2 + (1 / 2) * g (3 * t - 2)) =
        (1 / 2) * (f (3 * t - 2) - g (3 * t - 2)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (h (3 * t - 2)) (by norm_num)

lemma cantorApprox_succ_sub : ∀ (m : ℕ) (t : ℝ),
    |cantorApprox (m + 1) t - cantorApprox m t| ≤ (1 / 2 : ℝ) ^ (m + 1)
  | 0, t => by
    obtain ⟨h0, h1⟩ := cantorApprox_mem_Icc 1 t
    obtain ⟨g0, g1⟩ := cantorApprox_mem_Icc 0 t
    simp only [cantorApprox, cantorStep] at h0 h1 ⊢
    by_cases ht1 : t ≤ 1 / 3
    · rw [if_pos ht1]
      by_cases ht0 : t ≤ 0
      · have h3 : min 1 (3 * t) = 3 * t := min_eq_right (by linarith)
        have h1' : min 1 t = t := min_eq_right (by linarith)
        rw [h3, h1', max_eq_left (by linarith), max_eq_left ht0]
        norm_num
      · have h3 : max 0 (min 1 (3 * t)) = 3 * t := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have h1' : max 0 (min 1 t) = t := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [h3, h1', abs_le]
        constructor <;> linarith
    · rw [if_neg ht1]
      by_cases ht2 : t ≤ 2 / 3
      · rw [if_pos ht2]
        have h1' : max 0 (min 1 t) = t := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [h1', abs_le]
        constructor <;> linarith
      · rw [if_neg ht2]
        by_cases ht3 : t ≤ 1
        · have h3 : max 0 (min 1 (3 * t - 2)) = 3 * t - 2 := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have h1' : max 0 (min 1 t) = t := by
            rw [min_eq_right ht3, max_eq_right (by linarith)]
          rw [h3, h1', abs_le]
          constructor <;> linarith
        · have h3 : max 0 (min 1 (3 * t - 2)) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have h1' : max 0 (min 1 t) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [h3, h1']
          norm_num
  | m + 1, t => by
    have h := cantorStep_sub_le (by positivity) (cantorApprox_succ_sub m) t
    simpa only [cantorApprox, pow_succ'] using h

lemma cantorApprox_dist_le (m k : ℕ) (t : ℝ) :
    |cantorApprox (m + k) t - cantorApprox m t| ≤ (1 / 2 : ℝ) ^ m := by
  have hstrong : |cantorApprox (m + k) t - cantorApprox m t| ≤
      (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : |cantorApprox (m + k + 1) t - cantorApprox m t| ≤
          |cantorApprox (m + k + 1) t - cantorApprox (m + k) t| +
            |cantorApprox (m + k) t - cantorApprox m t| := by
        rw [show cantorApprox (m + k + 1) t - cantorApprox m t =
          (cantorApprox (m + k + 1) t - cantorApprox (m + k) t) +
            (cantorApprox (m + k) t - cantorApprox m t) by ring]
        exact abs_add_le _ _
      have hstep := cantorApprox_succ_sub (m + k) t
      have hpow : (1 / 2 : ℝ) ^ (m + k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ (m + k) := by
        rw [pow_succ']
      rw [← add_assoc]
      linarith
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + k) := by positivity
  linarith

lemma cauchySeq_cantorApprox (t : ℝ) : CauchySeq (fun m => cantorApprox m t) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨M, fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hba
  · obtain ⟨k, rfl⟩ := exists_add_of_le hab
    rw [dist_comm, Real.dist_eq]
    exact (cantorApprox_dist_le a k t).trans_lt (hM a ha)
  · obtain ⟨k, rfl⟩ := exists_add_of_le hba
    rw [Real.dist_eq]
    exact (cantorApprox_dist_le b k t).trans_lt (hM b hb)

noncomputable def cantorFn (t : ℝ) : ℝ :=
  limUnder atTop (fun m => cantorApprox m t)

lemma tendsto_cantorApprox (t : ℝ) :
    Tendsto (fun m => cantorApprox m t) atTop (nhds (cantorFn t)) :=
  (cauchySeq_cantorApprox t).tendsto_limUnder

lemma tendstoUniformly_cantorApprox :
    TendstoUniformly cantorApprox cantorFn atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with m hm t
  have hlim : Tendsto (fun k : ℕ => |cantorApprox (k + m) t - cantorApprox m t|)
      atTop (nhds |cantorFn t - cantorApprox m t|) :=
    (((tendsto_cantorApprox t).comp (tendsto_add_atTop_nat m)).sub_const (cantorApprox m t)).abs
  have hle : |cantorFn t - cantorApprox m t| ≤ (1 / 2 : ℝ) ^ m :=
    le_of_tendsto' hlim (fun k => by rw [add_comm]; exact cantorApprox_dist_le m k t)
  rw [Real.dist_eq]
  exact hle.trans_lt hm

lemma cantorFn_continuous : Continuous cantorFn :=
  tendstoUniformly_cantorApprox.continuous
    (Eventually.of_forall cantorApprox_continuous).frequently

lemma cantorFn_monotone : Monotone cantorFn := fun a b hab =>
  le_of_tendsto_of_tendsto' (tendsto_cantorApprox a) (tendsto_cantorApprox b)
    (fun m => cantorApprox_monotone m hab)

lemma cantorFn_of_nonpos {t : ℝ} (ht : t ≤ 0) : cantorFn t = 0 :=
  tendsto_nhds_unique (tendsto_cantorApprox t)
    (tendsto_const_nhds.congr (fun m => (cantorApprox_of_nonpos m ht).symm))

lemma cantorFn_of_one_le {t : ℝ} (ht : 1 ≤ t) : cantorFn t = 1 :=
  tendsto_nhds_unique (tendsto_cantorApprox t)
    (tendsto_const_nhds.congr (fun m => (cantorApprox_of_one_le m ht).symm))

lemma cantorFn_mem_Icc (t : ℝ) : cantorFn t ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_cantorApprox t)
    (Eventually.of_forall (fun m => cantorApprox_mem_Icc m t))

lemma cantorFn_eq_step (t : ℝ) : cantorFn t = cantorStep cantorFn t := by
  have hlhs : Tendsto (fun m => cantorApprox (m + 1) t) atTop (nhds (cantorFn t)) :=
    (tendsto_cantorApprox t).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun m => cantorStep (cantorApprox m) t)
      atTop (nhds (cantorStep cantorFn t)) := by
    simp only [cantorStep]
    split_ifs
    · exact (tendsto_cantorApprox (3 * t)).const_mul _
    · exact tendsto_const_nhds
    · exact ((tendsto_cantorApprox (3 * t - 2)).const_mul _).const_add _
  exact tendsto_nhds_unique hlhs hrhs

noncomputable def cantorStieltjes : StieltjesFunction ℝ where
  toFun := cantorFn
  mono' := cantorFn_monotone
  right_continuous' := fun _ => cantorFn_continuous.continuousAt.continuousWithinAt

noncomputable def cantorMeas : Measure ℝ := cantorStieltjes.measure

lemma cantorMeas_Ioc (a b : ℝ) :
    cantorMeas (Ioc a b) = ENNReal.ofReal (cantorFn b - cantorFn a) :=
  cantorStieltjes.measure_Ioc a b

lemma cantorMeas_singleton (x : ℝ) : cantorMeas {x} = 0 := by
  refine le_antisymm ?_ bot_le
  have ht : Tendsto
      (fun k : ℕ => ENNReal.ofReal (cantorFn x - cantorFn (x - 1 / ((k : ℝ) + 1))))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun k : ℕ => x - 1 / ((k : ℝ) + 1)) atTop (nhds x) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub h0
    have hc : Tendsto (fun k : ℕ => cantorFn x - cantorFn (x - 1 / ((k : ℝ) + 1)))
        atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self] using
        (tendsto_const_nhds (x := cantorFn x)).sub
          ((cantorFn_continuous.tendsto x).comp hsub)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hc
  refine ge_of_tendsto' ht fun k => ?_
  rw [← cantorMeas_Ioc]
  exact measure_mono (singleton_subset_iff.2 ⟨by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith, le_rfl⟩)

lemma cantorMeas_Ioo (a b : ℝ) :
    cantorMeas (Ioo a b) = ENNReal.ofReal (cantorFn b - cantorFn a) := by
  by_cases hab : a < b
  · have hu : Ioc a b = Ioo a b ∪ {b} := (Ioo_union_right hab).symm
    rw [← cantorMeas_Ioc, hu,
      measure_union (disjoint_singleton_right.2 fun h => h.2.false) (measurableSet_singleton b),
      cantorMeas_singleton, add_zero]
  · rw [Ioo_eq_empty hab, measure_empty,
      ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (cantorFn_monotone (not_lt.1 hab)))]

lemma cantorMeas_Icc (a b : ℝ) :
    cantorMeas (Icc a b) = ENNReal.ofReal (cantorFn b - cantorFn a) := by
  by_cases hab : a ≤ b
  · have hu : Icc a b = {a} ∪ Ioc a b := by
      ext t; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => h1.eq_or_lt.imp Eq.symm (fun h => ⟨h, h2⟩),
        fun h => h.elim (fun h => ⟨h.symm.le, h ▸ hab⟩) fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
    rw [hu, measure_union (disjoint_singleton_left.2 fun h => h.1.false) measurableSet_Ioc,
      cantorMeas_singleton, zero_add, cantorMeas_Ioc]
  · rw [Icc_eq_empty hab, measure_empty,
      ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (cantorFn_monotone (not_le.1 hab).le))]

lemma cantorMeas_Iio_zero : cantorMeas (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ ⋃ k : ℕ, Ioc (-(k : ℝ) - 1) 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact mem_iUnion.2 ⟨k, by linarith, hx.le⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [cantorMeas_Ioc, cantorFn_of_nonpos le_rfl, cantorFn_of_nonpos (by linarith),
    sub_self, ENNReal.ofReal_zero]

lemma cantorMeas_Ioi_one : cantorMeas (Ioi 1) = 0 := by
  have hsub : Ioi (1 : ℝ) ⊆ ⋃ k : ℕ, Ioc 1 ((k : ℝ) + 2) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt x
    exact mem_iUnion.2 ⟨k, hx, by linarith⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  rw [cantorMeas_Ioc, cantorFn_of_one_le (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith),
    cantorFn_of_one_le le_rfl, sub_self, ENNReal.ofReal_zero]

lemma cantorMeas_compl_Icc : cantorMeas (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have heq : (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    exact ⟨fun h => if hx : x < 0 then Or.inl hx
        else Or.inr (not_le.1 fun h1 => h ⟨not_lt.1 hx, h1⟩),
      fun h hx => h.elim (fun h0 => h0.not_ge hx.1) (fun h1 => h1.not_ge hx.2)⟩
  rw [heq]
  exact measure_union_null cantorMeas_Iio_zero cantorMeas_Ioi_one

lemma cantorMeas_univ : cantorMeas univ = 1 := by
  rw [← union_compl_self (Icc (0 : ℝ) 1),
    measure_union disjoint_compl_right measurableSet_Icc.compl,
    cantorMeas_compl_Icc, add_zero, cantorMeas_Icc,
    cantorFn_of_one_le le_rfl, cantorFn_of_nonpos le_rfl, sub_zero, ENNReal.ofReal_one]

lemma isFiniteMeasure_cantorMeas : IsFiniteMeasure cantorMeas :=
  ⟨by rw [cantorMeas_univ]; exact ENNReal.one_lt_top⟩

def cantorStage : ℕ → Set ℝ
  | 0 => Icc 0 1
  | m + 1 => ((fun t : ℝ => t / 3) '' cantorStage m) ∪
      ((fun t : ℝ => t / 3 + 2 / 3) '' cantorStage m)

def cantorSet : Set ℝ := ⋂ m : ℕ, cantorStage m

lemma cantorStage_subset_Icc : ∀ m : ℕ, cantorStage m ⊆ Icc (0 : ℝ) 1
  | 0 => Subset.rfl
  | m + 1 => by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨h0, h1⟩ := cantorStage_subset_Icc m ht
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h0, h1⟩ := cantorStage_subset_Icc m ht
      exact ⟨by linarith, by linarith⟩

lemma isCompact_cantorStage : ∀ m : ℕ, IsCompact (cantorStage m)
  | 0 => isCompact_Icc
  | m + 1 =>
    ((isCompact_cantorStage m).image (continuous_id.div_const 3)).union
      ((isCompact_cantorStage m).image ((continuous_id.div_const 3).add continuous_const))

lemma isClosed_cantorSet : IsClosed cantorSet :=
  isClosed_iInter fun m => (isCompact_cantorStage m).isClosed

lemma volume_cantorStage : ∀ m : ℕ, volume (cantorStage m) = (2 / 3 : ℝ≥0∞) ^ m
  | 0 => by simp [cantorStage, Real.volume_Icc]
  | m + 1 => by
    have hdisj : Disjoint ((fun t : ℝ => t / 3) '' cantorStage m)
        ((fun t : ℝ => t / 3 + 2 / 3) '' cantorStage m) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have h1 := (cantorStage_subset_Icc m ht₁).2
      have h2 := (cantorStage_subset_Icc m ht₂).1
      linarith
    have hm2 : MeasurableSet ((fun t : ℝ => t / 3 + 2 / 3) '' cantorStage m) :=
      ((isCompact_cantorStage m).image
        ((continuous_id.div_const 3).add continuous_const)).isClosed.measurableSet
    have hleft : (fun t : ℝ => t / 3) '' cantorStage m = (1 / 3 : ℝ) • cantorStage m := by
      ext x; simp [Set.mem_smul_set, smul_eq_mul, div_eq_inv_mul]
    have hright : (fun t : ℝ => t / 3 + 2 / 3) '' cantorStage m =
        (fun y : ℝ => y + 2 / 3) '' ((1 / 3 : ℝ) • cantorStage m) := by
      ext x
      simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨(1 / 3) * t, ⟨t, ht, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ring⟩
    simp only [cantorStage]
    rw [measure_union hdisj hm2, hleft, hright, image_add_right, measure_preimage_add_right,
      Measure.addHaar_smul, Module.finrank_self, pow_one, volume_cantorStage m]
    have h3 : ENNReal.ofReal |(1 / 3 : ℝ)| = (1 / 3 : ℝ≥0∞) := by
      rw [abs_of_nonneg (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h3, ← two_mul, ← mul_assoc, pow_succ']
    congr 1
    simp [ENNReal.div_eq_inv_mul, mul_comm]

lemma volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ bot_le
  have htend : Tendsto (fun m : ℕ => (2 / 3 : ℝ≥0∞) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num)
  exact ge_of_tendsto' htend fun m =>
    (measure_mono (iInter_subset cantorStage m)).trans_eq (volume_cantorStage m)

lemma cantorStage_gaps : ∀ m : ℕ, ∃ S : Finset (ℝ × ℝ),
    (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ cantorFn p.1 = cantorFn p.2) ∧
    Icc (0 : ℝ) 1 \ cantorStage m ⊆ ⋃ p ∈ S, Ioo p.1 p.2
  | 0 => ⟨∅, by simp, by simp [cantorStage]⟩
  | m + 1 => by
    classical
    obtain ⟨S, hS, hcov⟩ := cantorStage_gaps m
    let fL : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / 3, p.2 / 3)
    let fR : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / 3 + 2 / 3, p.2 / 3 + 2 / 3)
    refine ⟨insert ((1 / 3 : ℝ), (2 / 3 : ℝ)) (S.image fL ∪ S.image fR), ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
        rw [cantorFn_eq_step (1 / 3), cantorFn_eq_step (2 / 3)]
        simp only [cantorStep, if_pos (le_refl (1 / 3 : ℝ)),
          if_neg (show ¬ (2 / 3 : ℝ) ≤ 1 / 3 by norm_num), if_pos (le_refl (2 / 3 : ℝ)),
          show (3 : ℝ) * (1 / 3) = 1 by norm_num, cantorFn_of_one_le le_rfl]
        norm_num
      · obtain ⟨h0, h12, h2, heq⟩ := hS q hq
        dsimp only [fL]
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        rw [cantorFn_eq_step (q.1 / 3), cantorFn_eq_step (q.2 / 3)]
        simp only [cantorStep, if_pos (show q.1 / 3 ≤ 1 / 3 by linarith),
          if_pos (show q.2 / 3 ≤ 1 / 3 by linarith),
          show 3 * (q.1 / 3) = q.1 by ring, show 3 * (q.2 / 3) = q.2 by ring, heq]
      · obtain ⟨h0, h12, h2, heq⟩ := hS q hq
        dsimp only [fR]
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        have hrec : ∀ r : ℝ, 0 ≤ r → cantorFn (r / 3 + 2 / 3) = 1 / 2 + (1 / 2) * cantorFn r := by
          intro r hr
          rw [cantorFn_eq_step (r / 3 + 2 / 3)]
          simp only [cantorStep, if_neg (show ¬ r / 3 + 2 / 3 ≤ 1 / 3 by linarith)]
          by_cases hr0 : r = 0
          · subst hr0
            simp [cantorFn_of_nonpos le_rfl]
          · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            rw [if_neg (show ¬ r / 3 + 2 / 3 ≤ 2 / 3 by linarith),
              show 3 * (r / 3 + 2 / 3) - 2 = r by ring]
        rw [hrec q.1 h0, hrec q.2 (h0.trans h12), heq]
    · rintro x ⟨⟨hx0, hx1⟩, hxnot⟩
      simp only [cantorStage, mem_union, mem_image, not_or, not_exists, not_and] at hxnot
      by_cases hxL : x ≤ 1 / 3
      · have h3mem : 3 * x ∈ Icc (0 : ℝ) 1 \ cantorStage m :=
          ⟨⟨by linarith, by linarith⟩, fun h => hxnot.1 (3 * x) h (by ring)⟩
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov h3mem)
        refine mem_iUnion₂.2 ⟨fL q, Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem fL hq)), ?_⟩
        dsimp only [fL, fR]
        exact ⟨by linarith [hxq.1], by linarith [hxq.2]⟩
      · by_cases hxM : x < 2 / 3
        · exact mem_iUnion₂.2 ⟨(1 / 3, 2 / 3), Finset.mem_insert_self _ _,
            ⟨by linarith, hxM⟩⟩
        · have h3mem : 3 * x - 2 ∈ Icc (0 : ℝ) 1 \ cantorStage m :=
            ⟨⟨by linarith, by linarith⟩, fun h => hxnot.2 (3 * x - 2) h (by ring)⟩
          obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov h3mem)
          refine mem_iUnion₂.2 ⟨fR q, Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem fR hq)), ?_⟩
          dsimp only [fR]
          exact ⟨by linarith [hxq.1], by linarith [hxq.2]⟩

lemma cantorMeas_compl_cantorSet : cantorMeas cantorSetᶜ = 0 := by
  have hstage : ∀ m : ℕ, cantorMeas (cantorStage m)ᶜ = 0 := by
    intro m
    have hsub : (cantorStage m)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ (Icc (0 : ℝ) 1 \ cantorStage m) := by
      intro x hx
      by_cases h : x ∈ Icc (0 : ℝ) 1
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h
    obtain ⟨S, hS, hcov⟩ := cantorStage_gaps m
    refine measure_mono_null hsub (measure_union_null cantorMeas_compl_Icc ?_)
    refine measure_mono_null hcov ((measure_biUnion_null_iff S.countable_toSet).2 ?_)
    intro p hp
    rw [cantorMeas_Ioo, (hS p hp).2.2.2, sub_self, ENNReal.ofReal_zero]
  rw [cantorSet, compl_iInter]
  exact measure_iUnion_null hstage

lemma cantorFn_ibp_unit {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    ∫ t in Icc (0 : ℝ) 1, cantorFn t * f' t = f 1 - ∫ s, f s ∂cantorMeas := by
  have : IsFiniteMeasure cantorMeas := isFiniteMeasure_cantorMeas
  let μI : Measure ℝ := cantorMeas.restrict (Icc 0 1)
  let νI : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top cantorMeas univ)⟩
  have : IsFiniteMeasure νI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let K : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then f' p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
      (hf'.measurable.comp measurable_snd) measurable_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuousOn : ContinuousOn f' (Icc 0 1))
  have hK_int : Integrable K (μI.prod νI) := by
    have hrestrict : μI.prod νI =
        (cantorMeas.prod volume).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      Measure.prod_restrict (Icc 0 1) (Icc 0 1)
    refine Integrable.mono' (integrable_const (max M 0)) hK_meas.aestronglyMeasurable ?_
    rw [hrestrict, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    refine Eventually.of_forall fun p hp => ?_
    simp only [K]
    split_ifs
    · exact (hM p.2 hp.2).trans (le_max_left M 0)
    · rw [norm_zero]; exact le_max_right M 0
  have hlhs : ∫ p, K p ∂(μI.prod νI) = ∫ t in Icc (0 : ℝ) 1, cantorFn t * f' t := by
    rw [integral_prod_symm K hK_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hinner : ∫ s, K (s, t) ∂μI = (cantorMeas (Icc 0 t)).toReal * f' t := by
      have heq : (fun s : ℝ => K (s, t)) = (Iic t).indicator (fun _ => f' t) := by
        ext s; simp [K, indicator_apply]
      rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      congr 1
      rw [Measure.real, Measure.restrict_apply measurableSet_Iic,
        show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor <;> intro h
          · exact ⟨h.2.1, h.1⟩
          · exact ⟨h.2, h.1, h.2.trans ht.2⟩]
    rw [hinner, cantorMeas_Icc, cantorFn_of_nonpos le_rfl, sub_zero,
      ENNReal.toReal_ofReal (cantorFn_mem_Icc t).1]
  have hrhs : ∫ p, K p ∂(μI.prod νI) = f 1 - ∫ s, f s ∂cantorMeas := by
    rw [integral_prod K hK_int]
    have hcongr : ∫ s in Icc (0 : ℝ) 1, (∫ t, K (s, t) ∂νI) ∂cantorMeas =
        ∫ s in Icc (0 : ℝ) 1, (f 1 - f s) ∂cantorMeas := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have heq : (fun t : ℝ => K (s, t)) = (Ici s).indicator f' := by
        ext t; simp [K, indicator_apply]
      rw [heq, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Ici s ∩ Icc (0 : ℝ) 1 = Icc s 1 by
          ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor <;> intro h
          · exact ⟨h.1, h.2.2⟩
          · exact ⟨h.1, hs.1.trans h.1, h.2⟩,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          (hf'.intervalIntegrable s 1)]
    rw [hcongr]
    have hres : cantorMeas.restrict (Icc (0 : ℝ) 1) = cantorMeas :=
      Measure.restrict_eq_self_of_ae_mem
        ((mem_ae_iff (μ := cantorMeas)).2 cantorMeas_compl_Icc)
    have hfull : ∫ s in Icc (0 : ℝ) 1, (f 1 - f s) ∂cantorMeas =
        ∫ s, (f 1 - f s) ∂cantorMeas := by rw [hres]
    have hf_int : Integrable f cantorMeas := by
      rw [← hres]
      exact hf.continuousOn.integrableOn_compact isCompact_Icc
    rw [hfull, integral_sub (integrable_const (f 1)) hf_int, integral_const,
      Measure.real, cantorMeas_univ, ENNReal.toReal_one, one_smul]
  linarith

noncomputable def cantorShift (c ρ : ℝ) : Measure ℝ :=
  Measure.map (fun s : ℝ => c + ρ * s) cantorMeas

lemma isFiniteMeasure_cantorShift (c ρ : ℝ) : IsFiniteMeasure (cantorShift c ρ) := by
  have : IsFiniteMeasure cantorMeas := isFiniteMeasure_cantorMeas
  refine ⟨?_⟩
  rw [cantorShift, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  exact measure_lt_top cantorMeas _

lemma cantorShift_compl_Icc (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    cantorShift c ρ (Icc c (c + ρ))ᶜ = 0 := by
  rw [cantorShift, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null ?_ cantorMeas_compl_Icc
  intro s hs hs01
  apply hs
  exact ⟨by nlinarith [hs01.1], by nlinarith [hs01.2]⟩

def shiftedCantorSet (c ρ : ℝ) : Set ℝ := (fun s : ℝ => c + ρ * s) '' cantorSet

lemma measurableSet_shiftedCantorSet (c ρ : ℝ) :
    MeasurableSet (shiftedCantorSet c ρ) := by
  have hcomp : IsCompact cantorSet :=
    isCompact_Icc.of_isClosed_subset isClosed_cantorSet (iInter_subset cantorStage 0)
  exact (hcomp.image (by fun_prop)).isClosed.measurableSet

lemma volume_shiftedCantorSet (c ρ : ℝ) : volume (shiftedCantorSet c ρ) = 0 := by
  have heq : shiftedCantorSet c ρ = (fun y : ℝ => y + c) '' (ρ • cantorSet) := by
    ext x
    simp only [shiftedCantorSet, mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ρ * t, ⟨t, ht, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ring⟩
  rw [heq, image_add_right, measure_preimage_add_right, Measure.addHaar_smul,
    volume_cantorSet, mul_zero]

lemma cantorShift_compl_shiftedCantorSet (c ρ : ℝ) :
    cantorShift c ρ (shiftedCantorSet c ρ)ᶜ = 0 := by
  rw [cantorShift, Measure.map_apply (by fun_prop) (measurableSet_shiftedCantorSet c ρ).compl]
  refine measure_mono_null ?_ cantorMeas_compl_cantorSet
  intro s hs hsc
  exact hs ⟨s, hsc, rfl⟩

noncomputable def cantorTrap (a b ρ t : ℝ) : ℝ :=
  cantorFn ((t - a) / ρ) - cantorFn ((t - (b - ρ)) / ρ)

lemma continuous_cantorTrap (a b ρ : ℝ) : Continuous (cantorTrap a b ρ) :=
  (cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).sub
    (cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ))

lemma cantorTrap_of_le_left {a b ρ t : ℝ} (hρ : 0 < ρ) (hab : a + 2 * ρ ≤ b) (ht : t ≤ a) :
    cantorTrap a b ρ t = 0 := by
  simp only [cantorTrap]
  rw [cantorFn_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le),
    cantorFn_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), sub_self]

lemma cantorTrap_of_right_le {a b ρ t : ℝ} (hρ : 0 < ρ) (hab : a + 2 * ρ ≤ b) (ht : b ≤ t) :
    cantorTrap a b ρ t = 0 := by
  simp only [cantorTrap]
  rw [cantorFn_of_one_le ((one_le_div hρ).2 (by linarith)),
    cantorFn_of_one_le ((one_le_div hρ).2 (by linarith)), sub_self]

lemma cantorTrap_eq_one {a b ρ t : ℝ} (hρ : 0 < ρ) (ht1 : a + ρ ≤ t) (ht2 : t ≤ b - ρ) :
    cantorTrap a b ρ t = 1 := by
  simp only [cantorTrap]
  rw [cantorFn_of_one_le ((one_le_div hρ).2 (by linarith)),
    cantorFn_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), sub_zero]

lemma cantorTrap_mem_Icc {a b ρ t : ℝ} (hρ : 0 < ρ) (hab : a + 2 * ρ ≤ b) :
    cantorTrap a b ρ t ∈ Icc (0 : ℝ) 1 := by
  simp only [cantorTrap]
  have hmono : cantorFn ((t - (b - ρ)) / ρ) ≤ cantorFn ((t - a) / ρ) :=
    cantorFn_monotone ((div_le_div_iff_of_pos_right hρ).2 (by linarith))
  have h1 := (cantorFn_mem_Icc ((t - a) / ρ)).2
  have h2 := (cantorFn_mem_Icc ((t - (b - ρ)) / ρ)).1
  exact ⟨by linarith, by linarith⟩

lemma cantorFn_shift_ibp {c b ρ : ℝ} (hρ : 0 < ρ) (hcb : c + ρ ≤ b)
    {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    ∫ t in c..b, cantorFn ((t - c) / ρ) * f' t =
      f b - ∫ t, f t ∂(cantorShift c ρ) := by
  have h1int : IntervalIntegrable (fun t => cantorFn ((t - c) / ρ) * f' t) volume c (c + ρ) :=
    ((cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).mul
      hf').intervalIntegrable _ _
  have h2int : IntervalIntegrable (fun t => cantorFn ((t - c) / ρ) * f' t) volume (c + ρ) b :=
    ((cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).mul
      hf').intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1int h2int]
  have hpart2 : ∫ t in (c + ρ)..b, cantorFn ((t - c) / ρ) * f' t = f b - f (c + ρ) := by
    have hcongr : ∫ t in (c + ρ)..b, cantorFn ((t - c) / ρ) * f' t =
        ∫ t in (c + ρ)..b, f' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hcb] at ht
      rw [cantorFn_of_one_le ((one_le_div hρ).2 (by linarith [ht.1])), one_mul]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hderiv x) (hf'.intervalIntegrable _ _)]
  have hpart1 : ∫ t in c..(c + ρ), cantorFn ((t - c) / ρ) * f' t =
      f (c + ρ) - ∫ t, f t ∂(cantorShift c ρ) := by
    let g : ℝ → ℝ := fun s => f (c + ρ * s)
    let g' : ℝ → ℝ := fun s => ρ * f' (c + ρ * s)
    have hsub : ∫ s in (0 : ℝ)..1, cantorFn s * g' s =
        ∫ t in c..(c + ρ), cantorFn ((t - c) / ρ) * f' t := by
      have hcomp : ρ • ∫ s in (0 : ℝ)..1,
          cantorFn ((ρ * s + c - c) / ρ) * f' (ρ * s + c) =
          ∫ t in (ρ * 0 + c)..(ρ * 1 + c), cantorFn ((t - c) / ρ) * f' t := by
        have h0 := intervalIntegral.integral_comp_mul_add
          (fun t => cantorFn ((t - c) / ρ) * f' t) hρ.ne' c (a := 0) (b := 1)
        rw [h0, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      rw [show ρ * 0 + c = c by ring, show ρ * 1 + c = c + ρ by ring, smul_eq_mul,
        ← intervalIntegral.integral_const_mul] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [g']
      have harg : (ρ * s + c - c) / ρ = s := by rw [add_sub_cancel_right]; field_simp
      rw [harg, show ρ * s + c = c + ρ * s by ring]
      ring
    have hcg : Continuous g :=
      hf.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hcg' : Continuous g' :=
      continuous_const.mul (hf'.comp (continuous_const.add (continuous_const.mul continuous_id)))
    rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
      cantorFn_ibp_unit hcg hcg' (fun s => by
        have hlin : HasDerivAt (fun u : ℝ => c + ρ * u) ρ s := by
          simpa using ((hasDerivAt_id s).const_mul ρ).const_add c
        have hd : HasDerivAt (fun u : ℝ => f (c + ρ * u)) (f' (c + ρ * s) * ρ) s :=
          HasDerivAt.comp s (hderiv (c + ρ * s)) hlin
        simpa only [g, g', mul_comm] using hd)]
    simp only [g, mul_one]
    rw [cantorShift, integral_map (by fun_prop) hf.aestronglyMeasurable]
  linarith

lemma cantorTrap_ibp {a b ρ : ℝ} (hρ : 0 < ρ) (hab : a + 2 * ρ ≤ b)
    {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    ∫ t : ℝ, cantorTrap a b ρ t * f' t =
      -((∫ t, f t ∂(cantorShift a ρ)) - (∫ t, f t ∂(cantorShift (b - ρ) ρ))) := by
  have hsupp : ∫ t : ℝ, cantorTrap a b ρ t * f' t =
      ∫ t in Ioc a b, cantorTrap a b ρ t * f' t := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc a b
    · simp [ht]
    · rw [indicator_of_notMem ht]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hta | htb
      · dsimp only; rw [cantorTrap_of_le_left hρ hab hta, zero_mul]
      · dsimp only; rw [cantorTrap_of_right_le hρ hab htb.le, zero_mul]
  rw [hsupp, ← intervalIntegral.integral_of_le (by linarith)]
  have hi1 : IntervalIntegrable (fun t => cantorFn ((t - a) / ρ) * f' t) volume a b :=
    ((cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).mul
      hf').intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t => cantorFn ((t - (b - ρ)) / ρ) * f' t) volume a b :=
    ((cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).mul
      hf').intervalIntegrable a b
  have hsplit : ∫ t in a..b, cantorTrap a b ρ t * f' t =
      (∫ t in a..b, cantorFn ((t - a) / ρ) * f' t) -
        (∫ t in a..b, cantorFn ((t - (b - ρ)) / ρ) * f' t) := by
    simp only [cantorTrap, sub_mul]
    exact intervalIntegral.integral_sub hi1 hi2
  have hsecond : ∫ t in a..b, cantorFn ((t - (b - ρ)) / ρ) * f' t =
      ∫ t in (b - ρ)..b, cantorFn ((t - (b - ρ)) / ρ) * f' t := by
    have hcont2 : Continuous (fun t => cantorFn ((t - (b - ρ)) / ρ) * f' t) :=
      (cantorFn_continuous.comp ((continuous_id.sub continuous_const).div_const ρ)).mul hf'
    have hL : IntervalIntegrable (fun t => cantorFn ((t - (b - ρ)) / ρ) * f' t)
        volume a (b - ρ) := hcont2.intervalIntegrable _ _
    have hR : IntervalIntegrable (fun t => cantorFn ((t - (b - ρ)) / ρ) * f' t)
        volume (b - ρ) b := hcont2.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR]
    have hzero : ∫ t in a..(b - ρ), cantorFn ((t - (b - ρ)) / ρ) * f' t = 0 := by
      have hc : ∫ t in a..(b - ρ), cantorFn ((t - (b - ρ)) / ρ) * f' t =
          ∫ _ in a..(b - ρ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith)] at ht
        rw [cantorFn_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hρ.le),
          zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    rw [hzero, zero_add]
  rw [hsplit, cantorFn_shift_ibp hρ (by linarith) hf hf' hderiv, hsecond,
    cantorFn_shift_ibp hρ (by linarith) hf hf' hderiv]
  ring

/-! ### Section 2: Raw BV decompositions, algebraic operations, and Jordan normalization -/

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

def HasRawBV {N : ℕ} (Ω : Set (Euc N)) (u : Euc N → ℝ) (g : Euc N → Euc N)
    (σPos σNeg : Fin N → Measure (Euc N)) : Prop :=
  IntegrableOn u Ω volume ∧
  IntegrableOn g Ω volume ∧
  (∀ i : Fin N,
    IsFiniteMeasure (σPos i) ∧
    IsFiniteMeasure (σNeg i) ∧
    σPos i Ωᶜ = 0 ∧
    σNeg i Ωᶜ = 0 ∧
    Measure.MutuallySingular (σPos i) (volume.restrict Ω) ∧
    Measure.MutuallySingular (σNeg i) (volume.restrict Ω)) ∧
  ∀ φ : Euc N → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin N,
      ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -((∫ x in Ω, g x i * φ x) +
          (∫ x, φ x ∂(σPos i)) -
          (∫ x, φ x ∂(σNeg i)))

lemma HasRawBV.of_isBV {N : ℕ} {Ω : Set (Euc N)} {u : Euc N → ℝ} {g : Euc N → Euc N}
    {σPos σNeg : Fin N → Measure (Euc N)}
    (h : OMA.S_mo_232456.IsBVWithDecomposition Ω u g σPos σNeg) :
    HasRawBV Ω u g σPos σNeg := by
  rcases h with ⟨hu, hg, hσ, hibp⟩
  exact ⟨hu, hg, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, (hσ i).2.2.2.1,
    (hσ i).2.2.2.2.2.1, (hσ i).2.2.2.2.2.2⟩, hibp⟩

lemma integrable_coord_mul_test {N : ℕ} {Ω : Set (Euc N)} {g : Euc N → Euc N}
    (hg : IntegrableOn g Ω volume) {φ : Euc N → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (i : Fin N) :
    IntegrableOn (fun x => g x i * φ x) Ω volume := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ
  have hgi : IntegrableOn (fun x => g x i) Ω volume :=
    (EuclideanSpace.proj i : Euc N →L[ℝ] ℝ).integrable_comp hg
  refine Integrable.mono' (hgi.norm.mul_const (max M 0))
    (hgi.aestronglyMeasurable.mul hφ.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg _)

lemma integrable_test_of_finite {N : ℕ} (μ : Measure (Euc N)) [IsFiniteMeasure μ]
    {φ : Euc N → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Integrable φ μ := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ
  exact Integrable.mono' (integrable_const M) hφ.aestronglyMeasurable
    (Eventually.of_forall hM)

lemma integrable_mul_partial_test {N : ℕ} {Ω : Set (Euc N)} {u : Euc N → ℝ}
    (hu : IntegrableOn u Ω volume) {φ : Euc N → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (i : Fin N) :
    IntegrableOn (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) Ω volume := by
  let dφ : Euc N → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hdφ_cont : Continuous dφ :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ :=
    (hsupp.fderiv ℝ).mono fun x hx => by intro hx0; apply hx; simp [dφ, hx0]
  obtain ⟨M, hM⟩ := hdφ_supp.exists_bound_of_continuous hdφ_cont
  refine Integrable.mono' (hu.norm.mul_const (max M 0))
    (hu.aestronglyMeasurable.mul hdφ_cont.aestronglyMeasurable.restrict)
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg _)

lemma HasRawBV.zero {N : ℕ} (Ω : Set (Euc N)) :
    HasRawBV Ω (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨integrableOn_zero, integrableOn_zero, fun _ => ?_, fun φ _ _ _ i => ?_⟩
  · exact ⟨inferInstance, inferInstance, by simp, by simp,
      Measure.MutuallySingular.zero_left, Measure.MutuallySingular.zero_left⟩
  · simp

lemma HasRawBV.add {N : ℕ} {Ω : Set (Euc N)}
    {u₁ u₂ : Euc N → ℝ} {g₁ g₂ : Euc N → Euc N}
    {σP₁ σN₁ σP₂ σN₂ : Fin N → Measure (Euc N)}
    (h₁ : HasRawBV Ω u₁ g₁ σP₁ σN₁) (h₂ : HasRawBV Ω u₂ g₂ σP₂ σN₂) :
    HasRawBV Ω (fun x => u₁ x + u₂ x) (fun x => g₁ x + g₂ x)
      (fun i => σP₁ i + σP₂ i) (fun i => σN₁ i + σN₂ i) := by
  rcases h₁ with ⟨hu₁, hg₁, hσ₁, hibp₁⟩
  rcases h₂ with ⟨hu₂, hg₂, hσ₂, hibp₂⟩
  refine ⟨hu₁.add hu₂, hg₁.add hg₂, fun i => ?_, fun φ hφ hsupp hts i => ?_⟩
  · have := (hσ₁ i).1; have := (hσ₁ i).2.1
    have := (hσ₂ i).1; have := (hσ₂ i).2.1
    refine ⟨inferInstance, inferInstance, ?_, ?_,
      (hσ₁ i).2.2.2.2.1.add_left (hσ₂ i).2.2.2.2.1,
      (hσ₁ i).2.2.2.2.2.add_left (hσ₂ i).2.2.2.2.2⟩
    · simp [(hσ₁ i).2.2.1, (hσ₂ i).2.2.1]
    · simp [(hσ₁ i).2.2.2.1, (hσ₂ i).2.2.2.1]
  · have := (hσ₁ i).1; have := (hσ₁ i).2.1
    have := (hσ₂ i).1; have := (hσ₂ i).2.1
    have hlhs : ∫ x in Ω, (u₁ x + u₂ x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        (∫ x in Ω, u₁ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
          (∫ x in Ω, u₂ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      simp only [add_mul]
      exact integral_add (integrable_mul_partial_test hu₁ hφ hsupp i)
        (integrable_mul_partial_test hu₂ hφ hsupp i)
    have hgsum : ∫ x in Ω, (g₁ x + g₂ x) i * φ x =
        (∫ x in Ω, g₁ x i * φ x) + (∫ x in Ω, g₂ x i * φ x) := by
      simp only [PiLp.add_apply, add_mul]
      exact integral_add (integrable_coord_mul_test hg₁ hφ.continuous hsupp i)
        (integrable_coord_mul_test hg₂ hφ.continuous hsupp i)
    rw [hlhs, hibp₁ φ hφ hsupp hts i, hibp₂ φ hφ hsupp hts i, hgsum,
      integral_add_measure (integrable_test_of_finite (σP₁ i) hφ.continuous hsupp)
        (integrable_test_of_finite (σP₂ i) hφ.continuous hsupp),
      integral_add_measure (integrable_test_of_finite (σN₁ i) hφ.continuous hsupp)
        (integrable_test_of_finite (σN₂ i) hφ.continuous hsupp)]
    ring

lemma HasRawBV.smul {N : ℕ} {Ω : Set (Euc N)} (c : ℝ)
    {u : Euc N → ℝ} {g : Euc N → Euc N} {σP σN : Fin N → Measure (Euc N)}
    (h : HasRawBV Ω u g σP σN) :
    ∃ σP' σN' : Fin N → Measure (Euc N),
      HasRawBV Ω (fun x => c * u x) (fun x => c • g x) σP' σN' := by
  rcases h with ⟨hu, hg, hσ, hibp⟩
  by_cases hc : 0 ≤ c
  · refine ⟨fun i => ENNReal.ofReal c • σP i, fun i => ENNReal.ofReal c • σN i,
      hu.const_mul c, hg.smul c, fun i => ?_, fun φ hφ hsupp hts i => ?_⟩
    · have := (hσ i).1; have := (hσ i).2.1
      refine ⟨⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩,
        ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩,
        by simp [(hσ i).2.2.1], by simp [(hσ i).2.2.2.1],
        (hσ i).2.2.2.2.1.smul _, (hσ i).2.2.2.2.2.smul _⟩
    · simp only [mul_assoc, integral_const_mul, hibp φ hφ hsupp hts i,
        PiLp.smul_apply, smul_eq_mul, integral_smul_measure,
        ENNReal.toReal_ofReal hc]
      ring
  · have hnc : 0 ≤ -c := by linarith
    refine ⟨fun i => ENNReal.ofReal (-c) • σN i, fun i => ENNReal.ofReal (-c) • σP i,
      hu.const_mul c, hg.smul c, fun i => ?_, fun φ hφ hsupp hts i => ?_⟩
    · have := (hσ i).1; have := (hσ i).2.1
      refine ⟨⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩,
        ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩,
        by simp [(hσ i).2.2.2.1], by simp [(hσ i).2.2.1],
        (hσ i).2.2.2.2.2.smul _, (hσ i).2.2.2.2.1.smul _⟩
    · simp only [mul_assoc, integral_const_mul, hibp φ hφ hsupp hts i,
        PiLp.smul_apply, smul_eq_mul, integral_smul_measure,
        ENNReal.toReal_ofReal hnc]
      ring

lemma HasRawBV.finset_sum_zero_grad {N : ℕ} {ι : Type*} (Ω : Set (Euc N))
    (S : Finset ι) (f : ι → Euc N → ℝ)
    (hf : ∀ q ∈ S, ∃ σP σN, HasRawBV Ω (f q) (fun _ => 0) σP σN) :
    ∃ σP σN, HasRawBV Ω (fun x => ∑ q ∈ S, f q x) (fun _ => 0) σP σN := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    simpa only [Finset.sum_empty] using HasRawBV.zero Ω
  | @insert q₀ S hq₀ ih =>
    obtain ⟨σP₁, σN₁, h₁⟩ := hf q₀ (Finset.mem_insert_self q₀ S)
    obtain ⟨σP₂, σN₂, h₂⟩ := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
    refine ⟨fun i => σP₁ i + σP₂ i, fun i => σN₁ i + σN₂ i, ?_⟩
    have hsum := h₁.add h₂
    have hf_eq : (fun x => f q₀ x + ∑ q ∈ S, f q x) =
        fun x => ∑ q ∈ insert q₀ S, f q x := by
      ext x; rw [Finset.sum_insert hq₀]
    have hg_eq : (fun _ : Euc N => (0 : Euc N) + 0) = fun _ => 0 := by ext x i; simp
    rwa [hf_eq, hg_eq] at hsum

lemma jordan_normalize_pair {N : ℕ} {Ω : Set (Euc N)} (μ ν : Measure (Euc N))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμΩ : μ Ωᶜ = 0) (hνΩ : ν Ωᶜ = 0)
    (hμs : Measure.MutuallySingular μ (volume.restrict Ω))
    (hνs : Measure.MutuallySingular ν (volume.restrict Ω)) :
    ∃ μ' ν' : Measure (Euc N),
      IsFiniteMeasure μ' ∧ IsFiniteMeasure ν' ∧
      μ' Ωᶜ = 0 ∧ ν' Ωᶜ = 0 ∧
      Measure.MutuallySingular μ' ν' ∧
      Measure.MutuallySingular μ' (volume.restrict Ω) ∧
      Measure.MutuallySingular ν' (volume.restrict Ω) ∧
      ∀ φ : Euc N → ℝ, Continuous φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ') - (∫ x, φ x ∂ν') = (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) := by
  let s : SignedMeasure (Euc N) := μ.toSignedMeasure - ν.toSignedMeasure
  let j := s.toJordanDecomposition
  obtain ⟨P, hPm, hPpos, hPneg, hpos_eq, hneg_eq⟩ := s.toJordanDecomposition_spec
  have hs_apply : ∀ E : Set (Euc N), MeasurableSet E →
      s E = (μ E).toReal - (ν E).toReal := by
    intro E hE
    simp [s, Measure.toSignedMeasure_apply_measurable hE, Measure.real]
  have hpos_apply : ∀ E : Set (Euc N), MeasurableSet E →
      j.posPart E = ENNReal.ofReal ((μ (P ∩ E)).toReal - (ν (P ∩ E)).toReal) := by
    intro E hE
    rw [show j.posPart = s.toJordanDecomposition.posPart from rfl, hpos_eq,
      SignedMeasure.toMeasureOfZeroLE_apply s hPpos hPm hE]
    have hval := hs_apply (P ∩ E) (hPm.inter hE)
    rw [← ENNReal.ofReal_coe_nnreal]
    simp [hval]
  have hneg_apply : ∀ E : Set (Euc N), MeasurableSet E →
      j.negPart E = ENNReal.ofReal ((ν (Pᶜ ∩ E)).toReal - (μ (Pᶜ ∩ E)).toReal) := by
    intro E hE
    rw [show j.negPart = s.toJordanDecomposition.negPart from rfl, hneg_eq,
      SignedMeasure.toMeasureOfLEZero_apply s hPneg hPm.compl hE]
    have hval := hs_apply (Pᶜ ∩ E) (hPm.compl.inter hE)
    rw [← ENNReal.ofReal_coe_nnreal]
    simp [hval]
  have hpos_le : j.posPart ≤ μ := by
    refine Measure.le_intro fun E hE _ => ?_
    rw [hpos_apply E hE]
    have h1 : (μ (P ∩ E)).toReal - (ν (P ∩ E)).toReal ≤ (μ (P ∩ E)).toReal :=
      sub_le_self _ ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal h1).trans
      ((ENNReal.ofReal_toReal (measure_ne_top μ _)).le.trans (measure_mono inter_subset_right))
  have hneg_le : j.negPart ≤ ν := by
    refine Measure.le_intro fun E hE _ => ?_
    rw [hneg_apply E hE]
    have h1 : (ν (Pᶜ ∩ E)).toReal - (μ (Pᶜ ∩ E)).toReal ≤ (ν (Pᶜ ∩ E)).toReal :=
      sub_le_self _ ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal h1).trans
      ((ENNReal.ofReal_toReal (measure_ne_top ν _)).le.trans (measure_mono inter_subset_right))
  have hbalance : j.posPart + ν = j.negPart + μ := by
    ext E hE
    have hpos_nn : 0 ≤ (μ (P ∩ E)).toReal - (ν (P ∩ E)).toReal := by
      have h0 : (0 : SignedMeasure (Euc N)).restrict P E ≤ s.restrict P E := hPpos E hE
      rw [VectorMeasure.restrict_zero, show (0 : SignedMeasure (Euc N)) E = 0 from rfl,
        s.restrict_apply hPm hE, inter_comm, hs_apply _ (hPm.inter hE)] at h0
      exact h0
    have hneg_nn : 0 ≤ (ν (Pᶜ ∩ E)).toReal - (μ (Pᶜ ∩ E)).toReal := by
      have h0 : s.restrict Pᶜ E ≤ (0 : SignedMeasure (Euc N)).restrict Pᶜ E := hPneg E hE
      rw [VectorMeasure.restrict_zero, show (0 : SignedMeasure (Euc N)) E = 0 from rfl,
        s.restrict_apply hPm.compl hE, inter_comm, hs_apply _ (hPm.compl.inter hE)] at h0
      linarith
    have hu : P ∩ E ∪ Pᶜ ∩ E = E := by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    have hd : Disjoint (P ∩ E) (Pᶜ ∩ E) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hμsplit : (μ E).toReal = (μ (P ∩ E)).toReal + (μ (Pᶜ ∩ E)).toReal := by
      conv_lhs => rw [← hu]
      rw [measure_union hd (hPm.compl.inter hE),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have hνsplit : (ν E).toReal = (ν (P ∩ E)).toReal + (ν (Pᶜ ∩ E)).toReal := by
      conv_lhs => rw [← hu]
      rw [measure_union hd (hPm.compl.inter hE),
        ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
    have hlhs_fin : (j.posPart + ν) E ≠ ⊤ :=
      measure_ne_top (j.posPart + ν) E
    have hrhs_fin : (j.negPart + μ) E ≠ ⊤ :=
      measure_ne_top (j.negPart + μ) E
    rw [← ENNReal.toReal_eq_toReal_iff' hlhs_fin hrhs_fin]
    simp only [Measure.coe_add, Pi.add_apply]
    rw [ENNReal.toReal_add (measure_ne_top j.posPart E) (measure_ne_top ν E),
      ENNReal.toReal_add (measure_ne_top j.negPart E) (measure_ne_top μ E),
      hpos_apply E hE, hneg_apply E hE,
      ENNReal.toReal_ofReal hpos_nn, ENNReal.toReal_ofReal hneg_nn]
    linarith
  refine ⟨j.posPart, j.negPart, inferInstance, inferInstance,
    le_antisymm ((hpos_le Ωᶜ).trans hμΩ.le) bot_le,
    le_antisymm ((hneg_le Ωᶜ).trans hνΩ.le) bot_le,
    j.mutuallySingular,
    hμs.mono_ac (Measure.absolutelyContinuous_of_le hpos_le) Measure.AbsolutelyContinuous.rfl,
    hνs.mono_ac (Measure.absolutelyContinuous_of_le hneg_le) Measure.AbsolutelyContinuous.rfl,
    fun φ hφ hsupp => ?_⟩
  have heq : ∫ x, φ x ∂(j.posPart + ν) = ∫ x, φ x ∂(j.negPart + μ) := by rw [hbalance]
  rw [integral_add_measure (integrable_test_of_finite j.posPart hφ hsupp)
      (integrable_test_of_finite ν hφ hsupp),
    integral_add_measure (integrable_test_of_finite j.negPart hφ hsupp)
      (integrable_test_of_finite μ hφ hsupp)] at heq
  linarith

lemma HasRawBV.toIsBV {N : ℕ} {Ω : Set (Euc N)} {u : Euc N → ℝ} {g : Euc N → Euc N}
    {σP σN : Fin N → Measure (Euc N)} (h : HasRawBV Ω u g σP σN) :
    ∃ σP' σN' : Fin N → Measure (Euc N),
      OMA.S_mo_232456.IsBVWithDecomposition Ω u g σP' σN' := by
  rcases h with ⟨hu, hg, hσ, hibp⟩
  have hnorm : ∀ i : Fin N, ∃ μ' ν' : Measure (Euc N),
      IsFiniteMeasure μ' ∧ IsFiniteMeasure ν' ∧
      μ' Ωᶜ = 0 ∧ ν' Ωᶜ = 0 ∧
      Measure.MutuallySingular μ' ν' ∧
      Measure.MutuallySingular μ' (volume.restrict Ω) ∧
      Measure.MutuallySingular ν' (volume.restrict Ω) ∧
      ∀ φ : Euc N → ℝ, Continuous φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ') - (∫ x, φ x ∂ν') = (∫ x, φ x ∂(σP i)) - (∫ x, φ x ∂(σN i)) := by
    intro i
    have := (hσ i).1; have := (hσ i).2.1
    exact jordan_normalize_pair (σP i) (σN i) (hσ i).2.2.1 (hσ i).2.2.2.1
      (hσ i).2.2.2.2.1 (hσ i).2.2.2.2.2
  choose σP' σN' hspec using hnorm
  refine ⟨σP', σN', hu, hg, fun i => ?_, fun φ hφ hsupp hts i => ?_⟩
  · rcases hspec i with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · have hint := (hspec i).2.2.2.2.2.2.2 φ hφ.continuous hsupp
    rw [hibp φ hφ hsupp hts i]
    linarith

/-! ### Section 3: Coordinate splitting and N-dimensional pure-Cantor boxes -/

noncomputable def eucFromPi (m : ℕ) : (Fin m → ℝ) ≃ᵐ Euc m :=
  MeasurableEquiv.toLp 2 (Fin m → ℝ)

lemma measurePreserving_eucFromPi (m : ℕ) :
    MeasurePreserving (eucFromPi m) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm

noncomputable def coordEquiv {n : ℕ} (i : Fin (n + 1)) :
    ℝ × (Fin n → ℝ) ≃ᵐ Euc (n + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.trans
    (eucFromPi (n + 1))

lemma measurePreserving_coordEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (coordEquiv i) (volume.prod volume) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm).trans
    (measurePreserving_eucFromPi (n + 1))

lemma coordEquiv_apply_self {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    coordEquiv i (t, y) i = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) i t y

lemma coordEquiv_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (t : ℝ) (y : Fin n → ℝ) :
    coordEquiv i (t, y) (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) i t y j

lemma coordEquiv_add_single {n : ℕ} (i : Fin (n + 1)) (t h : ℝ) (y : Fin n → ℝ) :
    coordEquiv i (t + h, y) = coordEquiv i (t, y) + h • EuclideanSpace.single i 1 := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [coordEquiv_apply_self]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [coordEquiv_apply_succAbove, Fin.succAbove_ne]

lemma hasDerivAt_comp_coordEquiv {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ)
    {φ : Euc (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (coordEquiv i (s, y)))
      (fderiv ℝ φ (coordEquiv i (t, y)) (EuclideanSpace.single i 1)) t := by
  let L : ℝ →L[ℝ] Euc (n + 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
  have hline : HasDerivAt (fun s : ℝ => coordEquiv i (s, y))
      (EuclideanSpace.single i (1 : ℝ)) t := by
    have heq : (fun s : ℝ => coordEquiv i (s, y)) =
        fun s : ℝ => coordEquiv i (0, y) + L s := by
      ext s k
      have h0 := congrArg (fun v : Euc (n + 1) => v k) (coordEquiv_add_single i 0 s y)
      simpa [L] using h0
    rw [heq]
    simpa [L] using L.hasFDerivAt.hasDerivAt.const_add (coordEquiv i (0, y))
  exact ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t hline

lemma continuous_coordEquiv {n : ℕ} (i : Fin (n + 1)) : Continuous (coordEquiv i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp (continuous_pi fun k => ?_)
  change Continuous (fun p : ℝ × (Fin n → ℝ) => coordEquiv i p k)
  by_cases hk : k = i
  · subst hk
    have heq : (fun p : ℝ × (Fin n → ℝ) => coordEquiv k p k) = Prod.fst := by
      ext ⟨t, y⟩; exact coordEquiv_apply_self k t y
    rw [heq]; exact continuous_fst
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have heq : (fun p : ℝ × (Fin n → ℝ) => coordEquiv i p (i.succAbove j)) =
        fun p => p.2 j := by
      ext ⟨t, y⟩; exact coordEquiv_apply_succAbove i j t y
    rw [heq]; exact (continuous_apply j).comp continuous_snd

lemma integrable_pi_prod_real : ∀ (m : ℕ) (η : Fin m → ℝ → ℝ),
    (∀ j, Integrable (η j) volume) →
    Integrable (fun y : Fin m → ℝ => ∏ j : Fin m, η j (y j)) volume
  | 0, _, _ => by simp
  | m + 1, η, hη => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hf : ((fun y : Fin (m + 1) → ℝ => ∏ j, η j (y j)) ∘ e) =
        fun p : ℝ × (Fin m → ℝ) => η 0 p.1 * ∏ j : Fin m, η j.succ (p.2 j) := by
      ext ⟨t, y⟩; simp [e, Fin.prod_univ_succ]
    rw [hf]
    exact (hη 0).mul_prod (integrable_pi_prod_real m (fun j => η j.succ) (fun j => hη j.succ))

lemma integral_pi_prod_real : ∀ (m : ℕ) (ψ : Fin m → ℝ → ℝ),
    (∀ j, Integrable (ψ j) volume) →
    ∫ y : Fin m → ℝ, ∏ j : Fin m, ψ j (y j) = ∏ j : Fin m, ∫ t : ℝ, ψ j t
  | 0, _, _ => by
    have hu : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      have huniv : (univ : Set (Fin 0 → ℝ)) = univ.pi fun _ => (univ : Set ℝ) := by ext x; simp
      rw [huniv, Measure.pi_pi]
      exact Finset.prod_empty
    simp [Measure.real, hu]
  | m + 1, ψ, hψ => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    rw [← hmp.integral_comp e.measurableEmbedding (fun y : Fin (m + 1) → ℝ => ∏ j, ψ j (y j))]
    have hfun : (fun p : ℝ × (Fin m → ℝ) => ∏ j : Fin (m + 1), ψ j (e p j)) =
        fun p : ℝ × (Fin m → ℝ) => ψ 0 p.1 * ∏ j : Fin m, ψ j.succ (p.2 j) := by
      ext ⟨t, y⟩; simp [e, Fin.prod_univ_succ]
    rw [hfun, integral_prod _ ((hψ 0).mul_prod
      (integrable_pi_prod_real m (fun j => ψ j.succ) (fun j => hψ j.succ)))]
    simp only [integral_const_mul, integral_pi_prod_real m (fun j => ψ j.succ)
      (fun j => hψ j.succ), integral_mul_const, Fin.prod_univ_succ]

lemma integrable_euc_prod {n : ℕ} (ψ : Fin (n + 1) → ℝ → ℝ)
    (hψ : ∀ i, Integrable (ψ i) volume) :
    Integrable (fun x : Euc (n + 1) => ∏ i, ψ i (x i)) volume :=
  ((measurePreserving_eucFromPi (n + 1)).integrable_comp_emb
    (eucFromPi (n + 1)).measurableEmbedding).1 (integrable_pi_prod_real (n + 1) ψ hψ)

lemma integral_euc_prod {n : ℕ} (ψ : Fin (n + 1) → ℝ → ℝ)
    (hψ : ∀ i, Integrable (ψ i) volume) :
    ∫ x : Euc (n + 1), ∏ i, ψ i (x i) = ∏ i, ∫ t : ℝ, ψ i t := by
  rw [← (measurePreserving_eucFromPi (n + 1)).integral_comp
    (eucFromPi (n + 1)).measurableEmbedding (fun x : Euc (n + 1) => ∏ i, ψ i (x i))]
  exact integral_pi_prod_real (n + 1) ψ hψ

def closedBox {N : ℕ} (a b : Fin N → ℝ) : Set (Euc N) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

def openBox {N : ℕ} (a b : Fin N → ℝ) : Set (Euc N) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

lemma measurableSet_closedBox {N : ℕ} (a b : Fin N → ℝ) : MeasurableSet (closedBox a b) := by
  have heq : closedBox a b = ⋂ i : Fin N, {x : Euc N | a i ≤ x i} ∩ {x : Euc N | x i ≤ b i} := by
    ext x; simp [closedBox]
  rw [heq]
  exact (isClosed_iInter fun i =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)).measurableSet

lemma measurableSet_openBox {N : ℕ} (a b : Fin N → ℝ) : MeasurableSet (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin N, {x : Euc N | a i < x i} ∩ {x : Euc N | x i < b i} := by
    ext x; simp [openBox]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)).measurableSet

lemma volume_closedBox {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i ≤ b i) :
    (volume (closedBox a b)).toReal = ∏ i, (b i - a i) := by
  have heq : (closedBox a b).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) =
      fun x => ∏ i, (Icc (a i) (b i)).indicator (fun _ => (1 : ℝ)) (x i) := by
    ext x
    by_cases hx : x ∈ closedBox a b
    · rw [indicator_of_mem hx,
        Finset.prod_eq_one fun i _ =>
          indicator_of_mem (show x i ∈ _ from hx i) (fun _ : ℝ => (1 : ℝ))]
    · rw [indicator_of_notMem hx]
      change ¬ ∀ i, a i ≤ x i ∧ x i ≤ b i at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hi' : x i ∉ Icc (a i) (b i) := fun h => (hi h.1).not_ge h.2
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hi' (fun _ : ℝ => (1 : ℝ)))).symm
  have hint : ∀ i, Integrable ((Icc (a i) (b i)).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    fun i => (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have h := integral_euc_prod (fun i => (Icc (a i) (b i)).indicator (fun _ => (1 : ℝ))) hint
  rw [← heq, integral_indicator (measurableSet_closedBox a b), setIntegral_const,
    smul_eq_mul, mul_one] at h
  simp only [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 (hab _))] at h
  exact h

lemma volume_openBox {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i ≤ b i) :
    (volume (openBox a b)).toReal = ∏ i, (b i - a i) := by
  have heq : (openBox a b).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) =
      fun x => ∏ i, (Ioo (a i) (b i)).indicator (fun _ => (1 : ℝ)) (x i) := by
    ext x
    by_cases hx : x ∈ openBox a b
    · rw [indicator_of_mem hx,
        Finset.prod_eq_one fun i _ =>
          indicator_of_mem (show x i ∈ _ from hx i) (fun _ : ℝ => (1 : ℝ))]
    · rw [indicator_of_notMem hx]
      change ¬ ∀ i, a i < x i ∧ x i < b i at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hi' : x i ∉ Ioo (a i) (b i) := fun h => (hi h.1).not_gt h.2
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hi' (fun _ : ℝ => (1 : ℝ)))).symm
  have hint : ∀ i, Integrable ((Ioo (a i) (b i)).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    fun i => (integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
      measurableSet_Ioo
  have h := integral_euc_prod (fun i => (Ioo (a i) (b i)).indicator (fun _ => (1 : ℝ))) hint
  rw [← heq, integral_indicator (measurableSet_openBox a b), setIntegral_const,
    smul_eq_mul, mul_one] at h
  simp only [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 (hab _))] at h
  exact h

lemma volume_closedBox_lt_top {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    volume (closedBox a b) < ⊤ := by
  rw [← (measurePreserving_eucFromPi (n + 1)).measure_preimage
    (measurableSet_closedBox a b).nullMeasurableSet]
  have hpre : eucFromPi (n + 1) ⁻¹' closedBox a b = univ.pi (fun i => Icc (a i) (b i)) := by
    ext y; simp only [mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [hpre, show (volume : Measure (Fin (n + 1) → ℝ)) (univ.pi fun i => Icc (a i) (b i)) =
      ∏ i : Fin (n + 1), volume (Icc (a i) (b i)) from Measure.pi_pi _ _]
  exact ENNReal.prod_lt_top fun i _ => by simp [Real.volume_Icc]

lemma volume_box_boundary_zero {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume (closedBox a b \ openBox a b) = 0 := by
  have hsub : openBox a b ⊆ closedBox a b := fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hfin : volume (closedBox a b) ≠ ⊤ := (volume_closedBox_lt_top a b).ne
  have hofin : volume (openBox a b) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (volume_closedBox_lt_top a b)).ne
  have heq : volume (closedBox a b) = volume (openBox a b) := by
    rw [← ENNReal.toReal_eq_toReal_iff' hfin hofin,
      volume_closedBox a b hab, volume_openBox a b hab]
  rw [measure_sdiff hsub (measurableSet_openBox a b).nullMeasurableSet hofin, heq, tsub_self]

noncomputable def boxCantor {N : ℕ} (a b : Fin N → ℝ) (ρ : ℝ) (x : Euc N) : ℝ :=
  ∏ i : Fin N, cantorTrap (a i) (b i) ρ (x i)

lemma continuous_boxCantor {N : ℕ} (a b : Fin N → ℝ) (ρ : ℝ) :
    Continuous (boxCantor a b ρ) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_cantorTrap (a i) (b i) ρ).comp (PiLp.continuous_apply 2 _ i)

lemma boxCantor_eq_zero_of_notMem_openBox {N : ℕ} {a b : Fin N → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hab : ∀ i, a i + 2 * ρ ≤ b i) {x : Euc N} (hx : x ∉ openBox a b) :
    boxCantor a b ρ x = 0 := by
  change ¬ ∀ i, a i < x i ∧ x i < b i at hx
  simp only [not_forall, not_and_or, not_lt] at hx
  obtain ⟨i, hle | hge⟩ := hx
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (cantorTrap_of_le_left hρ (hab i) hle)
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (cantorTrap_of_right_le hρ (hab i) hge)

lemma boxCantor_mem_Icc {N : ℕ} {a b : Fin N → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hab : ∀ i, a i + 2 * ρ ≤ b i) (x : Euc N) :
    boxCantor a b ρ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun i _ => (cantorTrap_mem_Icc hρ (hab i)).1,
    Finset.prod_le_one (fun i _ => (cantorTrap_mem_Icc hρ (hab i)).1)
      (fun i _ => (cantorTrap_mem_Icc hρ (hab i)).2)⟩

lemma cantorTrap_integrable {a b ρ : ℝ} (hρ : 0 < ρ) (hab : a + 2 * ρ ≤ b) :
    Integrable (cantorTrap a b ρ) volume := by
  refine Integrable.mono'
    ((integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      (measurableSet_Icc (a := a) (b := b)))
    (continuous_cantorTrap a b ρ).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (cantorTrap_mem_Icc hρ hab).1]
    exact (cantorTrap_mem_Icc hρ hab).2
  · rw [indicator_of_notMem ht]
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with hta | htb
    · simp [cantorTrap_of_le_left hρ hab hta.le]
    · simp [cantorTrap_of_right_le hρ hab htb.le]

lemma boxCantor_l1_approx {n : ℕ} {Ω : Set (Euc (n + 1))}
    {a b : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hab : ∀ i, a i + 2 * ρ ≤ b i)
    (hsub : closedBox a b ⊆ Ω) :
    ∫ x in Ω, |boxCantor a b ρ x - (openBox a b).indicator (fun _ => (1 : ℝ)) x| ≤
      (∏ i, (b i - a i)) - (∏ i, (b i - a i - 2 * ρ)) := by
  let inner := closedBox (fun i => a i + ρ) (fun i => b i - ρ)
  have hinner_sub : inner ⊆ openBox a b := fun x hx i => by
    have hxi : a i + ρ ≤ x i ∧ x i ≤ b i - ρ := hx i
    exact ⟨by linarith, by linarith⟩
  have hopen_sub : openBox a b ⊆ Ω := fun x hx =>
    hsub (show x ∈ closedBox a b from fun i => ⟨(hx i).1.le, (hx i).2.le⟩)
  have hbound : ∀ x : Euc (n + 1),
      |boxCantor a b ρ x - (openBox a b).indicator (fun _ => (1 : ℝ)) x| ≤
        (openBox a b \ inner).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ openBox a b
    · rw [indicator_of_mem hx]
      by_cases hxi : x ∈ inner
      · have hone : boxCantor a b ρ x = 1 :=
          Finset.prod_eq_one fun i _ => cantorTrap_eq_one hρ (hxi i).1 (hxi i).2
        rw [hone, sub_self, abs_zero, indicator_of_notMem (fun h => h.2 hxi)]
      · rw [indicator_of_mem (show x ∈ openBox a b \ inner from ⟨hx, hxi⟩)]
        obtain ⟨h0, h1⟩ := boxCantor_mem_Icc hρ hab x
        rw [abs_of_nonpos (by linarith)]
        linarith
    · rw [indicator_of_notMem hx, boxCantor_eq_zero_of_notMem_openBox hρ hab hx,
        sub_zero, abs_zero, indicator_of_notMem (fun h => hx h.1)]
  have hdiff_meas : MeasurableSet (openBox a b \ inner) :=
    (measurableSet_openBox a b).diff (measurableSet_closedBox _ _)
  have hdiff_fin : volume (openBox a b \ inner) < ⊤ :=
    (measure_mono (show openBox a b \ inner ⊆ closedBox a b from
      fun x hx i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩)).trans_lt
      (volume_closedBox_lt_top a b)
  have hint_lhs : IntegrableOn
      (fun x => |boxCantor a b ρ x - (openBox a b).indicator (fun _ => (1 : ℝ)) x|) Ω volume := by
    have hb : Integrable (boxCantor a b ρ) volume :=
      integrable_euc_prod _ (fun i => cantorTrap_integrable hρ (hab i))
    have ho : Integrable ((openBox a b).indicator (fun _ : Euc (n + 1) => (1 : ℝ))) volume :=
      (integrableOn_const ((measure_mono (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩ :
        openBox a b ⊆ closedBox a b)).trans_lt
        (volume_closedBox_lt_top a b)).ne).integrable_indicator (measurableSet_openBox a b)
    exact (hb.sub ho).norm.integrableOn
  have hint_rhs : IntegrableOn ((openBox a b \ inner).indicator (fun _ => (1 : ℝ))) Ω volume :=
    ((integrableOn_const hdiff_fin.ne).integrable_indicator hdiff_meas).integrableOn
  calc ∫ x in Ω, |boxCantor a b ρ x - (openBox a b).indicator (fun _ => (1 : ℝ)) x|
      ≤ ∫ x in Ω, (openBox a b \ inner).indicator (fun _ => (1 : ℝ)) x :=
        setIntegral_mono hint_lhs hint_rhs hbound
    _ = (volume (openBox a b \ inner)).toReal := by
        rw [integral_indicator hdiff_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply hdiff_meas,
          inter_eq_self_of_subset_left (sdiff_subset.trans hopen_sub)]
    _ = (∏ i, (b i - a i)) - (∏ i, (b i - a i - 2 * ρ)) := by
        have hif : volume inner ≠ ⊤ := (volume_closedBox_lt_top _ _).ne
        have hof : volume (openBox a b) ≠ ⊤ :=
          ((measure_mono (show openBox a b ⊆ closedBox a b from
            fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩)).trans_lt
            (volume_closedBox_lt_top a b)).ne
        rw [measure_sdiff hinner_sub (measurableSet_closedBox _ _).nullMeasurableSet hif,
          ENNReal.toReal_sub_of_le (measure_mono hinner_sub) hof,
          volume_openBox a b (fun i => by linarith [hab i]),
          volume_closedBox _ _ (fun i => by linarith [hab i])]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by ring

noncomputable def sliceCantorMeasure {n : ℕ} (a b : Fin (n + 1) → ℝ) (ρ : ℝ)
    (i : Fin (n + 1)) (c : ℝ) : Measure (Euc (n + 1)) :=
  let w : (Fin n → ℝ) → ℝ := fun y =>
    ∏ j : Fin n, cantorTrap (a (i.succAbove j)) (b (i.succAbove j)) ρ (y j)
  let slice : Measure (Fin n → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (w y))
  Measure.map (coordEquiv i) ((cantorShift c ρ).prod slice)

lemma sliceCantorMeasure_props {n : ℕ} {Ω : Set (Euc (n + 1))}
    {a b : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hab : ∀ k, a k + 2 * ρ ≤ b k)
    (hsub : closedBox a b ⊆ Ω) (i : Fin (n + 1)) {c : ℝ}
    (hca : a i ≤ c) (hcb : c + ρ ≤ b i) :
    IsFiniteMeasure (sliceCantorMeasure a b ρ i c) ∧
    sliceCantorMeasure a b ρ i c Ωᶜ = 0 ∧
    Measure.MutuallySingular (sliceCantorMeasure a b ρ i c) (volume.restrict Ω) ∧
    ∀ φ : Euc (n + 1) → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x ∂(sliceCantorMeasure a b ρ i c) =
        ∫ y : Fin n → ℝ,
          (∏ j : Fin n, cantorTrap (a (i.succAbove j)) (b (i.succAbove j)) ρ (y j)) *
            (∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift c ρ)) := by
  let w : (Fin n → ℝ) → ℝ := fun y =>
    ∏ j : Fin n, cantorTrap (a (i.succAbove j)) (b (i.succAbove j)) ρ (y j)
  let slice : Measure (Fin n → ℝ) := volume.withDensity (fun y => ENNReal.ofReal (w y))
  have hw_cont : Continuous w :=
    continuous_finsetProd _ fun j _ =>
      (continuous_cantorTrap _ _ ρ).comp (continuous_apply j)
  have hw_nn : ∀ y, 0 ≤ w y := fun y =>
    Finset.prod_nonneg fun j _ => (cantorTrap_mem_Icc hρ (hab _)).1
  let boxY : Set (Fin n → ℝ) := univ.pi fun j => Icc (a (i.succAbove j)) (b (i.succAbove j))
  have hboxY_meas : MeasurableSet boxY :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hboxY_fin : volume boxY < ⊤ := by
    rw [show (volume : Measure (Fin n → ℝ)) boxY =
      ∏ j : Fin n, volume (Icc (a (i.succAbove j)) (b (i.succAbove j))) from Measure.pi_pi _ _]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hw_zero : ∀ y, y ∉ boxY → w y = 0 := by
    intro y hy
    simp only [boxY, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hy
    obtain ⟨j, hlt | hgt⟩ := hy
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (cantorTrap_of_le_left hρ (hab _) hlt.le)
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (cantorTrap_of_right_le hρ (hab _) hgt.le)
  have hw_int : Integrable w volume := by
    refine Integrable.mono'
      ((integrableOn_const (C := (1 : ℝ)) hboxY_fin.ne).integrable_indicator hboxY_meas)
      hw_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ boxY
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hw_nn y)]
      exact Finset.prod_le_one (fun j _ => (cantorTrap_mem_Icc hρ (hab _)).1)
        (fun j _ => (cantorTrap_mem_Icc hρ (hab _)).2)
    · simp [indicator_of_notMem hy, hw_zero y hy]
  have : IsFiniteMeasure slice := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw_nn)).1 hw_int.hasFiniteIntegral
  have : IsFiniteMeasure (cantorShift c ρ) := isFiniteMeasure_cantorShift c ρ
  have hfin : IsFiniteMeasure (sliceCantorMeasure a b ρ i c) := by
    refine ⟨?_⟩
    rw [sliceCantorMeasure, Measure.map_apply (coordEquiv i).measurable MeasurableSet.univ]
    exact measure_lt_top _ _
  have hslice_compl : slice boxYᶜ = 0 := by
    rw [withDensity_apply _ hboxY_meas.compl]
    refine (lintegral_eq_zero_iff (by fun_prop)).2 ?_
    exact (ae_restrict_iff' hboxY_meas.compl).2
      (Eventually.of_forall fun y hy => by simp [hw_zero y hy])
  have hcompl : sliceCantorMeasure a b ρ i c Ωᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.2 hsub) ?_
    rw [sliceCantorMeasure,
      Measure.map_apply (coordEquiv i).measurable (measurableSet_closedBox a b).compl]
    have hsub' : (coordEquiv i) ⁻¹' (closedBox a b)ᶜ ⊆
        (Icc c (c + ρ))ᶜ ×ˢ univ ∪ univ ×ˢ boxYᶜ := by
      rintro ⟨t, y⟩ hnot
      by_cases ht : t ∈ Icc c (c + ρ)
      · by_cases hy : y ∈ boxY
        · exfalso; apply hnot
          intro k
          by_cases hk : k = i
          · subst hk; rw [coordEquiv_apply_self]; exact ⟨hca.trans ht.1, ht.2.trans hcb⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
            rw [coordEquiv_apply_succAbove]; exact hy j (mem_univ j)
        · exact Or.inr ⟨mem_univ t, hy⟩
      · exact Or.inl ⟨ht, mem_univ y⟩
    refine measure_mono_null hsub' (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, cantorShift_compl_Icc c hρ, zero_mul]
    · rw [Measure.prod_prod, hslice_compl, mul_zero]
  have hsing : Measure.MutuallySingular (sliceCantorMeasure a b ρ i c) (volume.restrict Ω) := by
    let Z : Set (Euc (n + 1)) := (coordEquiv i).symm ⁻¹' (shiftedCantorSet c ρ ×ˢ univ)
    have hZm : MeasurableSet Z :=
      (coordEquiv i).symm.measurable ((measurableSet_shiftedCantorSet c ρ).prod MeasurableSet.univ)
    refine ⟨Zᶜ, hZm.compl, ?_, ?_⟩
    · rw [sliceCantorMeasure, Measure.map_apply (coordEquiv i).measurable hZm.compl]
      have hpre : coordEquiv i ⁻¹' Zᶜ = (shiftedCantorSet c ρ)ᶜ ×ˢ univ := by
        ext ⟨t, y⟩; simp [Z]
      rw [hpre, Measure.prod_prod, cantorShift_compl_shiftedCantorSet c ρ, zero_mul]
    · rw [compl_compl]
      refine le_antisymm ((Measure.restrict_apply_le Ω Z).trans_eq ?_) bot_le
      rw [← (measurePreserving_coordEquiv i).measure_preimage hZm.nullMeasurableSet]
      have hpre : coordEquiv i ⁻¹' Z = shiftedCantorSet c ρ ×ˢ univ := by
        ext ⟨t, y⟩; simp [Z]
      rw [hpre, Measure.prod_prod, volume_shiftedCantorSet c ρ, zero_mul]
  refine ⟨hfin, hcompl, hsing, fun φ hφ hsupp => ?_⟩
  rw [sliceCantorMeasure, integral_map (coordEquiv i).measurable.aemeasurable
    hφ.aestronglyMeasurable]
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ
  have hcomp_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => φ (coordEquiv i p)) :=
    hφ.comp (continuous_coordEquiv i)
  have hcomp_int : Integrable (fun p => φ (coordEquiv i p)) ((cantorShift c ρ).prod slice) :=
    Integrable.mono' (integrable_const M) hcomp_cont.aestronglyMeasurable
      (Eventually.of_forall fun p => hM (coordEquiv i p))
  rw [integral_prod_symm _ hcomp_int]
  have hw_ae : ∀ᵐ y ∂volume, ENNReal.ofReal (w y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) hw_ae]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul]

lemma boxCantor_hasRawBV {n : ℕ} {Ω : Set (Euc (n + 1))}
    {a b : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hab : ∀ i, a i + 2 * ρ ≤ b i)
    (hsub : closedBox a b ⊆ Ω) :
    ∃ σP σN, HasRawBV Ω (boxCantor a b ρ) (fun _ => 0) σP σN := by
  let σP : Fin (n + 1) → Measure (Euc (n + 1)) := fun i =>
    sliceCantorMeasure a b ρ i (a i)
  let σN : Fin (n + 1) → Measure (Euc (n + 1)) := fun i =>
    sliceCantorMeasure a b ρ i (b i - ρ)
  have hP := fun i => sliceCantorMeasure_props (Ω := Ω) hρ hab hsub i
    le_rfl (by linarith [hab i])
  have hN := fun i => sliceCantorMeasure_props (Ω := Ω) hρ hab hsub i
    (c := b i - ρ) (by linarith [hab i]) (by linarith)
  have hu : Integrable (boxCantor a b ρ) volume :=
    integrable_euc_prod _ (fun i => cantorTrap_integrable hρ (hab i))
  refine ⟨σP, σN, hu.integrableOn, integrableOn_zero, fun i =>
    ⟨(hP i).1, (hN i).1, (hP i).2.1, (hN i).2.1, (hP i).2.2.1, (hN i).2.2.1⟩,
    fun φ hφ hsupp _ i => ?_⟩
  let dφ : Euc (n + 1) → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hdφ_cont : Continuous dφ :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ :=
    (hsupp.fderiv ℝ).mono fun x hx => by intro hx0; apply hx; simp [dφ, hx0]
  obtain ⟨M, hM⟩ := hdφ_supp.exists_bound_of_continuous hdφ_cont
  have hfull : ∫ x in Ω, boxCantor a b ρ x * dφ x = ∫ x, boxCantor a b ρ x * dφ x := by
    have hind : (fun z => boxCantor a b ρ z * dφ z) =
        (openBox a b).indicator (fun z => boxCantor a b ρ z * dφ z) := by
      ext x
      by_cases hx : x ∈ openBox a b
      · simp [hx]
      · simp [hx, boxCantor_eq_zero_of_notMem_openBox hρ hab hx]
    rw [hind, integral_indicator (measurableSet_openBox a b),
      integral_indicator (measurableSet_openBox a b),
      Measure.restrict_restrict (measurableSet_openBox a b),
      inter_eq_self_of_subset_left (fun x hx => hsub fun k => ⟨(hx k).1.le, (hx k).2.le⟩)]
  rw [hfull, ← (measurePreserving_coordEquiv i).integral_comp (coordEquiv i).measurableEmbedding
    (fun x => boxCantor a b ρ x * dφ x)]
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      boxCantor a b ρ (coordEquiv i p) * dφ (coordEquiv i p)) (volume.prod volume) := by
    have hbase : Integrable (fun x => boxCantor a b ρ x * dφ x) volume :=
      Integrable.mono' (hu.norm.mul_const (max M 0))
        ((continuous_boxCantor a b ρ).mul hdφ_cont).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
    exact ((measurePreserving_coordEquiv i).integrable_comp_emb
      (coordEquiv i).measurableEmbedding).2 hbase
  rw [integral_prod_symm _ hprod_int]
  let w : (Fin n → ℝ) → ℝ := fun y =>
    ∏ j : Fin n, cantorTrap (a (i.succAbove j)) (b (i.succAbove j)) ρ (y j)
  have hslice_eq : ∀ y : Fin n → ℝ,
      ∫ t : ℝ, boxCantor a b ρ (coordEquiv i (t, y)) * dφ (coordEquiv i (t, y)) =
        -(w y * (∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift (a i) ρ)) -
          w y * (∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift (b i - ρ) ρ))) := by
    intro y
    have hfac : ∀ t : ℝ, boxCantor a b ρ (coordEquiv i (t, y)) * dφ (coordEquiv i (t, y)) =
        w y * (cantorTrap (a i) (b i) ρ t * dφ (coordEquiv i (t, y))) := by
      intro t
      simp only [boxCantor]
      rw [Fin.prod_univ_succAbove _ i, coordEquiv_apply_self]
      have hrest : (∏ j : Fin n, cantorTrap (a (i.succAbove j)) (b (i.succAbove j)) ρ
          (coordEquiv i (t, y) (i.succAbove j))) = w y :=
        Finset.prod_congr rfl fun j _ => by rw [coordEquiv_apply_succAbove]
      rw [hrest]
      ring
    simp only [hfac, integral_const_mul]
    have h1d := cantorTrap_ibp hρ (hab i)
      (f := fun t => φ (coordEquiv i (t, y)))
      (f' := fun t => dφ (coordEquiv i (t, y)))
      (hφ.continuous.comp ((continuous_coordEquiv i).comp (Continuous.prodMk_left y)))
      (hdφ_cont.comp ((continuous_coordEquiv i).comp (Continuous.prodMk_left y)))
      (hasDerivAt_comp_coordEquiv i y hφ)
    rw [h1d]
    ring
  simp only [hslice_eq, integral_neg, PiLp.zero_apply, zero_mul, integral_zero, zero_add]
  congr 1
  obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  have hw_int : Integrable w volume := by
    let boxY : Set (Fin n → ℝ) := univ.pi fun j => Icc (a (i.succAbove j)) (b (i.succAbove j))
    have hboxY_meas : MeasurableSet boxY := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hboxY_fin : volume boxY < ⊤ := by
      rw [show (volume : Measure (Fin n → ℝ)) boxY =
        ∏ j : Fin n, volume (Icc (a (i.succAbove j)) (b (i.succAbove j))) from Measure.pi_pi _ _]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    refine Integrable.mono'
      ((integrableOn_const (C := (1 : ℝ)) hboxY_fin.ne).integrable_indicator hboxY_meas)
      (continuous_finsetProd _ fun j _ =>
        (continuous_cantorTrap _ _ ρ).comp (continuous_apply j)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ boxY
    · rw [indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun j _ => (cantorTrap_mem_Icc hρ (hab _)).1)]
      exact Finset.prod_le_one (fun j _ => (cantorTrap_mem_Icc hρ (hab _)).1)
        (fun j _ => (cantorTrap_mem_Icc hρ (hab _)).2)
    · rw [indicator_of_notMem hy]
      simp only [boxY, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hy
      obtain ⟨j, hlt | hgt⟩ := hy
      · have hz0 : w y = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
          (cantorTrap_of_le_left hρ (hab _) hlt.le)
        simp [hz0]
      · have hz0 : w y = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
          (cantorTrap_of_right_le hρ (hab _) hgt.le)
        simp [hz0]
  have hint_shift : ∀ c : ℝ,
      Integrable (fun y => w y * ∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift c ρ)) volume := by
    intro c
    have : IsFiniteMeasure (cantorShift c ρ) := isFiniteMeasure_cantorShift c ρ
    let B : ℝ := max Mφ 0 * (cantorShift c ρ univ).toReal
    have hg_meas : StronglyMeasurable
        (fun y : Fin n → ℝ => ∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift c ρ)) :=
      StronglyMeasurable.integral_prod_left
        (hφ.continuous.comp (continuous_coordEquiv i)).stronglyMeasurable
    refine Integrable.mono' (hw_int.norm.mul_const B)
      (hw_int.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∫ t, φ (coordEquiv i (t, y)) ∂(cantorShift c ρ)|
        ≤ ∫ t, |φ (coordEquiv i (t, y))| ∂(cantorShift c ρ) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t => φ (coordEquiv i (t, y)))
      _ ≤ ∫ _, max Mφ 0 ∂(cantorShift c ρ) :=
          integral_mono (Integrable.mono' (integrable_const (max Mφ 0))
              (hφ.continuous.comp ((continuous_coordEquiv i).comp
                (Continuous.prodMk_left y))).abs.aestronglyMeasurable
              (Eventually.of_forall fun _ => by
                simpa using (hMφ _).trans (le_max_left Mφ 0)))
            (integrable_const _)
            (fun _ => (hMφ _).trans (le_max_left Mφ 0))
      _ = B := by simp [B, Measure.real, mul_comm]
  rw [integral_sub (hint_shift (a i)) (hint_shift (b i - ρ)),
    (hP i).2.2.2 φ hφ.continuous hsupp, (hN i).2.2.2 φ hφ.continuous hsupp]

/-! ### Section 4: L^1(Ω) density of continuous pure-Cantor BV functions -/

lemma approx_indicator_by_cantor {n : ℕ} {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω)
    (c : ℝ) {s : Set (Euc (n + 1))} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Ω) (hs_fin : volume s < ⊤) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (w : Euc (n + 1) → ℝ) (σP σN : Fin (n + 1) → Measure (Euc (n + 1))),
        Continuous w ∧ HasRawBV Ω w (fun _ => 0) σP σN ∧
        ∫ x in Ω, |w x - s.indicator (fun _ => c) x| < ε := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨fun _ => 0, _, _, continuous_const, HasRawBV.zero Ω, ?_⟩
    simpa using hε
  have hca : 0 < |c| := abs_pos.2 hc
  let δ : ℝ := ε / (4 * |c|)
  have hδ : 0 < δ := by positivity
  have hδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  obtain ⟨K, hK_sub, hK_comp, hK_diff⟩ :=
    hs_meas.exists_isCompact_sdiff_lt hs_fin.ne hδ_enn.ne'
  obtain ⟨W, hW_sup, hW_open, hW_lt⟩ :=
    exists_isOpen_lt_of_lt s (volume s + ENNReal.ofReal δ)
      (ENNReal.lt_add_right hs_fin.ne hδ_enn.ne')
  let U : Set (Euc (n + 1)) := W ∩ Ω
  have hU_open : IsOpen U := hW_open.inter hΩ
  have hKU : K ⊆ U := fun x hx => ⟨hW_sup (hK_sub hx), hs_sub (hK_sub hx)⟩
  have hU_sub : U ⊆ Ω := inter_subset_right
  have hUs_lt : volume (U \ s) ≤ ENNReal.ofReal δ := by
    have hsub' : U \ s ⊆ W \ s := sdiff_subset_sdiff_left inter_subset_left
    refine (measure_mono hsub').trans ?_
    rw [measure_sdiff hW_sup hs_meas.nullMeasurableSet hs_fin.ne]
    exact tsub_le_iff_left.2 hW_lt.le
  obtain ⟨r, hr, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  obtain ⟨M_grid, hM_grid⟩ := exists_nat_gt (Real.sqrt ((n + 1 : ℕ) : ℝ) / r)
  let h : ℝ := 1 / ((M_grid : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_diam : Real.sqrt ((n + 1 : ℕ) : ℝ) * h < r := by
    have hM1 : Real.sqrt ((n + 1 : ℕ) : ℝ) / r < (M_grid : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hr] at hM1
    simpa only [h, one_div, ← div_eq_mul_inv] using (div_lt_iff₀ (by positivity)).2
      (by linarith : Real.sqrt ((n + 1 : ℕ) : ℝ) < r * ((M_grid : ℝ) + 1))
  let aOf : (Fin (n + 1) → ℤ) → Fin (n + 1) → ℝ := fun z i => (z i : ℝ) * h
  let bOf : (Fin (n + 1) → ℤ) → Fin (n + 1) → ℝ := fun z i => ((z i : ℝ) + 1) * h
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  let Bz : ℤ := Nat.ceil ((max R 0 + 1) / h)
  let gridAll : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Bz) Bz
  classical
  let F : Finset (Fin (n + 1) → ℤ) :=
    gridAll.filter fun z => (closedBox (aOf z) (bOf z) ∩ K).Nonempty
  have hF_cover : K ⊆ ⋃ z ∈ F, closedBox (aOf z) (bOf z) := by
    intro x hx
    let z : Fin (n + 1) → ℤ := fun i => Int.floor (x i / h)
    have hzx : x ∈ closedBox (aOf z) (bOf z) := fun i => by
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀ hh_pos).1 (Int.floor_le (x i / h))
      · exact (div_le_iff₀ hh_pos).1 (Int.lt_floor_add_one (x i / h)).le
    have hz_grid : z ∈ gridAll := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxi : |x i| ≤ max R 0 := by
        have h1 : ‖x‖ ≤ R := by simpa using hR hx
        have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact (h2.trans h1).trans (le_max_left R 0)
      have hBz : (max R 0 + 1) / h ≤ (Bz : ℝ) := by
        exact_mod_cast Nat.le_ceil ((max R 0 + 1) / h)
      have hlo : -(Bz : ℝ) ≤ (z i : ℝ) := by
        have h1 : (z i : ℝ) ≥ x i / h - 1 := by linarith [Int.lt_floor_add_one (x i / h)]
        have h2 : -(max R 0 / h) ≤ x i / h := by
          rw [← neg_div]
          exact (div_le_div_iff_of_pos_right hh_pos).2 (neg_le_of_abs_le hxi)
        have h3 : (max R 0) / h + 1 ≤ (Bz : ℝ) := by
          have hadd : (max R 0 + 1) / h = max R 0 / h + 1 / h := add_div _ _ _
          have h1h : (1 : ℝ) ≤ 1 / h := by
            have hM0 : (0 : ℝ) ≤ (M_grid : ℝ) := Nat.cast_nonneg M_grid
            have heqh : 1 / h = (M_grid : ℝ) + 1 := one_div_one_div ((M_grid : ℝ) + 1)
            linarith
          have hBz' : max R 0 / h + 1 / h ≤ (Bz : ℝ) := hadd ▸ hBz
          linarith
        linarith
      have hhi : (z i : ℝ) ≤ (Bz : ℝ) := by
        have h1 : (z i : ℝ) ≤ x i / h := Int.floor_le (x i / h)
        have h2 : x i / h ≤ max R 0 / h :=
          (div_le_div_iff_of_pos_right hh_pos).2 (le_of_abs_le hxi)
        have h3 : max R 0 / h ≤ (max R 0 + 1) / h :=
          (div_le_div_iff_of_pos_right hh_pos).2 (by linarith)
        linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    exact mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hz_grid, ⟨x, hzx, hx⟩⟩, hzx⟩
  have hF_subU : ∀ z ∈ F, closedBox (aOf z) (bOf z) ⊆ U := by
    intro z hz x hx
    obtain ⟨y, hybox, hyK⟩ := (Finset.mem_filter.1 hz).2
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨y, hyK, ?_⟩
    have hdist : dist x y ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * h := by
      rw [EuclideanSpace.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : Fin (n + 1), dist (x i) (y i) ^ 2
          ≤ ∑ _ : Fin (n + 1), h ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hx1 : aOf z i ≤ x i := (hx i).1
            have hx2 : x i ≤ bOf z i := (hx i).2
            have hy1 : aOf z i ≤ y i := (hybox i).1
            have hy2 : y i ≤ bOf z i := (hybox i).2
            have hba : bOf z i = aOf z i + h := by dsimp only [aOf, bOf]; ring
            have habs : |x i - y i| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
            rw [Real.dist_eq]
            exact (sq_le_sq₀ (abs_nonneg _) hh_pos.le).2 habs
        _ = ((n + 1 : ℕ) : ℝ) * h ^ 2 := by simp
    exact hdist.trans_lt hh_diam
  have hF_disj : ∀ z₁ z₂ : Fin (n + 1) → ℤ, z₁ ≠ z₂ →
      Disjoint (openBox (aOf z₁) (bOf z₁)) (openBox (aOf z₂) (bOf z₂)) := by
    intro z₁ z₂ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
    apply hne; ext i
    have h1 := hx₁ i; have h2 := hx₂ i
    simp only [aOf, bOf] at h1 h2
    have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 :=
      (mul_lt_mul_iff_of_pos_right hh_pos).1 (h1.1.trans h2.2)
    have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 :=
      (mul_lt_mul_iff_of_pos_right hh_pos).1 (h2.1.trans h1.2)
    have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
    have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
    omega
  let stepFn : Euc (n + 1) → ℝ := fun x =>
    ∑ z ∈ F, c * (openBox (aOf z) (bOf z)).indicator (fun _ => (1 : ℝ)) x
  let unionOpen : Set (Euc (n + 1)) := ⋃ z ∈ F, openBox (aOf z) (bOf z)
  have hstep_eq : stepFn = unionOpen.indicator (fun _ => c) := by
    ext x
    by_cases hx : x ∈ unionOpen
    · obtain ⟨z₀, hz₀, hxz₀⟩ := mem_iUnion₂.1 hx
      rw [indicator_of_mem hx]
      simp only [stepFn]
      rw [Finset.sum_eq_single z₀
        (fun z _ hne => by
          rw [indicator_of_notMem (Set.disjoint_left.1 (hF_disj z₀ z hne.symm) hxz₀), mul_zero])
        (fun h => absurd hz₀ h), indicator_of_mem hxz₀, mul_one]
    · rw [indicator_of_notMem hx]
      simp only [stepFn]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [indicator_of_notMem (fun h => hx (mem_iUnion₂.2 ⟨z, hz, h⟩)), mul_zero]
  have hstep_err : ∫ x in Ω, |stepFn x - s.indicator (fun _ => c) x| ≤ 2 * |c| * δ := by
    let symDiff : Set (Euc (n + 1)) := (unionOpen \ s) ∪ (s \ unionOpen)
    have huo_meas : MeasurableSet unionOpen :=
      Finset.measurableSet_biUnion F fun z _ => measurableSet_openBox _ _
    have hsym_meas : MeasurableSet symDiff := (huo_meas.diff hs_meas).union (hs_meas.diff huo_meas)
    have hpt : ∀ x, |stepFn x - s.indicator (fun _ => c) x| =
        |c| * symDiff.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      rw [hstep_eq]
      by_cases h1 : x ∈ unionOpen <;> by_cases h2 : x ∈ s <;>
        simp [symDiff, h1, h2]
    have huo_sub : unionOpen ⊆ U := iUnion₂_subset fun z hz x hx =>
      hF_subU z hz fun i => ⟨(hx i).1.le, (hx i).2.le⟩
    have hbdry_null : volume (K \ unionOpen) = 0 := by
      have hsub' : K \ unionOpen ⊆
          ⋃ z ∈ F, (closedBox (aOf z) (bOf z) \ openBox (aOf z) (bOf z)) := by
        rintro x ⟨hxK, hxnot⟩
        obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hF_cover hxK)
        exact mem_iUnion₂.2 ⟨z, hz, hxz, fun h => hxnot (mem_iUnion₂.2 ⟨z, hz, h⟩)⟩
      refine measure_mono_null hsub' ((measure_biUnion_null_iff F.countable_toSet).2 fun z _ => ?_)
      exact volume_box_boundary_zero _ _ (fun i => by simp [aOf, bOf]; linarith)
    have hvol_sym : volume symDiff ≤ ENNReal.ofReal (2 * δ) := by
      have h1 : volume (unionOpen \ s) ≤ ENNReal.ofReal δ :=
        (measure_mono (sdiff_subset_sdiff_left huo_sub)).trans hUs_lt
      have h2 : volume (s \ unionOpen) ≤ ENNReal.ofReal δ := by
        have hsub' : s \ unionOpen ⊆ (s \ K) ∪ (K \ unionOpen) := by
          intro x ⟨hxs, hxn⟩
          by_cases hxK : x ∈ K
          · exact Or.inr ⟨hxK, hxn⟩
          · exact Or.inl ⟨hxs, hxK⟩
        refine (measure_mono hsub').trans ((measure_union_le _ _).trans ?_)
        rw [hbdry_null, add_zero]
        exact hK_diff.le
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
    simp only [hpt, integral_const_mul, integral_indicator hsym_meas, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real]
    have hres_le : volume.restrict Ω symDiff ≤ ENNReal.ofReal (2 * δ) :=
      (Measure.restrict_apply_le Ω symDiff).trans hvol_sym
    have htoReal : (volume.restrict Ω symDiff).toReal ≤ 2 * δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hres_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    nlinarith
  have hcont_pow : Tendsto (fun ρ : ℝ => h ^ (n + 1) - (h - 2 * ρ) ^ (n + 1))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc' : Continuous (fun ρ : ℝ => h ^ (n + 1) - (h - 2 * ρ) ^ (n + 1)) := by fun_prop
    have h0 : Tendsto (fun ρ : ℝ => h ^ (n + 1) - (h - 2 * ρ) ^ (n + 1)) (nhds 0) (nhds 0) := by
      simpa using hc'.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have htarget : 0 < δ / ((F.card : ℝ) + 1) := by positivity
  have hev := (hcont_pow.eventually (gt_mem_nhds htarget)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < h / 4 by positivity))
  obtain ⟨ρ, hρ_err, hρ_pos, hρ_hi⟩ := hev.exists
  have hab : ∀ z : Fin (n + 1) → ℤ, ∀ i, aOf z i + 2 * ρ ≤ bOf z i := by
    intro z i; simp only [aOf, bOf]; linarith
  let w : Euc (n + 1) → ℝ := fun x => ∑ z ∈ F, c * boxCantor (aOf z) (bOf z) ρ x
  have hw_cont : Continuous w :=
    continuous_finsetSum F fun z _ => continuous_const.mul (continuous_boxCantor _ _ ρ)
  obtain ⟨σP, σN, hw_bv⟩ := HasRawBV.finset_sum_zero_grad Ω F
    (fun z x => c * boxCantor (aOf z) (bOf z) ρ x)
    (fun z hz => by
      obtain ⟨p, q, hpq⟩ := boxCantor_hasRawBV hρ_pos (hab z) ((hF_subU z hz).trans hU_sub)
      obtain ⟨p', q', hpq'⟩ := hpq.smul c
      exact ⟨p', q', by simpa using hpq'⟩)
  have hw_step : ∫ x in Ω, |w x - stepFn x| ≤ |c| * δ := by
    have hpt : ∀ x, |w x - stepFn x| ≤
        ∑ z ∈ F, |c| * |boxCantor (aOf z) (bOf z) ρ x -
          (openBox (aOf z) (bOf z)).indicator (fun _ => (1 : ℝ)) x| := by
      intro x
      simp only [w, stepFn, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun z _ => abs_mul _ _
    have hint_each : ∀ z ∈ F, IntegrableOn
        (fun x => |c| * |boxCantor (aOf z) (bOf z) ρ x -
          (openBox (aOf z) (bOf z)).indicator (fun _ => (1 : ℝ)) x|) Ω volume := by
      intro z _
      have hb : Integrable (boxCantor (aOf z) (bOf z) ρ) volume :=
        integrable_euc_prod _ fun i => cantorTrap_integrable hρ_pos (hab z i)
      have ho : Integrable ((openBox (aOf z) (bOf z)).indicator (fun _ : Euc (n + 1) => (1 : ℝ)))
          volume :=
        (integrableOn_const ((measure_mono (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩ :
          openBox (aOf z) (bOf z) ⊆ closedBox (aOf z) (bOf z))).trans_lt
          (volume_closedBox_lt_top _ _)).ne).integrable_indicator (measurableSet_openBox _ _)
      exact ((hb.sub ho).norm.const_mul |c|).integrableOn
    have hint_diff : IntegrableOn (fun x => |w x - stepFn x|) Ω volume := by
      have hst : IntegrableOn stepFn Ω volume := by
        rw [hstep_eq]
        have huo_fin : volume unionOpen < ⊤ :=
          measure_biUnion_lt_top F.finite_toSet fun z _ =>
            (measure_mono (show openBox (aOf z) (bOf z) ⊆ closedBox (aOf z) (bOf z) from
              fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩)).trans_lt
              (volume_closedBox_lt_top _ _)
        exact ((integrableOn_const huo_fin.ne).integrable_indicator
          (Finset.measurableSet_biUnion F fun _ _ => measurableSet_openBox _ _)).integrableOn
      exact (hw_bv.1.sub hst).norm
    calc ∫ x in Ω, |w x - stepFn x|
        ≤ ∫ x in Ω, ∑ z ∈ F, |c| * |boxCantor (aOf z) (bOf z) ρ x -
            (openBox (aOf z) (bOf z)).indicator (fun _ => (1 : ℝ)) x| :=
          setIntegral_mono hint_diff (integrable_finsetSum F hint_each) hpt
      _ = ∑ z ∈ F, |c| * ∫ x in Ω, |boxCantor (aOf z) (bOf z) ρ x -
            (openBox (aOf z) (bOf z)).indicator (fun _ => (1 : ℝ)) x| := by
          rw [integral_finsetSum F hint_each]
          exact Finset.sum_congr rfl fun z _ => integral_const_mul |c| _
      _ ≤ ∑ _z ∈ F, |c| * (δ / ((F.card : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ hca.le
          have hb := boxCantor_l1_approx hρ_pos (hab z) ((hF_subU z hz).trans hU_sub)
          have hprod : (∏ i : Fin (n + 1), (bOf z i - aOf z i)) -
              (∏ i : Fin (n + 1), (bOf z i - aOf z i - 2 * ρ)) =
              h ^ (n + 1) - (h - 2 * ρ) ^ (n + 1) := by
            have hba : ∀ i, bOf z i - aOf z i = h := fun i => by simp [aOf, bOf]; ring
            simp [hba]
          exact (hb.trans_eq hprod).trans hρ_err.le
      _ ≤ |c| * δ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [show (F.card : ℝ) * (|c| * (δ / ((F.card : ℝ) + 1))) =
            |c| * δ * ((F.card : ℝ) / ((F.card : ℝ) + 1)) by ring]
          have hle1 : (F.card : ℝ) / ((F.card : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).2 (by linarith)
          exact mul_le_of_le_one_right (mul_nonneg hca.le hδ.le) hle1
  refine ⟨w, σP, σN, hw_cont, hw_bv, ?_⟩
  have hst_int : IntegrableOn stepFn Ω volume := by
    rw [hstep_eq]
    have huo_fin : volume unionOpen < ⊤ :=
      measure_biUnion_lt_top F.finite_toSet fun z _ =>
        (measure_mono (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩ :
          openBox _ _ ⊆ closedBox _ _)).trans_lt
          (volume_closedBox_lt_top _ _)
    exact ((integrableOn_const huo_fin.ne).integrable_indicator
      (Finset.measurableSet_biUnion F fun _ _ => measurableSet_openBox _ _)).integrableOn
  have hs_int : IntegrableOn (s.indicator (fun _ => c)) Ω volume :=
    ((integrableOn_const hs_fin.ne).integrable_indicator hs_meas).integrableOn
  have htri : ∫ x in Ω, |w x - s.indicator (fun _ => c) x| ≤
      (∫ x in Ω, |w x - stepFn x|) + (∫ x in Ω, |stepFn x - s.indicator (fun _ => c) x|) := by
    have hiA : IntegrableOn (fun x => |w x - stepFn x|) Ω volume := (hw_bv.1.sub hst_int).norm
    have hiB : IntegrableOn (fun x => |stepFn x - s.indicator (fun _ => c) x|) Ω volume :=
      (hst_int.sub hs_int).norm
    rw [← integral_add hiA hiB]
    have hiC : IntegrableOn (fun x => |w x - s.indicator (fun _ => c) x|) Ω volume :=
      (hw_bv.1.sub hs_int).norm
    refine setIntegral_mono hiC (hiA.add hiB) fun x => ?_
    rw [show w x - s.indicator (fun _ => c) x =
      (w x - stepFn x) + (stepFn x - s.indicator (fun _ => c) x) by ring]
    exact abs_add_le _ _
  have htot : 3 * |c| * δ = (3 / 4) * ε := by
    simp only [δ]; field_simp
  linarith

lemma dense_pureCantor_L1 {n : ℕ} {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω)
    {u : Euc (n + 1) → ℝ} (hu : IntegrableOn u Ω volume) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (w : Euc (n + 1) → ℝ) (σP σN : Fin (n + 1) → Measure (Euc (n + 1))),
        Continuous w ∧ HasRawBV Ω w (fun _ => 0) σP σN ∧
        ∫ x in Ω, |w x - u x| < ε := by
  let P : (Euc (n + 1) → ℝ) → Prop := fun f =>
    ∀ ε : ℝ, 0 < ε →
      ∃ (w : Euc (n + 1) → ℝ) (σP σN : Fin (n + 1) → Measure (Euc (n + 1))),
        Continuous w ∧ HasRawBV Ω w (fun _ => 0) σP σN ∧
        ∫ x in Ω, |w x - f x| < ε
  refine Integrable.induction (μ := volume.restrict Ω) P ?_ ?_ ?_ ?_ hu
  · intro c s hs hfin ε hε
    have hs' : MeasurableSet (s ∩ Ω) := hs.inter hΩ.measurableSet
    have hfin' : volume (s ∩ Ω) < ⊤ := by
      simpa [Measure.restrict_apply hs] using hfin
    obtain ⟨w, σP, σN, hwc, hwbv, hwerr⟩ :=
      approx_indicator_by_cantor hΩ c hs' inter_subset_right hfin' ε hε
    refine ⟨w, σP, σN, hwc, hwbv, ?_⟩
    have hcongr : ∫ x in Ω, |w x - s.indicator (fun _ => c) x| =
        ∫ x in Ω, |w x - (s ∩ Ω).indicator (fun _ => c) x| :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by
        by_cases hxs : x ∈ s <;> simp [hxs, hx]
    rwa [hcongr]
  · intro f₁ f₂ _ hf₁ hf₂ hP₁ hP₂ ε hε
    obtain ⟨w₁, p₁, n₁, hc₁, hbv₁, he₁⟩ := hP₁ (ε / 2) (half_pos hε)
    obtain ⟨w₂, p₂, n₂, hc₂, hbv₂, he₂⟩ := hP₂ (ε / 2) (half_pos hε)
    refine ⟨fun x => w₁ x + w₂ x, fun i => p₁ i + p₂ i, fun i => n₁ i + n₂ i,
      hc₁.add hc₂, ?_, ?_⟩
    · have hsum := hbv₁.add hbv₂
      have hg0 : (fun _ : Euc (n + 1) => (0 : Euc (n + 1)) + 0) = fun _ => 0 := by ext x i; simp
      rwa [hg0] at hsum
    · have htri : ∫ x in Ω, |(w₁ x + w₂ x) - (f₁ x + f₂ x)| ≤
          (∫ x in Ω, |w₁ x - f₁ x|) + (∫ x in Ω, |w₂ x - f₂ x|) := by
        have hi1 : IntegrableOn (fun x => |w₁ x - f₁ x|) Ω volume := (hbv₁.1.sub hf₁).norm
        have hi2 : IntegrableOn (fun x => |w₂ x - f₂ x|) Ω volume := (hbv₂.1.sub hf₂).norm
        have hi12 : IntegrableOn (fun x => |(w₁ x + w₂ x) - (f₁ x + f₂ x)|) Ω volume :=
          ((hbv₁.1.add hbv₂.1).sub (hf₁.add hf₂)).norm
        rw [← integral_add hi1 hi2]
        refine setIntegral_mono hi12 (hi1.add hi2) fun x => ?_
        rw [show (w₁ x + w₂ x) - (f₁ x + f₂ x) = (w₁ x - f₁ x) + (w₂ x - f₂ x) by ring]
        exact abs_add_le _ _
      exact htri.trans_lt (by linarith)
  · rw [isClosed_iff_nhds]
    intro F hF ε hε
    have hmem : Metric.ball F (ε / 2) ∈ nhds F := Metric.ball_mem_nhds F (half_pos hε)
    obtain ⟨G, hGball, hGP⟩ := hF _ hmem
    obtain ⟨w, p, q, hwc, hwbv, hwerr⟩ := hGP (ε / 2) (half_pos hε)
    have hGF : ∫ x in Ω, |G x - F x| < ε / 2 := by
      have hlint : ∫⁻ x in Ω, ‖(G - F : Lp ℝ 1 (volume.restrict Ω)) x‖ₑ =
          eLpNorm (G - F : Lp ℝ 1 (volume.restrict Ω)) 1 (volume.restrict Ω) := by
        simp [eLpNorm, eLpNorm']
      have hae : ∀ᵐ x ∂(volume.restrict Ω),
          |G x - F x| = ‖(G - F : Lp ℝ 1 (volume.restrict Ω)) x‖ := by
        filter_upwards [Lp.coeFn_sub G F] with x hx
        rw [hx, Pi.sub_apply, Real.norm_eq_abs]
      rw [integral_congr_ae hae,
        integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable (G - F)), hlint,
        ← Lp.norm_def, ← dist_eq_norm]
      exact hGball
    refine ⟨w, p, q, hwc, hwbv, ?_⟩
    have hG_int : IntegrableOn G Ω volume := L1.integrable_coeFn G
    have hF_int : IntegrableOn F Ω volume := L1.integrable_coeFn F
    have htri : ∫ x in Ω, |w x - F x| ≤
        (∫ x in Ω, |w x - G x|) + (∫ x in Ω, |G x - F x|) := by
      have hiA : IntegrableOn (fun x => |w x - G x|) Ω volume := (hwbv.1.sub hG_int).norm
      have hiB : IntegrableOn (fun x => |G x - F x|) Ω volume := (hG_int.sub hF_int).norm
      rw [← integral_add hiA hiB]
      have hiC : IntegrableOn (fun x => |w x - F x|) Ω volume := (hwbv.1.sub hF_int).norm
      refine setIntegral_mono hiC (hiA.add hiB) fun x => ?_
      rw [show w x - F x = (w x - G x) + (G x - F x) by ring]
      exact abs_add_le _ _
    linarith
  · intro f₁ f₂ hae _ hP₁ ε hε
    obtain ⟨w, p, q, hwc, hwbv, hwerr⟩ := hP₁ ε hε
    refine ⟨w, p, q, hwc, hwbv, ?_⟩
    have hcongr : ∫ x in Ω, |w x - f₂ x| = ∫ x in Ω, |w x - f₁ x| :=
      integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    rwa [hcongr]

/-! ### Section 5: Compactly supported C^1 bump matching the gradient L^1 norm -/

noncomputable def bump1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ 2 else 0

noncomputable def bump1Deriv (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -4 * t * (1 - t ^ 2) else 0

lemma bump1_nonneg (t : ℝ) : 0 ≤ bump1 t := by
  simp only [bump1]; split_ifs <;> positivity

lemma continuous_bump1 : Continuous bump1 := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const ?_
  intro t ht
  have hsq : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
  simp [hsq]

lemma continuous_bump1Deriv : Continuous bump1Deriv := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const ?_
  intro t ht
  have hsq : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
  simp [hsq]

lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump1Deriv t) t := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (-4 * s * (1 - s ^ 2)) s := by
    intro s
    have hsqd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      have hm : HasDerivAt (fun x : ℝ => x * x) (1 * s + s * 1) s :=
        (hasDerivAt_id' s).mul (hasDerivAt_id' s)
      simpa only [sq, one_mul, mul_one, two_mul] using hm
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
      simpa using hsqd.const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ 2))
        (-(2 * s) * (1 - s ^ 2) + (1 - s ^ 2) * -(2 * s)) s := h1.mul h1
    have hfn : (fun x : ℝ => (1 - x ^ 2) ^ 2) = fun x => (1 - x ^ 2) * (1 - x ^ 2) := by
      ext x; ring
    have hval : -4 * s * (1 - s ^ 2) = -(2 * s) * (1 - s ^ 2) + (1 - s ^ 2) * -(2 * s) := by ring
    rw [hfn, hval]
    exact h2
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · simp only [bump1Deriv, if_pos hlt.le]
    refine (hpoly t).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
    exact if_pos hs.le
  · have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hd0 : bump1Deriv t = 0 := by simp [bump1Deriv, hsq]
    have hb0 : bump1 t = 0 := by simp [bump1, hsq]
    rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun h => ?_) (show Tendsto (fun h : ℝ => |h| * (|h| + 2) ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) by
      have hc : Continuous (fun h : ℝ => |h| * (|h| + 2) ^ 2) := by fun_prop
      have h0 : Tendsto (fun h : ℝ => |h| * (|h| + 2) ^ 2) (nhds 0) (nhds 0) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds)
    simp only [hb0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    by_cases hs : |t + h| ≤ 1
    · simp only [bump1, if_pos hs]
      have hfac : 1 - (t + h) ^ 2 = -h * (2 * t + h) := by linear_combination -hsq
      have h2t : |2 * t + h| ≤ |h| + 2 := by
        calc |2 * t + h| ≤ |2 * t| + |h| := abs_add_le _ _
          _ = |h| + 2 := by rw [abs_mul, abs_of_pos (by norm_num), heq]; ring
      by_cases hh0 : h = 0
      · simp [hh0]
      · rw [hfac, show (-h * (2 * t + h)) ^ 2 = h ^ 2 * (2 * t + h) ^ 2 by ring,
          show h⁻¹ * (h ^ 2 * (2 * t + h) ^ 2) = h * (2 * t + h) ^ 2 by field_simp,
          abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2t 2) (abs_nonneg h)
    · simp only [bump1, if_neg hs, mul_zero, abs_zero]
      positivity
  · simp only [bump1Deriv, if_neg (not_le.2 hgt)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hgt)] with s hs
    exact if_neg (not_le.2 hs)

lemma integrable_bump1 : Integrable bump1 volume := by
  refine Integrable.mono'
    ((integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      (measurableSet_Icc (a := -1) (b := 1)))
    continuous_bump1.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (bump1_nonneg t)]
    simp only [bump1, if_pos ht]
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
    have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    nlinarith
  · rw [indicator_of_notMem (show t ∉ Icc (-1 : ℝ) 1 from fun h => ht (abs_le.2 h))]
    simp [bump1, if_neg ht]

lemma integrable_bump1Deriv : Integrable bump1Deriv volume := by
  refine Integrable.mono'
    ((integrableOn_const (C := (4 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      (measurableSet_Icc (a := -1) (b := 1)))
    continuous_bump1Deriv.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    rw [indicator_of_mem hmem, Real.norm_eq_abs]
    simp only [bump1Deriv, if_pos ht]
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
    have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    rw [show |-4 * t * (1 - t ^ 2)| = 4 * |t| * (1 - t ^ 2) by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]; norm_num]
    nlinarith
  · rw [indicator_of_notMem (show t ∉ Icc (-1 : ℝ) 1 from fun h => ht (abs_le.2 h))]
    simp [bump1Deriv, if_neg ht]

lemma integral_bump1_pos : 0 < ∫ t : ℝ, bump1 t := by
  have hsub : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (1 / 4 : ℝ) ≤ ∫ t : ℝ, bump1 t := by
    calc ∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), (1 / 4 : ℝ)
        ≤ ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), bump1 t :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
            integrable_bump1.integrableOn measurableSet_Icc fun t ht => by
              have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
              simp only [bump1, if_pos habs]
              nlinarith [ht.1, ht.2]
      _ ≤ ∫ t : ℝ, bump1 t :=
          setIntegral_le_integral integrable_bump1 (Eventually.of_forall bump1_nonneg)
  have hval : ∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), (1 / 4 : ℝ) = 1 / 4 := by
    simp [Measure.real, Real.volume_Icc]
    norm_num
  linarith

lemma integral_abs_bump1Deriv_pos : 0 < ∫ t : ℝ, |bump1Deriv t| := by
  have hsub : ∫ _ in Icc (1 / 4 : ℝ) (3 / 4), (1 / 4 : ℝ) ≤ ∫ t : ℝ, |bump1Deriv t| := by
    calc ∫ _ in Icc (1 / 4 : ℝ) (3 / 4), (1 / 4 : ℝ)
        ≤ ∫ t in Icc (1 / 4 : ℝ) (3 / 4), |bump1Deriv t| :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
            integrable_bump1Deriv.norm.integrableOn measurableSet_Icc fun t ht => by
              have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
              simp only [bump1Deriv, if_pos habs]
              have hneg : -4 * t * (1 - t ^ 2) ≤ -(1 / 4) := by
                have h1 : 1 - t ^ 2 ≥ 7 / 16 := by nlinarith [ht.1, ht.2]
                nlinarith [ht.1]
              rw [abs_of_neg (by linarith)]
              linarith
      _ ≤ ∫ t : ℝ, |bump1Deriv t| :=
          setIntegral_le_integral integrable_bump1Deriv.norm
            (Eventually.of_forall fun _ => abs_nonneg _)
  have hval : ∫ _ in Icc (1 / 4 : ℝ) (3 / 4), (1 / 4 : ℝ) = 1 / 8 := by
    simp [Measure.real, Real.volume_Icc]
    norm_num
  linarith

lemma integral_comp_shift_scale {f : ℝ → ℝ} (hf_supp : ∀ s : ℝ, 1 < |s| → f s = 0)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, f ((t - c) / r) = r * ∫ s : ℝ, f s := by
  have hlhs : ∫ t : ℝ, f ((t - c) / r) =
      ∫ t in (r * (-2) + c)..(r * 2 + c), f ((t - c) / r) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (r * (-2) + c) (r * 2 + c)
    · exact (indicator_of_mem ht (fun u : ℝ => f ((u - c) / r))).symm
    · rw [indicator_of_notMem ht]
      refine hf_supp _ ?_
      rw [abs_div, abs_of_pos hr, one_lt_div hr, lt_abs]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hrhs : ∫ s : ℝ, f s = ∫ s in (-2 : ℝ)..2, f s := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioc (-2 : ℝ) 2
    · simp [hs]
    · rw [indicator_of_notMem hs]
      refine hf_supp s ?_
      rw [lt_abs]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with h1 | h2
      · exact Or.inr (by linarith : (1 : ℝ) < -s)
      · exact Or.inl (by linarith : (1 : ℝ) < s)
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun t : ℝ => f ((t - c) / r)) hr.ne' c (a := -2) (b := 2)
  have hcongr : ∫ s in (-2 : ℝ)..2, f ((r * s + c - c) / r) = ∫ s in (-2 : ℝ)..2, f s :=
    intervalIntegral.integral_congr fun s _ => by
      have : (r * s + c - c) / r = s := by rw [add_sub_cancel_right]; field_simp
      rw [this]
  have hcomp' : ∫ t in (r * (-2) + c)..(r * 2 + c), f ((t - c) / r) =
      r * ∫ s in (-2 : ℝ)..2, f ((r * s + c - c) / r) := by
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hlhs, hcomp', hcongr, hrhs]

lemma integrable_comp_shift_scale {f : ℝ → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hM : ∀ s : ℝ, |f s| ≤ M) (hf_supp : ∀ s : ℝ, 1 < |s| → f s = 0)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => f ((t - c) / r)) volume := by
  refine Integrable.mono'
    ((integrableOn_const (C := max M 0) (by simp [Real.volume_Icc])).integrable_indicator
      (measurableSet_Icc (a := c - r) (b := c + r)))
    (hf_cont.comp ((continuous_id.sub continuous_const).div_const r)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (c - r) (c + r)
  · rw [indicator_of_mem ht, Real.norm_eq_abs]
    exact (hM _).trans (le_max_left M 0)
  · rw [indicator_of_notMem ht]
    have hgt : 1 < |(t - c) / r| := by
      rw [abs_div, abs_of_pos hr, one_lt_div hr, lt_abs]
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hz0 : f ((t - c) / r) = 0 := hf_supp _ hgt
    simp [hz0]

lemma bump1_bound (s : ℝ) : |bump1 s| ≤ 1 := by
  rw [abs_of_nonneg (bump1_nonneg s)]
  by_cases hs : |s| ≤ 1
  · have hm := abs_le.1 hs
    simp only [bump1, if_pos hs]
    have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hm.1, hm.2]
    have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    nlinarith
  · simp [bump1, if_neg hs]

lemma bump1_supp {s : ℝ} (hs : 1 < |s|) : bump1 s = 0 := if_neg (not_le.2 hs)

lemma bump1Deriv_bound (s : ℝ) : |bump1Deriv s| ≤ 4 := by
  by_cases hs : |s| ≤ 1
  · have hm := abs_le.1 hs
    simp only [bump1Deriv, if_pos hs]
    have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hm.1, hm.2]
    have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    rw [show |-4 * s * (1 - s ^ 2)| = 4 * |s| * (1 - s ^ 2) by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]; norm_num]
    nlinarith
  · simp [bump1Deriv, if_neg hs]

lemma bump1Deriv_supp {s : ℝ} (hs : 1 < |s|) : bump1Deriv s = 0 := if_neg (not_le.2 hs)

noncomputable def bumpScale {n : ℕ} (r₀ lam : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = 0 then lam else r₀

noncomputable def bumpN {n : ℕ} (x₀ : Euc (n + 1)) (r₀ lam : ℝ) (x : Euc (n + 1)) : ℝ :=
  ∏ i : Fin (n + 1), bump1 ((x i - x₀ i) / bumpScale r₀ lam i)

noncomputable def bumpNPartial {n : ℕ} (x₀ : Euc (n + 1)) (r₀ lam : ℝ)
    (i : Fin (n + 1)) (x : Euc (n + 1)) : ℝ :=
  (bumpScale r₀ lam i)⁻¹ * bump1Deriv ((x i - x₀ i) / bumpScale r₀ lam i) *
    ∏ j : Fin n, bump1 ((x (i.succAbove j) - x₀ (i.succAbove j)) /
      bumpScale r₀ lam (i.succAbove j))

noncomputable def bumpNGrad {n : ℕ} (x₀ : Euc (n + 1)) (r₀ lam : ℝ)
    (x : Euc (n + 1)) : Euc (n + 1) :=
  WithLp.toLp 2 (fun i => bumpNPartial x₀ r₀ lam i x)

lemma exists_smooth_grad_matcher {n : ℕ} {Ω : Set (Euc (n + 1))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (A : ℝ) (hA : 0 ≤ A) (η : ℝ) (hη : 0 < η) :
    ∃ (z : Euc (n + 1) → ℝ) (gz : Euc (n + 1) → Euc (n + 1)),
      Continuous z ∧ HasRawBV Ω z gz (fun _ => 0) (fun _ => 0) ∧
      (∫ x in Ω, |z x| < η) ∧ (∫ x in Ω, ‖gz x‖ = A) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let r₀ : ℝ := R / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))
  have hr₀ : 0 < r₀ := by positivity
  have hcube_sub : closedBox (fun i => x₀ i - r₀) (fun i => x₀ i + r₀) ⊆ Ω := by
    intro x hx
    apply hball
    rw [mem_ball, EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin (n + 1), dist (x i) (x₀ i) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * r₀ ^ 2 := by
      calc ∑ i : Fin (n + 1), dist (x i) (x₀ i) ^ 2
          ≤ ∑ _ : Fin (n + 1), r₀ ^ 2 := Finset.sum_le_sum fun i _ => by
            have h1 : x₀ i - r₀ ≤ x i := (hx i).1
            have h2 : x i ≤ x₀ i + r₀ := (hx i).2
            have habs : |x i - x₀ i| ≤ r₀ := abs_le.2 ⟨by linarith, by linarith⟩
            rw [Real.dist_eq]
            exact (sq_le_sq₀ (abs_nonneg _) hr₀.le).2 habs
        _ = ((n + 1 : ℕ) : ℝ) * r₀ ^ 2 := by simp
    have hrhs : ((n + 1 : ℕ) : ℝ) * r₀ ^ 2 = (R / 2) ^ 2 := by
      simp only [r₀]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      field_simp
      rw [Real.sq_sqrt hpos.le]
    exact (Real.sqrt_le_iff.2 ⟨by positivity, hsq.trans_eq hrhs⟩).trans_lt (by linarith)
  let J₁ : ℝ := ∫ t : ℝ, bump1 t
  let D₁ : ℝ := ∫ t : ℝ, |bump1Deriv t|
  have hJ₁ : 0 < J₁ := integral_bump1_pos
  have hD₁ : 0 < D₁ := integral_abs_bump1Deriv_pos
  let Ctrans : ℝ := (r₀ * J₁) ^ n
  have hCtrans : 0 < Ctrans := by positivity
  let Istar : ℝ := D₁ * Ctrans
  have hIstar : 0 < Istar := mul_pos hD₁ hCtrans
  let lam : ℝ := min r₀ (η * Istar / (2 * (A * J₁ * Ctrans + 1)))
  have hlam_pos : 0 < lam := lt_min hr₀ (by positivity)
  have hlam_le : lam ≤ r₀ := min_le_left _ _
  have hscale_pos : ∀ i : Fin (n + 1), 0 < bumpScale r₀ lam i := fun i => by
    simp only [bumpScale]; split_ifs <;> assumption
  have hscale_le : ∀ i : Fin (n + 1), bumpScale r₀ lam i ≤ r₀ := fun i => by
    simp only [bumpScale]; split_ifs; exacts [hlam_le, le_rfl]
  have hsupp_z : ∀ x, x ∉ closedBox (fun i => x₀ i - r₀) (fun i => x₀ i + r₀) →
      bumpN x₀ r₀ lam x = 0 := by
    intro x hx
    change ¬ ∀ i, x₀ i - r₀ ≤ x i ∧ x i ≤ x₀ i + r₀ at hx
    rw [not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hgt : 1 < |(x i - x₀ i) / bumpScale r₀ lam i| := by
      rw [abs_div, abs_of_pos (hscale_pos i), one_lt_div (hscale_pos i)]
      by_contra hle; push Not at hle
      have habs : |x i - x₀ i| ≤ r₀ := hle.trans (hscale_le i)
      rw [abs_le] at habs
      exact hi ⟨by linarith, by linarith⟩
    simp [bump1, if_neg (not_le.2 hgt)]
  have hsupp_g : ∀ i x, x ∉ closedBox (fun k => x₀ k - r₀) (fun k => x₀ k + r₀) →
      bumpNPartial x₀ r₀ lam i x = 0 := by
    intro i x hx
    change ¬ ∀ k, x₀ k - r₀ ≤ x k ∧ x k ≤ x₀ k + r₀ at hx
    rw [not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    have hgt : 1 < |(x k - x₀ k) / bumpScale r₀ lam k| := by
      rw [abs_div, abs_of_pos (hscale_pos k), one_lt_div (hscale_pos k)]
      by_contra hle; push Not at hle
      have habs : |x k - x₀ k| ≤ r₀ := hle.trans (hscale_le k)
      rw [abs_le] at habs
      exact hk ⟨by linarith, by linarith⟩
    by_cases hki : k = i
    · subst hki
      simp [bumpNPartial, bump1Deriv, if_neg (not_le.2 hgt)]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simp only [bumpNPartial]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bump1, if_neg (not_le.2 hgt)]),
        mul_zero]
  have hcont_b : Continuous (bumpN x₀ r₀ lam) :=
    continuous_finsetProd _ fun i _ =>
      continuous_bump1.comp (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _)
  have hcont_p : ∀ i, Continuous (bumpNPartial x₀ r₀ lam i) := fun i =>
    (continuous_const.mul (continuous_bump1Deriv.comp
      (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _))).mul
      (continuous_finsetProd _ fun j _ => continuous_bump1.comp
        (((PiLp.continuous_apply 2 _ _).sub continuous_const).div_const _))
  have hcont_g : Continuous (bumpNGrad x₀ r₀ lam) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hcont_p)
  have hint_b : Integrable (bumpN x₀ r₀ lam) volume :=
    integrable_euc_prod _ fun i =>
      integrable_comp_shift_scale continuous_bump1 bump1_bound
          (fun _ => bump1_supp) (x₀ i) (hscale_pos i)
  have hint_p : ∀ i, Integrable (bumpNPartial x₀ r₀ lam i) volume := by
    intro i
    let ψ : Fin (n + 1) → ℝ → ℝ := fun k t =>
      if k = i then (bumpScale r₀ lam i)⁻¹ * bump1Deriv ((t - x₀ i) / bumpScale r₀ lam i)
      else bump1 ((t - x₀ k) / bumpScale r₀ lam k)
    have heq : bumpNPartial x₀ r₀ lam i = fun x => ∏ k, ψ k (x k) := by
      ext x
      simp only [bumpNPartial]
      rw [Fin.prod_univ_succAbove _ i]
      simp only [ψ, if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun j _ => (if_neg (Fin.succAbove_ne i j)).symm
    rw [heq]
    refine integrable_euc_prod ψ fun k => ?_
    simp only [ψ]
    split_ifs
    · exact (integrable_comp_shift_scale continuous_bump1Deriv bump1Deriv_bound
          (fun _ => bump1Deriv_supp) (x₀ i) (hscale_pos i)).const_mul _
    · exact integrable_comp_shift_scale continuous_bump1 bump1_bound
          (fun _ => bump1_supp) (x₀ k) (hscale_pos k)
  have hint_g : Integrable (bumpNGrad x₀ r₀ lam) volume := by
    refine Integrable.mono'
      (integrable_finsetSum Finset.univ fun i _ => (hint_p i).norm)
      hcont_g.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hdecomp : bumpNGrad x₀ r₀ lam x =
        ∑ i : Fin (n + 1), bumpNPartial x₀ r₀ lam i x • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      have hsum : (∑ i : Fin (n + 1),
          bumpNPartial x₀ r₀ lam i x • EuclideanSpace.single i (1 : ℝ)) k =
          ∑ i : Fin (n + 1),
            (bumpNPartial x₀ r₀ lam i x • EuclideanSpace.single i (1 : ℝ)) k :=
        map_sum (EuclideanSpace.proj k) _ _
      rw [hsum]
      simp [bumpNGrad]
    have h1 : ‖bumpNGrad x₀ r₀ lam x‖ ≤
        ∑ i : Fin (n + 1), ‖bumpNPartial x₀ r₀ lam i x • EuclideanSpace.single i (1 : ℝ)‖ := by
      rw [hdecomp]; exact norm_sum_le _ _
    have h2 : (∑ i : Fin (n + 1),
        ‖bumpNPartial x₀ r₀ lam i x • EuclideanSpace.single i (1 : ℝ)‖) =
        ∑ i : Fin (n + 1), |bumpNPartial x₀ r₀ lam i x| :=
      Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact (h1.trans_eq h2).trans_eq (Finset.sum_congr rfl fun _ _ => rfl)
  have hbv_b : HasRawBV Ω (bumpN x₀ r₀ lam) (bumpNGrad x₀ r₀ lam) (fun _ => 0) (fun _ => 0) := by
    refine ⟨hint_b.integrableOn, hint_g.integrableOn, fun _ =>
      ⟨inferInstance, inferInstance, by simp, by simp,
        Measure.MutuallySingular.zero_left, Measure.MutuallySingular.zero_left⟩,
      fun φ hφ hsupp _ i => ?_⟩
    simp only [integral_zero_measure, add_zero, sub_zero]
    let dφ : Euc (n + 1) → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
    have hdφ_cont : Continuous dφ :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφ_supp : HasCompactSupport dφ :=
      (hsupp.fderiv ℝ).mono fun x hx => by intro hx0; apply hx; simp [dφ, hx0]
    obtain ⟨Md, hMd⟩ := hdφ_supp.exists_bound_of_continuous hdφ_cont
    obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    let box := closedBox (fun k => x₀ k - r₀) (fun k => x₀ k + r₀)
    have hrestr_eq : ∀ F : Euc (n + 1) → ℝ, (∀ x, x ∉ box → F x = 0) →
        ∫ x in Ω, F x = ∫ x, F x := by
      intro F hF
      have hind : F = box.indicator F := by
        ext x; by_cases hx : x ∈ box <;> simp [hx, hF]
      rw [hind, integral_indicator (measurableSet_closedBox _ _),
        integral_indicator (measurableSet_closedBox _ _),
        Measure.restrict_restrict (measurableSet_closedBox _ _),
        inter_eq_self_of_subset_left hcube_sub]
    rw [hrestr_eq _ (fun x hx => by simp [hsupp_z x hx]),
      hrestr_eq _ (fun x hx => by simp [bumpNGrad, hsupp_g i x hx]),
      ← (measurePreserving_coordEquiv i).integral_comp (coordEquiv i).measurableEmbedding
        (fun x => bumpN x₀ r₀ lam x * dφ x),
      ← (measurePreserving_coordEquiv i).integral_comp (coordEquiv i).measurableEmbedding
        (fun x => (bumpNGrad x₀ r₀ lam x) i * φ x)]
    have hi1 : Integrable (fun p => bumpN x₀ r₀ lam (coordEquiv i p) * dφ (coordEquiv i p))
        (volume.prod volume) :=
      ((measurePreserving_coordEquiv i).integrable_comp_emb
        (coordEquiv i).measurableEmbedding).2
        (Integrable.mono' (hint_b.norm.mul_const (max Md 0))
          (hcont_b.mul hdφ_cont).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            change |bumpN x₀ r₀ lam x * dφ x| ≤ |bumpN x₀ r₀ lam x| * max Md 0
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hMd x).trans (le_max_left Md 0)) (abs_nonneg _)))
    have hi2 : Integrable (fun p => (bumpNGrad x₀ r₀ lam (coordEquiv i p)) i *
        φ (coordEquiv i p)) (volume.prod volume) :=
      ((measurePreserving_coordEquiv i).integrable_comp_emb
        (coordEquiv i).measurableEmbedding).2
        (Integrable.mono' ((hint_p i).norm.mul_const (max Mφ 0))
          ((hcont_p i).mul hφ.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            change |bumpNPartial x₀ r₀ lam i x * φ x| ≤
              |bumpNPartial x₀ r₀ lam i x| * max Mφ 0
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hMφ x).trans (le_max_left Mφ 0)) (abs_nonneg _)))
    rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    let si := bumpScale r₀ lam i
    have hsi : 0 < si := hscale_pos i
    let wy : ℝ := ∏ j : Fin n,
      bump1 ((y j - x₀ (i.succAbove j)) / bumpScale r₀ lam (i.succAbove j))
    let β : ℝ → ℝ := fun t => bump1 ((t - x₀ i) / si)
    let β' : ℝ → ℝ := fun t => si⁻¹ * bump1Deriv ((t - x₀ i) / si)
    let Φ : ℝ → ℝ := fun t => φ (coordEquiv i (t, y))
    let Φ' : ℝ → ℝ := fun t => dφ (coordEquiv i (t, y))
    have hL : ∀ t, bumpN x₀ r₀ lam (coordEquiv i (t, y)) * dφ (coordEquiv i (t, y)) =
        wy * (β t * Φ' t) := by
      intro t
      simp only [bumpN]
      rw [Fin.prod_univ_succAbove _ i, coordEquiv_apply_self]
      have hrest : (∏ j : Fin n, bump1 ((coordEquiv i (t, y) (i.succAbove j) -
          x₀ (i.succAbove j)) / bumpScale r₀ lam (i.succAbove j))) = wy :=
        Finset.prod_congr rfl fun j _ => by rw [coordEquiv_apply_succAbove]
      rw [hrest]; dsimp only [β, Φ', si]; ring
    have hR : ∀ t, (bumpNGrad x₀ r₀ lam (coordEquiv i (t, y))) i * φ (coordEquiv i (t, y)) =
        wy * (β' t * Φ t) := by
      intro t
      simp only [bumpNGrad, bumpNPartial, coordEquiv_apply_self]
      have hrest : (∏ j : Fin n, bump1 ((coordEquiv i (t, y) (i.succAbove j) -
          x₀ (i.succAbove j)) / bumpScale r₀ lam (i.succAbove j))) = wy :=
        Finset.prod_congr rfl fun j _ => by rw [coordEquiv_apply_succAbove]
      rw [hrest]; dsimp only [β', Φ, si]; ring
    have hsum_zero : ∫ t : ℝ, (β t * Φ' t + β' t * Φ t) = 0 := by
      let a₁ := x₀ i - si - 1
      let b₁ := x₀ i + si + 1
      have hvan : ∀ t, t ∉ Ioc a₁ b₁ → β t = 0 ∧ β' t = 0 := by
        intro t ht
        simp only [mem_Ioc, not_and_or, not_lt, not_le, a₁, b₁] at ht
        have hgt : 1 < |(t - x₀ i) / si| := by
          rw [abs_div, abs_of_pos hsi, one_lt_div hsi, lt_abs]
          rcases ht with h1 | h2
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        exact ⟨by simp [β, bump1, if_neg (not_le.2 hgt)],
          by simp [β', bump1Deriv, if_neg (not_le.2 hgt)]⟩
      have hred : ∫ t : ℝ, (β t * Φ' t + β' t * Φ t) =
          ∫ t in a₁..b₁, (β t * Φ' t + β' t * Φ t) := by
        rw [intervalIntegral.integral_of_le (by dsimp [a₁, b₁]; linarith),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Ioc a₁ b₁
        · simp [ht]
        · obtain ⟨h1, h2⟩ := hvan t ht
          simp [ht, h1, h2]
      have hderiv_prod : ∀ t : ℝ, HasDerivAt (fun s => β s * Φ s) (β t * Φ' t + β' t * Φ t) t := by
        intro t
        have hdβ : HasDerivAt β (β' t) t := by
          have hlin : HasDerivAt (fun s : ℝ => (s - x₀ i) / si) si⁻¹ t := by
            simpa only [one_div] using ((hasDerivAt_id' t).sub_const (x₀ i)).div_const si
          have h1 := HasDerivAt.comp t (hasDerivAt_bump1 ((t - x₀ i) / si)) hlin
          simpa only [Function.comp_def, β, β', mul_comm] using h1
        have hdΦ : HasDerivAt Φ (Φ' t) t := hasDerivAt_comp_coordEquiv i y hφ t
        have hm : HasDerivAt (fun s => β s * Φ s) (β' t * Φ t + β t * Φ' t) t := hdβ.mul hdΦ
        simpa only [add_comm] using hm
      have hcont_sum : Continuous (fun t => β t * Φ' t + β' t * Φ t) := by
        have hcβ : Continuous β := continuous_bump1.comp (by fun_prop)
        have hcβ' : Continuous β' := continuous_const.mul (continuous_bump1Deriv.comp (by fun_prop))
        have hcΦ : Continuous Φ :=
          hφ.continuous.comp ((continuous_coordEquiv i).comp (Continuous.prodMk_left y))
        have hcΦ' : Continuous Φ' :=
          hdφ_cont.comp ((continuous_coordEquiv i).comp (Continuous.prodMk_left y))
        exact (hcβ.mul hcΦ').add (hcβ'.mul hcΦ)
      rw [hred, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv_prod t) (hcont_sum.intervalIntegrable a₁ b₁)]
      have hba : β a₁ = 0 := by
        refine if_neg (not_le.2 ?_)
        rw [abs_div, abs_of_pos hsi, one_lt_div hsi, lt_abs]
        exact Or.inr (by dsimp [a₁]; linarith)
      have hbb : β b₁ = 0 := by
        refine if_neg (not_le.2 ?_)
        rw [abs_div, abs_of_pos hsi, one_lt_div hsi, lt_abs]
        exact Or.inl (by dsimp [b₁]; linarith)
      simp [hba, hbb]
    have hiβΦ' : Integrable (fun t => β t * Φ' t) volume :=
      Integrable.mono'
        ((integrable_comp_shift_scale continuous_bump1 bump1_bound
          (fun _ => bump1_supp) (x₀ i) hsi).norm.mul_const (max Md 0))
        ((continuous_bump1.comp (by fun_prop)).mul
          (hdφ_cont.comp ((continuous_coordEquiv i).comp
            (Continuous.prodMk_left y)))).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((hMd _).trans (le_max_left Md 0)) (abs_nonneg _))
    have hiβ'Φ : Integrable (fun t => β' t * Φ t) volume :=
      Integrable.mono'
        (((integrable_comp_shift_scale continuous_bump1Deriv bump1Deriv_bound
          (fun _ => bump1Deriv_supp) (x₀ i) hsi).const_mul
          si⁻¹).norm.mul_const (max Mφ 0))
        ((continuous_const.mul (continuous_bump1Deriv.comp (by fun_prop))).mul
          (hφ.continuous.comp ((continuous_coordEquiv i).comp
            (Continuous.prodMk_left y)))).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          change |β' t * Φ t| ≤ |β' t| * max Mφ 0
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hMφ _).trans (le_max_left Mφ 0)) (abs_nonneg _))
    rw [integral_add hiβΦ' hiβ'Φ] at hsum_zero
    simp only [hL, hR, integral_const_mul]
    have : ∫ t, β t * Φ' t = -(∫ t, β' t * Φ t) := by linarith
    rw [this]; ring
  have hl1_b : ∫ x in Ω, |bumpN x₀ r₀ lam x| = lam * J₁ * Ctrans := by
    have hnn : ∀ x, |bumpN x₀ r₀ lam x| = bumpN x₀ r₀ lam x := fun x =>
      abs_of_nonneg (Finset.prod_nonneg fun i _ => bump1_nonneg _)
    have hfull : ∫ x in Ω, bumpN x₀ r₀ lam x = ∫ x, bumpN x₀ r₀ lam x := by
      let box := closedBox (fun k => x₀ k - r₀) (fun k => x₀ k + r₀)
      have hind : bumpN x₀ r₀ lam = box.indicator (bumpN x₀ r₀ lam) := by
        ext x; by_cases hx : x ∈ box
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hsupp_z x hx]
      rw [hind, integral_indicator (measurableSet_closedBox _ _),
        integral_indicator (measurableSet_closedBox _ _),
        Measure.restrict_restrict (measurableSet_closedBox _ _),
        inter_eq_self_of_subset_left hcube_sub]
    simp only [hnn, hfull]
    have hprod := integral_euc_prod
      (fun i t => bump1 ((t - x₀ i) / bumpScale r₀ lam i))
      (fun i => integrable_comp_shift_scale continuous_bump1 bump1_bound
        (fun _ => bump1_supp) (x₀ i) (hscale_pos i))
    change (∫ x : Euc (n + 1), ∏ i, bump1 ((x i - x₀ i) / bumpScale r₀ lam i)) =
      lam * J₁ * Ctrans
    rw [hprod, Fin.prod_univ_succ]
    have h0s : bumpScale r₀ lam (0 : Fin (n + 1)) = lam := rfl
    have hjs : ∀ j : Fin n, bumpScale r₀ lam j.succ = r₀ := fun j => if_neg j.succ_ne_zero
    simp only [h0s, hjs, integral_comp_shift_scale (fun _ => bump1_supp) _ hlam_pos,
      integral_comp_shift_scale (fun _ => bump1_supp) _ hr₀,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  let Ilam : ℝ := ∫ x in Ω, ‖bumpNGrad x₀ r₀ lam x‖
  have hIlam_ge : Istar ≤ Ilam := by
    have hfull : ∫ x in Ω, |bumpNPartial x₀ r₀ lam 0 x| =
        ∫ x, |bumpNPartial x₀ r₀ lam 0 x| := by
      let box := closedBox (fun k => x₀ k - r₀) (fun k => x₀ k + r₀)
      have hind : (fun x => |bumpNPartial x₀ r₀ lam 0 x|) =
          box.indicator (fun x => |bumpNPartial x₀ r₀ lam 0 x|) := by
        ext x; by_cases hx : x ∈ box
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hsupp_g 0 x hx, abs_zero]
      rw [hind, integral_indicator (measurableSet_closedBox _ _),
        integral_indicator (measurableSet_closedBox _ _),
        Measure.restrict_restrict (measurableSet_closedBox _ _),
        inter_eq_self_of_subset_left hcube_sub]
    have hval : ∫ x, |bumpNPartial x₀ r₀ lam 0 x| = Istar := by
      let ψ : Fin (n + 1) → ℝ → ℝ := fun k t =>
        if k = 0 then lam⁻¹ * |bump1Deriv ((t - x₀ 0) / lam)|
        else bump1 ((t - x₀ k) / r₀)
      have heq : (fun x => |bumpNPartial x₀ r₀ lam 0 x|) = fun x => ∏ k, ψ k (x k) := by
        ext x
        have h0s : bumpScale r₀ lam (0 : Fin (n + 1)) = lam := rfl
        have hjs : ∀ j : Fin n, bumpScale r₀ lam j.succ = r₀ :=
          fun j => if_neg j.succ_ne_zero
        rw [Fin.prod_univ_succ]
        simp only [bumpNPartial, h0s, hjs, Fin.succAbove_zero, ψ, if_pos rfl,
          if_neg (Fin.succ_ne_zero _)]
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hlam_pos),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => bump1_nonneg _)]
      rw [heq, integral_euc_prod ψ fun k => by
        simp only [ψ]; split_ifs
        · exact (integrable_comp_shift_scale continuous_bump1Deriv.abs
            (fun s => by simpa using bump1Deriv_bound s)
            (fun _ h => by simp [bump1Deriv_supp h]) (x₀ 0)
            hlam_pos).const_mul _
        · exact integrable_comp_shift_scale continuous_bump1 bump1_bound
            (fun _ => bump1_supp) (x₀ k) hr₀]
      have hD0 : ∫ t : ℝ, |bump1Deriv ((t - x₀ 0) / lam)| = lam * D₁ :=
        integral_comp_shift_scale (f := fun s => |bump1Deriv s|)
          (fun _ h => by rw [bump1Deriv_supp h, abs_zero]) (x₀ 0) hlam_pos
      rw [Fin.prod_univ_succ]
      simp only [ψ, if_pos rfl, if_neg (Fin.succ_ne_zero _), integral_const_mul, hD0,
        integral_comp_shift_scale (fun _ => bump1_supp) _ hr₀,
        inv_mul_cancel_left₀ hlam_pos.ne', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [← hval, ← hfull]
    refine setIntegral_mono (hint_p 0).norm.integrableOn hint_g.norm.integrableOn fun x => ?_
    simpa [bumpNGrad, Real.norm_eq_abs] using PiLp.norm_apply_le (bumpNGrad x₀ r₀ lam x) 0
  have hIlam_pos : 0 < Ilam := hIstar.trans_le hIlam_ge
  let coeff : ℝ := A / Ilam
  have hcoeff_nn : 0 ≤ coeff := div_nonneg hA hIlam_pos.le
  have hbv_z0 : HasRawBV Ω (fun x => coeff * bumpN x₀ r₀ lam x)
      (fun x => coeff • bumpNGrad x₀ r₀ lam x) (fun _ => 0) (fun _ => 0) := by
    refine ⟨hbv_b.1.const_mul coeff, hbv_b.2.1.smul coeff, fun _ =>
      ⟨inferInstance, inferInstance, by simp, by simp,
        Measure.MutuallySingular.zero_left, Measure.MutuallySingular.zero_left⟩,
      fun φ hφ hsupp hts i => ?_⟩
    have h0 := hbv_b.2.2.2 φ hφ hsupp hts i
    simp only [integral_zero_measure, add_zero, sub_zero] at h0 ⊢
    simp only [mul_assoc, integral_const_mul, h0, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun x => coeff * bumpN x₀ r₀ lam x, fun x => coeff • bumpNGrad x₀ r₀ lam x,
    continuous_const.mul hcont_b, hbv_z0, ?_, ?_⟩
  · simp only [abs_mul, abs_of_nonneg hcoeff_nn, integral_const_mul, hl1_b]
    have hcoeff_le : coeff ≤ A / Istar :=
      div_le_div_of_nonneg_left hA hIstar hIlam_ge
    have hlam_bound : lam ≤ η * Istar / (2 * (A * J₁ * Ctrans + 1)) := min_le_right _ _
    have h1 : coeff * (lam * J₁ * Ctrans) ≤ (A / Istar) * (lam * J₁ * Ctrans) :=
      mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
    have h2 : (A / Istar) * (lam * J₁ * Ctrans) ≤
        (A * J₁ * Ctrans) / (2 * (A * J₁ * Ctrans + 1)) * η := by
      have h3 : (A / Istar) * (lam * J₁ * Ctrans) =
          (A * J₁ * Ctrans / Istar) * lam := by ring
      rw [h3]
      calc (A * J₁ * Ctrans / Istar) * lam
          ≤ (A * J₁ * Ctrans / Istar) * (η * Istar / (2 * (A * J₁ * Ctrans + 1))) :=
            mul_le_mul_of_nonneg_left hlam_bound (by positivity)
        _ = (A * J₁ * Ctrans) / (2 * (A * J₁ * Ctrans + 1)) * η := by
            field_simp
    have h3 : (A * J₁ * Ctrans) / (2 * (A * J₁ * Ctrans + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [show 0 ≤ A * J₁ * Ctrans by positivity]
    nlinarith
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn, integral_const_mul]
    exact div_mul_cancel₀ A hIlam_pos.ne'

/-! ### Section 6: Exact invariance of the approximate jump set -/

lemma isOpen_openHalfBall {N : ℕ} (x ν : Euc N) (r : ℝ) :
    IsOpen (OMA.S_mo_232456.openHalfBall x ν r) := by
  have heq : OMA.S_mo_232456.openHalfBall x ν r =
      Metric.ball x r ∩ {y : Euc N | (0 : ℝ) < @inner ℝ _ _ (y - x) ν} := by
    ext y; rfl
  rw [heq]
  exact Metric.isOpen_ball.inter
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))

lemma volume_openHalfBall_pos_and_lt_top {N : ℕ} (x ν : Euc N) (hν : ‖ν‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    0 < volume (OMA.S_mo_232456.openHalfBall x ν r) ∧
      volume (OMA.S_mo_232456.openHalfBall x ν r) < ⊤ := by
  have hne : (OMA.S_mo_232456.openHalfBall x ν r).Nonempty := by
    refine ⟨x + (r / 2) • ν, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · rw [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow]
      simp [half_pos hr]
  exact ⟨(isOpen_openHalfBall x ν r).measure_pos volume hne,
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩

lemma tendsto_halfBall_add_smul {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {x : Euc N} (hx : x ∈ Ω) {f v : Euc N → ℝ} (hf : Continuous f)
    (hv : IntegrableOn v Ω volume) {τ : ℝ} (hτ : 0 < τ)
    {ν : Euc N} (hν : ‖ν‖ = 1) {a : ℝ}
    (ha : Tendsto
      (fun r : ℝ =>
        (volume (OMA.S_mo_232456.openHalfBall x ν r)).toReal⁻¹ *
          ∫ y in OMA.S_mo_232456.openHalfBall x ν r, |v y - a|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto
      (fun r : ℝ =>
        (volume (OMA.S_mo_232456.openHalfBall x ν r)).toReal⁻¹ *
          ∫ y in OMA.S_mo_232456.openHalfBall x ν r, |(f y + τ * v y) - (f x + τ * a)|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨rΩ, hrΩ, hballΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨rf, hrf, hclose⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (half_pos hε)
  have hev_a := ha.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / (2 * τ) by positivity))
  filter_upwards [hev_a, Ioo_mem_nhdsGT (lt_min hrΩ hrf)] with r hra hrI
  have hr_pos : 0 < r := hrI.1
  have hr_ltΩ : r < rΩ := hrI.2.trans_le (min_le_left _ _)
  have hr_ltf : r < rf := hrI.2.trans_le (min_le_right _ _)
  let H := OMA.S_mo_232456.openHalfBall x ν r
  obtain ⟨hH_pos, hH_fin⟩ := volume_openHalfBall_pos_and_lt_top x ν hν hr_pos
  have hH_toReal : 0 < (volume H).toReal := ENNReal.toReal_pos hH_pos.ne' hH_fin.ne
  have hH_sub : H ⊆ Ω := fun y hy => hballΩ (Metric.ball_subset_ball hr_ltΩ.le hy.1)
  have hf_int : IntegrableOn (fun y => |f y - f x|) H volume :=
    Integrable.mono' (integrableOn_const (C := ε / 2) hH_fin.ne)
      (hf.sub continuous_const).abs.aestronglyMeasurable.restrict
      ((ae_restrict_iff' (isOpen_openHalfBall x ν r).measurableSet).2
        (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs, abs_abs]
          exact (hclose (lt_trans hy.1 hr_ltf)).le))
  have hv_int : IntegrableOn (fun y => |v y - a|) H volume :=
    ((hv.mono_set hH_sub).sub (integrableOn_const hH_fin.ne)).norm
  have hcomb_int : IntegrableOn (fun y => |(f y + τ * v y) - (f x + τ * a)|) H volume :=
    Integrable.mono' (hf_int.add (hv_int.const_mul τ))
      ((hf.aestronglyMeasurable.restrict.add
        ((hv.mono_set hH_sub).aestronglyMeasurable.const_mul τ)).sub
        aestronglyMeasurable_const).norm
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs,
          show (f y + τ * v y) - (f x + τ * a) = (f y - f x) + τ * (v y - a) by ring]
        exact (abs_add_le _ _).trans_eq (by dsimp only [Pi.add_apply]; rw [abs_mul, abs_of_pos hτ]))
  have hint_le : ∫ y in H, |(f y + τ * v y) - (f x + τ * a)| ≤
      (ε / 2) * (volume H).toReal + τ * ∫ y in H, |v y - a| := by
    calc ∫ y in H, |(f y + τ * v y) - (f x + τ * a)|
        ≤ ∫ y in H, (|f y - f x| + τ * |v y - a|) :=
          setIntegral_mono hcomb_int (hf_int.add (hv_int.const_mul τ)) fun y => by
            dsimp only
            rw [show (f y + τ * v y) - (f x + τ * a) = (f y - f x) + τ * (v y - a) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hτ])
      _ = (∫ y in H, |f y - f x|) + τ * ∫ y in H, |v y - a| := by
          rw [integral_add hf_int (hv_int.const_mul τ), integral_const_mul]
      _ ≤ (ε / 2) * (volume H).toReal + τ * ∫ y in H, |v y - a| := by
          gcongr
          calc ∫ y in H, |f y - f x|
              ≤ ∫ _ in H, (ε / 2) :=
                setIntegral_mono_on hf_int (integrableOn_const hH_fin.ne)
                  (isOpen_openHalfBall x ν r).measurableSet fun y hy =>
                  (hclose (lt_trans hy.1 hr_ltf)).le
            _ = (ε / 2) * (volume H).toReal := by
                simp [Measure.real, mul_comm]
  have hnn : 0 ≤ (volume H).toReal⁻¹ * ∫ y in H, |(f y + τ * v y) - (f x + τ * a)| :=
    mul_nonneg (inv_nonneg.2 hH_toReal.le)
      (setIntegral_nonneg (isOpen_openHalfBall x ν r).measurableSet fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h1 : (volume H).toReal⁻¹ * ∫ y in H, |(f y + τ * v y) - (f x + τ * a)| ≤
      ε / 2 + τ * ((volume H).toReal⁻¹ * ∫ y in H, |v y - a|) := by
    calc (volume H).toReal⁻¹ * ∫ y in H, |(f y + τ * v y) - (f x + τ * a)|
        ≤ (volume H).toReal⁻¹ * ((ε / 2) * (volume H).toReal + τ * ∫ y in H, |v y - a|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hH_toReal.le)
      _ = ε / 2 + τ * ((volume H).toReal⁻¹ * ∫ y in H, |v y - a|) := by
          field_simp
  have ha_lt : (volume H).toReal⁻¹ * ∫ y in H, |v y - a| < ε / (2 * τ) := by
    rw [Real.dist_eq, sub_zero] at hra
    exact (le_abs_self _).trans_lt hra
  have h2 : τ * ((volume H).toReal⁻¹ * ∫ y in H, |v y - a|) < ε / 2 := by
    calc τ * ((volume H).toReal⁻¹ * ∫ y in H, |v y - a|)
        < τ * (ε / (2 * τ)) := mul_lt_mul_of_pos_left ha_lt hτ
      _ = ε / 2 := by field_simp
  linarith

lemma isApproxJumpPoint_add_smul {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {x : Euc N} (hx : x ∈ Ω) {f v : Euc N → ℝ} (hf : Continuous f)
    (hv : IntegrableOn v Ω volume) {τ : ℝ} (hτ : 0 < τ)
    (hj : OMA.S_mo_232456.IsApproxJumpPoint v x) :
    OMA.S_mo_232456.IsApproxJumpPoint (fun y => f y + τ * v y) x := by
  rcases hj with ⟨a, b, ν, hab, hν, ha, hb⟩
  refine ⟨f x + τ * a, f x + τ * b, ν, fun heq => hab (mul_left_cancel₀ hτ.ne' (by linarith)),
    hν, tendsto_halfBall_add_smul hΩ hx hf hv hτ hν ha,
    tendsto_halfBall_add_smul hΩ hx hf hv hτ (by rw [norm_neg, hν]) hb⟩

lemma jumpSet_add_smul {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {f v : Euc N → ℝ} (hf : Continuous f) (hv : IntegrableOn v Ω volume)
    {τ : ℝ} (hτ : 0 < τ) :
    OMA.S_mo_232456.jumpSet Ω (fun y => f y + τ * v y) = OMA.S_mo_232456.jumpSet Ω v := by
  ext x
  refine ⟨fun ⟨hx, hj⟩ => ⟨hx, ?_⟩,
    fun ⟨hx, hj⟩ => ⟨hx, isApproxJumpPoint_add_smul hΩ hx hf hv hτ hj⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hB : IsOpen (Metric.ball x (r / 2)) := Metric.isOpen_ball
  have hxB : x ∈ Metric.ball x (r / 2) := Metric.mem_ball_self (half_pos hr)
  have hfB : IntegrableOn f (Metric.ball x (r / 2)) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x (r / 2))).mono_set
      Metric.ball_subset_closedBall
  have hvB : IntegrableOn v (Metric.ball x (r / 2)) volume :=
    hv.mono_set ((Metric.ball_subset_ball (half_le_self hr.le)).trans hball)
  have hback := isApproxJumpPoint_add_smul hB hxB (hf.const_mul (-τ⁻¹))
    (hfB.add (hvB.const_mul τ)) (inv_pos.2 hτ) hj
  have hback' : OMA.S_mo_232456.IsApproxJumpPoint
      (fun y => -τ⁻¹ * f y + τ⁻¹ * (f y + τ * v y)) x := hback
  have heq : (fun y => -τ⁻¹ * f y + τ⁻¹ * (f y + τ * v y)) = v := by
    ext y; field_simp; ring
  rwa [heq] at hback'

/-! ### Section 7: Assembly of the modified sequence -/

theorem solve_main :
    ∀ (N : ℕ), 0 < N →
    ∀ (Ω : Set (Euc N)),
      IsOpen Ω → Bornology.IsBounded Ω → OMA.S_mo_232456.HasSmoothBoundary Ω →
    ∀ (u : Euc N → ℝ) (g : Euc N → Euc N)
      (σPos σNeg : Fin N → Measure (Euc N)),
      OMA.S_mo_232456.IsBVWithDecomposition Ω u g σPos σNeg →
      Measure.hausdorffMeasure ((N - 1 : ℕ) : ℝ) (OMA.S_mo_232456.jumpSet Ω u) < ⊤ →
    ∀ (uSeq : ℕ → Euc N → ℝ) (gSeq : ℕ → Euc N → Euc N)
      (σPosSeq σNegSeq : ℕ → Fin N → Measure (Euc N)),
      (∀ k : ℕ,
        OMA.S_mo_232456.IsBVWithDecomposition Ω (uSeq k) (gSeq k) (σPosSeq k) (σNegSeq k)) →
      OMA.S_mo_232456.TendstoWeaklyBV Ω uSeq gSeq σPosSeq σNegSeq u g σPos σNeg →
      Tendsto
        (fun k : ℕ => Metric.hausdorffEDist (OMA.S_mo_232456.jumpSet Ω (uSeq k))
          (OMA.S_mo_232456.jumpSet Ω u))
        atTop (nhds 0) →
    ∃ (uMod : ℕ → Euc N → ℝ) (gMod : ℕ → Euc N → Euc N)
      (σPosMod σNegMod : ℕ → Fin N → Measure (Euc N)),
      (∀ k : ℕ,
        OMA.S_mo_232456.IsBVWithDecomposition Ω (uMod k) (gMod k) (σPosMod k) (σNegMod k)) ∧
      (∀ k : ℕ, OMA.S_mo_232456.jumpSet Ω (uMod k) = OMA.S_mo_232456.jumpSet Ω (uSeq k)) ∧
      Tendsto (fun k : ℕ => ∫ x in Ω, |uMod k x - u x|) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ => ∫ x in Ω, ‖gMod k x‖) atTop (nhds (∫ x in Ω, ‖g x‖)) := by
  intro N hN Ω hΩ _ _ u g σPos σNeg huBV _ uSeq gSeq σPosSeq σNegSeq hSeqBV _ _
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨uSeq, gSeq, σPosSeq, σNegSeq, hSeqBV, fun _ => rfl,
      by simp, by simp⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let A : ℝ := ∫ x in Ω, ‖g x‖
  have hA : 0 ≤ A := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
  have hstep : ∀ k : ℕ,
      ∃ (uk : Euc (n + 1) → ℝ) (gk : Euc (n + 1) → Euc (n + 1))
        (pK qK : Fin (n + 1) → Measure (Euc (n + 1))),
        OMA.S_mo_232456.IsBVWithDecomposition Ω uk gk pK qK ∧
        OMA.S_mo_232456.jumpSet Ω uk = OMA.S_mo_232456.jumpSet Ω (uSeq k) ∧
        (∫ x in Ω, |uk x - u x| ≤ 3 / ((k : ℝ) + 1)) ∧
        |(∫ x in Ω, ‖gk x‖) - A| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    let η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    obtain ⟨w, pW, qW, hwc, hwbv, hw_err⟩ := dense_pureCantor_L1 hΩ huBV.1 η hη
    obtain ⟨z, gz, hzc, hzbv, hz_err, hz_grad⟩ :=
      exists_smooth_grad_matcher hΩ hne A hA η hη
    let Lu : ℝ := ∫ x in Ω, |uSeq k x|
    let Lg : ℝ := ∫ x in Ω, ‖gSeq k x‖
    have hLu : 0 ≤ Lu := setIntegral_nonneg hΩ.measurableSet fun _ _ => abs_nonneg _
    have hLg : 0 ≤ Lg := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
    let τ : ℝ := η / (1 + Lu + Lg)
    have hτ : 0 < τ := by positivity
    obtain ⟨pS, qS, hsbv⟩ := (HasRawBV.of_isBV (hSeqBV k)).smul τ
    have hfz_bv : HasRawBV Ω (fun x => w x + z x) gz pW qW := by
      have hs0 := hwbv.add hzbv
      simpa only [zero_add, add_zero] using hs0
    have htot_raw : HasRawBV Ω (fun x => (w x + z x) + τ * uSeq k x)
        (fun x => gz x + τ • gSeq k x) (fun i => pW i + pS i) (fun i => qW i + qS i) :=
      hfz_bv.add hsbv
    obtain ⟨pK, qK, htot_bv⟩ := htot_raw.toIsBV
    have hjump : OMA.S_mo_232456.jumpSet Ω (fun x => (w x + z x) + τ * uSeq k x) =
        OMA.S_mo_232456.jumpSet Ω (uSeq k) :=
      jumpSet_add_smul hΩ (hwc.add hzc) (hSeqBV k).1 hτ
    have hl1 : ∫ x in Ω, |((w x + z x) + τ * uSeq k x) - u x| ≤ 3 * η := by
      have hi1 : IntegrableOn (fun x => |w x - u x|) Ω volume := (hwbv.1.sub huBV.1).norm
      have hi2 : IntegrableOn (fun x => |z x|) Ω volume := hzbv.1.norm
      have hi3 : IntegrableOn (fun x => τ * |uSeq k x|) Ω volume :=
        ((hSeqBV k).1.norm).const_mul τ
      have htri : ∫ x in Ω, |((w x + z x) + τ * uSeq k x) - u x| ≤
          (∫ x in Ω, |w x - u x|) + (∫ x in Ω, |z x|) + τ * Lu := by
        calc ∫ x in Ω, |((w x + z x) + τ * uSeq k x) - u x|
            ≤ ∫ x in Ω, ((|w x - u x| + |z x|) + τ * |uSeq k x|) :=
              setIntegral_mono
                (show IntegrableOn (fun x => |((w x + z x) + τ * uSeq k x) - u x|) Ω volume from
                  (htot_bv.1.sub huBV.1).norm)
                ((hi1.add hi2).add hi3) fun x => by
                rw [show ((w x + z x) + τ * uSeq k x) - u x =
                  ((w x - u x) + z x) + τ * uSeq k x by ring]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_of_pos hτ]
                linarith [abs_add_le (w x - u x) (z x)]
          _ = (∫ x in Ω, |w x - u x|) + (∫ x in Ω, |z x|) + τ * Lu := by
              have hi12 : IntegrableOn (fun x => |w x - u x| + |z x|) Ω volume := hi1.add hi2
              rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
      have hτLu : τ * Lu ≤ η := by
        simp only [τ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hgrad : |(∫ x in Ω, ‖gz x + τ • gSeq k x‖) - A| ≤ η := by
      rw [← hz_grad, abs_le]
      have hgz_int : IntegrableOn (fun x => ‖gz x‖) Ω volume := hzbv.2.1.norm
      have hgs_int : IntegrableOn (fun x => τ * ‖gSeq k x‖) Ω volume :=
        ((hSeqBV k).2.1.norm).const_mul τ
      have hsum_int : IntegrableOn (fun x => ‖gz x + τ • gSeq k x‖) Ω volume := htot_bv.2.1.norm
      have hτLg : τ * Lg ≤ η := by
        simp only [τ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have hup : (∫ x in Ω, ‖gz x + τ • gSeq k x‖) ≤ (∫ x in Ω, ‖gz x‖) + τ * Lg := by
        calc ∫ x in Ω, ‖gz x + τ • gSeq k x‖
            ≤ ∫ x in Ω, (‖gz x‖ + τ * ‖gSeq k x‖) :=
              setIntegral_mono hsum_int (hgz_int.add hgs_int) fun x =>
                (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ])
          _ = (∫ x in Ω, ‖gz x‖) + τ * Lg := by
              rw [integral_add hgz_int hgs_int, integral_const_mul]
      have hlo : (∫ x in Ω, ‖gz x‖) ≤ (∫ x in Ω, ‖gz x + τ • gSeq k x‖) + τ * Lg := by
        calc ∫ x in Ω, ‖gz x‖
            ≤ ∫ x in Ω, (‖gz x + τ • gSeq k x‖ + τ * ‖gSeq k x‖) :=
              setIntegral_mono hgz_int (hsum_int.add hgs_int) fun x => by
                have h1 := norm_sub_le (gz x + τ • gSeq k x) (τ • gSeq k x)
                rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hτ] at h1
                exact h1
          _ = (∫ x in Ω, ‖gz x + τ • gSeq k x‖) + τ * Lg := by
              rw [integral_add hsum_int hgs_int, integral_const_mul]
      constructor <;> linarith
    exact ⟨_, _, pK, qK, htot_bv, hjump, by simpa [η, div_eq_mul_inv, mul_comm] using hl1, hgrad⟩
  choose uMod gMod σPosMod σNegMod hspec using hstep
  have hinv_tend : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨uMod, gMod, σPosMod, σNegMod,
    fun k => (hspec k).1,
    fun k => (hspec k).2.1, ?_, ?_⟩
  · refine squeeze_zero (fun k => setIntegral_nonneg hΩ.measurableSet fun _ _ => abs_nonneg _)
      (fun k => (hspec k).2.2.1) ?_
    simpa [div_eq_mul_inv] using hinv_tend.const_mul 3
  · rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using (hspec k).2.2.2) hinv_tend

end MO232456

theorem OMA.solution : type_of% @OMA.S_mo_232456.main :=
  MO232456.solve_main
