import OMAStatements.S_mo_115772
import Mathlib

-- Problem: mo-115772
-- Upstream: https://mathoverflow.net/questions/115772
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped NNReal ENNReal


namespace OMA.Aux_mo_115772
open TopologicalSpace Filter OMA.S_mo_115772

noncomputable def q := denseSeq ℝ≥0

lemma earlier {x : ℝ≥0 → ℝ} (hc : Continuous x) (hz : x 0 = 0)
    {b : ℝ} (hb : 0 < b) {t : ℝ≥0} (ht : b < x t) :
    ∃ i j, q i < q j ∧ q j < t ∧ b < x (q i) := by
  obtain ⟨y, hy, hyt⟩ := exists_between ht
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show 0 ≤ t from bot_le)
    hc.continuousOn (show y ∈ Set.Icc (x 0) (x t) from
      ⟨by rw [hz]; exact (hb.trans hy).le, hyt.le⟩)
  have hst := hs.2.lt_of_ne (by rintro rfl; exact hyt.ne he.symm)
  obtain ⟨i, hi, hi'⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open
    (isOpen_Iio.inter (isOpen_lt continuous_const hc))
    (show (Set.Iio t ∩ {z | b < x z}).Nonempty from ⟨s, hst, hy.trans_eq he.symm⟩)
  obtain ⟨j, hj, hj'⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr (show q i < t from hi))
  exact ⟨i, j, hj, hj', hi'⟩

open Classical in
noncomputable def stop (d : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if ∀ n, d n < d (n+1) then ⨆ n, d n else ⊤

lemma stop_le (d : ℕ → ℝ≥0∞) (t : ℝ≥0) :
    stop d ≤ t ↔ ∀ n, min (d n) (t : ℝ≥0∞) < min (d (n+1)) (t : ℝ≥0∞) := by
  unfold stop
  constructor
  · intro h
    split at h
    next hd =>
      have l := iSup_le_iff.mp h
      intro n
      rw [min_eq_left (l n), min_eq_left (l (n+1))]
      exact hd n
    next => exact absurd h (not_le.mpr ENNReal.coe_lt_top)
  · intro h
    have l (n : ℕ) : d n < t := by
      by_contra! hn
      exact (h n).not_ge ((min_le_right _ _).trans (le_min hn le_rfl))
    have hd (n : ℕ) := h n
    simp only [min_eq_left (l _).le] at hd
    rw [if_pos hd]
    exact iSup_le fun n => (l n).le

lemma hit_le (x : ℝ≥0 → ℝ) (hc : Continuous x) (a : ℝ) (t : ℝ≥0) :
    firstHit x a ≤ t ↔ ∃ s ≤ t, a ≤ x s := by
  unfold firstHit
  split
  next h =>
    rw [ENNReal.coe_le_coe]
    exact ⟨fun l => ⟨_, l, (isClosed_le continuous_const hc).csInf_mem h
      ⟨0, fun _ _ => bot_le⟩⟩, fun ⟨s, l, hs⟩ =>
        (csInf_le (s := {z | a ≤ x z}) ⟨0, fun _ _ => bot_le⟩ hs).trans l⟩
  next h =>
    exact iff_of_false (not_le.mpr ENNReal.coe_lt_top)
      (fun ⟨s, _, hs⟩ => h ⟨s, hs⟩)

end OMA.Aux_mo_115772

open OMA.Aux_mo_115772 OMA.S_mo_115772 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_115772.main := by
  classical
  intro Ω m P _ F A hA hpaths a ha
  obtain ⟨b, mono, hb, lim⟩ := exists_seq_strictMono_tendsto' ha
  choose E hm he using fun (n i j : ℕ) (h : q i < q j) =>
    hA _ _ h (Set.Ioi (b n)) measurableSet_Ioi
  let D (n : ℕ) (w : Ω) : ℝ≥0∞ :=
    ⨅ i, ⨅ j, ⨅ (h : q i < q j), ⨅ (_ : w ∈ E n i j h), (q j : ℝ≥0∞)
  have cut (n : ℕ) (w : Ω) (r : ℝ≥0∞) :
      D n w < r ↔ ∃ i j, ∃ (h : q i < q j), w ∈ E n i j h ∧ (q j : ℝ≥0∞) < r := by
    simp only [D, iInf_lt_iff, exists_prop]
  refine ⟨fun w => stop (fun n => D n w), ?_, ?_⟩
  · intro t
    have meas (n : ℕ) : Measurable[F t] (fun w => min (D n w) (t : ℝ≥0∞)) := by
      apply measurable_of_Iio
      intro r
      change MeasurableSet[F t] {w | min (D n w) (t : ℝ≥0∞) < r}
      by_cases hr : (t : ℝ≥0∞) < r
      · simp [hr]
      simp only [min_lt_iff, hr, or_false, cut, Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      apply MeasurableSet.iUnion
      intro j
      apply MeasurableSet.iUnion
      intro h
      by_cases hj : (q j : ℝ≥0∞) < r
      · simp only [hj, and_true, Set.ofPred_mem_eq]
        exact F.mono (ENNReal.coe_le_coe.mp (hj.le.trans (le_of_not_gt hr))) _ (hm n i j h)
      · simp [hj]
    change MeasurableSet[F t] {w | stop (fun n => D n w) ≤ (t : ℝ≥0∞)}
    simp only [stop_le, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt (meas n) (meas (n+1))
  have good : ∀ᵐ w ∂P, ∀ n i j, ∀ (h : q i < q j), w ∈ E n i j h ↔ b n < A (q i) w := by
    simp only [ae_all_iff]
    intro n i j h
    filter_upwards [he n i j h] with w hw
    exact Iff.of_eq hw
  filter_upwards [good, hpaths] with w hw hp
  let x := fun t => A t w
  have hc : Continuous x := hp.2
  have low (n : ℕ) (s : ℝ≥0) (hs : b n < x s) : D n w < s := by
    obtain ⟨i,j,h,lt,hx⟩ := earlier hc hp.1 (hb n).1 hs
    exact (cut _ _ _).mpr ⟨i,j,h,(hw _ _ _ h).mpr hx, ENNReal.coe_lt_coe.mpr lt⟩
  have iff_t (t : ℝ≥0) : stop (fun n => D n w) ≤ t ↔ firstHit x a ≤ t := by
    rw [stop_le, hit_le x hc]
    constructor
    · intro h
      obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ t from bot_le)) hc.continuousOn
      refine ⟨s, hs.2, le_of_tendsto lim (Eventually.of_forall fun n => ?_)⟩
      have l := (h n).trans_le (min_le_right _ _)
      have ld : D n w < t := (min_lt_iff.mp l).resolve_right (lt_irrefl _)
      obtain ⟨i,j,ij,hE,hj⟩ := (cut _ _ _).mp ld
      exact ((hw _ _ _ ij).mp hE).le.trans
        (hmax (show q i ∈ Set.Icc 0 t from ⟨bot_le, (ij.trans (ENNReal.coe_lt_coe.mp hj)).le⟩))
    · rintro ⟨s, st, hs⟩ n
      have l (k : ℕ) := (low k s ((hb k).2.trans_le hs)).trans_le (ENNReal.coe_le_coe.mpr st)
      rw [min_eq_left (l n).le, min_eq_left (l (n+1)).le]
      let U := {z | b (n+1) ≤ x z}
      have ne : U.Nonempty := ⟨s, (hb _).2.le.trans hs⟩
      have bd : BddBelow U := ⟨0, fun _ _ => bot_le⟩
      have hu : b (n+1) ≤ x (sInf U) := (isClosed_le continuous_const hc).csInf_mem ne bd
      apply (low n _ ((mono (Nat.lt_succ_self n)).trans_le hu)).trans_le
      by_contra! h
      obtain ⟨i,j,ij,hE,hj⟩ := (cut _ _ _).mp h
      exact (ij.trans (ENNReal.coe_lt_coe.mp hj)).not_ge
        (csInf_le bd ((hw _ _ _ ij).mp hE).le)
  change stop (fun n => D n w) = firstHit x a
  apply le_antisymm
  · by_contra! h
    obtain ⟨t, l, r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    exact r.not_ge ((iff_t t).mpr l.le)
  · by_contra! h
    obtain ⟨t, l, r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    exact r.not_ge ((iff_t t).mp l.le)
