import OMAStatements.S_mo_81933
import Mathlib

open OMA.S_mo_81933 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  classical
  intro hmain
  obtain ⟨U, hfin, -, -, hdense, -⟩ := hmain 1 one_pos
  have hsepU : ∀ n, TopologicalSpace.IsSeparable ((U n : Set BoundedFuncs)) := by
    intro n
    haveI := hfin n
    have h := TopologicalSpace.isSeparable_range (f := fun x : U n => (x : BoundedFuncs))
      continuous_subtype_val
    convert h using 1
    ext x
    simp
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set BoundedFuncs) := by
    have h1 := (TopologicalSpace.IsSeparable.iUnion hsepU).closure
    rwa [hdense.closure_eq] at h1
  haveI : TopologicalSpace.SeparableSpace BoundedFuncs :=
    TopologicalSpace.isSeparable_univ_iff.mp hsep
  let f : Interval → BoundedFuncs := fun i => lp.single ⊤ i (1 : ℝ)
  have hdist : ∀ i j : Interval, i ≠ j → 1 ≤ dist (f i) (f j) := by
    intro i j hij
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (f i - f j) i
    rw [lp.coeFn_sub, Pi.sub_apply] at h
    simp only [f] at h
    rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hij] at h
    simpa using h
  have hdisj : (Set.univ : Set Interval).PairwiseDisjoint
      (fun i => Metric.ball (f i) (1 / 2 : ℝ)) := by
    intro i _ j _ hij
    exact Metric.ball_disjoint_ball (by norm_num; exact hdist i j hij)
  have hcount := hdisj.countable_of_isOpen (fun i _ => Metric.isOpen_ball)
    (fun i _ => ⟨f i, Metric.mem_ball_self (by norm_num)⟩)
  rw [Set.countable_univ_iff] at hcount
  have h1 : Cardinal.mk (Set.Icc (-1 : ℝ) 1) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcount
  rw [Cardinal.mk_Icc_real (by norm_num)] at h1
  exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)
