import OMAStatements.S_mo_466226
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

open OMA.S_mo_466226
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_466226.main := fun n hn s hs => by
  have iwpos (k : ℕ) : 0 < inverseWeight s k := Real.rpow_pos_of_pos (by positivity) _
  have cds (c : Fin n) (j k : ℕ) : chaosDegree (c, Finsupp.single j k) = k := by simp [chaosDegree, Finsupp.sum_single_index]
  have smcb (i : HermiteIndex n) : lp.single 2 i (1 : ℝ) ∈ Metric.closedBall (0 : WienerL2 n) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]; simp
  have embs (i : HermiteIndex n) : sobolevEmbedding s hs (lp.single 2 i (1 : ℝ)) = lp.single 2 i (inverseWeight s (chaosDegree i)) := by
    refine lp.ext (funext fun j => ?_)
    change inverseWeight s (chaosDegree j) * (lp.single 2 i 1 : WienerL2 n) j = (lp.single 2 i (inverseWeight s (chaosDegree i)) : WienerL2 n) j
    by_cases h : j = i
    · subst j; rw [lp.single_apply_self, lp.single_apply_self, mul_one]
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]
  refine ⟨fun hcompact => ?_, fun N _ => ?_⟩
  · let c : Fin n := ⟨0, hn⟩
    let i (j : ℕ) : HermiteIndex n := (c, Finsupp.single j 1)
    let x (j : ℕ) : WienerL2 n := lp.single 2 (i j) (inverseWeight s 1)
    have hi : Function.Injective i := fun j k heq => by_contra fun hne => by
      have hval := congrArg (fun a : HermiteIndex n => a.2 j) heq
      change Finsupp.single j 1 j = Finsupp.single k 1 j at hval
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
    have hx j : x j ∈ sobolevEmbedding s hs '' Metric.closedBall (0 : WienerL2 n) 1 :=
      ⟨lp.single 2 (i j) (1 : ℝ), smcb (i j), by rw [embs, cds]⟩
    have hdist {j k} (hne : j ≠ k) : inverseWeight s 1 ≤ dist (x j) (x k) := by
      rw [dist_eq_norm]
      simpa only [x, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ (hi.ne hne), sub_zero,
        Real.norm_of_nonneg (iwpos 1).le] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x j - x k) (i j)
    obtain ⟨_, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq fun j => subset_closure (hx j)
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (inverseWeight s 1) (iwpos 1)
    exact (not_lt_of_ge (hdist (hφ (Nat.lt_succ_self k)).ne')) (hk (k + 1) (Nat.le_succ k))
  · let i : HermiteIndex n := (⟨0, hn⟩, Finsupp.single 0 N)
    have hi : chaosDegree i = N := cds _ 0 N
    have ps : chaosProjection N (lp.single 2 i (inverseWeight s (chaosDegree i))) = 0 := lp.ext <| funext fun j => by
      change (if chaosDegree j < N then (lp.single 2 i (inverseWeight s (chaosDegree i)) : WienerL2 n) j else 0) = 0
      by_cases h : j = i
      · subst j; rw [if_neg (not_lt_of_ge hi.ge)]
      · rw [lp.single_apply_ne _ _ _ h, ite_self]
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨sobolevEmbedding s hs (lp.single 2 i 1), ⟨_, smcb i, rfl⟩, ?_⟩
      change ‖chaosProjection N (sobolevEmbedding s hs (lp.single 2 i (1 : ℝ))) - sobolevEmbedding s hs (lp.single 2 i (1 : ℝ))‖ = inverseWeight s N
      rw [embs, ps, zero_sub, norm_neg, lp.norm_single (by norm_num), hi, Real.norm_of_nonneg (iwpos N).le]
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have err : ‖chaosProjection N (sobolevEmbedding s hs g) - sobolevEmbedding s hs g‖ ≤ inverseWeight s N * ‖g‖ := by
        calc _ ≤ ‖inverseWeight s N • g‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i => by
              change ‖(if chaosDegree i < N then inverseWeight s (chaosDegree i) * g i else 0) - inverseWeight s (chaosDegree i) * g i‖ ≤ ‖inverseWeight s N * g i‖
              by_cases hi : chaosDegree i < N
              · rw [if_pos hi, sub_self, norm_zero]; exact norm_nonneg _
              · rw [if_neg hi, zero_sub, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (iwpos _).le, Real.norm_of_nonneg (iwpos N).le]
                exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add (Nat.cast_le.mpr (Nat.le_of_not_gt hi)) le_rfl) (by linarith)) (norm_nonneg _)
          _ = inverseWeight s N * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg (iwpos N).le]
      exact err.trans (mul_le_of_le_one_right (iwpos N).le (by simpa [Metric.mem_closedBall] using hg))
