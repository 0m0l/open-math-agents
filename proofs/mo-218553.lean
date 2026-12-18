import OMAStatements.S_mo_218553
import Mathlib

open scoped ENNReal

namespace MO218553

/-- Second half of the open mapping argument: approximate preimages give exact preimages. -/
theorem surj_of_approx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ y, ∃ x, dist (f x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective f := by
  choose g hg using hC
  let h : F → F := fun y => y - f (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  intro y
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, Function.iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [Function.iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u : ℕ → E := fun n => g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      C * ‖h^[n] y‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (C * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  have fsumeq : ∀ n : ℕ, f (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [f.map_zero]
    | succ n IH =>
      rw [Finset.sum_range_succ, f.map_add, IH, Function.iterate_succ_apply', sub_add]
  have key : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, u i) Filter.atTop (nhds (tsum u)) :=
    su.hasSum.tendsto_sum_nat
  have L₁ : Filter.Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) Filter.atTop
      (nhds (f (tsum u))) :=
    (f.continuous.tendsto _).comp key
  simp only [fsumeq] at L₁
  have L₂ : Filter.Tendsto (fun n => y - h^[n] y) Filter.atTop (nhds (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : f (tsum u) = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨_, feq⟩

theorem sep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) := by
  have hs : TopologicalSpace.IsSeparable
      (Set.range fun n : ℕ => (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)) :=
    (Set.countable_range _).isSeparable
  have hsp := (hs.span (R := ℝ)).closure
  have hd : closure ((Submodule.span ℝ (Set.range fun n : ℕ =>
      (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)) : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2)) :
      Set (lp (fun _ : ℕ => ℝ) 2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => ?_
    have hf := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
    refine mem_closure_of_tendsto hf (Filter.Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : lp.single 2 i (f i) = (f i) • (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) := by
      rw [← lp.single_smul]; simp
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hd] at hsp
  exact TopologicalSpace.isSeparable_univ_iff.mp hsp

theorem exists_surj (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    ∃ q : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] Y, Function.Surjective q := by
  classical
  let u : ℕ → Y := TopologicalSpace.denseSeq Y
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq Y
  let v : ℕ → Y := fun n => if ‖u n‖ ≤ 2 then u n else 0
  have hv : ∀ n, ‖v n‖ ≤ 2 := by
    intro n
    simp only [v]
    split_ifs with h
    · exact h
    · simp
  let q : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] Y :=
    (lp.tsumCLM ℝ ℕ Y).comp
      (lp.mapCLM (E := fun _ : ℕ => ℝ) (F := fun _ : ℕ => Y) 1
        (fun n => ContinuousLinearMap.toSpanSingleton ℝ (v n)) (by norm_num : (0:ℝ) ≤ 2)
        (fun n => by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hv n))
  have hq : ∀ (n : ℕ) (c : ℝ), q (lp.single 1 n c) = c • v n := by
    intro n c
    have h1 : q (lp.single 1 n c)
        = ∑' i, (lp.single 1 n c : lp (fun _ : ℕ => ℝ) 1) i • v i := rfl
    rw [h1, tsum_eq_single n]
    · simp
    · intro m hm
      simp [hm]
  refine ⟨q, surj_of_approx q 1 zero_le_one fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp, by simp⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨n, hn⟩ := hu.exists_dist_lt (‖y‖⁻¹ • y) (by norm_num : (0:ℝ) < 1/2)
  rw [dist_comm, dist_eq_norm] at hn
  have hz : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
  have hun : ‖u n‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (u n) (‖y‖⁻¹ • y)
    linarith
  have hvn : v n = u n := if_pos hun
  refine ⟨lp.single 1 n ‖y‖, ?_, ?_⟩
  · rw [hq, hvn, dist_eq_norm]
    have h2 : ‖y‖ • u n - y = ‖y‖ • (u n - ‖y‖⁻¹ • y) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
    rw [h2, norm_smul, norm_norm]
    nlinarith
  · rw [lp.norm_single (by norm_num)]
    simp

theorem not_compact : ¬ IsCompact (closure
    ((ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) '' Metric.closedBall 0 1)) := by
  intro hc
  let e : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun n => lp.single 2 n (1 : ℝ)
  have he : ∀ n, e n ∈ closure
      ((ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) '' Metric.closedBall 0 1) := by
    intro n
    refine subset_closure ⟨e n, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]
    simp
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq he
  have hcs := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcs
  obtain ⟨N, hN⟩ := hcs 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h2 : (1 : ℝ) ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    rw [dist_eq_norm]
    have h3 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (e (φ N) - e (φ (N + 1))) (φ N)
    simpa [e, hne] using h3
  simp only [Function.comp] at h1
  linarith

end MO218553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218553.main) := by
  intro h
  have := MO218553.sep
  obtain ⟨q, hq⟩ := MO218553.exists_surj (lp (fun _ : ℕ => ℝ) 2)
  exact MO218553.not_compact
    (h ℝ 1 2 (by norm_num) (by simp) (lp (fun _ : ℕ => ℝ) 2) q hq (ContinuousLinearMap.id ℝ _))
