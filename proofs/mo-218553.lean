import OMAStatements.S_mo_218553

open OMA.S_mo_218553
open Filter TopologicalSpace
open scoped ENNReal Topology BigOperators

set_option maxHeartbeats 2000000 in
lemma OMA.mo218553_secondCountable : SecondCountableTopology (Seq ℝ 2) := by
  classical
  let f (s : Finset ℕ) (x : ℕ → ℝ) : Seq ℝ 2 :=
    ∑ i ∈ s, lp.single 2 i (x i)
  let A : Set (Seq ℝ 2) := ⋃ s : Finset ℕ, Set.range (f s)
  have hA : IsSeparable A := by
    change IsSeparable (⋃ s : Finset ℕ, Set.range (f s))
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    change Continuous (fun x : ℕ → ℝ =>
      ∑ i ∈ s, (lp.single 2 i (x i) : Seq ℝ 2))
    have hterm (i : ℕ) : Continuous (fun x : ℕ → ℝ =>
        (lp.single 2 i (x i) : Seq ℝ 2)) :=
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i).continuous.comp
        (continuous_apply i)
    first
    | exact continuous_finsetSum s (fun i _ => hterm i)
    | exact continuous_finset_sum s (fun i _ => hterm i)
  have hd : Dense A := by
    intro x
    have hs : HasSum (fun i : ℕ => lp.single 2 i (x i)) x :=
      lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) x
    have ht : Tendsto (fun n : ℕ => f (Finset.range n) (fun i => x i))
        atTop (𝓝 x) :=
      hs.tendsto_sum_nat
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    change f (Finset.range n) (fun i => x i) ∈ ⋃ s : Finset ℕ, Set.range (f s)
    exact Set.mem_iUnion.mpr ⟨Finset.range n, ⟨fun i => x i, rfl⟩⟩
  letI : SeparableSpace (Seq ℝ 2) := hd.isSeparable_iff.mp hA
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense (Seq ℝ 2)
  refine Metric.secondCountable_of_almost_dense_set
    (fun ε hε => ⟨s, hsc, fun x => ?_⟩)
  obtain ⟨y, hy, hxy⟩ := hsd.exists_dist_lt x hε
  exact ⟨y, hy, hxy.le⟩

set_option maxHeartbeats 2000000 in
lemma OMA.mo218553_surjective_of_approx
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : E →L[ℝ] F)
    (h : ∀ y : F, ∃ x : E, ‖x‖ ≤ ‖y‖ ∧ ‖y - q x‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    Function.Surjective q := by
  classical
  choose g hg using h
  intro y
  let r : ℕ → F := Nat.rec y (fun _ z => z - q (g z))
  have hr (n : ℕ) : r (n + 1) = r n - q (g (r n)) := rfl
  have hbound (n : ℕ) : ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      calc
        ‖r (n + 1)‖ = ‖r n - q (g (r n))‖ := by rw [hr]
        _ ≤ (1 / 2 : ℝ) * ‖r n‖ := (hg (r n)).2
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by
          rw [pow_succ]
          ring
  let u (n : ℕ) : E := g (r n)
  have hu : Summable u :=
    (summable_geometric_two.mul_right ‖y‖).of_norm_bounded
      (fun n => ((hg (r n)).1).trans (hbound n))
  have hpartial (n : ℕ) : q (∑ i ∈ Finset.range n, u i) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hr]
      dsimp only [u]
      abel
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [← zero_mul ‖y‖]
    exact hp.mul tendsto_const_nhds
  have ht : Tendsto (fun n : ℕ => q (∑ i ∈ Finset.range n, u i)) atTop
      (𝓝 (q (∑' n, u n))) :=
    (q.continuous.tendsto _).comp hu.hasSum.tendsto_sum_nat
  simp only [hpartial] at ht
  have hy : Tendsto (fun n : ℕ => y - r n) atTop (𝓝 y) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y)).sub hr0
  exact ⟨∑' n, u n, tendsto_nhds_unique ht hy⟩

set_option maxHeartbeats 2000000 in
lemma OMA.mo218553_exists_quotient
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] :
    ∃ q : Seq ℝ 1 →L[ℝ] F, Function.Surjective q := by
  classical
  let B : Set F := Metric.closedBall 0 1
  letI : Nonempty B := ⟨⟨0, by
    change dist (0 : F) 0 ≤ 1
    simp⟩⟩
  obtain ⟨v, hv⟩ := exists_dense_seq B
  let w (n : ℕ) : F := (v n : F)
  have hw (n : ℕ) : ‖w n‖ ≤ 1 := by
    have hn : dist (w n) 0 ≤ 1 := (v n).property
    simpa only [dist_zero_right] using hn
  have hnorm (x : Seq ℝ 1) : HasSum (fun n : ℕ => ‖x n‖) ‖x‖ := by
    have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
    simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm hp x
  have hterm (x : Seq ℝ 1) (n : ℕ) : ‖x n • w n‖ ≤ ‖x n‖ := by
    calc
      ‖x n • w n‖ = ‖x n‖ * ‖w n‖ := norm_smul _ _
      _ ≤ ‖x n‖ * 1 := mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _)
      _ = ‖x n‖ := mul_one _
  have hs (x : Seq ℝ 1) : Summable (fun n => x n • w n) :=
    (hnorm x).summable.of_norm_bounded (hterm x)
  let L : Seq ℝ 1 →ₗ[ℝ] F :=
    { toFun := fun x => ∑' n, x n • w n
      map_add' := by
        intro x y
        change (∑' n : ℕ, (x n + y n) • w n) =
          (∑' n : ℕ, x n • w n) + ∑' n : ℕ, y n • w n
        simp only [add_smul]
        exact (hs x).tsum_add (hs y)
      map_smul' := by
        intro c x
        change (∑' n : ℕ, (c * x n) • w n) = c • ∑' n : ℕ, x n • w n
        simp only [mul_smul]
        exact Summable.tsum_const_smul c (hs x) }
  let q : Seq ℝ 1 →L[ℝ] F := L.mkContinuous 1 (by
    intro x
    change ‖∑' n : ℕ, x n • w n‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact tsum_of_norm_bounded (hnorm x) (hterm x))
  have hq (n : ℕ) (a : ℝ) : q (lp.single 1 n a) = a • w n := by
    change (∑' i : ℕ, lp.single (E := fun _ : ℕ => ℝ) 1 n a i • w i) = a • w n
    rw [tsum_eq_single n]
    · rw [lp.single_apply_self]
    · intro i hi
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n a hi, zero_smul]
  refine ⟨q, OMA.mo218553_surjective_of_approx q ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp, by simp⟩
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let z : F := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    exact inv_mul_cancel₀ (ne_of_gt hypos)
  let zB : B := ⟨z, by
    change dist z 0 ≤ 1
    rw [dist_zero_right, hz]⟩
  obtain ⟨n, hn⟩ := hv.exists_dist_lt zB (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiff : ‖z - w n‖ < (1 / 2 : ℝ) := by
    change dist z (w n) < (1 / 2 : ℝ) at hn
    rwa [dist_eq_norm] at hn
  have hscale : ‖y‖ • z = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hypos), one_smul]
  refine ⟨lp.single 1 n ‖y‖, ?_, ?_⟩
  · rw [lp.norm_single (zero_lt_one : (0 : ℝ≥0∞) < 1),
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
  · rw [hq]
    calc
      ‖y - ‖y‖ • w n‖ = ‖‖y‖ • (z - w n)‖ := by rw [smul_sub, hscale]
      _ = ‖y‖ * ‖z - w n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
      _ ≤ ‖y‖ * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hdiff.le (norm_nonneg y)
      _ = (1 / 2 : ℝ) * ‖y‖ := mul_comm _ _

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218553.main) := by
  classical
  intro h
  letI : SecondCountableTopology (Seq ℝ 2) := OMA.mo218553_secondCountable
  obtain ⟨q, hq⟩ := OMA.mo218553_exists_quotient (Seq ℝ 2)
  let T := ContinuousLinearMap.id ℝ (Seq ℝ 2)
  have hc : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    h ℝ 1 2 ENNReal.one_lt_two (by simp) (Seq ℝ 2) q hq T
  have htwo : (0 : ℝ≥0∞) < 2 := zero_lt_one.trans ENNReal.one_lt_two
  let e (n : ℕ) : Seq ℝ 2 := lp.single 2 n 1
  have he (n : ℕ) : e n ∈ Metric.closedBall (0 : Seq ℝ 2) 1 := by
    change dist (e n) 0 ≤ 1
    rw [dist_zero_right]
    dsimp only [e]
    rw [lp.norm_single htwo, norm_one]
  have hm (n : ℕ) : e n ∈ closure (T '' Metric.closedBall 0 1) :=
    subset_closure ⟨e n, he n, rfl⟩
  obtain ⟨z, _, φ, hφ, hlim⟩ := hc.tendsto_subseq hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by norm_num)
  have hnear : dist (e (φ N)) z < (1 / 2 : ℝ) := hN N le_rfl
  have hnext : dist (e (φ (N + 1))) z < (1 / 2 : ℝ) :=
    hN (N + 1) (Nat.le_succ N)
  have hdist : (1 : ℝ) ≤ dist (e (φ N)) (e (φ (N + 1))) := by
    rw [dist_eq_norm]
    have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
    have hcoord : (e (φ N) - e (φ (N + 1))) (φ N) = (1 : ℝ) := by
      change e (φ N) (φ N) - e (φ (N + 1)) (φ N) = 1
      dsimp only [e]
      rw [lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 (φ (N + 1)) 1 hne, sub_zero]
    have hn := lp.norm_apply_le_norm htwo.ne' (e (φ N) - e (φ (N + 1))) (φ N)
    rwa [hcoord, norm_one] at hn
  have htriangle := dist_triangle (e (φ N)) z (e (φ (N + 1)))
  rw [dist_comm z] at htriangle
  linarith only [hnear, hnext, hdist, htriangle]
