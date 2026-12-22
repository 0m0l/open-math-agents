import OMAStatements.S_mo_257538
import Mathlib

/-! Use lower semicontinuity of the sum of nonnegative continuous functions on the compact arc. -/
open Set in
open Filter in
open Topology in
open ContDiff in
open OMA.S_mo_257538 in
open OMA.S_mo_257538.PowerCurve in
open OMA.S_mo_257538.PowerSeriesEdge in
theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  have a : ∀ (f : ℕ → (Icc (0:ℝ) 1) → ℝ), (∀ k, Continuous (f k)) →
        (∀ k x, 0 ≤ f k x) → (∀ x, Summable fun k => f k x) →
        LowerSemicontinuous (fun x => ∑' k, f k x) := by
    intro f hc hn hs x y hy
    have ht := (hs x).hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hy)).exists
    have hcont : Continuous fun x' => ∑ k ∈ Finset.range N, f k x' := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hN)] with x' hx'
    exact lt_of_lt_of_le hx' ((hs x').sum_le_tsum _ (fun k _ => hn k x'))
  have b (t : ℝ) (h : t ≤ 1/4) : PowerCurve.eta t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have c (t : ℝ) (h : 1/2 ≤ t) : PowerCurve.eta t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have d (x y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) :
      PowerSeriesEdge.value x y = x * y / (1 - y) := by
    unfold PowerSeriesEdge.value PowerSeriesEdge.term
    have : ∀ k : ℕ, x * y ^ (k + 1) = (x * y) * y ^ k := fun k => by ring
    simp_rw [this]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
    ring
  have e (x y : ℝ) (h : |y| < 1) : (x, y) ∈ PowerSeriesEdge.absDomain := by
    show Summable fun k => |x * y ^ (k + 1)|
    have : ∀ k : ℕ, |x * y ^ (k + 1)| = |x * y| * |y| ^ k := fun k => by
      rw [abs_mul, abs_mul, abs_pow, pow_succ]; ring
    simp_rw [this]
    exact (summable_geometric_of_lt_one (abs_nonneg y) h).mul_left _
  have g (x y : ℝ) (hx : x ≠ 0) (h : 1 ≤ |y|) :
      (x, y) ∉ PowerSeriesEdge.absDomain := by
    intro hs
    have hs' : Summable fun k => |x * y ^ (k + 1)| := hs
    have := hs'.tendsto_atTop_zero
    have hge : ∀ k : ℕ, |x| ≤ |x * y ^ (k + 1)| := fun k => by
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_right (abs_nonneg x) (one_le_pow₀ h)
    have hlim := ge_of_tendsto this (Filter.Eventually.of_forall hge)
    exact hx (abs_nonpos_iff.mp hlim)

  have hetac : ContDiff ℝ ∞ eta := by
    unfold eta
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ∀ t, gamma t = (1 - t, t * eta t) := fun t => rfl
  have e01 : ∀ t, 0 ≤ eta t ∧ eta t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hy : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ t * eta t ∧ t * eta t ≤ t := fun t ht =>
    ⟨mul_nonneg ht.1 (e01 t).1, mul_le_of_le_one_right ht.1 (e01 t).2⟩
  have hal : ∀ t ∈ Ico (0:ℝ) 1, along t = (1 - t) * (t * eta t) / (1 - t * eta t) := by
    intro t ht
    have := hy t ⟨ht.1, ht.2.le⟩
    exact d (1 - t) (t * eta t) this.1 (by linarith [ht.2])
  have ha1 : along 1 = 0 := by
    show value (gamma 1).1 (gamma 1).2 = 0
    simp [hg, value, term]
  have hhalf : ∀ t ∈ Ico (1/2:ℝ) 1, along t = t := by
    intro t ht
    rw [hal t ⟨by linarith [ht.1], ht.2⟩, c t ht.1, mul_one]
    have : 1 - t ≠ 0 := by linarith [ht.2]
    field_simp
  have htend : Tendsto along (𝓝[<] 1) (𝓝 1) := by
    have : along =ᶠ[𝓝[<] (1:ℝ)] id := by
      filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with t ht
      exact hhalf t ⟨ht.1.le, ht.2⟩
    rw [tendsto_congr' this]
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using tendsto_id (x := 𝓝 (1:ℝ)))
  have hγ : ContDiff ℝ ∞ gamma := (contDiff_const.sub contDiff_id).prodMk (contDiff_id.mul hetac)
  have hγc : Continuous gamma := hγ.continuous
  refine ⟨a, hγ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha1, htend, ?_⟩
  · have hl : Function.LeftInverse (fun z : ℝ × ℝ => 1 - z.1) gamma := fun t => by simp [hg]
    exact hl.isEmbedding (by fun_prop) hγc
  · intro t h
    have hd : HasDerivAt gamma (deriv gamma t) t :=
      ((hγ.differentiable (by simp)) t).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hdiff : DifferentiableAt ℝ (fun t : ℝ => t * eta t) t :=
      (contDiff_id.mul hetac).differentiable (by simp) t
    have h3 := h2.prodMk hdiff.hasDerivAt
    have := hd.unique h3
    rw [h] at this
    have := congrArg Prod.fst this
    norm_num at this
  · simp [hg]
  · rw [hg, c 1 (by norm_num)]; simp
  · intro t ht
    rw [hg]
    have := hy t ⟨ht.1.le, ht.2.le⟩
    refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, this.1, by linarith [ht.2]⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      refine ⟨?_, by rw [ha1], by rw [ha1]; norm_num⟩
      show Summable fun k => |term (gamma 1).1 (gamma 1).2 k|
      simp [hg, term]
    · have := hy t ht
      refine ⟨?_, ?_, ?_⟩
      · rw [hg]
        exact e _ _ (by rw [abs_of_nonneg this.1]; linarith)
      · rw [hal t ⟨ht.1, h1⟩]
        apply div_nonneg (mul_nonneg (by linarith) this.1) (by linarith)
      · rw [hal t ⟨ht.1, h1⟩, div_lt_one (by linarith)]
        nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
  · intro t ht
    have hsub : {z : ℝ × ℝ | |z.2| < 1} ⊆ interior absDomain :=
      interior_maximal (fun z hz => e z.1 z.2 hz)
        (isOpen_lt (by fun_prop) continuous_const)
    apply hsub
    have := hy t ⟨ht.1, ht.2.le⟩
    show |(gamma t).2| < 1
    rw [hg, abs_of_nonneg this.1]
    linarith [ht.2]
  · intro hmem
    have h01 : gamma 1 = (0, 1) := by
      rw [hg, c 1 (by norm_num)]; norm_num
    rw [h01, mem_interior_iff_mem_nhds] at hmem
    have hT : Tendsto (fun n : ℕ => ((1:ℝ) / ((n:ℝ) + 1), (1:ℝ))) atTop (𝓝 ((0:ℝ), (1:ℝ))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    obtain ⟨n, hn⟩ := (hT.eventually hmem).exists
    exact g _ _ (by positivity) (by norm_num) hn
  · intro t ht
    show value (gamma t).1 (gamma t).2 = 0
    simp [hg, b t ht.2, value, term]
  · intro t ht
    exact hhalf t ht
  · intro hc
    have h1 : Tendsto along (𝓝[<] 1) (𝓝 (along 1)) := by
      apply hc.tendsto.mono_left
      apply nhdsWithin_le_of_mem
      exact mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)) Ioo_subset_Icc_self
    rw [ha1] at h1
    have := tendsto_nhds_unique htend h1
    norm_num at this
