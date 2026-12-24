import OMAStatements.S_mo_178664

open OMA.S_mo_178664
open MeasureTheory Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_178664.main := by
  classical
  intro Ω _ P _ T hT B hBc hBm X Y hXm hXc hXn hXs hYm hYc hYs hconv f
  let Z : ℕ → ℝ → Ω → ℝ := fun
    | 0 => Y
    | n + 1 => X n
  have hm (i : ℕ) : Measurable (fun p : ℝ × Ω => Z i p.1 p.2) := by
    cases i with
    | zero => exact hYm
    | succ n => exact hXm n
  have hs (i : ℕ) (ω : Ω) (t : ℝ) (ht : t ∉ Icc
      (sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T))) : Z i t ω = 0 := by
    cases i with
    | zero => exact hYs ω t ht
    | succ n => exact hXs n ω t ht
  let U (i : ℕ) (ω : Ω) := f (∫ t, Z i t ω)
  let V (k i : ℕ) (ω : Ω) := f (∫ t in Icc (-((k : ℝ)+1)) ((k : ℝ)+1), Z i t ω)
  have hU (i : ℕ) : Measurable (U i) :=
    f.continuous.measurable.comp (hm i).stronglyMeasurable.integral_prod_left'.measurable
  have hV (k i : ℕ) : Measurable (V k i) := by
    exact f.continuous.measurable.comp
      ((hm i).stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Icc (-((k : ℝ)+1)) ((k : ℝ)+1)))).measurable
  have hUi (i : ℕ) : Integrable (U i) P :=
    (integrable_const ‖f‖).mono' (hU i).aestronglyMeasurable
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hVi (k i : ℕ) : Integrable (V k i) P :=
    (integrable_const ‖f‖).mono' (hV k i).aestronglyMeasurable
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  let A (k : ℕ) : Set Ω := ⋂ i : ℕ, {ω | U i ω = V k i ω}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    MeasurableSet.iInter fun i => measurableSet_eq_fun (hU i) (hV k i)
  have hev (ω : Ω) : ∀ᶠ k in atTop, ω ∈ A k := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max
      (-sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T)))
    filter_upwards [eventually_ge_atTop N] with k hk
    have hh : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hl := le_max_left (-sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T))
    have hr := le_max_right (-sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T))
    apply mem_iInter.mpr
    intro i
    change U i ω = V k i ω
    unfold U V
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hs i ω t
    intro ht'
    apply ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  let D (k : ℕ) : Ω → ℝ := (A k)ᶜ.indicator (fun _ => 2 * ‖f‖)
  have hD (k : ℕ) : Measurable (D k) := measurable_const.indicator (hA k).compl
  have hDN (k : ℕ) (ω : Ω) : ‖D k ω‖ ≤ 2 * ‖f‖ := by
    by_cases h : ω ∈ A k
    · simp [D, h]
    · simp [D, h, abs_of_nonneg (norm_nonneg f), Real.norm_eq_abs]
  have hDi (k : ℕ) : Integrable (D k) P :=
    (integrable_const (2 * ‖f‖)).mono' (hD k).aestronglyMeasurable
      (ae_of_all _ (hDN k))
  have hlim : Tendsto (fun k => ∫ ω, D k ω ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := D) (f := fun _ => (0 : ℝ)) (μ := P) (fun _ => 2 * ‖f‖)
      (fun k => (hD k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hDN k)) (ae_of_all _ fun ω => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hev ω] with k hk
        simp [D, hk])
    simpa using h
  have herr (k i : ℕ) : ‖(∫ ω, U i ω ∂P) - ∫ ω, V k i ω ∂P‖ ≤
      ∫ ω, D k ω ∂P := by
    rw [← integral_sub (hUi i) (hVi k i)]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono ((hUi i).sub (hVi k i)).norm (hDi k)
    intro ω
    by_cases h : ω ∈ A k
    · have he : U i ω = V k i ω := mem_iInter.mp h i
      simp [D, h, he]
    · simp only [D, mem_compl_iff, h, not_false_eq_true, indicator_of_mem]
      exact (norm_sub_le _ _).trans (by
        have hu := f.norm_coe_le_norm (∫ t, Z i t ω)
        have hv := f.norm_coe_le_norm (∫ t in Icc (-((k : ℝ)+1)) ((k : ℝ)+1), Z i t ω)
        change ‖U i ω‖ ≤ ‖f‖ at hu
        change ‖V k i ω‖ ≤ ‖f‖ at hv
        linarith)
  change Tendsto (fun n : ℕ => ∫ ω, U (n+1) ω ∂P) atTop (𝓝 (∫ ω, U 0 ω ∂P))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε/3) (by positivity)
  have heK : (∫ ω, D K ω ∂P) < ε/3 := by
    have h := hK K le_rfl
    rw [dist_zero_right] at h
    exact (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using h)
  have hc : Tendsto (fun n : ℕ => ∫ ω, V K (n+1) ω ∂P) atTop
      (𝓝 (∫ ω, V K 0 ω ∂P)) := by
    have h := hconv ((K : ℝ)+1) (by positivity) f
    simpa [V, Z] using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid := hN n hn
  rw [dist_eq_norm] at hmid ⊢
  have ha := herr K (n+1)
  have hb := herr K 0
  calc
    _ ≤ ‖(∫ ω, U (n+1) ω ∂P) - ∫ ω, V K (n+1) ω ∂P‖ +
        ‖(∫ ω, V K (n+1) ω ∂P) - ∫ ω, V K 0 ω ∂P‖ +
        ‖(∫ ω, U 0 ω ∂P) - ∫ ω, V K 0 ω ∂P‖ := by
      simp only [← dist_eq_norm]
      rw [dist_comm (∫ ω, U 0 ω ∂P) (∫ ω, V K 0 ω ∂P)]
      refine (dist_triangle _ (∫ ω, V K 0 ω ∂P) _).trans ?_
      gcongr
      exact dist_triangle _ (∫ ω, V K (n+1) ω ∂P) _
    _ < ε := by linarith
