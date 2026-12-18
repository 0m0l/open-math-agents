import OMAStatements.S_mo_372120

namespace OMA.S_mo_372120
open Filter Set
open scoped Topology

lemma weakNull_of_disjoint (F : ℕ → CInterval)
    (h01 : ∀ m t, 0 ≤ F m t ∧ F m t ≤ 1)
    (hdis : ∀ m m' t, m ≠ m' → F m t ≠ 0 → F m' t = 0) (ℓ : Dual) :
    Tendsto (fun m => ℓ (F m)) atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun m => if 0 ≤ ℓ (F m) then 1 else -1 with hs
  have hsabs : ∀ m, |s m| = 1 := by
    intro m; simp only [hs]; split_ifs <;> simp
  have habs : ∀ m, |ℓ (F m)| = s m * ℓ (F m) := by
    intro m; simp only [hs]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hnorm : ∀ N, ‖∑ m ∈ Finset.range N, s m • F m‖ ≤ 1 := by
    intro N
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    by_cases hex : ∃ m ∈ Finset.range N, F m t ≠ 0
    · obtain ⟨m, hm, hne⟩ := hex
      rw [Finset.sum_eq_single m]
      · rw [abs_mul, hsabs, one_mul, abs_of_nonneg (h01 m t).1]; exact (h01 m t).2
      · intro b _ hb; rw [hdis m b t (Ne.symm hb) hne, mul_zero]
      · intro h; exact absurd hm h
    · push Not at hex
      rw [Finset.sum_eq_zero (fun m hm => by rw [hex m hm, mul_zero])]; simp
  have hsum : ∀ N, ∑ m ∈ Finset.range N, |ℓ (F m)| ≤ ‖ℓ‖ := by
    intro N
    have : ∑ m ∈ Finset.range N, |ℓ (F m)| = ℓ (∑ m ∈ Finset.range N, s m • F m) := by
      rw [map_sum]; simp only [map_smul, smul_eq_mul, habs]
    rw [this]
    calc ℓ (∑ m ∈ Finset.range N, s m • F m) ≤ ‖ℓ (∑ m ∈ Finset.range N, s m • F m)‖ :=
          Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖∑ m ∈ Finset.range N, s m • F m‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * 1 := by gcongr; exact hnorm N
      _ = ‖ℓ‖ := mul_one _
  have hsm : Summable (fun m => |ℓ (F m)|) :=
    summable_of_sum_range_le (fun m => abs_nonneg _) hsum
  have := hsm.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.norm_eq_abs] using this

lemma weak_tendsto (G : ℕ → CInterval)
    (hG : ∀ ℓ : Dual, Tendsto (fun m => ℓ (G m)) atTop (𝓝 0)) :
    Tendsto (fun m => toWeakSpace ℝ CInterval (G m)) atTop (𝓝 0) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto
    (B := (topDualPairing ℝ CInterval).flip) ?_).2 ?_
  · intro x y h
    exact SeparatingDual.eq_iff_forall_dual_eq.2 (fun g => LinearMap.congr_fun h g)
  · intro ℓ
    have h0 : ((topDualPairing ℝ CInterval).flip (0 : WeakSpace ℝ CInterval)) ℓ = 0 := by
      exact ℓ.map_zero
    rw [h0]
    exact hG ℓ

noncomputable def bump (a b : ℝ) : CInterval :=
  ⟨fun t => max 0 (min 1 (min ((t : ℝ) / a - 1) (2 - (t : ℝ) / b))), by fun_prop⟩

lemma bump_apply (a b : ℝ) (t : Interval) :
    bump a b t = max 0 (min 1 (min ((t : ℝ) / a - 1) (2 - (t : ℝ) / b))) := rfl

lemma bump_01 (a b : ℝ) (t : Interval) : 0 ≤ bump a b t ∧ bump a b t ≤ 1 := by
  rw [bump_apply]
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma bump_supp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : Interval) (h : bump a b t ≠ 0) :
    a < (t : ℝ) ∧ (t : ℝ) < 2 * b := by
  rw [bump_apply] at h
  constructor
  · by_contra hc
    push Not at hc
    apply h
    have : (t : ℝ) / a ≤ 1 := (div_le_one ha).2 hc
    apply max_eq_left
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · by_contra hc
    push Not at hc
    apply h
    have : 2 ≤ (t : ℝ) / b := (le_div_iff₀ hb).2 (by linarith)
    apply max_eq_left
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

lemma bump_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : Interval)
    (h1 : 2 * a ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ b) : bump a b t = 1 := by
  rw [bump_apply]
  have _ := ha
  have e1 : 2 ≤ (t : ℝ) / a := (le_div_iff₀ ha).2 (by linarith)
  have e2 : (t : ℝ) / b ≤ 1 := (div_le_one hb).2 h2
  rw [min_eq_left (le_min (by linarith) (by linarith))]
  simp

lemma bump_zero {a b : ℝ} (_ha : 0 < a) : bump a b ⟨0, by simp⟩ = 0 := by
  rw [bump_apply]
  apply max_eq_left
  simp only [zero_div]
  exact (min_le_right _ _).trans (min_le_left _ _ |>.trans (by norm_num))

end OMA.S_mo_372120

open OMA.S_mo_372120 Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_372120.main := by
  intro hK
  let x : ℕ → Interval := fun j => ⟨(1/2 : ℝ) ^ j, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let x0 : Interval := ⟨0, by simp⟩
  let u : ℕ → Dual := fun j => ContinuousMap.evalCLM ℝ (x j) - ContinuousMap.evalCLM ℝ x0
  have hu : ∀ j f, u j f = f (x j) - f x0 := fun j f => rfl
  have hx : Tendsto x atTop (nhds x0) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨cut, weight, v, hmono, hnn, hsum, hconv⟩ := hK u 0 (by
    intro f
    simp only [hu]
    show Tendsto _ _ (nhds 0)
    have := (f.continuous.tendsto x0).comp hx
    simpa using this.sub_const (f x0))
  let F : ℕ → CInterval := fun m => bump ((1/2 : ℝ) ^ cut (2*m+1)) ((1/2 : ℝ) ^ cut (2*m))
  have hdis0 : ∀ m m' t, m < m' → F m t ≠ 0 → F m' t ≠ 0 → False := by
    intro m m' t hlt h1 h2
    have s1 := (bump_supp (by positivity) (by positivity) t h1).1
    have s2 := (bump_supp (by positivity) (by positivity) t h2).2
    have hc : cut (2*m+1) + 1 ≤ cut (2*m') := by
      have := hmono (show 2*m+1 < 2*m+2 by omega)
      have := hmono.monotone (show 2*m+2 ≤ 2*m' by omega)
      omega
    have : 2 * (1/2 : ℝ) ^ cut (2*m') ≤ (1/2 : ℝ) ^ cut (2*m+1) := by
      calc 2 * (1/2 : ℝ) ^ cut (2*m') ≤ 2 * (1/2 : ℝ) ^ (cut (2*m+1) + 1) := by
            gcongr 2 * ?_
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
        _ = (1/2 : ℝ) ^ cut (2*m+1) := by rw [pow_succ]; ring
    linarith
  have hdis : ∀ m m' t, m ≠ m' → F m t ≠ 0 → F m' t = 0 := by
    intro m m' t hne h1
    by_contra h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdis0 m m' t h h1 h2
    · exact hdis0 m' m t h h2 h1
  have hF := weakNull_of_disjoint F (fun m t => bump_01 _ _ t) hdis
  let K : Set CInterval := insert 0 (range F)
  have hKc : IsCompact (toWeakSpace ℝ CInterval '' K) := by
    have : toWeakSpace ℝ CInterval '' K =
        insert 0 (range (fun m => toWeakSpace ℝ CInterval (F m))) := by
      rw [Set.image_insert_eq, map_zero, ← Set.range_comp]; rfl
    rw [this]
    exact (weak_tendsto F hF).isCompact_insert_range
  have hev := hconv K hKc (1/2) (by norm_num)
  have hev2 := (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2) : Tendsto (fun m : ℕ => 2 * m) atTop atTop).eventually hev
  have hv := (hF v).eventually (Ioo_mem_nhds (by norm_num : (-1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨m, hm1, hm2⟩ := (hev2.and hv).exists
  have hblock : ∑ j ∈ Finset.Ico (cut (2*m)) (cut (2*m+1)), weight (2*m) j * u j (F m) = 1 := by
    rw [← hsum (2*m)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hu]
    have e1 : F m (x j) = 1 := by
      apply bump_one (by positivity) (by positivity)
      · show 2 * (1/2 : ℝ) ^ cut (2*m+1) ≤ (1/2 : ℝ) ^ j
        calc 2 * (1/2 : ℝ) ^ cut (2*m+1) ≤ 2 * (1/2 : ℝ) ^ (j + 1) := by
              gcongr 2 * ?_
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1/2 : ℝ) ^ j := by rw [pow_succ]; ring
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.1
    have e0 : F m x0 = 0 := bump_zero (by positivity)
    rw [e1, e0]; ring
  have := hm1 (F m) (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
  rw [hblock] at this
  rw [abs_lt] at this
  linarith [this.1, hm2.2]
