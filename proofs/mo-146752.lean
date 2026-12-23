import OMAStatements.S_mo_146752

open Set Filter
open scoped Topology ContDiff

namespace OMA.P_mo_146752

open OMA.S_mo_146752

noncomputable section

private def unitBall (d : ℕ) : TopologicalSpace.Compacts (Ambient d) :=
  ⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩

private abbrev LocalTest (d : ℕ) :=
  ContDiffMapSupportedIn (Ambient d) ℝ ⊤ (unitBall d)

private def includeLocal (d : ℕ) : LocalTest d →L[ℝ] Test d :=
  TestFunction.ofSupportedInCLM ℝ (by simp)

private def localSeminorm (d : ℕ) (n : ℕ) : Seminorm ℝ (LocalTest d) :=
  ContDiffMapSupportedIn.seminorm ℝ (Ambient d) ℝ ⊤ (unitBall d) n

private def orderSeminorm (d : ℕ) (n : ℕ) : Seminorm ℝ (LocalTest d) :=
  (Finset.Iic n).sup (localSeminorm d)

private theorem uniform_local_order {d : ℕ} (B : BanachTests d)
    (hB : StrictlyContainsTempered B) :
    letI := B.normed
    letI := B.scalars
    ∃ n : ℕ, ∀ T : B.space →L[ℝ] ℝ, ∃ C : ℝ,
      ∀ f : LocalTest d, ‖T (B.includeTest (includeLocal d f))‖ ≤ C * orderSeminorm d n f := by
  let _ : NormedAddCommGroup B.space := B.normed
  let _ : NormedSpace ℝ B.space := B.scalars
  let D := B.space →L[ℝ] ℝ
  -- Each pair gives a bound on the order and the constant for the restriction.
  let A (nm : ℕ × ℕ) : Set D :=
    {T | ∀ f : LocalTest d,
      ‖T (B.includeTest (includeLocal d f))‖ ≤ (nm.2 : ℝ) * orderSeminorm d nm.1 f}
  have hclosed (nm : ℕ × ℕ) : IsClosed (A nm) := by
    have hA : A nm = ⋂ f : LocalTest d,
        {T : D | ‖T (B.includeTest (includeLocal d f))‖ ≤ (nm.2 : ℝ) * orderSeminorm d nm.1 f} := by
      ext T
      simp [A]
    rw [hA]
    exact isClosed_iInter fun f => isClosed_le
      (ContinuousLinearMap.apply ℝ ℝ (B.includeTest (includeLocal d f))).continuous.norm
      continuous_const
  have hcover : ⋃ nm, A nm = univ := by
    apply eq_univ_of_forall
    intro T
    let L : LocalTest d →ₗ[ℝ] ℝ :=
      T.toLinearMap.comp (B.includeTest.comp (includeLocal d).toLinearMap)
    have hL : Continuous (fun f : LocalTest d => ‖L f‖) :=
      ((hB.1 T).comp (includeLocal d).continuous).norm
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
      (ContDiffMapSupportedIn.withSeminorms ℝ (Ambient d) ℝ ⊤ (unitBall d))
      ((normSeminorm ℝ ℝ).comp L) hL
    obtain ⟨m, hm⟩ := exists_nat_ge (C : ℝ)
    let n := s.sup id
    refine mem_iUnion.2 ⟨(n, m), fun f => ?_⟩
    have hsup : s.sup (localSeminorm d) ≤ orderSeminorm d n := by
      refine Finset.sup_le fun i hi => Finset.le_sup ?_
      exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
    calc
      ‖T (B.includeTest (includeLocal d f))‖ ≤ (C : ℝ) * s.sup (localSeminorm d) f := hC f
      _ ≤ (m : ℝ) * orderSeminorm d n f :=
        mul_le_mul hm (hsup f) (apply_nonneg _ _) (Nat.cast_nonneg _)
  obtain ⟨⟨n, m⟩, X, hX⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX)
  refine ⟨n, fun T => ?_⟩
  have hX' : X ∈ A (n, m) := interior_subset hX
  -- Move along any dual vector while staying inside the interior ball.
  have hnear : ∀ᶠ a : ℝ in 𝓝 0, X + a • T ∈ Metric.ball X ε := by
    apply (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa using Metric.ball_mem_nhds X hε
  obtain ⟨a, ha, haX⟩ :=
    ((mem_closure_iff_frequently.mp (by simp : (0 : ℝ) ∈ closure (Ioi 0))).and_eventually hnear).exists
  have hY : X + a • T ∈ A (n, m) := hball haX
  refine ⟨(2 * (m : ℝ)) / a, fun f => ?_⟩
  let x := B.includeTest (includeLocal d f)
  have hdiff : (X + a • T) x - X x = a * T x := by simp
  have h := (norm_sub_le ((X + a • T) x) (X x)).trans (add_le_add (hY f) (hX' f))
  rw [hdiff, norm_mul, Real.norm_of_nonneg ha.le] at h
  change ‖T x‖ ≤ (2 * (m : ℝ) / a) * orderSeminorm d n f
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

private def jet {d : ℕ} (v : Ambient d) (hv : ‖v‖ ≤ 1) (k : ℕ) : Schwartz d →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun f : Schwartz d => iteratedFDeriv ℝ k f 0 (fun _ => v))
    (by
      intro f g
      change iteratedFDeriv ℝ k (⇑f + ⇑g) 0 _ = _
      rw [iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt]
      rfl)
    (by
      intro a f
      change iteratedFDeriv ℝ k (a • ⇑f) 0 _ = _
      rw [iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt]
      rfl)
    (by
      refine ⟨{(0, k)}, 1, zero_le_one, fun f => ?_⟩
      simp only [Finset.sup_singleton, one_mul]
      change _ ≤ SchwartzMap.seminorm ℝ 0 k f
      refine (ContinuousMultilinearMap.unit_le_opNorm _ ?_).trans
        (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f k 0)
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => hv))

private def dilate {d : ℕ} (f : LocalTest d) (t : ℝ) (ht : 1 ≤ t) : LocalTest d :=
  ContDiffMapSupportedIn.of_support_subset
    (f.contDiff.comp ((t • ContinuousLinearMap.id ℝ (Ambient d)).contDiff)) (by
      intro x hx
      change x ∈ Metric.closedBall (0 : Ambient d) 1
      rw [Metric.mem_closedBall, dist_zero_right]
      have htx : t • x ∈ (unitBall d : Set (Ambient d)) := f.support_subset hx
      change t • x ∈ Metric.closedBall (0 : Ambient d) 1 at htx
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)] at htx
      exact (le_mul_of_one_le_left (norm_nonneg _) ht).trans htx)

private theorem deriv_dilate {d : ℕ} (f : LocalTest d) (t : ℝ) (ht : 1 ≤ t)
    (k : ℕ) (x : Ambient d) :
    iteratedFDeriv ℝ k (dilate f t ht) x = t ^ k • iteratedFDeriv ℝ k f (t • x) := by
  let L : Ambient d →L[ℝ] Ambient d := t • ContinuousLinearMap.id ℝ (Ambient d)
  change iteratedFDeriv ℝ k (f ∘ L) x = _
  rw [L.iteratedFDeriv_comp_right f.contDiff x (by exact_mod_cast le_top)]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    smul_apply]
  change iteratedFDeriv ℝ k f (t • x) (fun i => t • m i) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

private theorem order_dilate {d : ℕ} (f : LocalTest d) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    orderSeminorm d n (dilate f t ht) ≤ t ^ n * orderSeminorm d n f := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  apply Seminorm.finset_sup_apply_le (mul_nonneg (pow_nonneg ht0 _) (apply_nonneg _ _))
  intro k hk
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
    (mul_nonneg (pow_nonneg ht0 _) (apply_nonneg _ _)) k _).2
  intro x _
  rw [deriv_dilate, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
  exact mul_le_mul (pow_le_pow_right₀ ht (Finset.mem_Iic.mp hk))
    ((ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
      (Seminorm.le_finset_sup_apply hk)) (norm_nonneg _) (pow_nonneg ht0 _)

private theorem exists_seed (d : ℕ) (i : Fin d) :
    ∃ f : LocalTest d, ∀ k : ℕ, iteratedFDeriv ℝ k f 0 (fun _ => (1 : Ambient d)) = 1 := by
  let b : ContDiffBump (0 : Ambient d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let p : Ambient d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let g : Ambient d → ℝ := fun x => b x * Real.exp (p x)
  have hg : ContDiff ℝ ∞ g := b.contDiff.mul (Real.contDiff_exp.comp p.contDiff)
  have hsupport : Function.support g ⊆ (unitBall d : Set (Ambient d)) := by
    intro x hx
    have hbx : x ∈ Function.support b := fun hb => hx (by simp [g, hb])
    rw [b.support_eq] at hbx
    exact Metric.ball_subset_closedBall hbx
  let f : LocalTest d := ContDiffMapSupportedIn.of_support_subset hg hsupport
  let L : ℝ →L[ℝ] Ambient d := ContinuousLinearMap.toSpanSingleton ℝ (1 : Ambient d)
  have hnear : (g ∘ L) =ᶠ[𝓝 0] (fun s : ℝ => Real.exp (1 * s)) := by
    have hnear' := b.eventuallyEq_one.comp_tendsto (show Tendsto L (𝓝 0) (𝓝 0) by
      rw [← L.map_zero]
      exact L.continuous.continuousAt)
    filter_upwards [hnear'] with s hs
    change b (L s) = 1 at hs
    change b (L s) * Real.exp (p (L s)) = _
    rw [hs, one_mul]
    simp [p, L]
  refine ⟨f, fun k => ?_⟩
  have h := hnear.iteratedDeriv_eq k
  rw [iteratedDeriv_exp_const_mul] at h
  change iteratedFDeriv ℝ k g 0 (fun _ => (1 : Ambient d)) = 1
  simpa [iteratedDeriv, L.iteratedFDeriv_comp_right hg 0 (i := k) (by exact_mod_cast le_top), L] using h

end

end OMA.P_mo_146752

open OMA.S_mo_146752 OMA.P_mo_146752 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146752.main) := by
  rintro ⟨d, hd, B, hB⟩
  let _ : NormedAddCommGroup B.space := B.normed
  let _ : NormedSpace ℝ B.space := B.scalars
  obtain ⟨n, hn⟩ := uniform_local_order B hB
  let v : Ambient d := 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp [v])
  obtain ⟨T, hT⟩ := hB.2.1 (jet v hv (n + 1))
  obtain ⟨C, hC⟩ := hn T
  obtain ⟨f, hf⟩ := exists_seed d ⟨0, hd⟩
  let D := orderSeminorm d n f
  let t : ℝ := max 1 (max C 0 * D + 1)
  have ht : 1 ≤ t := le_max_left _ _
  have hEval : T (B.includeTest (includeLocal d (dilate f t ht))) = t ^ (n + 1) := by
    rw [hT]
    change iteratedFDeriv ℝ (n + 1) (dilate f t ht) 0 (fun _ => v) = _
    rw [deriv_dilate]
    simp [v, hf]
  have h' : t ^ (n + 1) ≤ max C 0 * (t ^ n * D) := by
    have hle : C * orderSeminorm d n (dilate f t ht) ≤
        max C 0 * orderSeminorm d n (dilate f t ht) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)
    have h := (hC (dilate f t ht)).trans (hle.trans
      (mul_le_mul_of_nonneg_left (order_dilate f t ht n) (le_max_right C 0)))
    simpa [hEval, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)] using h
  have ht' : max C 0 * D < t :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  rw [pow_succ] at h'
  have hlt := mul_lt_mul_of_pos_left ht' (pow_pos (zero_lt_one.trans_le ht) n)
  nlinarith
