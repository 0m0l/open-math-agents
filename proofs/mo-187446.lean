import OMAStatements.S_mo_187446
import Mathlib
open Set Filter

lemma OMA.S (a b m : ℝ) (h : a < m) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) * a + s * b < m :=
  let ⟨s, h1, h2⟩ := ((tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun s : ℝ => (1 - s) * a + s * b).tendsto' 0 a
    (by simp))).eventually (gt_mem_nhds h) |>.and (Ioo_mem_nhdsGT one_pos)).exists
  ⟨s, h2.1, h2.2, h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_187446.main := by
  refine ⟨fun E _ _ X C x₀ f y₀ hX ⟨v₀, hv₀⟩ hC hCX hx₀ hf hfc hmin hy _ huniq u hu huy => ?_,
    fun K _ _ => ⟨fun g₁ h₁ g₂ h₂ a b ha hb _ t => ?_, ⟨1, mem_interior.2 ⟨Metric.ball 1 1, fun g hg t => ?_, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩⟩⟩
  rotate_left
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    nlinarith [h₁ t, h₂ t]
  · have := (ContinuousMap.dist_apply_le_dist t).trans_lt hg
    rw [ContinuousMap.one_apply, Real.dist_eq, abs_lt] at this
    linarith
  by_contra! hlt
  obtain ⟨c₀, hc₀, hc₀y⟩ : ∃ c ∈ C, y₀ c < y₀ x₀ := by
    by_contra! H
    obtain ⟨c, hc, e⟩ := huniq (-y₀) (neg_ne_zero.2 hy) fun x hx => by simpa using H x hx
    exact hy ((smul_eq_zero.1 (by rw [add_smul, one_smul, ← e, neg_add_cancel] : (c + 1) • y₀ = 0)).resolve_left (by linarith))
  obtain ⟨s, hs0, hs1, hs⟩ := OMA.S _ (y₀ v₀) _ hc₀y
  have hv := hX.combo_self_interior_mem_interior (hCX hc₀) hv₀ (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  obtain ⟨t, ht0, ht1, ht⟩ := OMA.S _ (f ((1 - s) • c₀ + s • v₀)) _ hlt
  have hw := hX.combo_self_interior_mem_interior hu hv (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  set w := (1 - t) • u + t • ((1 - s) • c₀ + s • v₀)
  have hwU : w ∈ interior X ∩ {x ∈ X | f x < f x₀} := ⟨hw, interior_subset hw,
    (hf.2 hu (interior_subset hv) (by linarith) ht0.le (by ring)).trans_lt (by simpa using ht)⟩
  have hwy : y₀ w ≤ y₀ x₀ := by
    simp only [w, map_add, map_smul, smul_eq_mul] at hs ⊢
    nlinarith
  obtain ⟨g, a, hgU, hgC⟩ := geometric_hahn_banach_open (hX.interior.inter (hf.convex_lt _))
    (by convert (hfc.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio using 1
        exact Set.ext fun x => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, interior_subset h.1, h.2⟩⟩)
    hC (disjoint_left.2 fun x hx hxC => (hmin x hxC).not_gt hx.2.2)
  have hga : g x₀ ≤ a := by
    by_contra! H
    obtain ⟨r, hr0, hr1, hr⟩ := OMA.S (-g x₀) (-g w) (-a) (by linarith)
    have hp := hX.combo_self_interior_mem_interior (hCX hx₀) hw (by linarith : 0 ≤ 1 - r) hr0 (by ring)
    have := hgU _ ⟨hp, interior_subset hp, (hf.2 (hCX hx₀) (interior_subset hw) (by linarith) hr0.le (by ring)).trans_lt
      (by simp only [smul_eq_mul]; nlinarith [hwU.2.2])⟩
    simp only [map_add, map_smul, smul_eq_mul] at this
    linarith
  have h1 := hgU w hwU
  have h2 := hgC x₀ hx₀
  obtain ⟨c, hc, e⟩ := huniq (-g) (fun h => by simp [neg_eq_zero.1 h] at h1 h2; linarith) fun x hx => by simp; linarith [hgC x hx]
  have e1 := DFunLike.congr_fun e w
  have e2 := DFunLike.congr_fun e x₀
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at e1 e2
  nlinarith
