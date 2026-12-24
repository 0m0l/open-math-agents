import OMAStatements.S_arxiv_2112_06529
import Mathlib

namespace OMA2112

open Set Filter Topology

noncomputable def g (r u : ℝ) : ℝ := (1 - u ^ r) / (1 - u)

theorem g_slope (r u : ℝ) : g r u = slope (fun x : ℝ => x ^ r) 1 u := by
  rw [slope_def_field, Real.one_rpow, g, ← neg_sub, ← neg_sub u 1, neg_div_neg_eq]

theorem g_mono {r : ℝ} (hr : 1 < r) {u v : ℝ} (hu : 0 ≤ u) (hv : v < 1) (huv : u < v) :
    g r u < g r v := by
  rw [g_slope, g_slope, slope_def_field, slope_def_field]
  exact (strictConvexOn_rpow hr).secant_strict_mono (a := 1) (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans huv.le)) (by linarith) (by linarith) huv

theorem g_gt_one {r : ℝ} (hr : 1 < r) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 1 < g r u := by
  rw [g, one_lt_div (by linarith)]
  have := Real.rpow_lt_self_of_lt_one hu hu1 hr
  linarith

theorem g_lt_r {r : ℝ} (hr : 1 < r) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : g r u < r := by
  rw [g, div_lt_iff₀ (by linarith)]
  have := one_add_mul_self_lt_rpow_one_add (s := u - 1) (by linarith) (by linarith) hr
  rw [show 1 + (u - 1) = u by ring] at this
  linarith

theorem g_zero {r : ℝ} (hr : 0 < r) : g r 0 = 1 := by
  rw [g, Real.zero_rpow hr.ne']; norm_num

theorem g_near_one {r : ℝ} (hr : 1 < r) {y : ℝ} (hy : y < r) :
    ∃ v, 0 < v ∧ v < 1 ∧ y < g r v := by
  have hd : HasDerivAt (fun x : ℝ => x ^ r) (r * (1 : ℝ) ^ (r - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one, hasDerivAt_iff_tendsto_slope] at hd
  have hd' : Tendsto (slope (fun x : ℝ => x ^ r) 1) (𝓝[<] 1) (𝓝 r) :=
    hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  have e1 : ∀ᶠ v in 𝓝[<] (1 : ℝ), y < slope (fun x : ℝ => x ^ r) 1 v :=
    hd'.eventually (lt_mem_nhds hy)
  have e2 : ∀ᶠ v in 𝓝[<] (1 : ℝ), v < 1 := self_mem_nhdsWithin
  have e3 : ∀ᶠ v in 𝓝[<] (1 : ℝ), 0 < v :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨v, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  exact ⟨v, h3, h2, by rw [g_slope]; exact h1⟩

theorem h_eq (p q s : ℝ) (hp : 1 < p) (hs : 0 ≤ s) :
    OMA.S_arxiv_2112_06529.h p q s = g ((q - 1) / (p - 1)) (s ^ (p - 1)) := by
  unfold OMA.S_arxiv_2112_06529.h g
  rw [← Real.rpow_mul hs]
  have : (p - 1) ≠ 0 := by linarith
  congr 3
  field_simp

end OMA2112

open Set OMA2112 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main := by
  intro p q hp hpq
  set r := (q - 1) / (p - 1) with hrdef
  have ha : 0 < p - 1 := by linarith
  have hr : 1 < r := by rw [hrdef, one_lt_div ha]; linarith
  have hmaps : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < s ^ (p - 1) ∧ s ^ (p - 1) < 1 := by
    intro s hs
    exact ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 ha⟩
  have hmono : StrictMonoOn (OMA.S_arxiv_2112_06529.h p q) (Ioo 0 1) := by
    intro s hs t ht hst
    rw [h_eq p q s hp hs.1.le, h_eq p q t hp ht.1.le]
    exact g_mono hr (hmaps s hs).1.le (hmaps t ht).2
      (Real.rpow_lt_rpow hs.1.le hst ha)
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    rw [h_eq p q s hp hs.1.le]
    exact ⟨g_gt_one hr (hmaps s hs).1 (hmaps s hs).2, g_lt_r hr (hmaps s hs).1 (hmaps s hs).2⟩
  · intro y hy
    obtain ⟨v, hv0, hv1, hyv⟩ := g_near_one hr hy.2
    have hcont : ContinuousOn (g r) (Icc 0 v) := by
      apply ContinuousOn.div
      · exact (continuous_const.sub (Real.continuous_rpow_const (by linarith))).continuousOn
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro x hx; have := hx.2; intro h; linarith
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hv0.le hcont
      ⟨by rw [g_zero (by linarith)]; exact hy.1.le, hyv.le⟩
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [g_zero (by linarith)] at hgu; linarith [hy.1]
    have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hv1
    refine ⟨u ^ (1 / (p - 1)), ⟨Real.rpow_pos_of_pos hupos _,
      Real.rpow_lt_one hupos.le hu1 (by positivity)⟩, ?_⟩
    rw [h_eq p q _ hp (Real.rpow_pos_of_pos hupos _).le, ← Real.rpow_mul hupos.le,
      one_div_mul_cancel ha.ne', Real.rpow_one]
    exact hgu
