import OMAStatements.S_mo_41063

namespace OMA.S_mo_41063.Proof

open MeasureTheory Filter Topology Metric Set
open scoped Pointwise

private lemma hyperplane_measure_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x = 0} = 0 := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (innerSL ℝ u).toLinearMap
  have hL_ne : L ≠ ⊤ := by
    intro htop
    have huL : u ∈ L := by rw [htop]; trivial
    have h0 : inner ℝ u u = 0 := huL
    exact hu (inner_self_eq_zero.mp h0)
  have heq : {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x = 0} = (L : Set _) := rfl
  rw [heq]
  exact Measure.addHaar_submodule volume L hL_ne

private lemma half_ball_volume {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | inner ℝ u x < 0})).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal = 1 / 2 ∧
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | inner ℝ u x ≤ 0})).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal = 1 / 2 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
  let A_neg : Set (EuclideanSpace ℝ (Fin d)) := B ∩ {x | inner ℝ u x < 0}
  let A_pos : Set (EuclideanSpace ℝ (Fin d)) := B ∩ {x | 0 < inner ℝ u x}
  let A_zero : Set (EuclideanSpace ℝ (Fin d)) := B ∩ {x | inner ℝ u x = 0}
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' hB_fin
  have hzero : volume A_zero = 0 :=
    measure_mono_null Set.inter_subset_right (hyperplane_measure_zero hu)
  have hneg_eq_pos : volume A_pos = volume A_neg := by
    have hpre : Neg.neg ⁻¹' A_neg = A_pos := by
      ext x
      simp [A_neg, A_pos, B, inner_neg_right]
    rw [← hpre, Measure.measure_preimage_neg]
  have hA_neg_meas : MeasurableSet A_neg :=
    isOpen_ball.measurableSet.inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hA_pos_meas : MeasurableSet A_pos :=
    isOpen_ball.measurableSet.inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hdisj1 : Disjoint A_neg A_pos :=
    Set.disjoint_left.mpr fun x h1 h2 =>
      lt_asymm (show inner ℝ u x < 0 from h1.2) (show 0 < inner ℝ u x from h2.2)
  have hdisj2 : Disjoint (A_neg ∪ A_pos) A_zero := by
    refine Set.disjoint_left.mpr fun x h1 h2 => ?_
    rcases h1 with h1 | h1
    · exact h1.2.ne h2.2
    · exact h1.2.ne' h2.2
  have hunion : A_neg ∪ A_pos ∪ A_zero = B := by
    ext x
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hx
      rcases lt_trichotomy (inner ℝ u x) 0 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
  have hB_eq : volume B = volume A_neg + volume A_neg := by
    rw [← hunion, measure_union hdisj2 (isOpen_ball.measurableSet.inter
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet),
      hzero, add_zero, measure_union hdisj1 hA_pos_meas, hneg_eq_pos]
  have hA_neg_fin : volume A_neg ≠ ⊤ :=
    ne_top_of_le_ne_top hB_fin (measure_mono Set.inter_subset_left)
  have hB_toReal : (volume B).toReal = 2 * (volume A_neg).toReal := by
    rw [hB_eq, ENNReal.toReal_add hA_neg_fin hA_neg_fin]
    ring
  have hle_eq : volume (B ∩ {x | inner ℝ u x ≤ 0}) = volume A_neg := by
    have heq : B ∩ {x | inner ℝ u x ≤ 0} = A_neg ∪ A_zero := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, A_neg, A_zero]
      constructor
      · rintro ⟨hx, hle⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨hx, h.le⟩
        · exact ⟨hx, h.le⟩
    have hdisj3 : Disjoint A_neg A_zero :=
      Set.disjoint_left.mpr fun x h1 h2 =>
        (show inner ℝ u x < 0 from h1.2).ne (show inner ℝ u x = 0 from h2.2)
    have hA_zero_meas : MeasurableSet A_zero :=
      isOpen_ball.measurableSet.inter
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    rw [heq, measure_union hdisj3 hA_zero_meas, hzero, add_zero]
  constructor
  · change (volume A_neg).toReal / (volume B).toReal = 1 / 2
    rw [hB_toReal]
    have hpos : (volume A_neg).toReal ≠ 0 := by linarith
    field_simp [hpos]
  · change (volume (B ∩ {x | inner ℝ u x ≤ 0})).toReal / (volume B).toReal = 1 / 2
    rw [hle_eq, hB_toReal]
    have hpos : (volume A_neg).toReal ≠ 0 := by linarith
    field_simp [hpos]

private lemma smul_ball_ratio {d : ℕ} (C₀ : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r ∩ C₀)).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have h1 : ball (0 : EuclideanSpace ℝ (Fin d)) r ∩ C₀ =
      r • (ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀}) := by
    ext y
    constructor
    · rintro ⟨hyB, hyC⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr.ne' y⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        rw [mem_ball_zero_iff] at hyB
        calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hr)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      · simp [smul_inv_smul₀ hr.ne', hyC]
    · rintro ⟨x, ⟨hxB, hxC⟩, rfl⟩
      refine ⟨?_, hxC⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [mem_ball_zero_iff] at hxB
      calc r * ‖x‖ < r * 1 := mul_lt_mul_of_pos_left hxB hr
        _ = r := mul_one r
  have h2 : ball (0 : EuclideanSpace ℝ (Fin d)) r =
      r • ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext y
    constructor
    · intro hyB
      refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      rw [mem_ball_zero_iff] at hyB
      calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · rintro ⟨x, hxB, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      rw [mem_ball_zero_iff] at hxB
      calc r * ‖x‖ < r * 1 := mul_lt_mul_of_pos_left hxB hr
        _ = r := mul_one r
  rw [h1, h2, Measure.addHaar_smul, Measure.addHaar_smul,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hpow : (ENNReal.ofReal |r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))|).toReal ≠ 0 := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    exact (abs_pos.mpr (pow_ne_zero _ hr.ne')).ne'
  rw [mul_div_mul_left _ _ hpow]

private lemma ray_enters_convex {d : ℕ} {C₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀) (hC₀_int : (interior C₀).Nonempty)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C₀)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hu_supp : ∀ x ∈ C₀, inner ℝ u x ≤ 0)
    (huniq0 : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → (∀ x ∈ C₀, inner ℝ v x ≤ 0) →
      {x | inner ℝ v x = 0} = {x | inner ℝ u x = 0})
    {x : EuclideanSpace ℝ (Fin d)} (hx : inner ℝ u x < 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ C₀ := by
  by_contra hnot
  push Not at hnot
  let R : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ t : ℝ, 0 < t ∧ y = t • x}
  have hR_conv : Convex ℝ R := by
    rintro y₁ ⟨t₁, ht₁, rfl⟩ y₂ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'
        linarith
      · nlinarith
    · rw [smul_smul, smul_smul, ← add_smul]
  have hdisj : Disjoint (interior C₀) R := by
    refine Set.disjoint_left.mpr ?_
    rintro y hy ⟨t, ht, rfl⟩
    exact hnot t ht (interior_subset hy)
  obtain ⟨f, a, hf_lt, hf_ge⟩ :=
    geometric_hahn_banach_open hC₀_conv.interior isOpen_interior hR_conv hdisj
  let v : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hfv : ∀ y, f y = inner ℝ v y := fun y => by
    change f y = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v y
    simp [v]
  have hcl : closure (interior C₀) = C₀ := by
    rw [hC₀_conv.closure_interior_eq_closure_of_nonempty_interior hC₀_int, hC₀_closed.closure_eq]
  have hf_le_C₀ : ∀ y ∈ C₀, f y ≤ a := by
    intro y hy
    rw [← hcl] at hy
    have hclosed : IsClosed {z | f z ≤ a} := isClosed_le f.continuous continuous_const
    have hsub : interior C₀ ⊆ {z | f z ≤ a} := fun z hz => (hf_lt z hz).le
    exact (closure_minimal hsub hclosed) hy
  have ha_nonneg : 0 ≤ a := by
    have h := hf_le_C₀ 0 h0
    simpa using h
  have ha_nonpos : a ≤ 0 := by
    have htend : Tendsto (fun t : ℝ => t * f x) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t * f x) (𝓝 0) (𝓝 (0 * f x)) :=
        continuous_id.continuousAt.mul continuousAt_const
      simpa using h.mono_left nhdsWithin_le_nhds
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, a ≤ t * f x := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hf_ge (t • x) ⟨t, ht, rfl⟩
      simpa [map_smul, smul_eq_mul] using this
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hge
  have ha0 : a = 0 := le_antisymm ha_nonpos ha_nonneg
  subst ha0
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨y₀, hy₀⟩ := hC₀_int
    have h1 := hf_lt y₀ hy₀
    rw [hfv y₀, hv0, inner_zero_left] at h1
    exact lt_irrefl 0 h1
  have hv_supp : ∀ y ∈ C₀, inner ℝ v y ≤ 0 := fun y hy => by
    rw [← hfv y]
    exact hf_le_C₀ y hy
  have hker_eq : {y | inner ℝ v y = 0} = {y | inner ℝ u y = 0} :=
    huniq0 v hv_ne hv_supp
  let c : ℝ := inner ℝ v u / ‖u‖ ^ 2
  have hv_eq : v = c • u := by
    apply ext_inner_right ℝ
    intro y
    let z : EuclideanSpace ℝ (Fin d) := y - (inner ℝ u y / ‖u‖ ^ 2) • u
    have huz : inner ℝ u z = 0 := by
      simp only [z, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      field_simp [hu2]
      ring
    have hvz : inner ℝ v z = 0 := by
      have : z ∈ {w | inner ℝ v w = 0} := by
        rw [hker_eq]
        exact huz
      exact this
    simp only [z, inner_sub_right, inner_smul_right] at hvz
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real, c]
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have h1 : inner ℝ v y = inner ℝ u y / ‖u‖ ^ 2 * inner ℝ v u := by linarith
    rw [h1]
    ring
  have hc_pos : 0 < c := by
    obtain ⟨y₀, hy₀⟩ := hC₀_int
    have hvy₀ : inner ℝ v y₀ < 0 := by
      rw [← hfv y₀]
      exact hf_lt y₀ hy₀
    have huy₀ : inner ℝ u y₀ ≤ 0 := hu_supp y₀ (interior_subset hy₀)
    rw [hv_eq, inner_smul_left] at hvy₀
    simp only [RCLike.conj_to_real] at hvy₀
    nlinarith
  have hfx_ge : 0 ≤ f x := hf_ge x ⟨1, zero_lt_one, (one_smul ℝ x).symm⟩
  rw [hfv x, hv_eq, inner_smul_left] at hfx_ge
  simp only [RCLike.conj_to_real] at hfx_ge
  nlinarith

end OMA.S_mo_41063.Proof

theorem OMA.solution : type_of% @OMA.S_mo_41063.main := by
  intro d C hC_comp hC_conv hC_int huniq p hp
  let C₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | p + x ∈ C}
  have hC₀_closed : IsClosed C₀ :=
    hC_comp.isClosed.preimage (continuous_const.add continuous_id)
  have hC₀_conv : Convex ℝ C₀ := by
    intro x hx y hy a b ha hb hab
    change p + (a • x + b • y) ∈ C
    have heq : p + (a • x + b • y) = a • (p + x) + b • (p + y) := by
      have hp' : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
      calc p + (a • x + b • y) = (a • p + b • p) + (a • x + b • y) := by rw [hp']
        _ = (a • p + a • x) + (b • p + b • y) := by abel
        _ = a • (p + x) + b • (p + y) := by rw [smul_add, smul_add]
    rw [heq]
    exact hC_conv hx hy ha hb hab
  have hC₀_int : (interior C₀).Nonempty := by
    obtain ⟨y, hy⟩ := hC_int
    refine ⟨y - p, ?_⟩
    have hpre : C₀ = (Homeomorph.addLeft p) ⁻¹' C := rfl
    rw [hpre, ← (Homeomorph.addLeft p).preimage_interior]
    simpa [Homeomorph.addLeft] using hy
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ C₀ := by
    change p + 0 ∈ C
    rw [add_zero]
    exact hC_comp.isClosed.frontier_subset hp
  obtain ⟨H, ⟨u, a, hu, hH_eq, hpH, hu_C⟩, hH_uniq⟩ := huniq p hp
  have hp_inner : inner ℝ u p = a := by
    rw [hH_eq] at hpH
    exact hpH
  have hu_C₀ : ∀ x ∈ C₀, inner ℝ u x ≤ 0 := by
    intro x hx
    have h1 := hu_C (p + x) hx
    rw [inner_add_right, hp_inner] at h1
    linarith
  have huniq0 : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → (∀ x ∈ C₀, inner ℝ v x ≤ 0) →
      {x | inner ℝ v x = 0} = {x | inner ℝ u x = 0} := by
    intro v hv hv_C₀
    let Hv : Set (EuclideanSpace ℝ (Fin d)) := {x | inner ℝ v x = inner ℝ v p}
    have hHv : OMA.S_mo_41063.IsSupportingHyperplaneAt C p Hv := by
      refine ⟨v, inner ℝ v p, hv, rfl, rfl, fun y hy => ?_⟩
      have hy0 : y - p ∈ C₀ := by
        change p + (y - p) ∈ C
        simpa using hy
      have h1 := hv_C₀ (y - p) hy0
      rw [inner_sub_right] at h1
      linarith
    have hEq : Hv = H := hH_uniq Hv hHv
    ext x
    have hiff : p + x ∈ Hv ↔ p + x ∈ H := by rw [hEq]
    simp only [Hv, hH_eq, Set.mem_ofPred_eq, inner_add_right, hp_inner] at hiff
    change inner ℝ v x = 0 ↔ inner ℝ u x = 0
    constructor
    · intro h
      have h1 : inner ℝ v p + inner ℝ v x = inner ℝ v p := by linarith
      have h2 := hiff.mp h1
      linarith
    · intro h
      have h1 : a + inner ℝ u x = a := by linarith
      have h2 := hiff.mpr h1
      linarith
  have hratio_eq : ∀ r : ℝ, 0 < r →
      (MeasureTheory.volume (Metric.ball p r ∩ C)).toReal /
          (MeasureTheory.volume (Metric.ball p r)).toReal =
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal /
          (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    intro r hr
    have htr1 : MeasureTheory.volume (Metric.ball p r ∩ C) =
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ∩ C₀) := by
      have hpre : (fun x => p + x) ⁻¹' (Metric.ball p r ∩ C) = Metric.ball 0 r ∩ C₀ := by
        ext x
        simp [C₀, Metric.mem_ball, dist_eq_norm]
      rw [← hpre, MeasureTheory.measure_preimage_add]
    have htr2 : MeasureTheory.volume (Metric.ball p r) =
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
      have hpre : (fun x => p + x) ⁻¹' Metric.ball p r = Metric.ball 0 r := by
        ext x
        simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre, MeasureTheory.measure_preimage_add]
    rw [htr1, htr2]
    exact OMA.S_mo_41063.Proof.smul_ball_ratio C₀ hr
  have hhalf := OMA.S_mo_41063.Proof.half_ball_volume hu
  have hB_fin : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  have hB_pos : 0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne' hB_fin
  have hmono_r : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      {x : EuclideanSpace ℝ (Fin d) | r₂ • x ∈ C₀} ⊆ {x | r₁ • x ∈ C₀} := by
    intro r₁ r₂ hr₁ hr₁₂ x hx
    have hcomb : r₁ • x = (r₁ / r₂) • (r₂ • x) + (1 - r₁ / r₂) • (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ (lt_of_lt_of_le hr₁ hr₁₂).ne']
    change r₁ • x ∈ C₀
    rw [hcomb]
    exact hC₀_conv hx h0_mem (div_nonneg hr₁.le (lt_of_lt_of_le hr₁ hr₁₂).le)
      (sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le hr₁ hr₁₂)).mpr hr₁₂)) (add_sub_cancel _ _)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n => Metric.ball 0 1 ∩ {x | ((n + 1 : ℝ)⁻¹) • x ∈ C₀}
  have hS_mono : Monotone S := by
    intro m n hmn
    refine Set.inter_subset_inter_right _ (hmono_r (by positivity) ?_)
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsub_union : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | inner ℝ u x < 0} ⊆
      ⋃ n : ℕ, S n := by
    rintro x ⟨hxB, hxu⟩
    obtain ⟨t, ht, htx⟩ :=
      OMA.S_mo_41063.Proof.ray_enters_convex hC₀_closed hC₀_conv hC₀_int h0_mem hu hu_C₀ huniq0 hxu
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    refine Set.mem_iUnion.mpr ⟨n, hxB, ?_⟩
    have hinv_le : ((n + 1 : ℝ)⁻¹) ≤ t := by
      rw [← one_div]
      exact hn.le
    exact hmono_r (by positivity) hinv_le htx
  have htend_S : Filter.Tendsto (fun n => MeasureTheory.volume (S n)) Filter.atTop
      (nhds (MeasureTheory.volume (⋃ n : ℕ, S n))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hS_mono
  have hU_fin : MeasureTheory.volume (⋃ n : ℕ, S n) ≠ ⊤ :=
    ne_top_of_le_ne_top hB_fin (MeasureTheory.measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left))
  have htend_toReal : Filter.Tendsto (fun n => (MeasureTheory.volume (S n)).toReal) Filter.atTop
      (nhds (MeasureTheory.volume (⋃ n : ℕ, S n)).toReal) :=
    (ENNReal.continuousAt_toReal hU_fin).tendsto.comp htend_S
  have hU_ge : (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
        {x | inner ℝ u x < 0})).toReal ≤ (MeasureTheory.volume (⋃ n : ℕ, S n)).toReal :=
    ENNReal.toReal_mono hU_fin (MeasureTheory.measure_mono hsub_union)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htarget : 1 / 2 - ε <
      (MeasureTheory.volume (⋃ n : ℕ, S n)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    have hle : 1 / 2 ≤ (MeasureTheory.volume (⋃ n : ℕ, S n)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
      rw [← hhalf.1]
      exact div_le_div_of_nonneg_right hU_ge hB_pos.le
    linarith
  have htend_ratio : Filter.Tendsto
      (fun n => (MeasureTheory.volume (S n)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)
      Filter.atTop
      (nhds ((MeasureTheory.volume (⋃ n : ℕ, S n)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)) :=
    htend_toReal.div_const _
  obtain ⟨N, hN⟩ := (htend_ratio.eventually (Ioi_mem_nhds htarget)).exists
  have hN_pos : (0 : ℝ) < ((N + 1 : ℝ)⁻¹) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN_pos)] with r hr hrN
  rw [hratio_eq r hr, Real.dist_eq, abs_lt]
  have hlow : (MeasureTheory.volume (S N)).toReal ≤
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal := by
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top hB_fin (MeasureTheory.measure_mono Set.inter_subset_left))
    exact MeasureTheory.measure_mono (Set.inter_subset_inter_right _ (hmono_r hr hrN.le))
  have hhigh : (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal ≤
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | inner ℝ u x ≤ 0})).toReal := by
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top hB_fin (MeasureTheory.measure_mono Set.inter_subset_left))
    refine MeasureTheory.measure_mono (Set.inter_subset_inter_right _ fun x hx => ?_)
    have h1 := hu_C₀ (r • x) hx
    rw [inner_smul_right] at h1
    exact nonpos_of_mul_nonpos_right h1 hr
  have hratio_low : 1 / 2 - ε <
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    lt_of_lt_of_le hN (div_le_div_of_nonneg_right hlow hB_pos.le)
  have hratio_high :
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | r • x ∈ C₀})).toReal /
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤ 1 / 2 := by
    rw [← hhalf.2]
    exact div_le_div_of_nonneg_right hhigh hB_pos.le
  constructor <;> linarith
