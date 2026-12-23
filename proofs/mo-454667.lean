import OMAStatements.S_mo_454667

section Mo454667Frostman

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MO454667Frostman

open OMA.S_mo_454667

private def unitInterval : Set ℝ := Icc 0 1

private def intervalArc (a r : ℝ) : Set ℝ :=
  {x | x ∈ unitInterval ∧ ∃ k : ℤ, x + (k : ℝ) ∈ Icc a (a + r)}

private theorem measurableSet_intervalArc (a r : ℝ) : MeasurableSet (intervalArc a r) := by
  have he : intervalArc a r =
      unitInterval ∩ ⋃ k : ℤ, (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Icc a (a + r) := by
    ext x
    simp only [intervalArc, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
  rw [he]
  exact measurableSet_Icc.inter
    (MeasurableSet.iUnion fun _ ↦ (measurable_id.add_const _) measurableSet_Icc)

private theorem intervalArc_translate (a r : ℝ) (l : ℤ) :
    intervalArc (a + (l : ℝ)) r = intervalArc a r := by
  ext x
  constructor
  · rintro ⟨hx, k, hk⟩
    have h₁ := hk.1
    have h₂ := hk.2
    exact ⟨hx, k - l, by push_cast; exact ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hx, k, hk⟩
    have h₁ := hk.1
    have h₂ := hk.2
    exact ⟨hx, k + l, by push_cast; exact ⟨by linarith, by linarith⟩⟩

private theorem intervalArc_normalize (a r : ℝ) :
    ∃ b ∈ Ioc (0 : ℝ) 1, intervalArc a r = intervalArc b r := by
  refine ⟨a + ((1 - ⌈a⌉ : ℤ) : ℝ), ⟨?_, ?_⟩, (intervalArc_translate a r _).symm⟩
  · push_cast
    linarith [Int.ceil_lt_add_one a]
  · push_cast
    linarith [Int.le_ceil a]

private theorem intervalArc_subset_two_intervals {a r : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hr : r < 1) :
    intervalArc a r ⊆ Icc a (a + r) ∪ Icc (a - 1) (a + r - 1) := by
  rintro x ⟨hx, k, hk⟩
  have hx₁ := hx.1
  have hx₂ := hx.2
  have hk₁ := hk.1
  have hk₂ := hk.2
  have h0 : (0 : ℤ) ≤ k := by
    by_contra hn
    have ht : k ≤ -1 := by omega
    have htr : (k : ℝ) ≤ -1 := by exact_mod_cast ht
    linarith [ha.1]
  have h1 : k ≤ 1 := by
    by_contra hn
    have ht : 2 ≤ k := by omega
    have htr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
    linarith [ha.2]
  have h01 : k = 0 ∨ k = 1 := by omega
  rcases h01 with rfl | rfl
  · left
    simpa using hk
  · right
    norm_num at hk₁ hk₂
    exact ⟨by linarith, by linarith⟩

private def leftPreimage (a r : ℝ) : Set ℝ :=
  ((fun x : ℝ ↦ x / 2) ⁻¹' intervalArc a r) ∩ unitInterval

private def rightPreimage (a r : ℝ) : Set ℝ :=
  ((fun x : ℝ ↦ (1 + x) / 2) ⁻¹' intervalArc a r) ∩ unitInterval

private theorem left_right_preimage_disjoint (a : ℝ) {r : ℝ} (hr : r < 1 / 2) :
    Disjoint (leftPreimage a r) (rightPreimage a r) := by
  rw [Set.disjoint_left]
  intro x hx hy
  change ((x / 2) ∈ intervalArc a r) ∧ x ∈ unitInterval at hx
  change (((1 + x) / 2) ∈ intervalArc a r) ∧ x ∈ unitInterval at hy
  obtain ⟨k, hk⟩ := hx.1.2
  obtain ⟨l, hl⟩ := hy.1.2
  have hkl : (k : ℝ) - (l : ℝ) < 1 := by
    linarith [hk.2, hl.1]
  have hlk : (l : ℝ) - (k : ℝ) < 0 := by
    linarith [hl.2, hk.1]
  have hkl' : k - l < 1 := by exact_mod_cast hkl
  have hlk' : l - k < 0 := by exact_mod_cast hlk
  omega

private theorem left_right_preimage_union (a r : ℝ) :
    leftPreimage a r ∪ rightPreimage a r = intervalArc (2 * a) (2 * r) := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    · change x / 2 ∈ intervalArc a r ∧ x ∈ unitInterval at hx
      obtain ⟨k, hk⟩ := hx.1.2
      refine ⟨hx.2, 2 * k, ?_⟩
      constructor <;> push_cast
      · linarith [hk.1]
      · linarith [hk.2]
    · change (1 + x) / 2 ∈ intervalArc a r ∧ x ∈ unitInterval at hx
      obtain ⟨k, hk⟩ := hx.1.2
      refine ⟨hx.2, 2 * k + 1, ?_⟩
      constructor <;> push_cast
      · linarith [hk.1]
      · linarith [hk.2]
  · rintro ⟨hx, k, hk⟩
    have hx₁ := hx.1
    have hx₂ := hx.2
    have hk₁ := hk.1
    have hk₂ := hk.2
    rcases Int.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
    · left
      change x / 2 ∈ intervalArc a r ∧ x ∈ unitInterval
      refine ⟨⟨⟨by linarith, by linarith⟩, l, ?_⟩, hx⟩
      rw [hl] at hk₁ hk₂
      push_cast at hk₁ hk₂
      exact ⟨by linarith, by linarith⟩
    · right
      change (1 + x) / 2 ∈ intervalArc a r ∧ x ∈ unitInterval
      refine ⟨⟨⟨by linarith, by linarith⟩, l, ?_⟩, hx⟩
      rw [hl] at hk₁ hk₂
      push_cast at hk₁ hk₂
      exact ⟨by linarith, by linarith⟩

theorem fold_left_expands {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2))
    (hxy : x ≤ y) : y - x ≤ f y - f x := by
  obtain ⟨hmeas, hmap, hC, hzero, hhalf, hderiv⟩ := hf
  have hD : DifferentiableOn ℝ f (Icc 0 (1 / 2)) :=
    hC.differentiableOn (by norm_num)
  have hbound : ∀ z ∈ interior (Icc (0 : ℝ) (1 / 2)), 1 ≤ deriv f z := by
    intro z hz
    have hn : Icc (0 : ℝ) (1 / 2) ∈ 𝓝 z :=
      mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset
    rw [← derivWithin_of_mem_nhds hn]
    exact (hderiv z (interior_subset hz)).1.le
  simpa using (convex_Icc (0 : ℝ) (1 / 2)).mul_sub_le_image_sub_of_le_deriv
    hC.continuousOn (hD.mono interior_subset) hbound x hx y hy hxy

private theorem fold_preimage_interval_cover {f : ℝ → ℝ} (hf : IsFoldingMap f)
    (a r : ℝ) :
    ∃ u : ℝ, f ⁻¹' Icc a (a + r) ∩ unitInterval ⊆
      Icc u (u + r) ∪ Icc (1 - (u + r)) (1 - u) := by
  let A : Set ℝ := Icc (0 : ℝ) (1 / 2) ∩ f ⁻¹' Icc a (a + r)
  have hl : ∃ u : ℝ, A ⊆ Icc u (u + r) := by
    by_cases hA : A.Nonempty
    · have hB : BddBelow A := ⟨0, fun _ hx ↦ hx.1.1⟩
      refine ⟨sInf A, ?_⟩
      intro x hx
      refine ⟨csInf_le hB hx, ?_⟩
      have hlow : x - r ≤ sInf A := by
        apply le_csInf hA
        intro y hy
        by_cases hxy : y ≤ x
        · have hdiff := fold_left_expands hf hy.1 hx.1 hxy
          linarith [hx.2.2, hy.2.1]
        · linarith [hx.2.1, hx.2.2]
      linarith
    · exact ⟨0, fun x hx ↦ (hA ⟨x, hx⟩).elim⟩
  obtain ⟨u, hu⟩ := hl
  refine ⟨u, ?_⟩
  rintro x ⟨hfx, hx⟩
  by_cases hleft : x ≤ 1 / 2
  · exact Or.inl (hu ⟨⟨hx.1, hleft⟩, hfx⟩)
  · have hx' : 1 - x ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith⟩
    have he := (hf.2.2.2.2.2 (1 - x) hx').2
    rw [show 1 - (1 - x) = x by ring] at he
    have hfx' : f (1 - x) ∈ Icc a (a + r) := by
      rw [he]
      exact hfx
    have hu' := hu ⟨hx', hfx'⟩
    exact Or.inr ⟨by linarith [hu'.2], by linarith [hu'.1]⟩

private theorem supported_mass {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : μ unitIntervalᶜ = 0) (s : Set ℝ) :
    μ.real (s ∩ unitInterval) = μ.real s := by
  have hz : μ.real (s \ unitInterval) = 0 := by
    have hsub : s \ unitInterval ⊆ unitIntervalᶜ := fun _ hx ↦ hx.2
    simp [measureReal_def, measure_mono_null hsub h]
  have hh := measureReal_inter_add_sdiff (μ := μ) (s := s)
    (show MeasurableSet unitInterval from measurableSet_Icc)
  linarith

private noncomputable def arcMass (μ : Measure ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range fun a : ℝ ↦ μ.real (intervalArc a r))

private theorem arcMass_bddAbove (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    BddAbove (Set.range fun a : ℝ ↦ μ.real (intervalArc a r)) :=
  ⟨μ.real univ, by rintro _ ⟨a, rfl⟩; exact measureReal_mono (subset_univ _)⟩

private theorem measureReal_intervalArc_le {μ : Measure ℝ} [IsFiniteMeasure μ] (a r : ℝ) :
    μ.real (intervalArc a r) ≤ arcMass μ r :=
  le_csSup (arcMass_bddAbove μ r) ⟨a, rfl⟩

private theorem arcMass_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] (r : ℝ) :
    0 ≤ arcMass μ r :=
  measureReal_nonneg.trans (measureReal_intervalArc_le 0 r)

private theorem arcMass_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (r : ℝ) :
    arcMass μ r ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  calc
    μ.real (intervalArc a r) ≤ μ.real univ := measureReal_mono (subset_univ _)
    _ = 1 := by simp [measureReal_def]

private theorem measureReal_interval_le_arcMass {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : μ unitIntervalᶜ = 0) (a r : ℝ) :
    μ.real (Icc a (a + r)) ≤ arcMass μ r := by
  rw [← supported_mass h]
  apply le_trans (measureReal_mono ?_) (measureReal_intervalArc_le a r)
  rintro x ⟨hx, hxu⟩
  exact ⟨hxu, 0, by simpa using hx⟩

private theorem measureReal_fold_interval_preimage {f : ℝ → ℝ}
    (hf : IsFoldingMap f) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : μ unitIntervalᶜ = 0) (a r : ℝ) :
    μ.real (f ⁻¹' Icc a (a + r) ∩ unitInterval) ≤ 2 * arcMass μ r := by
  obtain ⟨u, hu⟩ := fold_preimage_interval_cover hf a r
  have h₁ := measureReal_interval_le_arcMass h u r
  have h₂ := measureReal_interval_le_arcMass h (1 - (u + r)) r
  rw [show 1 - (u + r) + r = 1 - u by ring] at h₂
  calc
    μ.real (f ⁻¹' Icc a (a + r) ∩ unitInterval) ≤
        μ.real (Icc u (u + r) ∪ Icc (1 - (u + r)) (1 - u)) := measureReal_mono hu
    _ ≤ μ.real (Icc u (u + r)) + μ.real (Icc (1 - (u + r)) (1 - u)) :=
      measureReal_union_le _ _
    _ ≤ 2 * arcMass μ r := by linarith

private theorem measureReal_fold_arc_preimage {f : ℝ → ℝ}
    (hf : IsFoldingMap f) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : μ unitIntervalᶜ = 0) (a : ℝ) {r : ℝ} (hr : r < 1) :
    μ.real (f ⁻¹' intervalArc a r ∩ unitInterval) ≤ 4 * arcMass μ r := by
  obtain ⟨b, hb, he⟩ := intervalArc_normalize a r
  rw [he]
  let S := f ⁻¹' Icc b (b + r) ∩ unitInterval
  let T := f ⁻¹' Icc (b - 1) ((b - 1) + r) ∩ unitInterval
  have hsub : f ⁻¹' intervalArc b r ∩ unitInterval ⊆ S ∪ T := by
    rintro x ⟨hfx, hx⟩
    have hfx' : f x ∈ Icc b (b + r) ∪ Icc (b - 1) (b + r - 1) :=
      intervalArc_subset_two_intervals hb hr hfx
    rcases hfx' with hfx' | hfx'
    · exact Or.inl ⟨hfx', hx⟩
    · rw [show b + r - 1 = (b - 1) + r by ring] at hfx'
      exact Or.inr ⟨hfx', hx⟩
  calc
    μ.real (f ⁻¹' intervalArc b r ∩ unitInterval) ≤ μ.real (S ∪ T) := measureReal_mono hsub
    _ ≤ μ.real S + μ.real T := measureReal_union_le _ _
    _ ≤ 4 * arcMass μ r := by
      have hs : μ.real S ≤ 2 * arcMass μ r := measureReal_fold_interval_preimage hf h b r
      have ht : μ.real T ≤ 2 * arcMass μ r := measureReal_fold_interval_preimage hf h (b - 1) r
      linarith

private theorem arc_stationary_mass {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hstat : IsStationary f p μ) (a : ℝ) {r : ℝ} (hr : r < 1 / 2) :
    μ.real (intervalArc a r) ≤ p / 2 * arcMass μ (2 * r) + (1 - p) * (4 * arcMass μ r) := by
  have hunit : μ unitIntervalᶜ = 0 := hstat.1
  have hR : MeasurableSet (rightPreimage a r) :=
    (measurable_const.add measurable_id |>.div_const _)
      (measurableSet_intervalArc a r) |>.inter measurableSet_Icc
  have hunion := measureReal_union (μ := μ) (left_right_preimage_disjoint a hr) hR
  rw [left_right_preimage_union] at hunion
  have hset := measurableSet_intervalArc a r
  have hm := congrArg (fun ν : Measure ℝ ↦ ν.real (intervalArc a r)) hstat.2
  change μ.real (intervalArc a r) =
    (ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ x / 2) +
      ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ (1 + x) / 2) +
      ENNReal.ofReal (1 - p) • μ.map f).real (intervalArc a r) at hm
  have hg0 : Measurable (fun x : ℝ ↦ x / 2) := measurable_id.div_const _
  have hg1 : Measurable (fun x : ℝ ↦ (1 + x) / 2) :=
    (measurable_const.add measurable_id).div_const _
  have hfinite (w : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
      (ENNReal.ofReal w • μ.map g) (intervalArc a r) ≠ ∞ := by
    rw [Measure.smul_apply, Measure.map_apply hg hset]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h₀ := hfinite (p / 2) _ hg0
  have h₁ := hfinite (p / 2) _ hg1
  have h₂ := hfinite (1 - p) _ hf.1
  have h₀₁ : (ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ x / 2) +
      ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ (1 + x) / 2)) (intervalArc a r) ≠ ∞ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.mpr ⟨h₀, h₁⟩
  rw [measureReal_add_apply h₀₁ h₂, measureReal_add_apply h₀ h₁] at hm
  have hp₂ : 0 ≤ p / 2 := by linarith [hp.1]
  have hpp : 0 ≤ 1 - p := by linarith [hp.2]
  simp only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hp₂,
    ENNReal.toReal_ofReal hpp, map_measureReal_apply hg0 hset,
    map_measureReal_apply hg1 hset, map_measureReal_apply hf.1 hset] at hm
  have hleft : μ.real ((fun x : ℝ ↦ x / 2) ⁻¹' intervalArc a r) =
      μ.real (leftPreimage a r) := (supported_mass hunit _).symm
  have hright : μ.real ((fun x : ℝ ↦ (1 + x) / 2) ⁻¹' intervalArc a r) =
      μ.real (rightPreimage a r) := (supported_mass hunit _).symm
  have hfold : μ.real (f ⁻¹' intervalArc a r) =
      μ.real (f ⁻¹' intervalArc a r ∩ unitInterval) := (supported_mass hunit _).symm
  rw [hleft, hright, hfold, ← mul_add, ← hunion] at hm
  rw [hm]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (measureReal_intervalArc_le _ _) (by linarith [hp.1]))
    (mul_le_mul_of_nonneg_left
      (measureReal_fold_arc_preimage hf hunit a (by linarith)) (by linarith [hp.2]))

private theorem arc_mass_two_step {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hstat : IsStationary f p μ)
    {r : ℝ} (hr : r < 1 / 2) :
    arcMass μ r ≤ (2 / 3) * arcMass μ (2 * r) := by
  have hs : arcMass μ r ≤ p / 2 * arcMass μ (2 * r) + (1 - p) * (4 * arcMass μ r) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨a, rfl⟩
    exact arc_stationary_mass hf hp hstat a hr
  have hpos : 0 < 4 * p - 3 := by linarith
  have hmul : (4 * p - 3) * arcMass μ r ≤ p / 2 * arcMass μ (2 * r) := by linarith
  have hcoeff : p / 2 ≤ (4 * p - 3) * (2 / 3) := by linarith
  have hmul' := mul_le_mul_of_nonneg_right hcoeff (arcMass_nonneg (μ := μ) (2 * r))
  have hmul'' : (4 * p - 3) * arcMass μ r ≤
      (4 * p - 3) * ((2 / 3) * arcMass μ (2 * r)) := by
    rw [← mul_assoc]
    exact hmul.trans hmul'
  exact (mul_le_mul_iff_of_pos_left hpos).mp hmul''

private theorem arc_mass_four_step {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hstat : IsStationary f p μ)
    {r : ℝ} (hr : r < 1 / 4) :
    arcMass μ r ≤ (1 / 2) * arcMass μ (4 * r) := by
  have hr₁ : r < 1 / 2 := by linarith
  have hr₂ : 2 * r < 1 / 2 := by linarith
  have h₁ := arc_mass_two_step hf hp hp' hstat hr₁
  have h₂ := arc_mass_two_step hf hp hp' hstat hr₂
  rw [show 2 * (2 * r) = 4 * r by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have hz := arcMass_nonneg (μ := μ) (4 * r)
  linarith

private theorem arc_mass_bound_at_scale {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {r : ℝ} (n : ℕ) (hsmall : ∀ k < n, (4 : ℝ) ^ k * r < 1 / 4) :
    arcMass μ r ≤ (1 / 2) ^ n := by
  induction n generalizing r with
  | zero =>
      simpa using arcMass_le_one (μ := μ) r
  | succ n ih =>
      have hr : r < 1 / 4 := by
        simpa using hsmall 0 (by omega)
      have hsmall' : ∀ k < n, (4 : ℝ) ^ k * (4 * r) < 1 / 4 := by
        intro k hk
        rw [← mul_assoc, ← pow_succ]
        exact hsmall (k + 1) (by omega)
      calc
        arcMass μ r ≤ (1 / 2) * arcMass μ (4 * r) :=
          arc_mass_four_step hf hp hp' hstat hr
        _ ≤ (1 / 2) * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_left (ih hsmall') (by norm_num)
        _ = (1 / 2) ^ (n + 1) := by rw [pow_succ, mul_comm]

private theorem arc_mass_sqrt_bound {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {r : ℝ} (hr : 0 < r) :
    arcMass μ r ≤ 2 * Real.sqrt r := by
  classical
  have hlarge : ∃ n : ℕ, 1 / 4 ≤ (4 : ℝ) ^ n * r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 4) / r) (show (1 : ℝ) < 4 by norm_num)
    exact ⟨n, (div_lt_iff₀ hr).mp hn |>.le⟩
  let n := Nat.find hlarge
  have hn : 1 / 4 ≤ (4 : ℝ) ^ n * r := Nat.find_spec hlarge
  have hsmall : ∀ k < n, (4 : ℝ) ^ k * r < 1 / 4 :=
    fun _ hk ↦ lt_of_not_ge (Nat.find_min hlarge hk)
  apply (arc_mass_bound_at_scale hf hp hp' hstat n hsmall).trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have he : ((1 / 2 : ℝ) ^ n) ^ 2 = 1 / (4 : ℝ) ^ n := by
    rw [pow_two, ← mul_pow]
    norm_num [div_pow]
  rw [he, mul_pow, Real.sq_sqrt hr.le, div_le_iff₀ (by positivity)]
  norm_num
  linarith

/-- A stationary law in the folding system has a uniform square-root bound
on ball masses when the probability of the fold is at most one sixteenth. -/
theorem stationary_ball_mass_le_sqrt {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball x r) ≤ 4 * Real.sqrt r := by
  have hsub : Metric.ball x r ∩ unitInterval ⊆ intervalArc (x - r) (2 * r) := by
    rintro y ⟨hy, hyu⟩
    have hd : |y - x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    refine ⟨hyu, 0, ?_⟩
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [← supported_mass hstat.1]
  have henlarge : Real.sqrt (2 * r) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hr.le]
    linarith
  calc
    μ.real (Metric.ball x r ∩ unitInterval) ≤ μ.real (intervalArc (x - r) (2 * r)) :=
      measureReal_mono hsub
    _ ≤ arcMass μ (2 * r) := measureReal_intervalArc_le _ _
    _ ≤ 2 * Real.sqrt (2 * r) := arc_mass_sqrt_bound hf hp hp' hstat (by positivity)
    _ ≤ 4 * Real.sqrt r := by linarith

theorem ae_ball_mass_positive (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ r > 0, 0 < μ.real (Metric.ball x r) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  intro r hr
  have hp := (Metric.nhds_basis_ball.mem_measureSupport (μ := μ)).mp hx r hr
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

theorem stationary_dimension_ge_half {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {d : ℝ} (hd : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ ↦ Real.log (μ.real (Metric.ball x r)) / Real.log r)
        (𝓝[>] 0) (𝓝 d)) :
    1 / 2 ≤ d := by
  have hdiv : Tendsto (fun r : ℝ ↦ Real.log 4 / Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  have hcomp : Tendsto (fun r : ℝ ↦ 1 / 2 + Real.log 4 / Real.log r)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add hdiv
  have hAE : ∀ᵐ x ∂μ, 1 / 2 ≤ d := by
    filter_upwards [hd, ae_ball_mass_positive μ] with x hxd hxpos
    apply le_of_tendsto_of_tendsto hcomp hxd
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hlt] with r hr hr₁
    have hlog : Real.log r < 0 := Real.log_neg hr hr₁
    apply (le_div_iff_of_neg hlog).mpr
    calc
      Real.log (μ.real (Metric.ball x r)) ≤ Real.log (4 * Real.sqrt r) :=
        Real.log_le_log (hxpos r hr) (stationary_ball_mass_le_sqrt hf hp hp' hstat x hr)
      _ = (1 / 2 + Real.log 4 / Real.log r) * Real.log r := by
        rw [Real.log_mul (by norm_num) (Real.sqrt_pos_of_pos hr).ne', Real.log_sqrt hr.le]
        field_simp [hlog.ne]
        ring
  exact hAE.exists.choose_spec

/-- A stationary point has small probability of being near a fold boundary. -/
theorem stationary_breakpoint_mass_le_sqrt {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball 0 r ∪ Metric.ball (1 / 2) r ∪ Metric.ball 1 r) ≤ 12 * Real.sqrt r := by
  have ha := stationary_ball_mass_le_sqrt hf hp hp' hstat 0 hr
  have hb := stationary_ball_mass_le_sqrt hf hp hp' hstat (1 / 2) hr
  have hc := stationary_ball_mass_le_sqrt hf hp hp' hstat 1 hr
  have hab := measureReal_union_le (μ := μ) (Metric.ball 0 r) (Metric.ball (1 / 2) r)
  have habc := measureReal_union_le (μ := μ)
    (Metric.ball 0 r ∪ Metric.ball (1 / 2) r) (Metric.ball 1 r)
  linarith

end MO454667Frostman

end Mo454667Frostman

section Mo454667Geometry

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MO454667Geometry

open OMA.S_mo_454667

/-- A monotone branch sends an open interval to the open interval between
the two images of its endpoints. -/
theorem image_Ioo_branch {F : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hF : ContinuousOn F (Icc l r))
    (hmono : StrictMonoOn F (Icc l r) ∨ StrictAntiOn F (Icc l r)) :
    F '' Ioo l r = Ioo (min (F l) (F r)) (max (F l) (F r)) := by
  rcases hmono with hm | hm
  · have h := hm.monotoneOn (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
    rw [min_eq_left h, max_eq_right h, hF.image_Ioo_of_strictMonoOn hlr hm]
  · have h := hm.antitoneOn (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
    rw [min_eq_right h, max_eq_left h, hF.image_Ioo_of_strictAntiOn hlr hm]

/-- The logarithmic change of an endpoint distance differs from the
logarithmic derivative at the center by at most its Lipschitz error. -/
theorem log_endpoint_step {F D : ℝ → ℝ} {a b x y : ℝ} {K : ℝ≥0}
    (hF : ContinuousOn F (Icc a b))
    (hF' : ∀ z ∈ Ioo a b, DifferentiableAt ℝ F z ∧ |deriv F z| = D z)
    (hpos : ∀ z ∈ Icc a b, 0 < D z)
    (hlog : LipschitzOnWith K (fun z ↦ Real.log (D z)) (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≠ y) :
    |Real.log |F y - F x| - Real.log |y - x| - Real.log (D x)| ≤ (K : ℝ) * |y - x| := by
  let l := min x y
  let r := max x y
  have hlr : l < r := min_lt_max.mpr hxy
  have hl : l ∈ Icc a b := min_rec' (· ∈ Icc a b) hx hy
  have hr : r ∈ Icc a b := max_rec' (· ∈ Icc a b) hx hy
  have hs : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1 hr.2
  have ht : Ioo l r ⊆ Ioo a b := Ioo_subset_Ioo hl.1 hr.2
  have hdiff : DifferentiableOn ℝ F (Ioo l r) :=
    fun z hz ↦ (hF' z (ht hz)).1.differentiableWithinAt
  obtain ⟨z, hz, hderiv⟩ := exists_deriv_eq_slope F hlr (hF.mono hs) hdiff
  have hz' : z ∈ Icc a b := hs (Ioo_subset_Icc_self hz)
  have hlength : |y - x| = r - l := by
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), show r = y from max_eq_right h,
        show l = x from min_eq_left h]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), show r = x from max_eq_left h,
        show l = y from min_eq_right h]
      ring
  have himage : |F y - F x| = |F r - F l| := by
    rcases le_total x y with h | h
    · rw [show r = y from max_eq_right h, show l = x from min_eq_left h]
    · rw [show r = x from max_eq_left h, show l = y from min_eq_right h, abs_sub_comm]
  have hzdist : |z - x| ≤ |y - x| := by
    have hx₁ : l ≤ x := min_le_left _ _
    have hx₂ : x ≤ r := le_max_left _ _
    rw [hlength, abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hslope := congrArg abs hderiv
  rw [abs_div, abs_of_pos (sub_pos.mpr hlr), (hF' z (ht hz)).2] at hslope
  have hmul : |F y - F x| = D z * |y - x| := by
    rw [himage, hlength, (eq_div_iff (sub_ne_zero.mpr hlr.ne')).mp hslope]
  have hLip := hlog.dist_le_mul z hz' x hx
  rw [Real.dist_eq, Real.dist_eq] at hLip
  have hlogmul := Real.log_mul (hpos z hz').ne' (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)).ne'
  rw [hmul, hlogmul, add_sub_cancel_right]
  exact hLip.trans (mul_le_mul_of_nonneg_left hzdist K.coe_nonneg)

/-- Summing the endpoint errors along a path gives a bound proportional
to the number of steps and the maximal intermediate endpoint distance. -/
theorem accumulate_log_endpoint_errors (a d : ℕ → ℝ) (K R : ℝ) (n : ℕ)
    (h : ∀ j < n, |a (j + 1) - a j - d j| ≤ K * R) :
    |a n - a 0 - ∑ j ∈ Finset.range n, d j| ≤ n * K * R := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast := h n (by omega)
    have hprev := ih (fun j hj ↦ h j (by omega))
    rw [Finset.sum_range_succ]
    have hsplit : a (n + 1) - a 0 - ((∑ j ∈ Finset.range n, d j) + d n) =
        (a n - a 0 - ∑ j ∈ Finset.range n, d j) + (a (n + 1) - a n - d n) := by ring
    rw [hsplit]
    calc
      _ ≤ |a n - a 0 - ∑ j ∈ Finset.range n, d j| + |a (n + 1) - a n - d n| :=
        abs_add_le _ _
      _ ≤ n * K * R + K * R := add_le_add hprev hlast
      _ = ↑(n + 1) * K * R := by push_cast; ring

private def leftInterval : Set ℝ := Icc 0 (1 / 2)

private def foldingReflection (x : ℝ) : ℝ := max 0 (min x (1 - x))

private theorem foldingReflection_maps_left : MapsTo foldingReflection univ leftInterval := by
  intro x _
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  by_cases hx : x ≤ 1 / 2
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (by linarith)

private theorem foldingReflection_left {x : ℝ} (hx : x ∈ leftInterval) :
    foldingReflection x = x := by
  unfold foldingReflection
  rw [min_eq_left (by linarith [hx.2]), max_eq_right hx.1]

private theorem foldingReflection_right {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    foldingReflection x = 1 - x := by
  unfold foldingReflection
  rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]

private theorem foldingReflection_lipschitz : LipschitzWith 1 foldingReflection := by
  have hsub : LipschitzWith 1 (fun x : ℝ ↦ 1 - x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show 1 - x - (1 - y) = y - x by ring, abs_sub_comm]
  unfold foldingReflection
  simpa using (LipschitzWith.id.min hsub).const_max (0 : ℝ)

/-- A globally defined positive derivative magnitude for the folding map.
On each open branch it is the absolute value of the derivative. -/
noncomputable def foldingDerivativeMagnitude (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin f leftInterval (foldingReflection x)

theorem foldingDerivativeMagnitude_gt_one {f : ℝ → ℝ} (hf : IsFoldingMap f) (x : ℝ) :
    1 < foldingDerivativeMagnitude f x :=
  (hf.2.2.2.2.2 _ (foldingReflection_maps_left (mem_univ x))).1

theorem fold_hasDerivAt_left {f : ℝ → ℝ} (hf : IsFoldingMap f) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : HasDerivAt f (foldingDerivativeMagnitude f x) x := by
  have hxs : x ∈ leftInterval := Ioo_subset_Icc_self hx
  have hn : leftInterval ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hD : DifferentiableAt ℝ f x :=
    (hf.2.2.1.differentiableOn (by norm_num) x hxs).differentiableAt hn
  rw [foldingDerivativeMagnitude, foldingReflection_left hxs, derivWithin_of_mem_nhds hn]
  exact hD.hasDerivAt

theorem fold_hasDerivAt_right {f : ℝ → ℝ} (hf : IsFoldingMap f) {x : ℝ}
    (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : HasDerivAt f (-foldingDerivativeMagnitude f x) x := by
  have hx' : 1 - x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd := fold_hasDerivAt_left hf hx'
  have hd' : foldingDerivativeMagnitude f (1 - x) = foldingDerivativeMagnitude f x := by
    simp only [foldingDerivativeMagnitude, foldingReflection_left (Ioo_subset_Icc_self hx'),
      foldingReflection_right (Ioo_subset_Icc_self hx)]
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hgs : (fun y : ℝ ↦ f y) =ᶠ[𝓝 x] fun y ↦ f (1 - y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy' : 1 - y ∈ leftInterval := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he := (hf.2.2.2.2.2 _ hy').2
    rw [show 1 - (1 - y) = y by ring] at he
    exact he.symm
  have hc := (hd.comp x hsub).congr_of_eventuallyEq hgs
  simpa only [hd', mul_neg, mul_one] using hc

theorem fold_strictMonoOn_left {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    StrictMonoOn f (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h := MO454667Frostman.fold_left_expands hf hx hy hxy.le
  linarith

theorem fold_strictAntiOn_right {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    StrictAntiOn f (Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : 1 - x ∈ leftInterval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ leftInterval := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := fold_strictMonoOn_left hf hy' hx' (by linarith)
  have hxe := (hf.2.2.2.2.2 _ hx').2
  have hye := (hf.2.2.2.2.2 _ hy').2
  rw [show 1 - (1 - x) = x by ring] at hxe
  rw [show 1 - (1 - y) = y by ring] at hye
  simpa [hxe, hye] using h

private theorem log_lipschitzOn_Ici_one : LipschitzOnWith 1 Real.log (Ici 1) := by
  apply (convex_Ici (1 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (Real.hasDerivAt_log hx'.ne').differentiableAt
  · intro x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [(Real.hasDerivAt_log hx'.ne').deriv]
    exact_mod_cast (show ‖x⁻¹‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx'.le)]
      exact inv_le_one_of_one_le₀ hx)

theorem exists_lipschitz_folding_derivative {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)) := by
  have hu : UniqueDiffOn ℝ leftInterval := uniqueDiffOn_Icc (by norm_num)
  have hC : ContDiffOn ℝ 1 (derivWithin f leftInterval) leftInterval :=
    hf.2.2.1.derivWithin hu (by norm_num)
  obtain ⟨K, hK⟩ := hC.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hD : LipschitzWith K (foldingDerivativeMagnitude f) := by
    have hcomp := hK.comp foldingReflection_lipschitz.lipschitzOnWith foldingReflection_maps_left
    unfold foldingDerivativeMagnitude
    simpa [Function.comp_def, lipschitzOnWith_univ] using hcomp
  have hmap : MapsTo (foldingDerivativeMagnitude f) univ (Ici 1) :=
    fun x _ ↦ (foldingDerivativeMagnitude_gt_one hf x).le
  have hcomp := log_lipschitzOn_Ici_one.comp hD.lipschitzOnWith hmap
  exact ⟨K, by simpa [Function.comp_def, lipschitzOnWith_univ] using hcomp⟩

theorem exists_folding_lipschitz_constant {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    ∃ L : ℝ≥0, 2 ≤ L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      ∀ x : ℝ, foldingDerivativeMagnitude f x ≤ L := by
  have hu : UniqueDiffOn ℝ leftInterval := uniqueDiffOn_Icc (by norm_num)
  have hcont : ContinuousOn (derivWithin f leftInterval) leftInterval :=
    hf.2.2.1.continuousOn_derivWithin hu (by norm_num)
  have hcompact : IsCompact ((derivWithin f leftInterval) '' leftInterval) :=
    isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨B, hB⟩ := hcompact.bddAbove
  have hbd (x : ℝ) : foldingDerivativeMagnitude f x ≤ B :=
    hB ⟨foldingReflection x, foldingReflection_maps_left (mem_univ x), rfl⟩
  obtain ⟨K, hK⟩ := hf.2.2.1.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  let L : ℝ≥0 := max 2 (max K B.toNNReal)
  have hK' : K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B.toNNReal ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hmaps : MapsTo foldingReflection (Icc 0 1) leftInterval :=
    foldingReflection_maps_left.mono_left (subset_univ _)
  have hcomp : LipschitzOnWith K (f ∘ foldingReflection) (Icc 0 1) := by
    simpa using hK.comp foldingReflection_lipschitz.lipschitzOnWith hmaps
  have hcongr : EqOn (f ∘ foldingReflection) f (Icc 0 1) := by
    intro x hx
    by_cases hxl : x ≤ 1 / 2
    · simp [foldingReflection_left (show x ∈ leftInterval from ⟨hx.1, hxl⟩)]
    · have hxr : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨not_le.mp hxl |>.le, hx.2⟩
      have hx' : 1 - x ∈ leftInterval := ⟨by linarith [hx.2], by linarith [hxr.1]⟩
      have he := (hf.2.2.2.2.2 _ hx').2
      rw [show 1 - (1 - x) = x by ring] at he
      simpa only [Function.comp_apply, foldingReflection_right hxr] using he
  refine ⟨L, le_max_left _ _, ?_, ?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have hs := hcomp.dist_le_mul x hx y hy
    rw [hcongr hx, hcongr hy] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK') dist_nonneg)
  · intro x
    exact (hbd x).trans ((Real.le_coe_toNNReal _).trans (by exact_mod_cast hB'))

end MO454667Geometry

end Mo454667Geometry

section Mo454667Model

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MO454667Model

open OMA.S_mo_454667 MO454667Geometry

abbrev UnitInterval := Icc (0 : ℝ) 1

noncomputable def realMap (f : ℝ → ℝ) (i : Fin 3) : ℝ → ℝ :=
  ![fun x ↦ x / 2, fun x ↦ (1 + x) / 2, f] i

noncomputable def mapLipschitzConstant (L : ℝ≥0) (i : Fin 3) : ℝ≥0 :=
  ![1 / 2, 1 / 2, L] i

noncomputable def mapDerivativeMagnitude (f : ℝ → ℝ) (i : Fin 3) : ℝ → ℝ :=
  ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, foldingDerivativeMagnitude f] i

theorem realMap_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) (i : Fin 3) :
    Measurable (realMap f i) := by
  fin_cases i
  · exact measurable_id.div_const _
  · exact (measurable_const.add measurable_id).div_const _
  · exact hf.1

theorem realMap_mapsTo_unit {f : ℝ → ℝ} (hf : IsFoldingMap f) (i : Fin 3) :
    MapsTo (realMap f i) UnitInterval UnitInterval := by
  fin_cases i
  · intro x hx
    change x / 2 ∈ UnitInterval
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    change (1 + x) / 2 ∈ UnitInterval
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact hf.2.1

noncomputable def intervalMap (f : ℝ → ℝ) (hf : IsFoldingMap f) (i : Fin 3)
    (x : UnitInterval) : UnitInterval :=
  ⟨realMap f i x, realMap_mapsTo_unit hf i x.property⟩

theorem intervalMap_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) (i : Fin 3) :
    Measurable (intervalMap f hf i) :=
  ((realMap_measurable hf i).comp measurable_subtype_coe).subtype_mk

theorem intervalMap_joint_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    Measurable (fun z : UnitInterval × Fin 3 ↦ intervalMap f hf z.2 z.1) :=
  measurable_from_prod_countable_left (intervalMap_measurable hf)

theorem realMap_lipschitzOn {f : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) (i : Fin 3) :
    LipschitzOnWith (mapLipschitzConstant L i) (realMap f i) UnitInterval := by
  fin_cases i
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist (x / 2) (y / 2) ≤ (((1 / 2 : ℝ≥0)) : ℝ) * dist x y
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div]
    norm_num
    linarith
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist ((1 + x) / 2) ((1 + y) / 2) ≤ (((1 / 2 : ℝ≥0)) : ℝ) * dist x y
    rw [Real.dist_eq, Real.dist_eq, show (1 + x) / 2 - (1 + y) / 2 = (x - y) / 2 by ring,
      abs_div]
    norm_num
    linarith
  · exact hL

theorem intervalMap_lipschitz {f : ℝ → ℝ} (hf : IsFoldingMap f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) (i : Fin 3) :
    LipschitzWith (mapLipschitzConstant L i) (intervalMap f hf i) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  exact (realMap_lipschitzOn hL i).dist_le_mul _ x.property _ y.property

theorem mapDerivativeMagnitude_pos {f : ℝ → ℝ} (hf : IsFoldingMap f) (i : Fin 3) (x : ℝ) :
    0 < mapDerivativeMagnitude f i x := by
  fin_cases i
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (0 : ℝ) < 1 / 2
    norm_num
  · exact zero_lt_one.trans (foldingDerivativeMagnitude_gt_one hf x)

theorem log_mapDerivativeMagnitude_lipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x))) (i : Fin 3) :
    LipschitzWith K (fun x ↦ Real.log (mapDerivativeMagnitude f i x)) := by
  fin_cases i
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (Real.log (1 / 2)) (Real.log (1 / 2)) ≤ (K : ℝ) * dist x y
    simpa only [dist_self] using mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := y))
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (Real.log (1 / 2)) (Real.log (1 / 2)) ≤ (K : ℝ) * dist x y
    simpa only [dist_self] using mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := y))
  · exact hK

noncomputable def symbolLaw (p : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (p / 2) • Measure.dirac 0 + ENNReal.ofReal (p / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - p) • Measure.dirac 2

theorem symbolLaw_probability {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (symbolLaw p) := by
  constructor
  have h₁ : 0 ≤ p / 2 := by linarith [hp.1]
  have h₂ : 0 ≤ 1 - p := by linarith [hp.2]
  simp only [symbolLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h₁ h₁, ← ENNReal.ofReal_add (add_nonneg h₁ h₁) h₂]
  rw [show p / 2 + p / 2 + (1 - p) = 1 by ring, ENNReal.ofReal_one]

theorem lintegral_symbolLaw (p : ℝ) (u : Fin 3 → ℝ≥0∞) :
    ∫⁻ i, u i ∂symbolLaw p =
      ENNReal.ofReal (p / 2) * u 0 + ENNReal.ofReal (p / 2) * u 1 +
        ENNReal.ofReal (1 - p) * u 2 := by
  have hu : Measurable u := measurable_of_finite _
  simp [symbolLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hu]

noncomputable def intervalLaw (μ : Measure ℝ) : Measure UnitInterval :=
  μ.comap ((↑) : UnitInterval → ℝ)

theorem intervalLaw_map {μ : Measure ℝ} (hunit : μ UnitIntervalᶜ = 0) :
    (intervalLaw μ).map ((↑) : UnitInterval → ℝ) = μ := by
  unfold intervalLaw
  rw [map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem (s := UnitInterval) hunit

theorem intervalLaw_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hunit : μ UnitIntervalᶜ = 0) : IsProbabilityMeasure (intervalLaw μ) := by
  constructor
  have h := congrArg (fun ν : Measure ℝ ↦ ν univ) (intervalLaw_map hunit)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at h
  simpa using h

theorem intervalLaw_stationary {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hstat : IsStationary f p μ) :
    ((intervalLaw μ).prod (symbolLaw p)).map
        (fun z : UnitInterval × Fin 3 ↦ intervalMap f hf z.2 z.1) = intervalLaw μ := by
  let _ := symbolLaw_probability hp
  let _ := intervalLaw_probability hstat.1
  apply (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).map_injective
  rw [intervalLaw_map hstat.1, Measure.map_map measurable_subtype_coe (intervalMap_joint_measurable hf)]
  ext E hE
  rw [Measure.map_apply (measurable_subtype_coe.comp (intervalMap_joint_measurable hf)) hE,
    Measure.prod_apply_symm ((measurable_subtype_coe.comp (intervalMap_joint_measurable hf)) hE)]
  have hs (i : Fin 3) :
      intervalLaw μ ((fun x : UnitInterval ↦ (x, i)) ⁻¹'
        (((↑) : UnitInterval → ℝ) ∘ fun z : UnitInterval × Fin 3 ↦ intervalMap f hf z.2 z.1)
          ⁻¹' E) = μ (realMap f i ⁻¹' E) := by
    change intervalLaw μ (((↑) : UnitInterval → ℝ) ⁻¹' (realMap f i ⁻¹' E)) = _
    rw [← Measure.map_apply measurable_subtype_coe ((realMap_measurable hf i) hE),
      intervalLaw_map hstat.1]
  simp_rw [hs]
  rw [lintegral_symbolLaw]
  have hm := congrArg (fun ν : Measure ℝ ↦ ν E) hstat.2
  have hg₀ : Measurable (fun x : ℝ ↦ x / 2) := realMap_measurable hf 0
  have hg₁ : Measurable (fun x : ℝ ↦ (1 + x) / 2) := realMap_measurable hf 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hg₀ hE, Measure.map_apply hg₁ hE,
    Measure.map_apply hf.1 hE] at hm
  exact hm.symm

theorem intervalLaw_measurePreserving_val {μ : Measure ℝ} (hunit : μ UnitIntervalᶜ = 0) :
    MeasurePreserving ((↑) : UnitInterval → ℝ) (intervalLaw μ) μ :=
  ⟨measurable_subtype_coe, intervalLaw_map hunit⟩

noncomputable def symbolWeight (p : ℝ) (i : Fin 3) : ℝ :=
  ![p / 2, p / 2, 1 - p] i

theorem symbolLaw_singleton (p : ℝ) (i : Fin 3) :
    symbolLaw p {i} = ENNReal.ofReal (symbolWeight p i) := by
  fin_cases i <;> simp [symbolLaw, symbolWeight, Measure.add_apply, Measure.smul_apply,
    Set.indicator]

theorem mapLipschitzConstant_pos {L : ℝ≥0} (hL : 0 < L) (i : Fin 3) :
    0 < mapLipschitzConstant L i := by
  fin_cases i
  · change (0 : ℝ≥0) < 1 / 2
    norm_num
  · change (0 : ℝ≥0) < 1 / 2
    norm_num
  · exact hL

theorem mapDerivativeMagnitude_le {f : ℝ → ℝ} {L : ℝ≥0}
    (hL : ∀ x, foldingDerivativeMagnitude f x ≤ L) (i : Fin 3) (x : ℝ) :
    mapDerivativeMagnitude f i x ≤ mapLipschitzConstant L i := by
  fin_cases i
  · change (1 / 2 : ℝ) ≤ (((1 / 2 : ℝ≥0)) : ℝ)
    norm_num
  · change (1 / 2 : ℝ) ≤ (((1 / 2 : ℝ≥0)) : ℝ)
    norm_num
  · exact hL x

theorem mean_lipschitz_lt_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {L : ℝ≥0}
    (hsmall : (1 - p) * (L : ℝ) < 1 / 2) :
    (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1 := by
  have hp₁ : 0 ≤ p / 2 := by linarith [hp.1]
  have hp₂ : 0 ≤ 1 - p := by linarith [hp.2]
  rw [lintegral_symbolLaw]
  change ENNReal.ofReal (p / 2) * ↑(1 / 2 : ℝ≥0) +
      ENNReal.ofReal (p / 2) * ↑(1 / 2 : ℝ≥0) + ENNReal.ofReal (1 - p) * ↑L < _
  simp only [← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [← ENNReal.ofReal_mul hp₁, ← ENNReal.ofReal_mul hp₂,
    ← ENNReal.ofReal_add (mul_nonneg hp₁ (by norm_num)) (mul_nonneg hp₁ (by norm_num)),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hp₂ L.coe_nonneg), ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
  linarith [hp.2]

theorem exists_near_one_contractivity {L : ℝ≥0} (hL : 2 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Icc (0 : ℝ) 1, 1 - p < ε →
      15 / 16 ≤ p ∧ (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := by linarith
  refine ⟨min (1 / 16) ((1 / 2) / (L : ℝ)), lt_min (by norm_num) (by positivity), ?_⟩
  intro p hp hnear
  have hleft := hnear.trans_le (min_le_left _ _)
  have hright := hnear.trans_le (min_le_right _ _)
  exact ⟨by linarith, mean_lipschitz_lt_one hp ((lt_div_iff₀ hLpos).mp hright)⟩

end MO454667Model

end Mo454667Model

section Mo454667Path

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace MO454667Path

open OMA.S_mo_454667 MO454667Geometry

/-- The properties of a single branch needed for the interval distortion argument. -/
structure IntervalBranch (g d : ℝ → ℝ) (K : ℝ≥0) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn g (Icc a b)
  strictMono_or_anti : StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)
  deriv_eq : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x ∧ |deriv g x| = d x
  d_pos : ∀ x ∈ Icc a b, 0 < d x
  log_lipschitz : LipschitzOnWith K (fun x ↦ Real.log (d x)) (Icc a b)

theorem affine_interval_branch (c : ℝ) (K : ℝ≥0) :
    IntervalBranch (fun x : ℝ ↦ (c + x) / 2) (fun _ ↦ 1 / 2) K 0 1 := by
  refine ⟨(by fun_prop), Or.inl ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    linarith
  · intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ (c + y) / 2) (1 / 2) x := by
      simpa only [id_eq] using ((hasDerivAt_id x).const_add c).div_const (2 : ℝ)
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  · intro x hx
    norm_num
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [dist_self] using mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := y))

theorem fold_interval_branch_left {f : ℝ → ℝ} (hf : IsFoldingMap f) {K : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x))) :
    IntervalBranch f (foldingDerivativeMagnitude f) K 0 (1 / 2) := by
  refine ⟨hf.2.2.1.continuousOn, Or.inl (fold_strictMonoOn_left hf), ?_, ?_, hK.lipschitzOnWith⟩
  · intro x hx
    have hd := fold_hasDerivAt_left hf hx
    exact ⟨hd.differentiableAt, by
      rw [hd.deriv, abs_of_pos (zero_lt_one.trans (foldingDerivativeMagnitude_gt_one hf x))]⟩
  · intro x hx
    exact zero_lt_one.trans (foldingDerivativeMagnitude_gt_one hf x)

theorem fold_interval_branch_right {f : ℝ → ℝ} (hf : IsFoldingMap f) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : LipschitzOnWith L f (Icc 0 1)) :
    IntervalBranch f (foldingDerivativeMagnitude f) K (1 / 2) 1 := by
  refine ⟨hL.continuousOn.mono (Icc_subset_Icc (by norm_num) le_rfl),
    Or.inr (fold_strictAntiOn_right hf), ?_, ?_, hK.lipschitzOnWith⟩
  · intro x hx
    have hd := fold_hasDerivAt_right hf hx
    exact ⟨hd.differentiableAt, by
      rw [hd.deriv, abs_neg, abs_of_pos (zero_lt_one.trans (foldingDerivativeMagnitude_gt_one hf x))]⟩
  · intro x hx
    exact zero_lt_one.trans (foldingDerivativeMagnitude_gt_one hf x)

def orbitPoint (g : ℕ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => g n (orbitPoint g x n)

theorem orbitPoint_mem {g : ℕ → ℝ → ℝ} {x : ℝ} {s : Set ℝ}
    (hx : x ∈ s) (hmap : ∀ n, MapsTo (g n) s s) :
    ∀ n, orbitPoint g x n ∈ s := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact hmap n ih

theorem orbitPoint_dist_le_prod {g : ℕ → ℝ → ℝ} {L : ℕ → ℝ≥0} {x y : ℝ} {s : Set ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hmap : ∀ n, MapsTo (g n) s s)
    (hLip : ∀ n, LipschitzOnWith (L n) (g n) s) (n : ℕ) :
    dist (orbitPoint g x n) (orbitPoint g y n) ≤
      (∏ j ∈ Finset.range n, (L j : ℝ)) * dist x y := by
  induction n with
  | zero => simp [orbitPoint]
  | succ n ih =>
      rw [orbitPoint, orbitPoint, Finset.prod_range_succ]
      calc
        _ ≤ (L n : ℝ) * dist (orbitPoint g x n) (orbitPoint g y n) :=
          (hLip n).dist_le_mul _ (orbitPoint_mem hx hmap n) _ (orbitPoint_mem hy hmap n)
        _ ≤ (L n : ℝ) * ((∏ j ∈ Finset.range n, (L j : ℝ)) * dist x y) :=
          mul_le_mul_of_nonneg_left ih (L n).coe_nonneg
        _ = _ := by ring

def orbitInterval (g : ℕ → ℝ → ℝ) (u v : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (min (orbitPoint g u n) (orbitPoint g v n)) (max (orbitPoint g u n) (orbitPoint g v n))

private theorem min_mem_Icc {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    min u v ∈ Icc a b := min_rec' (· ∈ Icc a b) hu hv

private theorem max_mem_Icc {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    max u v ∈ Icc a b := max_rec' (· ∈ Icc a b) hu hv

theorem orbitInterval_step {g D : ℕ → ℝ → ℝ} {K : ℝ≥0} {a b u v : ℝ} {j : ℕ}
    (h : IntervalBranch (g j) (D j) K a b)
    (hu : orbitPoint g u j ∈ Icc a b) (hv : orbitPoint g v j ∈ Icc a b) :
    g j '' orbitInterval g u v j = orbitInterval g u v (j + 1) := by
  let u' := orbitPoint g u j
  let v' := orbitPoint g v j
  have hsub : Icc (min u' v') (max u' v') ⊆ Icc a b :=
    Icc_subset_Icc (min_mem_Icc hu hv).1 (max_mem_Icc hu hv).2
  change g j '' Ioo (min u' v') (max u' v') =
    Ioo (min (g j u') (g j v')) (max (g j u') (g j v'))
  rw [image_Ioo_branch (min_le_max) (h.continuousOn.mono hsub)
    (h.strictMono_or_anti.imp (fun hm ↦ hm.mono hsub) (fun hm ↦ hm.mono hsub))]
  rcases le_total u' v' with huv | huv
  · rw [min_eq_left huv, max_eq_right huv]
  · rw [min_eq_right huv, max_eq_left huv, min_comm (g j v'), max_comm (g j v')]

theorem orbitInterval_trace {g D : ℕ → ℝ → ℝ} {K : ℝ≥0} {u v x : ℝ} {n : ℕ}
    (hx : x ∈ Ioo (min u v) (max u v))
    (hbranch : ∀ j < n, ∃ a b, IntervalBranch (g j) (D j) K a b ∧
      orbitPoint g u j ∈ Icc a b ∧ orbitPoint g v j ∈ Icc a b) :
    ∀ j ≤ n, orbitPoint g x j ∈ orbitInterval g u v j := by
  intro j
  induction j with
  | zero => intro _; exact hx
  | succ j ih =>
      intro hj
      obtain ⟨a, b, h, hu, hv⟩ := hbranch j (by omega)
      rw [← orbitInterval_step h hu hv]
      exact ⟨orbitPoint g x j, ih (by omega), rfl⟩

theorem orbit_endpoint_log_distortion {g D : ℕ → ℝ → ℝ} {K : ℝ≥0}
    {x y R : ℝ} {n : ℕ}
    (hbranch : ∀ j < n, ∃ a b, IntervalBranch (g j) (D j) K a b ∧
      orbitPoint g x j ∈ Icc a b ∧ orbitPoint g y j ∈ Icc a b)
    (hne : ∀ j < n, orbitPoint g x j ≠ orbitPoint g y j)
    (hsmall : ∀ j < n, dist (orbitPoint g y j) (orbitPoint g x j) ≤ R) :
    |Real.log (dist (orbitPoint g y n) (orbitPoint g x n)) -
        Real.log (dist y x) - ∑ j ∈ Finset.range n, Real.log (D j (orbitPoint g x j))| ≤
      n * (K : ℝ) * R := by
  apply accumulate_log_endpoint_errors
    (fun j ↦ Real.log (dist (orbitPoint g y j) (orbitPoint g x j)))
    (fun j ↦ Real.log (D j (orbitPoint g x j))) K R n
  intro j hj
  obtain ⟨a, b, h, hx, hy⟩ := hbranch j hj
  have h₁ := log_endpoint_step h.continuousOn h.deriv_eq h.d_pos h.log_lipschitz hx hy (hne j hj)
  have h₂ : |orbitPoint g y j - orbitPoint g x j| ≤ R := by
    simpa only [Real.dist_eq] using hsmall j hj
  simpa only [orbitPoint, Real.dist_eq] using h₁.trans (mul_le_mul_of_nonneg_left h₂ K.coe_nonneg)

private theorem ne_orbit_endpoints {g : ℕ → ℝ → ℝ} {x u v : ℝ} {j : ℕ}
    (h : orbitPoint g x j ∈ orbitInterval g u v j) :
    orbitPoint g x j ≠ orbitPoint g u j ∧ orbitPoint g x j ≠ orbitPoint g v j := by
  let X := orbitPoint g x j
  let U := orbitPoint g u j
  let V := orbitPoint g v j
  change X ∈ Ioo (min U V) (max U V) at h
  change X ≠ U ∧ X ≠ V
  rcases le_total U V with hUV | hVU
  · rw [min_eq_left hUV, max_eq_right hUV] at h
    exact ⟨h.1.ne', h.2.ne⟩
  · rw [min_eq_right hVU, max_eq_left hVU] at h
    exact ⟨h.2.ne, h.1.ne'⟩

/-- Start with a centered interval and take n images along valid local
branches. The sums of logarithmic derivatives control the two terminal radii. -/
theorem orbitInterval_ball_sandwich {g D : ℕ → ℝ → ℝ} {K : ℝ≥0}
    {x r R : ℝ} {n : ℕ} (hr : 0 < r)
    (hbranch : ∀ j < n, ∃ a b, IntervalBranch (g j) (D j) K a b ∧
      orbitPoint g x j ∈ Icc a b ∧
      orbitPoint g (x - r) j ∈ Icc a b ∧ orbitPoint g (x + r) j ∈ Icc a b)
    (hsmall : ∀ j < n,
      dist (orbitPoint g (x - r) j) (orbitPoint g x j) ≤ R ∧
      dist (orbitPoint g (x + r) j) (orbitPoint g x j) ≤ R) :
    let c := orbitPoint g x n
    let s := ∑ j ∈ Finset.range n, Real.log (D j (orbitPoint g x j))
    let e := (n : ℝ) * (K : ℝ) * R
    Metric.ball c (Real.exp (Real.log r + s - e)) ⊆ orbitInterval g (x - r) (x + r) n ∧
      orbitInterval g (x - r) (x + r) n ⊆ Metric.ball c (Real.exp (Real.log r + s + e)) := by
  dsimp only
  let s := ∑ j ∈ Finset.range n, Real.log (D j (orbitPoint g x j))
  let e := (n : ℝ) * (K : ℝ) * R
  let c := orbitPoint g x n
  let u := orbitPoint g (x - r) n
  let v := orbitPoint g (x + r) n
  have hmid : x ∈ Ioo (min (x - r) (x + r)) (max (x - r) (x + r)) := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have htrace := orbitInterval_trace hmid (n := n) (g := g) (D := D) (K := K)
    (fun j hj ↦ by
      obtain ⟨a, b, h, hx, hu, hv⟩ := hbranch j hj
      exact ⟨a, b, h, hu, hv⟩)
  have hpos : c ∈ Ioo (min u v) (max u v) := htrace n le_rfl
  have hne (j : ℕ) (hj : j ≤ n) :
      orbitPoint g x j ≠ orbitPoint g (x - r) j ∧
      orbitPoint g x j ≠ orbitPoint g (x + r) j :=
    ne_orbit_endpoints (htrace j hj)
  have hleft := orbit_endpoint_log_distortion (n := n) (K := K)
    (fun j hj ↦ by
      obtain ⟨a, b, h, hx, hu, hv⟩ := hbranch j hj
      exact ⟨a, b, h, hx, hu⟩)
    (fun j hj ↦ (hne j hj.le).1) (fun j hj ↦ (hsmall j hj).1)
  have hright := orbit_endpoint_log_distortion (n := n) (K := K)
    (fun j hj ↦ by
      obtain ⟨a, b, h, hx, hu, hv⟩ := hbranch j hj
      exact ⟨a, b, h, hx, hv⟩)
    (fun j hj ↦ (hne j hj.le).2) (fun j hj ↦ (hsmall j hj).2)
  have hrd₁ : dist (x - r) x = r := by
    rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
  have hrd₂ : dist (x + r) x = r := by
    rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
  rw [hrd₁] at hleft
  rw [hrd₂] at hright
  have hpair {z : ℝ} (hneq : z ≠ c)
      (hz : |Real.log (dist z c) - Real.log r - s| ≤ e) :
      Real.exp (Real.log r + s - e) ≤ dist z c ∧
        dist z c ≤ Real.exp (Real.log r + s + e) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    rw [← Real.exp_log (dist_pos.mpr hneq)]
    constructor <;> apply Real.exp_le_exp.mpr <;> linarith
  have hu : Real.exp (Real.log r + s - e) ≤ dist u c ∧
      dist u c ≤ Real.exp (Real.log r + s + e) :=
    hpair (hne n le_rfl).1.symm hleft
  have hv : Real.exp (Real.log r + s - e) ≤ dist v c ∧
      dist v c ≤ Real.exp (Real.log r + s + e) :=
    hpair (hne n le_rfl).2.symm hright
  have hl : Real.exp (Real.log r + s - e) ≤ c - min u v ∧
      c - min u v ≤ Real.exp (Real.log r + s + e) := by
    have he : dist (min u v) c = c - min u v := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpos.1.le)]
      ring
    rw [← he]
    rcases le_total u v with huv | hvu
    · simpa only [min_eq_left huv] using hu
    · simpa only [min_eq_right hvu] using hv
  have hR : Real.exp (Real.log r + s - e) ≤ max u v - c ∧
      max u v - c ≤ Real.exp (Real.log r + s + e) := by
    have he : dist (max u v) c = max u v - c := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpos.2.le)]
    rw [← he]
    rcases le_total u v with huv | hvu
    · simpa only [max_eq_right huv] using hv
    · simpa only [max_eq_left hvu] using hu
  change Metric.ball c (Real.exp (Real.log r + s - e)) ⊆ Ioo (min u v) (max u v) ∧
    Ioo (min u v) (max u v) ⊆ Metric.ball c (Real.exp (Real.log r + s + e))
  constructor
  · intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    exact ⟨by linarith [hl.1, hz.1], by linarith [hR.1, hz.2]⟩
  · intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hl.2, hz.1], by linarith [hR.2, hz.2]⟩

/-- If a backward sum has nonpositive asymptotic mean, every forward
subinterval beginning at time -n has upper bound o(n). -/
theorem eventually_backward_sum_sub_le {S : ℕ → ℝ} {κ ε : ℝ}
    (hS : Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 κ)) (hκ : κ ≤ 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, S n - S m ≤ ε * n := by
  have htol : 0 < ε / 3 := by positivity
  have hnear := (Metric.tendsto_nhds.mp hS) (ε / 3) htol
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear.and (eventually_gt_atTop (0 : ℕ)))
  have he (k : ℕ) (hk : N ≤ k) : |S k - κ * k| ≤ (ε / 3) * k := by
    obtain ⟨hclose, hkpos⟩ := hN k hk
    have hkpos' : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hdiv : (S k - κ * k) / (k : ℝ) = S k / k - κ := by
      field_simp [hkpos'.ne']
    rw [Real.dist_eq, ← hdiv, abs_div, abs_of_pos hkpos'] at hclose
    exact (div_lt_iff₀ hkpos').mp hclose |>.le
  let B := ∑ j ∈ Finset.range N, |S j - κ * j|
  have hbig : ∀ᶠ n : ℕ in atTop, B ≤ (ε / 3) * (n : ℝ) :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop htol).eventually (eventually_ge_atTop B))
  filter_upwards [eventually_ge_atTop N, hbig] with n hn hnB
  intro m hm
  have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
  have hm' : |S m - κ * m| ≤ (ε / 3) * n := by
    by_cases hmN : N ≤ m
    · exact (he m hmN).trans (mul_le_mul_of_nonneg_left hmR htol.le)
    · apply le_trans _ hnB
      exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (S k - κ * k))
        (Finset.mem_range.mpr (lt_of_not_ge hmN))
  have hsign : κ * ((n : ℝ) - m) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hκ (sub_nonneg.mpr hmR)
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hεn := mul_nonneg hε.le hnpos
  nlinarith [le_abs_self (S n - κ * n), neg_le_abs (S m - κ * m), he n hn]

end MO454667Path

end Mo454667Path

section Mo454667Branches

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MO454667Branches

open OMA.S_mo_454667 MO454667Model MO454667Path MO454667Geometry

def branchSymbol (a : Fin 4) : Fin 3 := ![0, 1, 2, 2] a

def branchDomain (a : Fin 4) : Set ℝ :=
  ![Icc 0 1, Icc 0 1, Ico 0 (1 / 2), Icc (1 / 2) 1] a

noncomputable def branchCode (i : Fin 3) (x : ℝ) : Fin 4 :=
  ![(fun _ ↦ 0), (fun _ ↦ 1), (fun x ↦ if x < 1 / 2 then 2 else 3)] i x

noncomputable def branchMap (f : ℝ → ℝ) (a : Fin 4) : ℝ → ℝ :=
  realMap f (branchSymbol a)

noncomputable def branchWeight (p : ℝ) (a : Fin 4) : ℝ :=
  symbolWeight p (branchSymbol a)

theorem measurableSet_branchDomain (a : Fin 4) : MeasurableSet (branchDomain a) := by
  fin_cases a
  · exact measurableSet_Icc
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Icc

theorem branchCode_measurable (i : Fin 3) : Measurable (branchCode i) := by
  fin_cases i
  · exact measurable_const
  · exact measurable_const
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem branchCode_eq_iff {x : ℝ} (hx : x ∈ UnitInterval) (i : Fin 3) (a : Fin 4) :
    branchCode i x = a ↔ i = branchSymbol a ∧ x ∈ branchDomain a := by
  by_cases h : x < (2 : ℝ)⁻¹
  · fin_cases i <;> fin_cases a <;>
      simp [branchCode, branchSymbol, branchDomain, h, not_le.mpr h, hx, hx.1, hx.2]
  · fin_cases i <;> fin_cases a <;>
      simp [branchCode, branchSymbol, branchDomain, h, not_lt.mp h, hx, hx.1, hx.2]

theorem branchMap_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) (a : Fin 4) :
    Measurable (branchMap f a) :=
  realMap_measurable hf (branchSymbol a)

theorem branchMap_injOn {f : ℝ → ℝ} (hf : IsFoldingMap f) (a : Fin 4) :
    InjOn (branchMap f a) (branchDomain a) := by
  fin_cases a
  · intro x hx y hy he
    change x / 2 = y / 2 at he
    linarith
  · intro x hx y hy he
    change (1 + x) / 2 = (1 + y) / 2 at he
    linarith
  · exact (fold_strictMonoOn_left hf).injOn.mono Ico_subset_Icc_self
  · exact (fold_strictAntiOn_right hf).injOn

theorem concrete_branch_geometry {f : ℝ → ℝ} (hf : IsFoldingMap f) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun t ↦ Real.log (foldingDerivativeMagnitude f t)))
    (hL : LipschitzOnWith L f UnitInterval) (i : Fin 3) {x u v : ℝ}
    (hx : x ∈ UnitInterval) (hu : u ∈ UnitInterval) (hv : v ∈ UnitInterval)
    (hxu : dist u x < dist x (1 / 2)) (hxv : dist v x < dist x (1 / 2)) :
    ∃ l r, IntervalBranch (realMap f i) (mapDerivativeMagnitude f i) K l r ∧
      x ∈ Icc l r ∧ u ∈ Icc l r ∧ v ∈ Icc l r ∧
      Ioo (min u v) (max u v) ⊆ branchDomain (branchCode i x) := by
  have hsubset : Ioo (min u v) (max u v) ⊆ UnitInterval :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2))
  fin_cases i
  · refine ⟨0, 1, ?_, hx, hu, hv, hsubset⟩
    change IntervalBranch (fun y : ℝ ↦ y / 2) (fun _ ↦ 1 / 2) K 0 1
    have h := affine_interval_branch 0 K
    simpa only [zero_add] using h
  · exact ⟨0, 1, affine_interval_branch 1 K, hx, hu, hv, hsubset⟩
  · simp only [Real.dist_eq] at hxu hxv
    by_cases h : x < 1 / 2
    · rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hxu hxv
      have hu' : u ≤ 1 / 2 := by linarith [(abs_lt.mp hxu).2]
      have hv' : v ≤ 1 / 2 := by linarith [(abs_lt.mp hxv).2]
      refine ⟨0, 1 / 2, fold_interval_branch_left hf hK,
        ⟨hx.1, h.le⟩, ⟨hu.1, hu'⟩, ⟨hv.1, hv'⟩, ?_⟩
      intro y hy
      have hy' := hsubset hy
      change y ∈ branchDomain (if x < 1 / 2 then 2 else 3)
      rw [if_pos h]
      exact ⟨hy'.1, hy.2.trans_le (max_le hu' hv')⟩
    · have h' := not_lt.mp h
      rw [abs_of_nonneg (sub_nonneg.mpr h')] at hxu hxv
      have hu' : 1 / 2 ≤ u := by linarith [(abs_lt.mp hxu).1]
      have hv' : 1 / 2 ≤ v := by linarith [(abs_lt.mp hxv).1]
      refine ⟨1 / 2, 1, fold_interval_branch_right hf hK hL,
        ⟨h', hx.2⟩, ⟨hu', hu.2⟩, ⟨hv', hv.2⟩, ?_⟩
      intro y hy
      have hy' := hsubset hy
      change y ∈ branchDomain (if x < 1 / 2 then 2 else 3)
      rw [if_neg h]
      exact ⟨(le_min hu' hv').trans hy.1.le, hy'.2⟩

noncomputable def branchMeasure (f : ℝ → ℝ) (p : ℝ) (μ : Measure ℝ) (a : Fin 4) :
    Measure ℝ :=
  ENNReal.ofReal (branchWeight p a) • (μ.restrict (branchDomain a)).map (branchMap f a)

private theorem restrict_fold_partition {μ : Measure ℝ} (hμ : μ UnitIntervalᶜ = 0) :
    μ.restrict (Ico (0 : ℝ) (1 / 2)) + μ.restrict (Icc (1 / 2 : ℝ) 1) = μ := by
  have hdis : Disjoint (Ico (0 : ℝ) (1 / 2)) (Icc (1 / 2 : ℝ) 1) := by
    exact Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hy.1) hx.2)
  have hunit : Ico (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 = UnitInterval := by
    ext x
    constructor
    · intro hx
      rcases hx with hl | hr
      · exact ⟨hl.1, by linarith [hl.2]⟩
      · exact ⟨by linarith [hr.1], hr.2⟩
    · intro hx
      by_cases h : x < 1 / 2
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨not_lt.mp h, hx.2⟩
  rw [← Measure.restrict_union hdis measurableSet_Icc, hunit]
  exact Measure.restrict_eq_self_of_ae_mem (s := UnitInterval) hμ

theorem sum_branchMeasure {f : ℝ → ℝ} (hf : IsFoldingMap f) {p : ℝ} {μ : Measure ℝ}
    (hstat : IsStationary f p μ) : ∑ a : Fin 4, branchMeasure f p μ a = μ := by
  have ha : μ.restrict UnitInterval = μ :=
    Measure.restrict_eq_self_of_ae_mem (s := UnitInterval) hstat.1
  simp [Fin.sum_univ_succ]
  change (ENNReal.ofReal (p / 2) • (μ.restrict UnitInterval).map (fun x : ℝ ↦ x / 2) +
        (ENNReal.ofReal (p / 2) • (μ.restrict UnitInterval).map (fun x : ℝ ↦ (1 + x) / 2) +
          (ENNReal.ofReal (1 - p) • (μ.restrict (Ico 0 (1 / 2))).map f +
            ENNReal.ofReal (1 - p) • (μ.restrict (Icc (1 / 2) 1)).map f))) = μ
  rw [ha, ← smul_add (ENNReal.ofReal (1 - p)), ← Measure.map_add _ _ hf.1,
    restrict_fold_partition hstat.1, ← add_assoc]
  exact hstat.2.symm

theorem branchMeasure_le {f : ℝ → ℝ} (hf : IsFoldingMap f) {p : ℝ} {μ : Measure ℝ}
    (hstat : IsStationary f p μ) (a : Fin 4) : branchMeasure f p μ a ≤ μ := by
  calc
    branchMeasure f p μ a ≤ ∑ i : Fin 4, branchMeasure f p μ i :=
      Finset.single_le_sum (fun i _ ↦ (branchMeasure f p μ i).zero_le)
        (Finset.mem_univ a)
    _ = μ := sum_branchMeasure hf hstat

theorem branchMeasure_image {f : ℝ → ℝ} (hf : IsFoldingMap f) (p : ℝ) (μ : Measure ℝ)
    (a : Fin 4) {J : Set ℝ} (hJ : J ⊆ branchDomain a)
    (himage : MeasurableSet (branchMap f a '' J)) :
    branchMeasure f p μ a (branchMap f a '' J) = ENNReal.ofReal (branchWeight p a) * μ J := by
  have hpre : branchMap f a ⁻¹' (branchMap f a '' J) ∩ branchDomain a = J := by
    ext x
    constructor
    · rintro ⟨hx, hxd⟩
      obtain ⟨y, hy, he⟩ := hx
      rwa [← branchMap_injOn hf a (hJ hy) hxd he]
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hJ hx⟩
  rw [branchMeasure, Measure.smul_apply, Measure.map_apply (branchMap_measurable hf a) himage,
    Measure.restrict_apply' (measurableSet_branchDomain a), hpre, smul_eq_mul]

theorem branch_event_probability {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hstat : IsStationary f p μ) (a : Fin 4) {E : Set ℝ} (hE : MeasurableSet E) :
    ((intervalLaw μ).prod (symbolLaw p))
      {z : UnitInterval × Fin 3 | branchCode z.2 z.1 = a ∧ realMap f z.2 z.1 ∈ E} =
        branchMeasure f p μ a E := by
  let _ := symbolLaw_probability hp
  let _ := intervalLaw_probability hstat.1
  let C : Set ℝ := branchMap f a ⁻¹' E ∩ branchDomain a
  have hC : MeasurableSet C :=
    ((branchMap_measurable hf a) hE).inter (measurableSet_branchDomain a)
  have he :
      {z : UnitInterval × Fin 3 | branchCode z.2 z.1 = a ∧ realMap f z.2 z.1 ∈ E} =
        (((↑) : UnitInterval → ℝ) ⁻¹' C) ×ˢ {branchSymbol a} := by
    ext ⟨x, i⟩
    change (branchCode i (x : ℝ) = a ∧ realMap f i (x : ℝ) ∈ E) ↔
      ((x : ℝ) ∈ C ∧ i = branchSymbol a)
    rw [branchCode_eq_iff x.property]
    constructor
    · rintro ⟨⟨rfl, hd⟩, hE'⟩
      exact ⟨⟨hE', hd⟩, rfl⟩
    · rintro ⟨⟨hE', hd⟩, rfl⟩
      exact ⟨⟨rfl, hd⟩, hE'⟩
  rw [he, Measure.prod_prod, symbolLaw_singleton,
    ← Measure.map_apply measurable_subtype_coe hC, intervalLaw_map hstat.1]
  rw [branchMeasure, Measure.smul_apply, Measure.map_apply (branchMap_measurable hf a) hE,
    Measure.restrict_apply' (measurableSet_branchDomain a), smul_eq_mul, mul_comm]
  rfl

theorem branchWeight_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : Fin 4) :
    0 < branchWeight p a := by
  fin_cases a
  · change 0 < p / 2
    linarith
  · change 0 < p / 2
    linarith
  · change 0 < 1 - p
    linarith
  · change 0 < 1 - p
    linarith

theorem branchMap_code_eq {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ UnitInterval) (i : Fin 3) :
    branchMap f (branchCode i x) = realMap f i := by
  have hi := ((branchCode_eq_iff hx i (branchCode i x)).mp rfl).1
  unfold branchMap
  rw [← hi]

theorem named_branch_event_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} (hf : IsFoldingMap f) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {X : Ω → UnitInterval} {I : Ω → Fin 3}
    (hpair : MeasurePreserving (fun ω ↦ (X ω, I ω)) P ((intervalLaw μ).prod (symbolLaw p)))
    (a : Fin 4) {E : Set ℝ} (hE : MeasurableSet E) :
    P {ω | branchCode (I ω) (X ω) = a ∧ realMap f (I ω) (X ω) ∈ E} =
      branchMeasure f p μ a E := by
  let B : Set (UnitInterval × Fin 3) :=
    {z | branchCode z.2 z.1 = a ∧ realMap f z.2 z.1 ∈ E}
  have hB₁ : Measurable (fun z : UnitInterval × Fin 3 ↦ branchCode z.2 z.1) :=
    measurable_from_prod_countable_left (fun i ↦ (branchCode_measurable i).comp measurable_subtype_coe)
  have hB₂ : Measurable (fun z : UnitInterval × Fin 3 ↦ realMap f z.2 z.1) :=
    measurable_subtype_coe.comp (intervalMap_joint_measurable hf)
  have hB : MeasurableSet B := (hB₁ (measurableSet_singleton a)).inter (hB₂ hE)
  change P ((fun ω ↦ (X ω, I ω)) ⁻¹' B) = _
  rw [← Measure.map_apply hpair.measurable hB, hpair.map_eq]
  exact branch_event_probability hf hp hstat a hE

end MO454667Branches

end Mo454667Branches

section Mo454667Backward

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators

namespace Mo454667Backward

abbrev I := Set.Icc (0 : ℝ) 1

variable {S : Type*}

/-- Compose the last n maps before time j, most recent map on the outside. -/
def backward (T : S → I → I) (ω : ℤ → S) (j : ℤ) : ℕ → I → I
  | 0 => id
  | n + 1 => backward T ω j n ∘ T (ω (j - (n : ℤ) - 1))

/-- Product of the Lipschitz constants in the same past block. -/
def factor (L : S → ℝ≥0) (ω : ℤ → S) (j : ℤ) : ℕ → ℝ≥0
  | 0 => 1
  | n + 1 => factor L ω j n * L (ω (j - (n : ℤ) - 1))

private theorem unit_dist_le (x y : I) : dist x y ≤ 1 := by
  change dist (x : ℝ) (y : ℝ) ≤ 1
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [x.property.1, y.property.2]
  · linarith [x.property.2, y.property.1]

theorem backward_lipschitz (T : S → I → I) (L : S → ℝ≥0)
    (hT : ∀ i, LipschitzWith (L i) (T i)) (ω : ℤ → S) (j : ℤ) (n : ℕ) :
    LipschitzWith (factor L ω j n) (backward T ω j n) := by
  induction n with
  | zero => exact LipschitzWith.id
  | succ n ih => exact ih.comp (hT _)

theorem backward_add (T : S → I → I) (ω : ℤ → S) (j : ℤ) (n k : ℕ) :
    backward T ω j (n + k) =
      backward T ω j n ∘ backward T ω (j - (n : ℤ)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, backward, ih, backward, Function.comp_assoc]
    push_cast
    have h : j - ((n : ℤ) + (k : ℤ)) - 1 = j - (n : ℤ) - (k : ℤ) - 1 := by ring
    rw [h]

theorem backward_tail_dist_le (T : S → I → I) (L : S → ℝ≥0)
    (hT : ∀ i, LipschitzWith (L i) (T i)) (ω : ℤ → S) (j : ℤ) (n k : ℕ) (x y : I) :
    dist (backward T ω j n x) (backward T ω j (n + k) y) ≤ factor L ω j n := by
  rw [backward_add, Function.comp_apply]
  simpa only [mul_one] using
    (backward_lipschitz T L hT ω j n).dist_le_mul_of_le (unit_dist_le _ _)

theorem backward_succ_time (T : S → I → I) (ω : ℤ → S) (j : ℤ) (n : ℕ) (x : I) :
    backward T ω (j + 1) (n + 1) x = T (ω j) (backward T ω j n x) := by
  induction n generalizing x with
  | zero => simp [backward]
  | succ n ih =>
    change backward T ω (j + 1) (n + 1) (T (ω (j + 1 - ((n + 1 : ℕ) : ℤ) - 1)) x) =
      T (ω j) (backward T ω j n (T (ω (j - (n : ℤ) - 1)) x))
    rw [ih]
    have h : j + 1 - ((n + 1 : ℕ) : ℤ) - 1 = j - (n : ℤ) - 1 := by push_cast; ring
    rw [h]

theorem backward_cauchy (T : S → I → I) (L : S → ℝ≥0)
    (hT : ∀ i, LipschitzWith (L i) (T i)) (ω : ℤ → S) (j : ℤ) (x : I)
    (h : Tendsto (fun n => (factor L ω j n : ℝ)) atTop (𝓝 0)) :
    CauchySeq (fun n => backward T ω j n x) := by
  apply cauchySeq_iff_le_tendsto_0.mpr
  have hsum : Tendsto (fun n => (factor L ω j n : ℝ) + (factor L ω j n : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_add] using h.add h
  refine ⟨fun n => (factor L ω j n : ℝ) + (factor L ω j n : ℝ), fun n => by positivity, ?_, hsum⟩
  intro i k n hni hnk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hni
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have ha := backward_tail_dist_le T L hT ω j n a x x
  have hb := backward_tail_dist_le T L hT ω j n b x x
  exact (dist_triangle _ (backward T ω j n x) _).trans (add_le_add (by rwa [dist_comm]) hb)

theorem backward_limit (T : S → I → I) (L : S → ℝ≥0)
    (hT : ∀ i, LipschitzWith (L i) (T i)) (ω : ℤ → S) (j : ℤ) (x : I)
    (h : Tendsto (fun n => (factor L ω j n : ℝ)) atTop (𝓝 0)) :
    ∃ y : I, Tendsto (fun n => backward T ω j n x) atTop (𝓝 y) := by
  let _ : CompleteSpace I := isClosed_Icc.completeSpace_coe
  exact cauchySeq_tendsto_of_complete (backward_cauchy T L hT ω j x h)

theorem backward_limit_recursion (T : S → I → I) (hT : ∀ i, Continuous (T i))
    (ω : ℤ → S) (j : ℤ) (x : I) {y z : I}
    (hy : Tendsto (fun n => backward T ω j n x) atTop (𝓝 y))
    (hz : Tendsto (fun n => backward T ω (j + 1) n x) atTop (𝓝 z)) :
    z = T (ω j) y := by
  apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hz)
  simpa only [backward_succ_time, Function.comp_def] using (hT (ω j)).continuousAt.tendsto.comp hy

section Measurable

variable [MeasurableSpace S]

theorem backward_measurable (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) (j : ℤ) (n : ℕ)
    {x : (ℤ → S) → I} (hx : Measurable x) :
    Measurable (fun ω => backward T ω j n (x ω)) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    have hnext : Measurable (fun ω : ℤ → S => T (ω (j - (n : ℤ) - 1)) (x ω)) :=
      hT.comp ((measurable_pi_apply _).prodMk hx)
    exact ih hnext

def shift (ω : ℤ → S) : ℤ → S := fun k => ω (k + 1)

omit [MeasurableSpace S] in
theorem backward_shift (T : S → I → I) (ω : ℤ → S) (j : ℤ) (n : ℕ) (x : I) :
    backward T (shift ω) j n x = backward T ω (j + 1) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change backward T (shift ω) j n (T (ω ((j - (n : ℤ) - 1) + 1)) x) =
      backward T ω (j + 1) n (T (ω (j + 1 - (n : ℤ) - 1)) x)
    rw [ih]
    have h : (j - (n : ℤ) - 1) + 1 = j + 1 - (n : ℤ) - 1 := by ring
    rw [h]

end Measurable

section IID

variable [MeasurableSpace S]

omit [MeasurableSpace S] in
theorem factor_finset_prod (L : S → ℝ≥0) (ω : ℤ → S) (j : ℤ) (n : ℕ) :
    factor L ω j n = ∏ k ∈ Finset.range n, L (ω (j - (k : ℤ) - 1)) := by
  induction n with
  | zero => simp [factor]
  | succ n ih => rw [factor, Finset.prod_range_succ, ih]

theorem factor_measurable (L : S → ℝ≥0) (hL : Measurable L) (j : ℤ) (n : ℕ) :
    Measurable (fun ω : ℤ → S => (factor L ω j n : ℝ≥0∞)) := by
  simp only [factor_finset_prod, ENNReal.ofNNReal_finsetProd]
  exact (Finset.range n).measurable_prod fun k _ =>
    (measurable_coe_nnreal_ennreal.comp hL).comp (measurable_pi_apply _)

theorem lintegral_factor (L : S → ℝ≥0) (hL : Measurable L)
    (μ : Measure S) [IsProbabilityMeasure μ] (j : ℤ) (n : ℕ) :
    (∫⁻ ω : ℤ → S, (factor L ω j n : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℤ => μ)) =
      (∫⁻ s, (L s : ℝ≥0∞) ∂μ) ^ n := by
  let index (k : ℕ) : ℤ := j - (k : ℤ) - 1
  have hi : Function.Injective index := by
    intro a b h
    dsimp [index] at h
    omega
  have hLc : Measurable (fun s => (L s : ℝ≥0∞)) := measurable_coe_nnreal_ennreal.comp hL
  have hInd : iIndepFun (fun k (ω : ℤ → S) => (L (ω (index k)) : ℝ≥0∞))
      (Measure.infinitePi (fun _ : ℤ => μ)) :=
    (iIndepFun_infinitePi (P := fun _ : ℤ => μ) (X := fun _ s => (L s : ℝ≥0∞))
      (fun _ => hLc)).precomp hi
  have hInt (k : ℕ) :
      (∫⁻ ω : ℤ → S, (L (ω (index k)) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℤ => μ)) =
        ∫⁻ s, (L s : ℝ≥0∞) ∂μ := by
    let hMP := measurePreserving_eval_infinitePi (fun _ : ℤ => μ) (index k)
    rw [← lintegral_map hLc hMP.measurable, hMP.map_eq]
  simp only [factor_finset_prod, ENNReal.ofNNReal_finsetProd]
  change (∫⁻ ω : ℤ → S, ∏ k ∈ Finset.range n, (L (ω (index k)) : ℝ≥0∞)
    ∂Measure.infinitePi (fun _ : ℤ => μ)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd
    (fun k => hLc.comp (measurable_pi_apply (index k)))]
  simp only [hInt, Finset.prod_const, Finset.card_range]

/-- Mean contraction implies almost-sure decay of every backward Lipschitz product. -/
theorem ae_factor_tendsto (L : S → ℝ≥0) (hL : Measurable L)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hMean : (∫⁻ s, (L s : ℝ≥0∞) ∂μ) < 1) :
    ∀ᵐ ω : ℤ → S ∂Measure.infinitePi (fun _ : ℤ => μ), ∀ j : ℤ,
      Tendsto (fun n => (factor L ω j n : ℝ)) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro j
  have hm : Measurable (fun ω : ℤ → S => ∑' n, (factor L ω j n : ℝ≥0∞)) :=
    Measurable.tsum (factor_measurable L hL j)
  have hInt :
      (∫⁻ ω : ℤ → S, ∑' n, (factor L ω j n : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℤ => μ)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (factor_measurable L hL j n).aemeasurable]
    simp_rw [lintegral_factor L hL μ j]
    exact (tsum_geometric_lt_top.mpr hMean).ne
  filter_upwards [ae_lt_top hm hInt] with ω h
  have he := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he
  simpa only [Function.comp_def, ENNReal.coe_toReal, ENNReal.toReal_zero] using hc

end IID

section State

/-- Limsup defines a state on every sequence and agrees with the pullback limit when it exists. -/
noncomputable def state (T : S → I → I) (x : I) (ω : ℤ → S) (j : ℤ) : I := by
  let u : ℕ → ℝ := fun n => (backward T ω j n x : ℝ)
  have hhi : ∀ᶠ n in atTop, u n ≤ 1 := Eventually.of_forall fun n =>
    (backward T ω j n x).property.2
  have hlo : ∀ᶠ n in atTop, 0 ≤ u n := Eventually.of_forall fun n =>
    (backward T ω j n x).property.1
  refine ⟨limsup u atTop, ?_, ?_⟩
  · refine le_limsup_of_le ⟨1, hhi⟩ fun b hb => ?_
    obtain ⟨n, hn⟩ := (hlo.and hb).exists
    exact hn.1.trans hn.2
  · exact limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_flip ⟨0, hlo⟩) hhi

theorem state_eq_of_tendsto (T : S → I → I) (x : I) (ω : ℤ → S) (j : ℤ) (y : I)
    (hy : Tendsto (fun n => backward T ω j n x) atTop (𝓝 y)) :
    state T x ω j = y := by
  apply Subtype.ext
  exact (continuous_subtype_val.continuousAt.tendsto.comp hy).limsup_eq

theorem state_measurable [MeasurableSpace S] (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) (x : I) (j : ℤ) :
    Measurable fun ω => state T x ω j := by
  exact (Measurable.limsup fun n =>
    measurable_subtype_coe.comp (backward_measurable T hT j n measurable_const)).subtype_mk

theorem state_shift (T : S → I → I) (x : I) (ω : ℤ → S) (j : ℤ) :
    state T x (shift ω) j = state T x ω (j + 1) := by
  apply Subtype.ext
  change Filter.limsup (fun n => ((backward T (shift ω) j n x : I) : ℝ)) atTop =
    Filter.limsup (fun n => ((backward T ω (j + 1) n x : I) : ℝ)) atTop
  simp_rw [backward_shift]

theorem ae_state_trajectory [MeasurableSpace S] (T : S → I → I)
    (L : S → ℝ≥0) (hT : ∀ i, LipschitzWith (L i) (T i)) (hL : Measurable L)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hMean : (∫⁻ s, (L s : ℝ≥0∞) ∂μ) < 1) (x : I) :
    ∀ᵐ ω : ℤ → S ∂Measure.infinitePi (fun _ : ℤ => μ), ∀ j : ℤ,
      (Tendsto (fun n => backward T ω j n x) atTop (𝓝 (state T x ω j))) ∧
      state T x ω (j + 1) = T (ω j) (state T x ω j) := by
  filter_upwards [ae_factor_tendsto L hL μ hMean] with ω hω
  have hlim (j : ℤ) : Tendsto (fun n => backward T ω j n x) atTop (𝓝 (state T x ω j)) := by
    obtain ⟨y, hy⟩ := backward_limit T L hT ω j x (hω j)
    rwa [state_eq_of_tendsto T x ω j y hy]
  exact fun j => ⟨hlim j, backward_limit_recursion T
    (fun i => (hT i).continuous) ω j x (hlim j) (hlim (j + 1))⟩

end State

section ShiftLaw

variable [MeasurableSpace S]

theorem shift_measurePreserving (μ : Measure S) [IsProbabilityMeasure μ] :
    MeasurePreserving (shift : (ℤ → S) → (ℤ → S)) (Measure.infinitePi (fun _ : ℤ => μ))
      (Measure.infinitePi (fun _ : ℤ => μ)) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun j => j - 1
      invFun := fun j => j + 1
      left_inv := by intro j; dsimp; omega
      right_inv := by intro j; dsimp; omega }
  have he : (shift : (ℤ → S) → (ℤ → S)) = MeasurableEquiv.piCongrLeft (fun _ : ℤ => S) e := by
    funext ω k
    obtain ⟨j, rfl⟩ := e.surjective k
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change ω (j - 1 + 1) = ω j
    congr 1
    ring
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : ℤ => S) e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => μ) e⟩

theorem state_shift_law (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) (x : I)
    (μ : Measure S) [IsProbabilityMeasure μ] (j : ℤ) :
    (Measure.infinitePi (fun _ : ℤ => μ)).map (fun ω => state T x ω (j + 1)) =
      (Measure.infinitePi (fun _ : ℤ => μ)).map (fun ω => state T x ω j) := by
  let h := shift_measurePreserving μ
  simp_rw [← state_shift]
  change (Measure.infinitePi (fun _ : ℤ => μ)).map ((fun ω => state T x ω j) ∘ shift) = _
  rw [← Measure.map_map (state_measurable T hT x j) h.measurable, h.map_eq]

private theorem backward_measurable_of_past {Ω : Type*} [MeasurableSpace Ω]
    (T : S → I → I) (hT : Measurable (fun z : S × I => T z.1 z.2))
    (j : ℤ) (Y : Ω → ℤ → S) (hY : ∀ i < j, Measurable fun ω => Y ω i)
    (n : ℕ) {x : Ω → I} (hx : Measurable x) :
    Measurable (fun ω => backward T (Y ω) j n (x ω)) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    have hnext : Measurable (fun ω => T (Y ω (j - (n : ℤ) - 1)) (x ω)) :=
      hT.comp ((hY _ (by omega)).prodMk hx)
    exact ih hnext

set_option maxHeartbeats 1000000 in
theorem indep_state_current (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) (x : I)
    (μ : Measure S) [IsProbabilityMeasure μ] (j : ℤ) :
    IndepFun (fun ω => state T x ω j) (fun ω => ω j) (Measure.infinitePi (fun _ : ℤ => μ)) := by
  let m (k : ℤ) : MeasurableSpace (ℤ → S) :=
    MeasurableSpace.comap (fun ω => ω k) inferInstance
  let past : MeasurableSpace (ℤ → S) := ⨆ k ∈ Iio j, m k
  have hid : iIndep m (Measure.infinitePi (fun _ : ℤ => μ)) :=
    ((iIndepFun_iff_iIndep (fun _ : ℤ => inferInstance) (fun (k : ℤ) (ω : ℤ → S) => ω k)
      (Measure.infinitePi (fun _ : ℤ => μ))).mp <| iIndepFun_infinitePi (P := fun _ : ℤ => μ)
      (X := fun _ s => s) fun _ => measurable_id)
  have hp : ∀ i, m i ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → S)) := by
    intro i
    have hm : @Measurable (ℤ → S) S MeasurableSpace.pi inferInstance (fun ω => ω i) :=
      measurable_pi_apply i
    exact hm.comap_le
  have hd : Disjoint (Iio j) ({j} : Set ℤ) := by simp
  have hind : Indep past (m j) (Measure.infinitePi (fun _ : ℤ => μ)) := by
    have hi := indep_iSup_of_disjoint (m := m) (S := Iio j) (T := ({j} : Set ℤ)) hp hid hd
    rw [iSup_singleton] at hi
    exact hi
  have hm (k : ℤ) (hk : k < j) :
      @Measurable (ℤ → S) S past inferInstance (fun ω => ω k) :=
    Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le hk le_rfl))
  have hstate : @Measurable (ℤ → S) I past inferInstance (fun ω => state T x ω j) := by
    let _ : MeasurableSpace (ℤ → S) := past
    exact (Measurable.limsup fun n => measurable_subtype_coe.comp
      (backward_measurable_of_past T hT j id hm n measurable_const)).subtype_mk
  exact indep_of_indep_of_le_left hind hstate.comap_le

/-- The pullback state has a stationary Markov law. -/
theorem state_law_stationary (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2))
    (L : S → ℝ≥0) (hLip : ∀ i, LipschitzWith (L i) (T i)) (hL : Measurable L)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hMean : (∫⁻ s, (L s : ℝ≥0∞) ∂μ) < 1) (x : I) (j : ℤ) :
    let ν := (Measure.infinitePi (fun _ : ℤ => μ)).map (fun ω => state T x ω j)
    (ν.prod μ).map (fun z => T z.2 z.1) = ν := by
  let P := Measure.infinitePi (fun _ : ℤ => μ)
  let X : (ℤ → S) → I := fun ω => state T x ω j
  let Y : (ℤ → S) → S := fun ω => ω j
  let U : I × S → I := fun z => T z.2 z.1
  have hX : Measurable X := state_measurable T hT x j
  have hY : Measurable Y := measurable_pi_apply j
  have hU : Measurable U := hT.comp measurable_swap
  have hYlaw : P.map Y = μ := (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) j).map_eq
  have hXY : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod μ := by
    rw [← hYlaw]
    exact (indep_state_current T hT x μ j).map_prod_eq_prod_map_map
      hX.aemeasurable hY.aemeasurable
  have hRec : (fun ω => U (X ω, Y ω)) =ᵐ[P] fun ω => state T x ω (j + 1) := by
    filter_upwards [ae_state_trajectory T L hLip hL μ hMean x] with ω hω
    exact (hω j).2.symm
  change ((P.map X).prod μ).map U = P.map X
  rw [← hXY, Measure.map_map hU (hX.prodMk hY)]
  exact (Measure.map_congr hRec).trans (state_shift_law T hT x μ j)

end ShiftLaw

end Mo454667Backward

end Mo454667Backward

section Mo454667Unique

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Mo454667Backward

variable {S : Type*} [MeasurableSpace S]

private def update (T : S → I → I) (z : I × S) : I := T z.2 z.1

private def coupledUpdate (T : S → I → I) (z : (I × I) × S) : I × I :=
  (T z.2 z.1.1, T z.2 z.1.2)

private theorem update_measurable (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) :
    Measurable (update T) := hT.comp measurable_swap

private theorem coupledUpdate_measurable (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2)) : Measurable (coupledUpdate T) :=
  (hT.comp (measurable_snd.prodMk measurable_fst.fst)).prodMk
    (hT.comp (measurable_snd.prodMk measurable_fst.snd))

private noncomputable def step (T : S → I → I) (ρ : Measure S) (σ : Measure (I × I)) :
    Measure (I × I) := (σ.prod ρ).map (coupledUpdate T)

private theorem step_fst (T : S → I → I) (hT : Measurable (fun z : S × I => T z.1 z.2))
    (ρ : Measure S) [IsProbabilityMeasure ρ] (σ : Measure (I × I)) [IsProbabilityMeasure σ] :
    (step T ρ σ).map Prod.fst = ((σ.map Prod.fst).prod ρ).map (update T) := by
  have he := Measure.map_prod_map σ ρ measurable_fst measurable_id
  rw [Measure.map_id] at he
  rw [step, Measure.map_map measurable_fst (coupledUpdate_measurable T hT), he,
    Measure.map_map (update_measurable T hT) (measurable_fst.prodMap measurable_id)]
  rfl

private theorem step_snd (T : S → I → I) (hT : Measurable (fun z : S × I => T z.1 z.2))
    (ρ : Measure S) [IsProbabilityMeasure ρ] (σ : Measure (I × I)) [IsProbabilityMeasure σ] :
    (step T ρ σ).map Prod.snd = ((σ.map Prod.snd).prod ρ).map (update T) := by
  have he := Measure.map_prod_map σ ρ measurable_snd measurable_id
  rw [Measure.map_id] at he
  rw [step, Measure.map_map measurable_snd (coupledUpdate_measurable T hT), he,
    Measure.map_map (update_measurable T hT) (measurable_snd.prodMap measurable_id)]
  rfl

private def pairDist (z : I × I) : ℝ := dist z.1 z.2

private theorem continuous_pairDist : Continuous pairDist := continuous_fst.dist continuous_snd

private theorem pairDist_nonneg (z : I × I) : 0 ≤ pairDist z := dist_nonneg

private theorem pairDist_le_one (z : I × I) : pairDist z ≤ 1 := by
  change dist (z.1.val : ℝ) z.2.val ≤ 1
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [z.1.property.1, z.1.property.2, z.2.property.1, z.2.property.2]

private theorem pairDist_integrable (σ : Measure (I × I)) [IsFiniteMeasure σ] :
    Integrable pairDist σ :=
  Integrable.of_bound continuous_pairDist.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (pairDist_nonneg z)]
    exact pairDist_le_one z)

private theorem mean_step (T : S → I → I) (hT : Measurable (fun z : S × I => T z.1 z.2))
    (L : S → ℝ≥0) (hLip : ∀ i, LipschitzWith (L i) (T i))
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hLI : Integrable (fun i => (L i : ℝ)) ρ)
    (σ : Measure (I × I)) [IsProbabilityMeasure σ] :
    (∫ z, pairDist z ∂step T ρ σ) ≤
      (∫ z, pairDist z ∂σ) * (∫ i, (L i : ℝ) ∂ρ) := by
  rw [step, integral_map (coupledUpdate_measurable T hT).aemeasurable
    continuous_pairDist.aestronglyMeasurable, ← integral_prod_mul pairDist (fun i => (L i : ℝ))]
  have hInt : Integrable (fun z : (I × I) × S => pairDist z.1 * (L z.2 : ℝ)) (σ.prod ρ) :=
    (pairDist_integrable σ).mul_prod hLI
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun z => pairDist_nonneg (coupledUpdate T z)
  · exact hInt
  · exact ae_of_all _ fun z => by
      change pairDist (coupledUpdate T z) ≤ pairDist z.1 * (L z.2 : ℝ)
      rw [mul_comm]
      exact (hLip z.2).dist_le_mul z.1.1 z.1.2

/-- Oscillation of a bounded continuous test function on the compact interval. -/
private theorem test_bound (f : I →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ ε + C * dist x y := by
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  let C := (2 * ‖f‖) / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x y => ?_⟩
  by_cases hxy : dist x y < δ
  · have h := hclose hxy
    rw [dist_eq_norm] at h
    exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hC dist_nonneg))
  · have hsmall : ‖f x - f y‖ ≤ 2 * ‖f‖ := by
      linarith [norm_sub_le (f x) (f y), f.norm_coe_le_norm x, f.norm_coe_le_norm y]
    have hc' : C * δ = 2 * ‖f‖ := by dsimp [C]; field_simp
    calc
      _ ≤ C * δ := hc' ▸ hsmall
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) hC
      _ ≤ ε + C * dist x y := le_add_of_nonneg_left hε.le

private theorem test_difference_bound (f : I →ᵇ ℝ) {ε C : ℝ}
    (h : ∀ x y, ‖f x - f y‖ ≤ ε + C * dist x y)
    (σ : Measure (I × I)) [IsProbabilityMeasure σ] :
    ‖(∫ x, f x ∂σ.map Prod.fst) - (∫ x, f x ∂σ.map Prod.snd)‖ ≤
      ε + C * ∫ z, pairDist z ∂σ := by
  have hf₁ : Integrable (fun z : I × I => f z.1) σ :=
    Integrable.of_bound (f.continuous.comp continuous_fst).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun z => f.norm_coe_le_norm z.1)
  have hf₂ : Integrable (fun z : I × I => f z.2) σ :=
    Integrable.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun z => f.norm_coe_le_norm z.2)
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_sub hf₁ hf₂]
  calc
    _ ≤ ∫ z : I × I, ‖f z.1 - f z.2‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : I × I, ε + C * pairDist z ∂σ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((integrable_const ε).add ((pairDist_integrable σ).const_mul C))
        (ae_of_all _ fun z => h z.1 z.2)
    _ = _ := by
      rw [integral_add (integrable_const ε) ((pairDist_integrable σ).const_mul C),
        integral_const, integral_const_mul]
      simp

/-- A common-symbol coupling makes the stationary probability unique. -/
theorem stationary_law_unique (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2))
    (L : S → ℝ≥0) (hLip : ∀ i, LipschitzWith (L i) (T i)) (hL : Measurable L)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hMean : (∫⁻ i, (L i : ℝ≥0∞) ∂ρ) < 1)
    (ν₁ ν₂ : Measure I) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : (ν₁.prod ρ).map (fun z => T z.2 z.1) = ν₁)
    (h₂ : (ν₂.prod ρ).map (fun z => T z.2 z.1) = ν₂) : ν₁ = ν₂ := by
  let a := ∫ i, (L i : ℝ) ∂ρ
  have hLc : Measurable (fun i => (L i : ℝ≥0∞)) := measurable_coe_nnreal_ennreal.comp hL
  have hLI : Integrable (fun i => (L i : ℝ)) ρ := by
    simpa only [ENNReal.coe_toReal] using integrable_toReal_of_lintegral_ne_top
      hLc.aemeasurable (hMean.trans ENNReal.one_lt_top).ne
  have ha0 : 0 ≤ a := integral_nonneg fun _ => NNReal.coe_nonneg _
  have ha1 : a < 1 := by
    have ha : ENNReal.ofReal a = ∫⁻ i, (L i : ℝ≥0∞) ∂ρ := by
      simpa only [ENNReal.ofReal_coe_nnreal] using
        ofReal_integral_eq_lintegral_ofReal hLI (ae_of_all _ fun _ => NNReal.coe_nonneg _)
    by_contra h
    have hh := ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    rw [ENNReal.ofReal_one, ha] at hh
    exact (not_le.mpr hMean) hh
  let σ : ℕ → Measure (I × I) := fun n => (step T ρ)^[n] (ν₁.prod ν₂)
  have hσnext (n : ℕ) : σ (n + 1) = step T ρ (σ n) := by
    exact Function.iterate_succ_apply' _ _ _
  have hσprob (n : ℕ) : IsProbabilityMeasure (σ n) := by
    induction n with
    | zero => change IsProbabilityMeasure (ν₁.prod ν₂); infer_instance
    | succ n ih =>
      rw [hσnext]
      exact Measure.isProbabilityMeasure_map (coupledUpdate_measurable T hT).aemeasurable
  have hσfst (n : ℕ) : (σ n).map Prod.fst = ν₁ := by
    induction n with
    | zero => simp [σ]
    | succ n ih =>
      let _ : IsProbabilityMeasure (σ n) := hσprob n
      rw [hσnext, step_fst T hT, ih]
      exact h₁
  have hσsnd (n : ℕ) : (σ n).map Prod.snd = ν₂ := by
    induction n with
    | zero => simp [σ]
    | succ n ih =>
      let _ : IsProbabilityMeasure (σ n) := hσprob n
      rw [hσnext, step_snd T hT, ih]
      exact h₂
  have hσdist (n : ℕ) : (∫ z, pairDist z ∂σ n) ≤ a ^ n := by
    let _ : IsProbabilityMeasure (σ n) := hσprob n
    induction n with
    | zero =>
      simpa using integral_mono_of_nonneg (μ := σ 0) (ae_of_all _ pairDist_nonneg)
        (integrable_const (1 : ℝ)) (ae_of_all _ pairDist_le_one)
    | succ n ih =>
      let _ : IsProbabilityMeasure (σ n) := hσprob n
      rw [hσnext, pow_succ]
      exact (mean_step T hT L hLip ρ hLI (σ n)).trans (mul_le_mul_of_nonneg_right ih ha0)
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let ε := ‖(∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)‖ / 2
  have hpos : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨C, hC, hf⟩ := test_bound f hpos
  have hb (n : ℕ) : ‖(∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)‖ ≤ ε + C * a ^ n := by
    let _ : IsProbabilityMeasure (σ n) := hσprob n
    have hh := test_difference_bound f hf (σ n)
    rw [hσfst, hσsnd] at hh
    exact hh.trans (add_le_add (le_refl ε) (mul_le_mul_of_nonneg_left (hσdist n) hC))
  have ht : Tendsto (fun n => ε + C * a ^ n) atTop (𝓝 ε) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul C |>.const_add ε
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
  dsimp [ε] at hpos hh
  linarith

/-- The prescribed stationary probability is the marginal of the pullback process. -/
theorem stationary_law_eq_state (T : S → I → I)
    (hT : Measurable (fun z : S × I => T z.1 z.2))
    (L : S → ℝ≥0) (hLip : ∀ i, LipschitzWith (L i) (T i)) (hL : Measurable L)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hMean : (∫⁻ i, (L i : ℝ≥0∞) ∂ρ) < 1)
    (ν : Measure I) [IsProbabilityMeasure ν]
    (hν : (ν.prod ρ).map (fun z => T z.2 z.1) = ν) (x : I) (j : ℤ) :
    ν = (Measure.infinitePi (fun _ : ℤ => ρ)).map (fun ω => state T x ω j) := by
  let ν' := (Measure.infinitePi (fun _ : ℤ => ρ)).map (fun ω => state T x ω j)
  let _ : IsProbabilityMeasure ν' :=
    Measure.isProbabilityMeasure_map (state_measurable T hT x j).aemeasurable
  exact stationary_law_unique T hT L hLip hL ρ hMean ν ν' hν
    (state_law_stationary T hT L hLip hL ρ hMean x j)

end Mo454667Backward

end Mo454667Unique

section Mo454667Realization

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MO454667Realization

open OMA.S_mo_454667 MO454667Model

abbrev Ω := ℤ → Fin 3

noncomputable def law (p : ℝ) : Measure Ω :=
  Measure.infinitePi (fun _ : ℤ ↦ symbolLaw p)

theorem law_probability {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (law p) := by
  let _ := symbolLaw_probability hp
  unfold law
  infer_instance

private def seed : UnitInterval := ⟨0, by norm_num⟩

private theorem map_joint_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) :
    Measurable (fun z : Fin 3 × UnitInterval ↦ intervalMap f hf z.1 z.2) :=
  (intervalMap_joint_measurable hf).comp measurable_swap

noncomputable def state (f : ℝ → ℝ) (hf : IsFoldingMap f) (j : ℤ) (ω : Ω) :
    UnitInterval :=
  Mo454667Backward.state (intervalMap f hf) seed ω j

theorem state_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) (j : ℤ) :
    Measurable (state f hf j) :=
  Mo454667Backward.state_measurable (intervalMap f hf) (map_joint_measurable hf) seed j

theorem state_shift {f : ℝ → ℝ} (hf : IsFoldingMap f) (j : ℤ) (ω : Ω) :
    state f hf j (Mo454667Backward.shift ω) = state f hf (j + 1) ω :=
  Mo454667Backward.state_shift (intervalMap f hf) seed ω j

theorem shift_measurePreserving {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving Mo454667Backward.shift (law p) (law p) := by
  let _ := symbolLaw_probability hp
  exact Mo454667Backward.shift_measurePreserving (symbolLaw p)

theorem ae_state_step {f : ℝ → ℝ} (hf : IsFoldingMap f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1) :
    ∀ᵐ ω ∂law p, ∀ j : ℤ, state f hf (j + 1) ω = intervalMap f hf (ω j) (state f hf j ω) := by
  let _ := symbolLaw_probability hp
  have h := Mo454667Backward.ae_state_trajectory (intervalMap f hf)
    (mapLipschitzConstant L) (intervalMap_lipschitz hf hL)
    (measurable_of_finite _) (symbolLaw p) hMean seed
  exact h.mono fun ω hω j ↦ (hω j).2

theorem state_law {f : ℝ → ℝ} (hf : IsFoldingMap f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ) (j : ℤ) :
    MeasurePreserving (state f hf j) (law p) (intervalLaw μ) := by
  let _ := symbolLaw_probability hp
  let _ := intervalLaw_probability hstat.1
  refine ⟨state_measurable hf j, ?_⟩
  exact (Mo454667Backward.stationary_law_eq_state (intervalMap f hf) (map_joint_measurable hf)
    (mapLipschitzConstant L) (intervalMap_lipschitz hf hL) (measurable_of_finite _) (symbolLaw p)
    hMean (intervalLaw μ) (intervalLaw_stationary hf hp hstat) seed j).symm

theorem real_state_law {f : ℝ → ℝ} (hf : IsFoldingMap f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ) (j : ℤ) :
    MeasurePreserving (fun ω ↦ (state f hf j ω : ℝ)) (law p) μ :=
  (intervalLaw_measurePreserving_val hstat.1).comp (state_law hf hL hp hMean hstat j)

theorem state_symbol_law {f : ℝ → ℝ} (hf : IsFoldingMap f) {L : ℝ≥0}
    (hL : LipschitzOnWith L f UnitInterval) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ) (j : ℤ) :
    MeasurePreserving (fun ω : Ω ↦ (state f hf j ω, ω j)) (law p)
      ((intervalLaw μ).prod (symbolLaw p)) := by
  let _ := symbolLaw_probability hp
  let _ := law_probability hp
  have hX := state_law hf hL hp hMean hstat j
  have hI : Measurable (fun ω : Ω ↦ ω j) := measurable_pi_apply j
  refine ⟨hX.measurable.prodMk hI, ?_⟩
  have hi := Mo454667Backward.indep_state_current (intervalMap f hf) (map_joint_measurable hf)
    seed (symbolLaw p) j
  change IndepFun (state f hf j) (fun ω : Ω ↦ ω j) (law p) at hi
  rw [hi.map_prod_eq_prod_map_map hX.measurable.aemeasurable hI.aemeasurable, hX.map_eq]
  congr 1
  exact Measure.infinitePi_map_eval _ j

end MO454667Realization

end Mo454667Realization

section Mo454667Means

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MO454667Means

open OMA.S_mo_454667 MO454667Model MO454667Geometry MO454667Realization

noncomputable def logLipschitz (L : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (mapLipschitzConstant L (ω 0) : ℝ)

noncomputable def logDerivative (f : ℝ → ℝ) (hf : IsFoldingMap f) (ω : Ω) : ℝ :=
  Real.log (mapDerivativeMagnitude f (ω 0) (state f hf 0 ω))

theorem logLipschitz_integrable {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (L : ℝ≥0) :
    Integrable (logLipschitz L) (law p) := by
  let _ := symbolLaw_probability hp
  have hpres : MeasurePreserving (fun ω : Ω ↦ ω 0) (law p) (symbolLaw p) :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  have hf : Integrable (fun i : Fin 3 ↦ Real.log (mapLipschitzConstant L i : ℝ)) (symbolLaw p) :=
    Integrable.of_finite
  exact hpres.integrable_comp_of_integrable hf

theorem logDerivative_measurable {f : ℝ → ℝ} (hf : IsFoldingMap f) {K : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x))) :
    Measurable (logDerivative f hf) := by
  have h : Measurable (fun z : UnitInterval × Fin 3 ↦
      Real.log (mapDerivativeMagnitude f z.2 z.1)) :=
    measurable_from_prod_countable_left (fun i ↦
      (log_mapDerivativeMagnitude_lipschitz hK i).continuous.measurable.comp measurable_subtype_coe)
  exact h.comp ((state_measurable hf 0).prodMk (measurable_pi_apply 0))

theorem logDerivative_integrable {f : ℝ → ℝ} (hf : IsFoldingMap f) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : ∀ x, foldingDerivativeMagnitude f x ≤ L)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Integrable (logDerivative f hf) (law p) := by
  let _ := law_probability hp
  let C := |Real.log (1 / 2)| + |Real.log (L : ℝ)|
  refine (integrable_const C).mono' (logDerivative_measurable hf hK).aestronglyMeasurable
    (ae_of_all _ (fun ω ↦ ?_))
  change ‖Real.log (mapDerivativeMagnitude f (ω 0) (state f hf 0 ω))‖ ≤ C
  generalize h : ω 0 = i
  fin_cases i
  · change ‖Real.log (1 / 2)‖ ≤ C
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · change ‖Real.log (1 / 2)‖ ≤ C
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · change ‖Real.log (foldingDerivativeMagnitude f (state f hf 0 ω))‖ ≤ C
    have hpos := foldingDerivativeMagnitude_gt_one hf (state f hf 0 ω)
    have hlog := Real.log_le_log (zero_lt_one.trans hpos) (hL (state f hf 0 ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpos.le)]
    exact hlog.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem integral_logLipschitz_lt_zero {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {L : ℝ≥0}
    (hLpos : 0 < L) (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1) :
    (∫ ω, logLipschitz L ω ∂law p) < 0 := by
  let _ := symbolLaw_probability hp
  let ν := symbolLaw p
  have hm : Measurable (fun i : Fin 3 ↦ (mapLipschitzConstant L i : ℝ)) :=
    measurable_of_finite _
  have h₀ : ∀ i, 0 < (mapLipschitzConstant L i : ℝ) := fun i ↦ by
    exact_mod_cast mapLipschitzConstant_pos hLpos i
  have hA : (∫ i, (mapLipschitzConstant L i : ℝ) ∂ν) < 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun i ↦ (h₀ i).le)
      hm.aestronglyMeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hMean.ne_top ENNReal.one_ne_top).mpr hMean
  have h₁ : (∫ i, Real.log (mapLipschitzConstant L i : ℝ) ∂ν) ≤
      (∫ i, ((mapLipschitzConstant L i : ℝ) - 1) ∂ν) :=
    integral_mono Integrable.of_finite Integrable.of_finite
      (fun i ↦ Real.log_le_sub_one_of_pos (h₀ i))
  rw [integral_sub Integrable.of_finite (integrable_const (1 : ℝ))] at h₁
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at h₁
  have hpres : MeasurePreserving (fun ω : Ω ↦ ω 0) (law p) ν :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  change (∫ ω, Real.log (mapLipschitzConstant L (ω 0) : ℝ) ∂law p) < 0
  have hfun : Measurable (fun i : Fin 3 ↦ Real.log (mapLipschitzConstant L i : ℝ)) :=
    measurable_of_finite _
  have he := integral_map (μ := law p) hpres.measurable.aemeasurable hfun.aestronglyMeasurable
  rw [hpres.map_eq] at he
  rw [← he]
  linarith

theorem integral_logDerivative_lt_zero {f : ℝ → ℝ} (hf : IsFoldingMap f) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : ∀ x, foldingDerivativeMagnitude f x ≤ L) (hLpos : 0 < L)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1) :
    (∫ ω, logDerivative f hf ω ∂law p) < 0 := by
  have hle : ∀ ω, logDerivative f hf ω ≤ logLipschitz L ω := by
    intro ω
    exact Real.log_le_log (mapDerivativeMagnitude_pos hf _ _)
      (mapDerivativeMagnitude_le hL _ _)
  exact (integral_mono (logDerivative_integrable hf hK hL hp)
    (logLipschitz_integrable hp L) hle).trans_lt (integral_logLipschitz_lt_zero hp hLpos hMean)

end MO454667Means

end Mo454667Means

section Mo454667Avoid

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MO454667Avoid

open OMA.S_mo_454667

/-- Visits to exponentially small sets eventually disappear from the
first n+1 observations of a sequence with a common law. -/
theorem ae_eventually_avoid_small_sets {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ m, MeasurePreserving (X m) P μ)
    (A : ℕ → Set ℝ) (hA : ∀ n, MeasurableSet (A n))
    {C : ℝ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hmass : ∀ n, μ.real (A n) ≤ C * q ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, X m ω ∉ A n := by
  let S (n : ℕ) := ⋃ m : Fin (n + 1), X m ⁻¹' A n
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (C * q ^ n) := by
    have hpoly := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hq₀] using hq₁)
    have hgeo := summable_geometric_of_lt_one hq₀ hq₁
    have hidentity : (fun n : ℕ ↦ ((n : ℝ) + 1) * (C * q ^ n)) =
        fun n : ℕ ↦ C * ((n : ℝ) ^ 1 * q ^ n + q ^ n) := by
      funext n
      simp only [pow_one]
      ring
    rw [hidentity]
    exact (hpoly.add hgeo).mul_left C
  have htail (n : ℕ) : P (S n) ≤ ENNReal.ofReal (((n : ℝ) + 1) * (C * q ^ n)) := by
    have hmp (m : Fin (n + 1)) : P.real (X m ⁻¹' A n) = μ.real (A n) := by
      simp only [measureReal_def, ← (hX m).map_eq, Measure.map_apply (hX m).measurable (hA n)]
    change P (S n) ≤ _
    rw [← ofReal_measureReal (μ := P) (s := S n)]
    apply ENNReal.ofReal_le_ofReal
    calc
      P.real (S n) ≤ ∑ m : Fin (n + 1), P.real (X m ⁻¹' A n) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _m : Fin (n + 1), C * q ^ n :=
        Finset.sum_le_sum (fun m _ ↦ (hmp m).trans_le (hmass n))
      _ = ((n : ℝ) + 1) * (C * q ^ n) := by simp [nsmul_eq_mul]
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ S n :=
    ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum htail))
  filter_upwards [hBC] with ω hω
  filter_upwards [hω] with n hn
  intro m hm hmA
  exact hn (mem_iUnion.mpr ⟨⟨m, by omega⟩, hmA⟩)

theorem ae_eventually_avoid_fold_breakpoints {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : IsFoldingMap f) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hp' : 15 / 16 ≤ p) (hstat : IsStationary f p μ)
    (X : ℕ → Ω → ℝ) (hX : ∀ m, MeasurePreserving (X m) P μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
      Real.exp (-δ * n) ≤ dist (X m ω) 0 ∧
      Real.exp (-δ * n) ≤ dist (X m ω) (1 / 2) ∧
      Real.exp (-δ * n) ≤ dist (X m ω) 1 := by
  let r (n : ℕ) := Real.exp (-δ * n)
  let A (n : ℕ) : Set ℝ :=
    Metric.ball 0 (r n) ∪ Metric.ball (1 / 2) (r n) ∪ Metric.ball 1 (r n)
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet).union
      Metric.isOpen_ball.measurableSet
  have hq : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos (n : ℕ) : 0 < r n := Real.exp_pos _
  have hrad (n : ℕ) : Real.sqrt (r n) = (Real.exp (-δ / 2)) ^ n := by
    rw [← Real.exp_nat_mul, Real.sqrt_eq_iff_eq_sq (hpos n).le (Real.exp_pos _).le,
      pow_two, ← Real.exp_add]
    dsimp [r]
    ring
  have hmass (n : ℕ) : μ.real (A n) ≤ 12 * (Real.exp (-δ / 2)) ^ n := by
    rw [← hrad]
    exact MO454667Frostman.stationary_breakpoint_mass_le_sqrt hf hp hp' hstat (hpos n)
  have hBC := ae_eventually_avoid_small_sets X hX A hA (Real.exp_pos _).le hq hmass
  filter_upwards [hBC] with ω hω
  filter_upwards [hω] with n hn
  intro m hm
  have hh := hn m hm
  simpa only [A, r, mem_union, Metric.mem_ball, not_or, not_lt, and_assoc] using hh

end MO454667Avoid

end Mo454667Avoid

section Mo454667SmallBall

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MO454667SmallBall

theorem measurable_ball_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun x : ℝ ↦ μ.real (Metric.ball x r)) := by
  have h : MeasurableSet {z : ℝ × ℝ | dist z.2 z.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  simpa [Measure.real, Metric.ball, preimage] using
    (measurable_measure_prodMk_left (ν := μ) h).ennreal_toReal

theorem measurableSet_bad_ball_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (r a : ℝ) :
    MeasurableSet {x : ℝ | μ.real (Metric.ball x r) < a} :=
  measurableSet_lt (measurable_ball_mass μ r) measurable_const

private def gridCell (N : ℕ) (i : Fin (N + 1)) : Set ℝ :=
  Icc ((i.val : ℝ) / N) ((i.val + 1 : ℝ) / N)

private theorem unit_interval_grid_cover {N : ℕ} (hN : 0 < (N : ℝ)) :
    Icc (0 : ℝ) 1 ⊆ ⋃ i : Fin (N + 1), gridCell N i := by
  intro x hx
  let k := ⌊(N : ℝ) * x⌋₊
  have hlow : (k : ℝ) ≤ (N : ℝ) * x :=
    Nat.floor_le (mul_nonneg hN.le hx.1)
  have hupp : (N : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkR : (k : ℝ) ≤ (N : ℝ) :=
    hlow.trans (mul_le_of_le_one_right hN.le hx.2)
  have hk : k ≤ N := by exact_mod_cast hkR
  refine mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
  exact ⟨(div_le_iff₀ hN).mpr (by simpa [mul_comm] using hlow),
    (le_div_iff₀ hN).mpr (by simpa [mul_comm] using hupp.le)⟩

private theorem gridCell_subset_ball {N : ℕ} {r : ℝ}
    (hN' : (1 : ℝ) / N < r) (i : Fin (N + 1)) {x : ℝ} (hx : x ∈ gridCell N i) :
    gridCell N i ⊆ Metric.ball x r := by
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have he : ((i.val + 1 : ℝ) / N) - (i.val : ℝ) / N = 1 / N := by
    ring
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ := hy.1
  have h₄ := hy.2
  constructor <;> linarith

/-- The points whose radius-r balls have mass below r² carry measure at most 4r. -/
theorem measureReal_bad_ball_square_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupport : μ (Icc (0 : ℝ) 1)ᶜ = 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    μ.real {x : ℝ | μ.real (Metric.ball x r) < r ^ 2} ≤ 4 * r := by
  classical
  let E : Set ℝ := {x : ℝ | μ.real (Metric.ball x r) < r ^ 2}
  let N := ⌈2 / r⌉₊
  have hNlow : 2 / r ≤ (N : ℝ) := Nat.le_ceil _
  have hNhigh : (N : ℝ) < 2 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 0 < (N : ℝ) := (by positivity : (0 : ℝ) < 2 / r).trans_le hNlow
  have hNr : (1 : ℝ) / N < r := by
    apply (div_lt_iff₀ hN).mpr
    have hh := (div_le_iff₀ hr).mp hNlow
    linarith [mul_comm (N : ℝ) r]
  let S (i : Fin (N + 1)) := gridCell N i ∩ E
  have hsub : E ∩ Icc (0 : ℝ) 1 ⊆ ⋃ i : Fin (N + 1), S i := by
    rintro x ⟨hx, hxunit⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (unit_interval_grid_cover hN hxunit)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have hS (i : Fin (N + 1)) : μ.real (S i) ≤ r ^ 2 := by
    by_cases hi : (S i).Nonempty
    · obtain ⟨x, hx, hxE⟩ := hi
      have hxmass : μ.real (Metric.ball x r) < r ^ 2 := hxE
      exact (measureReal_mono (inter_subset_left.trans
        (gridCell_subset_ball hNr i hx))).trans hxmass.le
    · rw [not_nonempty_iff_eq_empty.mp hi, measureReal_empty]
      positivity
  have he : μ.real E = μ.real (E ∩ Icc (0 : ℝ) 1) := by
    have hz : μ (E \ Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hsupport
    simpa [measureReal_def, hz] using
      (measureReal_inter_add_sdiff (μ := μ) (s := E) (measurableSet_Icc (a := (0 : ℝ))
        (b := 1))).symm
  change μ.real E ≤ 4 * r
  rw [he]
  calc
    μ.real (E ∩ Icc (0 : ℝ) 1) ≤ μ.real (⋃ i : Fin (N + 1), S i) := measureReal_mono hsub
    _ ≤ ∑ i : Fin (N + 1), μ.real (S i) := measureReal_iUnion_fintype_le S
    _ ≤ ∑ _i : Fin (N + 1), r ^ 2 := Finset.sum_le_sum (fun i _ ↦ hS i)
    _ = ((N : ℝ) + 1) * r ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (2 / r + 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
    _ ≤ 4 * r := by
      have hcalc : (2 / r + 2) * r ^ 2 = 2 * r + 2 * r ^ 2 := by
        field_simp [hr.ne']
      rw [hcalc]
      nlinarith [mul_le_of_le_one_right hr.le hr']

/-- Along any sequence with a common law on [0,1], balls of radius
\(\exp(-\delta n)\) have mass at least \(\exp(-2\delta n)\) eventually almost surely. -/
theorem ae_eventually_log_ball_mass_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupport : μ (Icc (0 : ℝ) 1)ᶜ = 0) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, MeasurePreserving (X n) P μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      -2 * δ * n ≤ Real.log (μ.real (Metric.ball (X n ω) (Real.exp (-δ * n)))) ∧
      Real.log (μ.real (Metric.ball (X n ω) (Real.exp (-δ * n)))) ≤ 0 := by
  let r (n : ℕ) := Real.exp (-δ * n)
  have hpos (n : ℕ) : 0 < r n := Real.exp_pos _
  have hr (n : ℕ) : r n ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n))
  have hrpow (n : ℕ) : r n = (Real.exp (-δ)) ^ n := by
    rw [← Real.exp_nat_mul, mul_comm]
  have hsum : Summable (fun n : ℕ ↦ 4 * r n) := by
    simp only [hrpow]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))).mul_left 4
  let E (n : ℕ) := {x : ℝ | μ.real (Metric.ball x (r n)) < (r n) ^ 2}
  let S (n : ℕ) := X n ⁻¹' E n
  have hmeas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_bad_ball_mass μ _ _
  have htail (n : ℕ) : P (S n) ≤ ENNReal.ofReal (4 * r n) := by
    have heq : P (S n) = μ (E n) := by
      rw [← (hX n).map_eq, Measure.map_apply (hX n).measurable (hmeas n)]
    rw [heq, ← ofReal_measureReal (μ := μ) (s := E n)]
    exact ENNReal.ofReal_le_ofReal (measureReal_bad_ball_square_le hsupport (hpos n) (hr n))
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ S n :=
    ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum htail))
  filter_upwards [hBC] with ω hω
  filter_upwards [hω] with n hn
  have hb : (r n) ^ 2 ≤ μ.real (Metric.ball (X n ω) (r n)) :=
    le_of_not_gt hn
  have hbpos : 0 < μ.real (Metric.ball (X n ω) (r n)) := (pow_pos (hpos n) _).trans_le hb
  have hl := Real.log_le_log (pow_pos (hpos n) 2) hb
  rw [Real.log_pow, show Real.log (r n) = -δ * n by simp [r]] at hl
  have hupper : μ.real (Metric.ball (X n ω) (r n)) ≤ 1 := by
    simpa [measureReal_def] using
      (measureReal_mono (μ := μ) (subset_univ (Metric.ball (X n ω) (r n))))
  refine ⟨?_, ?_⟩
  · change -2 * δ * n ≤ Real.log (μ.real (Metric.ball (X n ω) (r n)))
    norm_num at hl
    linarith only [hl]
  · change Real.log (μ.real (Metric.ball (X n ω) (r n))) ≤ 0
    simpa only [Real.log_one] using Real.log_le_log hbpos hupper

end MO454667SmallBall

end Mo454667SmallBall

section Mo454667TrajectoryPath

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MO454667TrajectoryPath

open OMA.S_mo_454667 MO454667Model MO454667Path MO454667Branches MO454667Geometry

def backwardSum (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a (-(k : ℤ) - 1)

theorem forward_sum_eq_backward_difference (a : ℤ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    (∑ k ∈ Finset.range j, a (-(n : ℤ) + (k : ℤ))) =
      backwardSum a n - backwardSum a (n - j) := by
  have hsplit := Finset.sum_range_add (fun k : ℕ ↦ a (-(k : ℤ) - 1)) (n - j) j
  rw [Nat.sub_add_cancel hj] at hsplit
  change backwardSum a n = backwardSum a (n - j) +
    ∑ k ∈ Finset.range j, a (-((n - j + k : ℕ) : ℤ) - 1) at hsplit
  rw [hsplit, add_sub_cancel_left, ← Finset.sum_range_reflect
    (fun k ↦ a (-(n : ℤ) + (k : ℤ))) j]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  congr 1
  norm_cast
  rw [Int.natCast_add, Int.natCast_sub hj]
  omega

theorem orbitPoint_eq_trajectory (G : ℤ → ℝ → ℝ) (X : ℤ → ℝ)
    (hstep : ∀ t : ℤ, X (t + 1) = G t (X t)) (s : ℤ) (j : ℕ) :
    orbitPoint (fun k ↦ G (s + (k : ℤ))) (X s) j = X (s + (j : ℤ)) := by
  induction j with
  | zero => simp [orbitPoint]
  | succ j ih =>
      rw [orbitPoint, ih, ← hstep]
      congr 1
      omega

noncomputable def pathRadius (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-δ * n)

def pathTime (n j : ℕ) : ℤ := -(n : ℤ) + (j : ℤ)

noncomputable def pathInterval (f : ℝ → ℝ) (I : ℤ → Fin 3) (X : ℤ → ℝ)
    (δ : ℝ) (n j : ℕ) : Set ℝ :=
  orbitInterval (fun k ↦ realMap f (I (pathTime n k)))
    (X (-(n : ℤ)) - pathRadius δ n) (X (-(n : ℤ)) + pathRadius δ n) j

theorem pathInterval_initial (f : ℝ → ℝ) (I : ℤ → Fin 3) (X : ℤ → ℝ) (δ : ℝ) (n : ℕ) :
    pathInterval f I X δ n 0 = Metric.ball (X (-(n : ℤ))) (pathRadius δ n) := by
  have hR : 0 < pathRadius δ n := Real.exp_pos _
  unfold pathInterval orbitInterval
  simp only [orbitPoint, min_eq_left (show X (-(n : ℤ)) - pathRadius δ n ≤
    X (-(n : ℤ)) + pathRadius δ n by linarith),
    max_eq_right (show X (-(n : ℤ)) - pathRadius δ n ≤
    X (-(n : ℤ)) + pathRadius δ n by linarith)]
  ext y
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · intro hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Estimates for one finite path, retaining the intervals in chronological
order. The branch mass statement accounts for the fold on each local image. -/
structure FinitePathEstimates (f : ℝ → ℝ) (p : ℝ) (μ : Measure ℝ)
    (I : ℤ → Fin 3) (X : ℤ → ℝ) (δ lyap η : ℝ) (n : ℕ) : Prop where
  initial_mass :
    -2 * δ * n ≤ Real.log (μ.real (pathInterval f I X δ n 0)) ∧
      Real.log (μ.real (pathInterval f I X δ n 0)) ≤ 0
  interval_center : ∀ j ≤ n, X (pathTime n j) ∈ pathInterval f I X δ n j
  interval_positive : ∀ j ≤ n, 0 < μ.real (pathInterval f I X δ n j)
  interval_small : ∀ j ≤ n,
    pathInterval f I X δ n j ⊆ Metric.ball (X (pathTime n j)) (2 * pathRadius (δ / 2) n)
  branch_step : ∀ j < n,
    let a := branchCode (I (pathTime n j)) (X (pathTime n j))
    (branchMeasure f p μ a) (pathInterval f I X δ n (j + 1)) =
      ENNReal.ofReal (branchWeight p a) * μ (pathInterval f I X δ n j)
  terminal_sandwich :
    Metric.ball (X 0) (Real.exp ((lyap - δ - η) * n)) ⊆ pathInterval f I X δ n n ∧
      pathInterval f I X δ n n ⊆ Metric.ball (X 0) (Real.exp ((lyap - δ + η) * n))

private theorem interval_abs_dist {a b c R : ℝ}
    (ha : dist a c ≤ R) (hb : dist b c ≤ R) (hR : 0 < R) :
    Ioo (min a b) (max a b) ⊆ Metric.ball c (2 * R) := by
  rw [Real.dist_eq, abs_le] at ha hb
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hl : -R ≤ min a b - c := by
    have hmin : c - R ≤ min a b := le_min (by linarith [ha.1]) (by linarith [hb.1])
    linarith
  have hu : max a b - c ≤ R := by
    have hmax : max a b ≤ c + R := max_le (by linarith [ha.2]) (by linarith [hb.2])
    linarith
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem finite_path_estimates_of_bounds {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K L : ℝ≥0} (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : LipschitzOnWith L f UnitInterval) (hLpos : 0 < L)
    (I : ℤ → Fin 3) (X : ℤ → ℝ)
    (hX : ∀ t : ℤ, X t ∈ UnitInterval) (hS : ∀ t : ℤ, X t ∈ μ.support)
    (hstep : ∀ t : ℤ, X (t + 1) = realMap f (I t) (X t))
    {δ lyap η : ℝ} (hδ : 0 < δ) (n : ℕ)
    (havoid : ∀ j ≤ n, pathRadius (δ / 2) n < dist (X (pathTime n j)) 0 ∧
      pathRadius (δ / 2) n < dist (X (pathTime n j)) (1 / 2) ∧
      pathRadius (δ / 2) n < dist (X (pathTime n j)) 1)
    (hprefix : ∀ j ≤ n,
      (∑ k ∈ Finset.range j, Real.log (mapLipschitzConstant L (I (pathTime n k)))) ≤
        (δ / 2) * n)
    (hinit : -2 * δ * n ≤ Real.log (μ.real (Metric.ball (X (-(n : ℤ))) (pathRadius δ n))) ∧
      Real.log (μ.real (Metric.ball (X (-(n : ℤ))) (pathRadius δ n))) ≤ 0)
    (hrate : |backwardSum (fun t ↦ Real.log (mapDerivativeMagnitude f (I t) (X t))) n - lyap * n| ≤
      (η / 2) * n)
    (herror : (K : ℝ) * pathRadius (δ / 2) n ≤ η / 2) :
    FinitePathEstimates f p μ I X δ lyap η n := by
  let x := X (-(n : ℤ))
  let r := pathRadius δ n
  let R := pathRadius (δ / 2) n
  let g (j : ℕ) := realMap f (I (pathTime n j))
  let D (j : ℕ) := mapDerivativeMagnitude f (I (pathTime n j))
  let A (j : ℕ) := mapLipschitzConstant L (I (pathTime n j))
  let J (j : ℕ) := pathInterval f I X δ n j
  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  have hrR : r ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hx : x ∈ UnitInterval := hX _
  have hu : x - r ∈ UnitInterval := by
    have hh : R < dist x 0 := by simpa [pathTime, x, R] using (havoid 0 (Nat.zero_le n)).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hh
    exact ⟨by linarith, by linarith [hx.2]⟩
  have hv : x + r ∈ UnitInterval := by
    have hh : R < dist x 1 := by simpa [pathTime, x, R] using (havoid 0 (Nat.zero_le n)).2.2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hh
    exact ⟨by linarith [hx.1], by linarith⟩
  have htrack (j : ℕ) : orbitPoint g x j = X (pathTime n j) :=
    orbitPoint_eq_trajectory (fun t ↦ realMap f (I t)) X hstep (-(n : ℤ)) j
  have hmaps (j : ℕ) : MapsTo (g j) UnitInterval UnitInterval := realMap_mapsTo_unit hf _
  have hlips (j : ℕ) : LipschitzOnWith (A j) (g j) UnitInterval := realMap_lipschitzOn hL _
  have hprod (j : ℕ) (hj : j ≤ n) : (∏ k ∈ Finset.range j, (A k : ℝ)) * r ≤ R := by
    have he : Real.exp (∑ k ∈ Finset.range j, Real.log (A k : ℝ)) =
        ∏ k ∈ Finset.range j, (A k : ℝ) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (by
        exact_mod_cast mapLipschitzConstant_pos hLpos (I (pathTime n k)))
    rw [← he]
    change Real.exp (∑ k ∈ Finset.range j, Real.log (A k : ℝ)) * Real.exp (-δ * n) ≤
      Real.exp (-(δ / 2) * n)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := hprefix j hj
    change (∑ k ∈ Finset.range j, Real.log (A k : ℝ)) ≤ (δ / 2) * n at h
    linarith
  have hu₀ : dist (x - r) x = r := by
    rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
  have hv₀ : dist (x + r) x = r := by
    rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
  have hsmall (j : ℕ) (hj : j ≤ n) :
      dist (orbitPoint g (x - r) j) (orbitPoint g x j) ≤ R ∧
      dist (orbitPoint g (x + r) j) (orbitPoint g x j) ≤ R := by
    constructor
    · have h := orbitPoint_dist_le_prod hu hx hmaps hlips j
      rw [hu₀] at h
      exact h.trans (hprod j hj)
    · have h := orbitPoint_dist_le_prod hv hx hmaps hlips j
      rw [hv₀] at h
      exact h.trans (hprod j hj)
  have hbranches (j : ℕ) (hj : j < n) :
      ∃ a b, IntervalBranch (g j) (D j) K a b ∧ orbitPoint g x j ∈ Icc a b ∧
        orbitPoint g (x - r) j ∈ Icc a b ∧ orbitPoint g (x + r) j ∈ Icc a b ∧
        J j ⊆ branchDomain (branchCode (I (pathTime n j)) (X (pathTime n j))) := by
    obtain ⟨huj, hvj⟩ := hsmall j hj.le
    rw [htrack] at huj hvj
    have hseam := (havoid j hj.le).2.1
    obtain ⟨a, b, hB, hxj, huj', hvj', hsub⟩ :=
      concrete_branch_geometry hf hK hL (I (pathTime n j)) (hX _) (orbitPoint_mem hu hmaps j)
        (orbitPoint_mem hv hmaps j) (huj.trans_lt hseam) (hvj.trans_lt hseam)
    exact ⟨a, b, hB, htrack j ▸ hxj, huj', hvj', hsub⟩
  have hcenter (j : ℕ) (hj : j ≤ n) : X (pathTime n j) ∈ J j := by
    have h₀ : x ∈ Ioo (min (x - r) (x + r)) (max (x - r) (x + r)) := by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith, by linarith⟩
    rw [← htrack]
    exact orbitInterval_trace h₀ (n := n) (D := D) (K := K) (fun k hk ↦ by
      obtain ⟨a, b, h, _, hu', hv', _⟩ := hbranches k hk
      exact ⟨a, b, h, hu', hv'⟩) j hj
  have hJs (j : ℕ) : IsOpen (J j) := isOpen_Ioo
  have hs (j : ℕ) (hj : j ≤ n) :
      J j ⊆ Metric.ball (X (pathTime n j)) (2 * R) := by
    rw [← htrack]
    exact interval_abs_dist (hsmall j hj).1 (hsmall j hj).2 hR
  have hfinal := orbitInterval_ball_sandwich (K := K) (D := D) (n := n) hr
    (fun j hj ↦ by
      obtain ⟨a, b, h, hx', hu', hv', _⟩ := hbranches j hj
      exact ⟨a, b, h, hx', hu', hv'⟩)
    (fun j hj ↦ hsmall j hj.le)
  have hsD : (∑ j ∈ Finset.range n, Real.log (D j (orbitPoint g x j))) =
      backwardSum (fun t ↦ Real.log (mapDerivativeMagnitude f (I t) (X t))) n := by
    simp_rw [htrack]
    unfold D pathTime
    rw [forward_sum_eq_backward_difference
      (fun t ↦ Real.log (mapDerivativeMagnitude f (I t) (X t))) (Nat.le_refl n), Nat.sub_self]
    simp [backwardSum]
  dsimp only at hfinal
  rw [hsD, htrack] at hfinal
  have ht : pathTime n n = 0 := by simp [pathTime]
  rw [ht] at hfinal
  have hlogr : Real.log r = -δ * n := Real.log_exp _
  rw [hlogr] at hfinal
  have he : (n : ℝ) * (K : ℝ) * R ≤ (η / 2) * n := by
    have h := mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg n)
    change (n : ℝ) * ((K : ℝ) * R) ≤ (n : ℝ) * (η / 2) at h
    simpa only [mul_assoc, mul_comm (η / 2)] using h
  obtain ⟨hRateLo, hRateHi⟩ := abs_le.mp hrate
  refine ⟨?_, hcenter, ?_, hs, ?_, ?_⟩
  · simpa only [pathInterval_initial] using hinit
  · intro j hj
    have hnh := (hJs j).mem_nhds (hcenter j hj)
    have hpos := (Measure.mem_support_iff_forall _).mp (hS _) _ hnh
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  · intro j hj
    let a := branchCode (I (pathTime n j)) (X (pathTime n j))
    obtain ⟨l, u, hB, hXj, hUj, hVj, hsub⟩ := hbranches j hj
    have hnext : g j '' J j = J (j + 1) := orbitInterval_step hB hUj hVj
    have hmap : branchMap f a = g j := branchMap_code_eq (hX _) _
    change (branchMeasure f p μ a) (J (j + 1)) = ENNReal.ofReal (branchWeight p a) * μ (J j)
    rw [← hnext, ← hmap]
    have hjmeas : MeasurableSet (branchMap f a '' J j) := by
      rw [hmap, hnext]
      exact (hJs (j + 1)).measurableSet
    exact branchMeasure_image hf p μ a hsub hjmeas
  · constructor
    · exact (Metric.ball_subset_ball (Real.exp_le_exp.mpr (by linarith))).trans hfinal.1
    · exact hfinal.2.trans (Metric.ball_subset_ball (Real.exp_le_exp.mpr (by linarith)))

/-- A fixed positive initial exponent gives almost-sure finite orbit
interval estimates once the two backward means have been identified. -/
theorem ae_finite_path_estimates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : IsFoldingMap f) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hp' : 15 / 16 ≤ p) (hstat : IsStationary f p μ) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : LipschitzOnWith L f UnitInterval) (hLpos : 0 < L)
    (I : ℤ → Ω → Fin 3) (X : ℤ → Ω → ℝ)
    (hunit : ∀ t ω, X t ω ∈ UnitInterval)
    (hLaw : ∀ t, MeasurePreserving (X t) P μ)
    (hstep : ∀ᵐ ω ∂P, ∀ t : ℤ, X (t + 1) ω = realMap f (I t ω) (X t ω))
    {κ lyap : ℝ} (hκ : κ ≤ 0)
    (hLipRate : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ backwardSum (fun t ↦ Real.log (mapLipschitzConstant L (I t ω))) n / n)
      atTop (𝓝 κ))
    (hDerivativeRate : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ backwardSum (fun t ↦ Real.log (mapDerivativeMagnitude f (I t ω) (X t ω))) n / n)
      atTop (𝓝 lyap))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      FinitePathEstimates f p μ (fun t ↦ I t ω) (fun t ↦ X t ω) δ lyap η n := by
  have hStart := MO454667SmallBall.ae_eventually_log_ball_mass_bound hstat.1
    (fun n : ℕ ↦ X (-(n : ℤ))) (fun n ↦ hLaw (-(n : ℤ))) hδ
  have hAvoid := MO454667Avoid.ae_eventually_avoid_fold_breakpoints hf hp hp' hstat
     (fun n : ℕ ↦ X (-(n : ℤ))) (fun n ↦ hLaw (-(n : ℤ))) (δ := δ / 4) (by positivity)
  have hSupport : ∀ᵐ ω ∂P, ∀ t : ℤ, X t ω ∈ μ.support := by
    rw [ae_all_iff]
    intro t
    exact (hLaw t).quasiMeasurePreserving.ae (Measure.support_mem_ae (μ := μ))
  have hdecay : Tendsto (pathRadius (δ / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [pathRadius, neg_mul, Function.comp_def] using
      (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < δ / 2 by positivity)))
  have hErrorLim : Tendsto (fun n ↦ (K : ℝ) * pathRadius (δ / 2) n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdecay
  have hErrors := (tendsto_order.mp hErrorLim).2 (η / 2) (by positivity)
  filter_upwards [hStart, hAvoid, hSupport, hstep, hLipRate, hDerivativeRate] with ω hSt hAv hSu
    hStep hLip hDeriv
  have hprefix := eventually_backward_sum_sub_le hLip hκ (ε := δ / 2) (by positivity)
  have hExp := (Metric.tendsto_nhds.mp hDeriv) (η / 2) (by positivity)
  filter_upwards [hSt, hAv, hprefix, hExp, hErrors, eventually_gt_atTop (0 : ℕ)] with n hnStart
    hnAvoid hnPrefix hnExp hnError hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply finite_path_estimates_of_bounds hf hK hL hLpos (fun t ↦ I t ω) (fun t ↦ X t ω)
    (fun t ↦ hunit t ω) hSu hStep hδ n _ _ hnStart _ hnError.le
  · intro j hj
    have hj' : n - j ≤ n := Nat.sub_le _ _
    have htime : pathTime n j = -((n - j : ℕ) : ℤ) := by
      unfold pathTime
      rw [Int.natCast_sub hj]
      ring
    rw [htime]
    have hN : pathRadius (δ / 2) n < Real.exp (-(δ / 4) * n) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hnR)
    exact ⟨hN.trans_le (hnAvoid (n - j) hj').1, hN.trans_le (hnAvoid (n - j) hj').2.1,
      hN.trans_le (hnAvoid (n - j) hj').2.2⟩
  · intro j hj
    unfold pathTime
    rw [forward_sum_eq_backward_difference
      (fun t ↦ Real.log (mapLipschitzConstant L (I t ω) : ℝ)) hj]
    exact hnPrefix (n - j) (Nat.sub_le _ _)
  · let S := backwardSum (fun t ↦ Real.log (mapDerivativeMagnitude f (I t ω) (X t ω))) n
    change |S - lyap * n| ≤ (η / 2) * n
    change dist (S / (n : ℝ)) lyap < η / 2 at hnExp
    have he : (S - lyap * (n : ℝ)) / (n : ℝ) = S / (n : ℝ) - lyap := by
      field_simp [hnR.ne']
    rw [Real.dist_eq, ← he, abs_div, abs_of_pos hnR] at hnExp
    exact ((div_lt_iff₀ hnR).mp hnExp).le

end MO454667TrajectoryPath

end Mo454667TrajectoryPath

section Mo454667Ergodic

namespace Mo454667Ergodic

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*}

noncomputable def runningMax (T : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (f x + runningMax T f n (T x))

theorem runningMax_nonneg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ runningMax T f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem runningMax_mono (T : Ω → Ω) (f : Ω → ℝ) (x : Ω) :
    Monotone fun n => runningMax T f n x := by
  have h (n : ℕ) (y : Ω) : runningMax T f n y ≤ runningMax T f (n + 1) y := by
    induction n generalizing y with
    | zero => exact le_max_left _ _
    | succ n ih =>
      exact max_le_max le_rfl (add_le_add le_rfl (ih (T y)))
  exact monotone_nat_of_le_succ fun n => h n x

theorem birkhoffSum_le_runningMax (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    birkhoffSum T f n x ≤ runningMax T f n x := by
  induction n generalizing x with
  | zero => simp [runningMax]
  | succ n ih =>
    rw [birkhoffSum_succ', runningMax]
    exact (add_le_add le_rfl (ih (T x))).trans (le_max_right _ _)

variable [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

theorem measurable_runningMax {f : Ω → ℝ} (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (runningMax T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

theorem integrable_runningMax {f : Ω → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) (n : ℕ) : Integrable (runningMax T f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ μ
  | succ n ih =>
    have hi := hf.add (hT.integrable_comp_of_integrable ih)
    apply hi.norm.mono' ((aemeasurable_const.max hi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    filter_upwards with x
    change ‖max 0 (f x + runningMax T f n (T x))‖ ≤ ‖f x + runningMax T f n (T x)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (le_abs_self _)

theorem integral_nonneg_on_runningMax {f : Ω → ℝ} (hT : MeasurePreserving T μ μ)
    (hm : Measurable f) (hi : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < runningMax T f n x}, f x ∂μ := by
  let H := runningMax T f n
  let A : Set Ω := {x | 0 < H x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_runningMax hT.measurable hm n)
  have hH : Integrable H μ := integrable_runningMax hT hi n
  have hHT : Integrable (fun x => H (T x)) μ := hT.integrable_comp_of_integrable hH
  have hle (x : Ω) : H x - H (T x) ≤ A.indicator f x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hx' : 0 < runningMax T f n x := hx
      have hn : n ≠ 0 := by intro hn; simp [hn, runningMax] at hx'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hx₁ : 0 < f x + runningMax T f k (T x) := by
        simpa only [runningMax, lt_max_iff, lt_irrefl, false_or] using hx'
      change max 0 (f x + runningMax T f k (T x)) - runningMax T f (k + 1) (T x) ≤ f x
      rw [max_eq_right hx₁.le]
      linarith [runningMax_mono T f (T x) (Nat.le_succ k)]
    · rw [Set.indicator_of_notMem hx]
      have hzero : H x = 0 := le_antisymm (not_lt.mp hx) (runningMax_nonneg T f n x)
      rw [hzero, zero_sub]
      exact neg_nonpos.mpr (runningMax_nonneg T f n (T x))
  have hM : ∫ x, H (T x) ∂μ = ∫ x, H x ∂μ := by
    have hs : AEStronglyMeasurable H (μ.map T) := by
      rw [hT.map_eq]
      exact hH.aestronglyMeasurable
    rw [← integral_map hT.measurable.aemeasurable hs, hT.map_eq]
  have hI := integral_mono (hH.sub hHT) (hi.indicator hA) hle
  change (∫ x, H x - H (T x) ∂μ) ≤ ∫ x, A.indicator f x ∂μ at hI
  rw [integral_sub hH hHT, hM, sub_self, integral_indicator hA] at hI
  exact hI

theorem maximal_birkhoffAverage_bound [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hT : MeasurePreserving T μ μ) (hm : Measurable g) (hi : Integrable g μ)
    (h₀ : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 < a) :
    μ {x | ∃ n, a < birkhoffAverage ℝ T g n x} ≤ ENNReal.ofReal ((∫ x, g x ∂μ) / a) := by
  let f : Ω → ℝ := fun x => g x - a
  let A : ℕ → Set Ω := fun n => {x | 0 < runningMax T f n x}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_runningMax hT.measurable (hm.sub measurable_const) n)
  have hmono : Monotone A := fun i j hij x hx => hx.trans_le (runningMax_mono T f x hij)
  have hbound (n : ℕ) : μ (A n) ≤ ENNReal.ofReal ((∫ x, g x ∂μ) / a) := by
    have hz := integral_nonneg_on_runningMax hT (hm.sub measurable_const) (hi.sub (integrable_const a)) n
    change 0 ≤ ∫ x in A n, (g x - a) ∂μ at hz
    rw [integral_sub hi.integrableOn (integrable_const a), setIntegral_const] at hz
    have hle : (∫ x in A n, g x ∂μ) ≤ ∫ x, g x ∂μ := by
      rw [← integral_indicator (hA n)]
      apply integral_mono (hi.indicator (hA n)) hi
      intro x
      by_cases hx : x ∈ A n <;> simp [hx, h₀ x]
    have hh : μ.real (A n) ≤ (∫ x, g x ∂μ) / a := by
      apply (le_div_iff₀ ha).2
      exact (sub_nonneg.mp hz).trans hle
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (A n))] using
      ENNReal.ofReal_le_ofReal hh
  have hsub : {x | ∃ n, a < birkhoffAverage ℝ T g n x} ⊆ ⋃ n, A n := by
    rintro x ⟨n, hn⟩
    have hn₀ : n ≠ 0 := by intro hn₀; simp [hn₀, birkhoffAverage_zero, not_lt.mpr ha.le] at hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
    rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hn'] at hn
    have hsum : birkhoffSum T f n x = birkhoffSum T g n x - (n : ℝ) * a := by
      change birkhoffSum T (g - fun _ => a) n x = _
      rw [birkhoffSum_sub]
      simp [birkhoffSum, nsmul_eq_mul]
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    exact (show 0 < birkhoffSum T f n x by rw [hsum, sub_pos, mul_comm]; exact hn).trans_le
      (birkhoffSum_le_runningMax T f n x)
  apply (measure_mono hsub).trans
  rw [hmono.measure_iUnion]
  exact iSup_le hbound

omit [MeasurableSpace Ω] in
theorem norm_birkhoffAverage_sub_le (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    ‖birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T g n x‖ ≤
      birkhoffAverage ℝ T (fun y => ‖f y - g y‖) n x := by
  have h := congrFun (congrFun (birkhoffAverage_sub (R := ℝ) (f := T) (g := f) (g' := g)) n) x
  simp only [Pi.sub_apply] at h
  rw [← h]
  simp only [birkhoffAverage, smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  gcongr
  exact norm_sum_le _ _

theorem ae_tendsto_birkhoffAverage_of_approx [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hmf : Measurable f) (hif : Integrable f μ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      (∫ x, ‖f x - g x‖ ∂μ) ≤ ε ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (∫ y, g y ∂μ)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let q : ℕ → ℝ := fun k => (1 / 2) ^ k
  have qpos (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have qle (k : ℕ) : q k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose g hmg hig hclose hgood using fun k : ℕ => happrox (q k ^ 2) (by positivity)
  let E : ℕ → Set Ω := fun k => {x | ∃ n, q k < birkhoffAverage ℝ T (fun y => ‖f y - g k y‖) n x}
  have hE (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (q k) := by
    have hm : Measurable (fun y => ‖f y - g k y‖) := (hmf.sub (hmg k)).norm
    have hi : Integrable (fun y => ‖f y - g k y‖) μ := (hif.sub (hig k)).norm
    have h := maximal_birkhoffAverage_bound hT hm hi (fun _ => norm_nonneg _) (qpos k)
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    apply (div_le_iff₀ (qpos k)).2
    simpa only [pow_two] using hclose k
  have htsum : (∑' k, μ (E k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (qpos k).le)]
    · exact ENNReal.ofReal_ne_top
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hAE := ae_finite_setOfPred_mem htsum
  have hall := ae_all_iff.mpr hgood
  filter_upwards [hAE, hall] with x hx hgx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hav : ∀ᶠ k : ℕ in atTop, x ∉ E k := by
    rw [← Nat.cofinite_eq_atTop]
    exact hx.eventually_cofinite_notMem
  have hsmall : ∀ᶠ k : ℕ in atTop, q k < ε / 3 :=
    hq.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k, hk, hk'⟩ := (hav.and hsmall).exists
  have hnear (n : ℕ) : dist (birkhoffAverage ℝ T f n x) (birkhoffAverage ℝ T (g k) n x) ≤ q k := by
    rw [dist_eq_norm]
    apply (norm_birkhoffAverage_sub_le T f (g k) n x).trans
    exact not_lt.mp fun h => hk ⟨n, h⟩
  have hmean : dist (∫ y, g k y ∂μ) (∫ y, f y ∂μ) ≤ q k := by
    rw [dist_comm, dist_eq_norm, ← integral_sub hif (hig k)]
    exact (norm_integral_le_integral_norm _).trans
      ((hclose k).trans (by nlinarith [mul_nonneg (qpos k).le (sub_nonneg.mpr (qle k))]))
  filter_upwards [Metric.tendsto_nhds.mp (hgx k) (ε / 3) (by positivity)] with n hn
  have hd₀ := dist_triangle (birkhoffAverage ℝ T f n x) (birkhoffAverage ℝ T (g k) n x)
    (∫ y, f y ∂μ)
  have hd₁ := dist_triangle (birkhoffAverage ℝ T (g k) n x) (∫ y, g k y ∂μ)
    (∫ y, f y ∂μ)
  linarith [hnear n]

end Mo454667Ergodic

namespace Mo454667Ergodic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

def shift {A : Type*} (d : ℤ) (ω : ℤ → A) (j : ℤ) : A := ω (j + d)

theorem shift_iterate {A : Type*} (d : ℤ) (n : ℕ) (ω : ℤ → A) (j : ℤ) :
    ((shift d)^[n] ω) j = ω (j + (n : ℤ) * d) := by
  induction n generalizing ω j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, shift]
    congr 1
    push_cast
    ring

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

noncomputable abbrev bernoulli (ν : Measure A) : Measure (ℤ → A) :=
  Measure.infinitePi (fun _ : ℤ => ν)

theorem measurePreserving_shift (ν : Measure A) [IsProbabilityMeasure ν] (d : ℤ) :
    MeasurePreserving (shift (A := A) d) (bernoulli ν) (bernoulli ν) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (i + d)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => add_right_cancel h)

def cylinder (s : Finset ℤ) (H : (s → A) → ℝ) (ω : ℤ → A) : ℝ := H fun i => ω i

theorem measurable_cylinder {s : Finset ℤ} {H : (s → A) → ℝ} (hH : Measurable H) :
    Measurable (cylinder s H) :=
  hH.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℤ))

theorem independent_cylinder_blocks {s : Finset ℤ} {H : (s → A) → ℝ} (hH : Measurable H)
    {m : ℕ} (hs : ∀ j ∈ s, -((m : ℤ)) ≤ j ∧ j ≤ m) (r : ℕ) :
    Pairwise (fun i j : ℕ => IndepFun
      (fun ω => cylinder s H ((shift 1)^[i * (2 * m + 1) + r] ω))
      (fun ω => cylinder s H ((shift 1)^[j * (2 * m + 1) + r] ω)) (bernoulli ν)) := by
  let k := 2 * m + 1
  let J : ℤ → Finset ℤ := fun a => s.map (Equiv.addRight a).toEmbedding
  let vproj (a : ℤ) (v : J a → A) : s → A := fun j =>
    v ⟨(j : ℤ) + a, Finset.mem_map.mpr ⟨j, j.2, rfl⟩⟩
  have hv (a : ℤ) : Measurable (H ∘ vproj a) :=
    hH.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have hJ (i j : ℕ) (hij : i ≠ j) :
      Disjoint (J ((i * k + r : ℕ) : ℤ)) (J ((j * k + r : ℕ) : ℤ)) := by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (by omega)).symm
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_map.mp hy
    change a + ((i * k + r : ℕ) : ℤ) = x at hax
    change b + ((j * k + r : ℕ) : ℤ) = x at hbx
    have hdiff : (1 : ℤ) ≤ (j : ℤ) - i := by omega
    have hdiffk := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ (k : ℤ) by positivity)
    push_cast at hax hbx
    have hkr : (k : ℤ) = 2 * m + 1 := by simp [k]
    nlinarith [(hs a ha).2, (hs b hb).1]
  have hcoord : iIndepFun (fun (j : ℤ) (ω : ℤ → A) => ω j) (bernoulli ν) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  intro i j hij
  let a : ℤ := (i * k + r : ℕ)
  let b : ℤ := (j * k + r : ℕ)
  have h := hcoord.indepFun_finset (J a) (J b) (hJ i j hij) (fun _ => measurable_pi_apply _)
  have he (n : ℕ) : (fun ω => cylinder s H ((shift 1)^[n * k + r] ω)) =
      (H ∘ vproj ((n * k + r : ℕ) : ℤ)) ∘
        (fun (ω : ℤ → A) (u : J ((n * k + r : ℕ) : ℤ)) => ω u) := by
    funext ω
    simp only [cylinder, Function.comp_apply, shift_iterate, mul_one, vproj]
  change IndepFun (fun ω => cylinder s H ((shift 1)^[i * k + r] ω))
    (fun ω => cylinder s H ((shift 1)^[j * k + r] ω)) (bernoulli ν)
  rw [he, he]
  exact h.comp (hv a) (hv b)

theorem sum_range_blocks (f : ℕ → ℝ) (n k : ℕ) :
    (∑ j ∈ Finset.range (n * k), f j) =
      ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range k, f (i * k + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

theorem ae_tendsto_cylinder_multiples {s : Finset ℤ} {H : (s → A) → ℝ} (hH : Measurable H)
    (hI : Integrable (cylinder s H) (bernoulli ν)) {m : ℕ}
    (hs : ∀ j ∈ s, -((m : ℤ)) ≤ j ∧ j ≤ m) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto
      (fun n : ℕ => birkhoffAverage ℝ (shift 1) (cylinder s H) (n * (2 * m + 1)) ω)
      atTop (𝓝 (∫ y, cylinder s H y ∂bernoulli ν)) := by
  let f := cylinder s H
  let k := 2 * m + 1
  let μ := bernoulli ν
  let S := shift (A := A) 1
  have hS := measurePreserving_shift ν 1
  have hf := measurable_cylinder hH
  let X (r i : ℕ) (ω : ℤ → A) := f (S^[i * k + r] ω)
  have hX (r i : ℕ) : Measurable (X r i) := hf.comp (hS.iterate _).measurable
  have hint (r i : ℕ) : Integrable (X r i) μ := (hS.iterate _).integrable_comp_of_integrable hI
  have hmap (r i : ℕ) : μ.map (X r i) = μ.map f := by
    change μ.map (f ∘ S^[i * k + r]) = μ.map f
    rw [← Measure.map_map hf (hS.iterate _).measurable, (hS.iterate _).map_eq]
  have hmean (r i : ℕ) : (∫ y, X r i y ∂μ) = ∫ y, f y ∂μ := by
    have Hm : AEStronglyMeasurable f (μ.map (S^[i * k + r])) := by
      rw [(hS.iterate _).map_eq]
      exact hI.aestronglyMeasurable
    change (∫ y, f (S^[i * k + r] y) ∂μ) = ∫ y, f y ∂μ
    rw [← integral_map (hS.iterate _).measurable.aemeasurable Hm, (hS.iterate _).map_eq]
  have hSLLN (r : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X r i ω) / (n : ℝ))
        atTop (𝓝 (∫ y, f y ∂μ)) := by
    have h := strong_law_ae_real (X r) (hint r 0) (independent_cylinder_blocks hH hs r)
      (fun i => ⟨(hX r i).aemeasurable, (hX r 0).aemeasurable, (hmap r i).trans (hmap r 0).symm⟩)
    simpa only [hmean r 0] using h
  have hall := ae_all_iff.mpr hSLLN
  filter_upwards [hall] with ω hω
  change Tendsto (fun n => birkhoffAverage ℝ S f (n * k) ω) atTop (𝓝 (∫ y, f y ∂μ))
  have hlim := tendsto_finsetSum (Finset.range k) (fun r _ => hω r)
  have hk : (k : ℝ) ≠ 0 := by dsimp [k]; positivity
  have hlim' := hlim.const_mul ((k : ℝ)⁻¹)
  have heq (n : ℕ) : birkhoffAverage ℝ S f (n * k) ω =
      (k : ℝ)⁻¹ * ∑ r ∈ Finset.range k, (∑ i ∈ Finset.range n, X r i ω) / (n : ℝ) := by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, sum_range_blocks, Finset.sum_comm, Nat.cast_mul]
    simp only [X, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
    ring
  have heq' : (k : ℝ)⁻¹ * (∑ _r ∈ Finset.range k, ∫ y, f y ∂μ) = ∫ y, f y ∂μ := by
    simp [Finset.card_range, nsmul_eq_mul, hk]
  simpa only [← heq, heq'] using hlim'

theorem tendsto_average_of_multiples (v : ℕ → ℝ) {C L : ℝ} (hC : ∀ n, ‖v n‖ ≤ C)
    {k : ℕ} (hk : 0 < k)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n * k), v i) / (n * k : ℕ))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, v i) / (n : ℝ)) atTop (𝓝 L) := by
  let avg (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, v i) / (n : ℝ)
  let m (n : ℕ) := (n / k) * k
  let r (n : ℕ) := n % k
  let b (n : ℕ) := ∑ i ∈ Finset.range (r n), v (m n + i)
  have hdiv : Tendsto (fun n : ℕ => n / k) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (N * k)] with n hn
    exact (Nat.le_div_iff_mul_le hk).2 hn
  have hs : Tendsto (fun n => avg (m n)) atTop (𝓝 L) := h.comp hdiv
  have hr : Tendsto (fun n => (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hk
  have hb (n : ℕ) : ‖b n‖ ≤ (r n : ℝ) * C :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ => hC (m n + i)).trans_eq (by
      simp [nsmul_eq_mul])
  have hbL : Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => C * ((r n : ℝ) / (n : ℝ)))
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc
        _ ≤ ((r n : ℝ) * C) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          simpa only [Real.norm_eq_abs] using hb n
        _ = _ := by ring
    · simpa only [mul_zero] using hr.const_mul C
  have hf : Tendsto (fun n => 1 - (r n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  have hL := (hf.mul hs).add hbL
  simp only [one_mul, add_zero] at hL
  apply hL.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  change (1 - (r n : ℝ) / (n : ℝ)) * avg (m n) + b n / (n : ℝ) = avg n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnm : m n + r n = n := by
    simpa [m, r, Nat.mul_comm] using Nat.div_add_mod n k
  have hsum : (∑ i ∈ Finset.range n, v i) = (∑ i ∈ Finset.range (m n), v i) + b n := by
    calc
      _ = ∑ i ∈ Finset.range (m n + r n), v i := congrArg (fun t => ∑ i ∈ Finset.range t, v i) hnm.symm
      _ = _ := Finset.sum_range_add _ _ _
  have hm : (m n : ℝ) * avg (m n) = ∑ i ∈ Finset.range (m n), v i := by
    by_cases hm : m n = 0
    · simp [hm]
    · have hmr : (m n : ℝ) ≠ 0 := by exact_mod_cast hm
      dsimp only [avg]
      field_simp
  have hrat : 1 - (r n : ℝ) / (n : ℝ) = (m n : ℝ) / (n : ℝ) := by
    have h' : (m n : ℝ) + (r n : ℝ) = n := by exact_mod_cast hnm
    field_simp
    linarith
  rw [hrat]
  calc
    _ = ((m n : ℝ) * avg (m n) + b n) / (n : ℝ) := by ring
    _ = avg n := by rw [hm, ← hsum]

omit [MeasurableSpace A] in
theorem bounded_cylinder [Finite A] (s : Finset ℤ) (H : (s → A) → ℝ) :
    ∃ C : ℝ, ∀ ω, ‖cylinder s H ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun x : s → A => ‖H x‖)).bddAbove
  exact ⟨C, fun ω => hC (mem_range_self (fun j : s => ω j))⟩

theorem ae_tendsto_cylinder [Finite A] {s : Finset ℤ} {H : (s → A) → ℝ} (hH : Measurable H) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto (fun n : ℕ => birkhoffAverage ℝ (shift 1) (cylinder s H) n ω)
      atTop (𝓝 (∫ y, cylinder s H y ∂bernoulli ν)) := by
  classical
  obtain ⟨C, hC⟩ := bounded_cylinder s H
  have hI : Integrable (cylinder s H) (bernoulli ν) :=
    Integrable.of_bound (measurable_cylinder hH).aestronglyMeasurable C (ae_of_all _ hC)
  let m := ∑ j ∈ s, j.natAbs
  have hs (j : ℤ) (hj : j ∈ s) : -(m : ℤ) ≤ j ∧ j ≤ m := by
    have hjm : j.natAbs ≤ m := Finset.single_le_sum (fun j _ => Nat.zero_le j.natAbs) hj
    omega
  filter_upwards [ae_tendsto_cylinder_multiples hH hI hs] with ω hω
  have hh := tendsto_average_of_multiples (L := ∫ y, cylinder s H y ∂bernoulli ν)
    (fun i => cylinder s H ((shift 1)^[i] ω))
    (fun _ => hC _) (show 0 < 2 * m + 1 by positivity)
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul] using
    hh (by simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul] using hω)

end Mo454667Ergodic

namespace Mo454667Ergodic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Uniformity

theorem exists_finite_coordinates {ι A : Type*} [UniformSpace A] [CompactSpace A]
    {f : (ι → A) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ x y : ι → A, (∀ i ∈ s, x i = y i) → dist (f x) (f y) < ε := by
  classical
  let U : Set ((ι → A) × (ι → A)) := {p | dist (f p.1) (f p.2) < ε}
  have hU : U ∈ 𝓤 (ι → A) :=
    (CompactSpace.uniformContinuous_of_continuous hf) (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity] at hU
  obtain ⟨I, hI, V, hV, hUV⟩ := Filter.mem_iInf.mp hU
  refine ⟨hI.toFinset, fun x y hxy => ?_⟩
  change (x, y) ∈ U
  rw [hUV]
  refine mem_iInter.mpr fun i => ?_
  obtain ⟨W, hW, hsub⟩ := Filter.mem_comap.mp (hV i)
  have he : x i = y i := hxy i (by simpa only [Set.Finite.mem_toFinset] using i.2)
  apply hsub
  change (x i, y i) ∈ W
  rw [he]
  exact refl_mem_uniformity hW

theorem exists_close_cylinder {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A] [Nonempty A] [Finite A]
    [BorelSpace (ℤ → A)]
    {ν : Measure A} [IsProbabilityMeasure ν] [(bernoulli ν).WeaklyRegular]
    {f : (ℤ → A) → ℝ} (hf : Integrable f (bernoulli ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (H : (s → A) → ℝ), Measurable H ∧
      Integrable (cylinder s H) (bernoulli ν) ∧
      (∫ x, ‖f x - cylinder s H x‖ ∂bernoulli ν) ≤ ε := by
  classical
  let : UniformSpace A := (⊥ : UniformSpace A).replaceTopology (by
    rw [UniformSpace.toTopologicalSpace_bot]
    exact DiscreteTopology.eq_bot)
  let μ := bernoulli ν
  obtain ⟨h, hd, hi⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε / 2 by positivity)
  obtain ⟨s, hs⟩ := exists_finite_coordinates h.continuous (show 0 < ε / 2 by positivity)
  let a : A := Classical.choice inferInstance
  let trunc (z : s → A) (j : ℤ) := if hj : j ∈ s then z ⟨j, hj⟩ else a
  let H (z : s → A) := h (trunc z)
  let g := cylinder s H
  have hHm : Measurable H := measurable_of_countable _
  obtain ⟨C, hC⟩ := bounded_cylinder s H
  have hig : Integrable g μ := Integrable.of_bound (measurable_cylinder hHm).aestronglyMeasurable C
    (ae_of_all _ hC)
  have hnear (x : ℤ → A) : ‖h x - g x‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    change dist (h x) (h (trunc (fun i : s => x i))) ≤ ε / 2
    exact (hs x _ (fun j hj => by simp [trunc, hj])).le
  have hbound : (∫ x, ‖h x - g x‖ ∂μ) ≤ ε / 2 := by
    have hh : Integrable (fun x => ‖h x - g x‖) μ := (hi.sub hig).norm
    have h' := integral_mono hh (integrable_const (μ := μ) (ε / 2)) hnear
    simpa using h'
  refine ⟨s, H, hHm, hig, ?_⟩
  change (∫ x, ‖f x - g x‖ ∂μ) ≤ ε
  have hl (x : ℤ → A) : ‖f x - g x‖ ≤ ‖f x - h x‖ + ‖h x - g x‖ := by
    rw [← sub_add_sub_cancel (f x) (h x) (g x)]
    exact norm_add_le _ _
  have hIg : Integrable (fun x => ‖f x - g x‖) μ := (hf.sub hig).norm
  have hIf : Integrable (fun x => ‖f x - h x‖) μ := (hf.sub hi).norm
  have hIh : Integrable (fun x => ‖h x - g x‖) μ := (hi.sub hig).norm
  have hh := integral_mono hIg (hIf.add hIh) hl
  change (∫ x, ‖f x - g x‖ ∂μ) ≤ ∫ x, (‖f x - h x‖) + (‖h x - g x‖) ∂μ at hh
  rw [integral_add hIf hIh] at hh
  linarith

theorem ae_tendsto_bernoulli_shift {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A] [Nonempty A] [Finite A]
    [BorelSpace (ℤ → A)]
    {ν : Measure A} [IsProbabilityMeasure ν] [(bernoulli ν).WeaklyRegular]
    {f : (ℤ → A) → ℝ} (hf : Integrable f (bernoulli ν)) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto (fun n : ℕ => birkhoffAverage ℝ (shift 1) f n ω) atTop
      (𝓝 (∫ y, f y ∂bernoulli ν)) := by
  let μ := bernoulli ν
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hgi : Integrable g μ := hf.congr he
  have hs := measurePreserving_shift ν 1
  have hEq : ∀ᵐ ω ∂μ, ∀ n : ℕ, birkhoffAverage ℝ (shift 1) f n ω =
      birkhoffAverage ℝ (shift 1) g n ω :=
    ae_all_iff.mpr (fun n => hs.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ he n)
  have hconv := ae_tendsto_birkhoffAverage_of_approx hs hgm hgi ?_
  · filter_upwards [hEq, hconv] with ω hω hconvω
    rw [integral_congr_ae he]
    exact hconvω.congr (fun n => (hω n).symm)
  · intro ε hε
    obtain ⟨s, H, hH, hi, hd⟩ := exists_close_cylinder hgi hε
    exact ⟨cylinder s H, measurable_cylinder hH, hi, hd, ae_tendsto_cylinder hH⟩

def reverseTime {A : Type*} (ω : ℤ → A) (i : ℤ) : A := ω (-i)

theorem measurePreserving_reverseTime {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (reverseTime (A := A)) (bernoulli ν) (bernoulli ν) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (-i)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => neg_injective h)

theorem reverseTime_shift_iterate {A : Type*} (n : ℕ) (ω : ℤ → A) :
    reverseTime ((shift 1)^[n] (reverseTime ω)) = (shift (-1))^[n] ω := by
  funext i
  simp only [reverseTime, shift_iterate]
  congr 1
  ring

theorem ae_tendsto_bernoulli_shift_backward {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]
    [Nonempty A] [Finite A]
    [BorelSpace (ℤ → A)] {ν : Measure A} [IsProbabilityMeasure ν] [(bernoulli ν).WeaklyRegular]
    {f : (ℤ → A) → ℝ} (hf : Integrable f (bernoulli ν)) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto (fun n : ℕ => birkhoffAverage ℝ (shift (-1)) f n ω) atTop
      (𝓝 (∫ y, f y ∂bernoulli ν)) := by
  let μ := bernoulli ν
  have hr := measurePreserving_reverseTime ν
  have hgf : Integrable (f ∘ reverseTime) μ := hr.integrable_comp_of_integrable hf
  have h := hr.quasiMeasurePreserving.ae (ae_tendsto_bernoulli_shift hgf)
  have hsm : AEStronglyMeasurable f (μ.map reverseTime) := by
    rw [hr.map_eq]
    exact hf.aestronglyMeasurable
  have hmean : (∫ y, f (reverseTime y) ∂μ) = ∫ y, f y ∂μ := by
    rw [← integral_map hr.measurable.aemeasurable hsm, hr.map_eq]
  filter_upwards [h] with ω hω
  change Tendsto (fun n : ℕ => birkhoffAverage ℝ (shift 1) (f ∘ reverseTime) n (reverseTime ω))
    atTop (𝓝 (∫ y, f (reverseTime y) ∂μ)) at hω
  rw [hmean] at hω
  simpa only [birkhoffAverage, birkhoffSum, Function.comp_apply, reverseTime_shift_iterate] using hω

end Mo454667Ergodic

end Mo454667Ergodic

section Mo454667PastTime

namespace Mo454667Ergodic

open MeasureTheory Filter
open scoped Topology

theorem shift_shift {A : Type*} (a b : ℤ) (ω : ℤ → A) :
    shift a (shift b ω) = shift (a + b) ω := by
  funext j
  simp only [shift, add_assoc]

theorem pastAverage_eq_backward {A : Type*} (f : (ℤ → A) → ℝ) (n : ℕ) (ω : ℤ → A) :
    (∑ k ∈ Finset.range n, f (shift (-((k : ℤ) + 1)) ω)) / (n : ℝ) =
      birkhoffAverage ℝ (shift (-1)) f n (shift (-1) ω) := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext j
  rw [shift_iterate]
  unfold shift
  congr 1
  ring

theorem pastSum_eq_reverse {A : Type*} (f : (ℤ → A) → ℝ) (n : ℕ) (ω : ℤ → A) :
    (∑ k ∈ Finset.range n, f (shift (-(n : ℤ) + (k : ℤ)) ω)) =
      ∑ k ∈ Finset.range n, f (shift (-((k : ℤ) + 1)) ω) := by
  rw [← Finset.sum_range_reflect (fun k => f (shift (-((k : ℤ) + 1)) ω)) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hcast : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast]
  congr 2
  ring

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

theorem ae_all_shift {p : (ℤ → A) → Prop} (h : ∀ᵐ ω ∂bernoulli ν, p ω) :
    ∀ᵐ ω ∂bernoulli ν, ∀ d : ℤ, p (shift d ω) :=
  ae_all_iff.mpr (fun d => (measurePreserving_shift ν d).quasiMeasurePreserving.ae h)

variable [MeasurableSingletonClass A] [TopologicalSpace A] [DiscreteTopology A]
  [CompactSpace A] [Nonempty A] [Finite A] [BorelSpace (ℤ → A)] [(bernoulli ν).WeaklyRegular]

theorem ae_tendsto_past_average_reverse {f : (ℤ → A) → ℝ} (hf : Integrable f (bernoulli ν)) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range n, f (shift (-((k : ℤ) + 1)) ω)) / (n : ℝ)) atTop
      (𝓝 (∫ y, f y ∂bernoulli ν)) := by
  have H := (measurePreserving_shift ν (-1)).quasiMeasurePreserving.ae
    (ae_tendsto_bernoulli_shift_backward hf)
  filter_upwards [H] with ω hω
  simpa only [pastAverage_eq_backward] using hω

theorem ae_tendsto_past_average {f : (ℤ → A) → ℝ} (hf : Integrable f (bernoulli ν)) :
    ∀ᵐ ω ∂bernoulli ν, Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range n, f (shift (-(n : ℤ) + (k : ℤ)) ω)) / (n : ℝ)) atTop
      (𝓝 (∫ y, f y ∂bernoulli ν)) := by
  simpa only [pastSum_eq_reverse] using ae_tendsto_past_average_reverse hf

end Mo454667Ergodic

end Mo454667PastTime

section Mo454667Rates

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MO454667Rates

open OMA.S_mo_454667 MO454667Model MO454667Geometry
open MO454667Realization MO454667Means MO454667TrajectoryPath

theorem state_shift_neg_one {f : ℝ → ℝ} (hf : IsFoldingMap f) (j : ℤ) (ω : Ω) :
    state f hf j (Mo454667Ergodic.shift (-1) ω) = state f hf (j - 1) ω := by
  have he : Mo454667Backward.shift (Mo454667Ergodic.shift (-1) ω) = ω := by
    funext k
    simp [Mo454667Backward.shift, Mo454667Ergodic.shift]
  have ht := state_shift hf (j - 1) (Mo454667Ergodic.shift (-1) ω)
  rw [he, sub_add_cancel] at ht
  exact ht.symm

theorem state_shift_neg_nat {f : ℝ → ℝ} (hf : IsFoldingMap f) (n : ℕ) (j : ℤ) (ω : Ω) :
    state f hf j (Mo454667Ergodic.shift (-(n : ℤ)) ω) =
      state f hf (j - (n : ℤ)) ω := by
  induction n generalizing j with
  | zero =>
      have hzero : Mo454667Ergodic.shift 0 ω = ω := by
        funext k
        simp [Mo454667Ergodic.shift]
      simp [hzero]
  | succ n ih =>
    have he : -(↑(n + 1) : ℤ) = -1 + -(n : ℤ) := by omega
    rw [he, ← Mo454667Ergodic.shift_shift, state_shift_neg_one, ih]
    congr 1
    omega

theorem ae_logLipschitz_rate {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (L : ℝ≥0) :
    ∀ᵐ ω ∂law p, Tendsto
      (fun n : ℕ ↦ backwardSum (fun t ↦ Real.log (mapLipschitzConstant L (ω t) : ℝ)) n / n)
      atTop (𝓝 (∫ z, logLipschitz L z ∂law p)) := by
  let _ := symbolLaw_probability hp
  have h := Mo454667Ergodic.ae_tendsto_past_average_reverse (ν := symbolLaw p)
    (logLipschitz_integrable hp L)
  have he (ω : Ω) (n : ℕ) :
      (∑ k ∈ Finset.range n, logLipschitz L (Mo454667Ergodic.shift (-((k : ℤ) + 1)) ω)) =
        backwardSum (fun t ↦ Real.log (mapLipschitzConstant L (ω t) : ℝ)) n := by
    unfold backwardSum
    apply Finset.sum_congr rfl
    intro k hk
    simp only [logLipschitz, Mo454667Ergodic.shift, zero_add,
      show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring]
  filter_upwards [h] with ω hω
  simpa only [he, Mo454667Ergodic.bernoulli, law] using hω

theorem ae_logDerivative_rate {f : ℝ → ℝ} (hf : IsFoldingMap f) {K L : ℝ≥0}
    (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : ∀ x, foldingDerivativeMagnitude f x ≤ L)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂law p, Tendsto
      (fun n : ℕ ↦ backwardSum
        (fun t ↦ Real.log (mapDerivativeMagnitude f (ω t) (state f hf t ω))) n / n)
      atTop (𝓝 (∫ z, logDerivative f hf z ∂law p)) := by
  let _ := symbolLaw_probability hp
  have h := Mo454667Ergodic.ae_tendsto_past_average_reverse (ν := symbolLaw p)
    (logDerivative_integrable hf hK hL hp)
  have he (ω : Ω) (n : ℕ) :
      (∑ k ∈ Finset.range n, logDerivative f hf (Mo454667Ergodic.shift (-((k : ℤ) + 1)) ω)) =
        backwardSum (fun t ↦ Real.log (mapDerivativeMagnitude f (ω t) (state f hf t ω))) n := by
    unfold backwardSum
    apply Finset.sum_congr rfl
    intro k hk
    have ht : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    have hs : state f hf 0 (Mo454667Ergodic.shift (-(k : ℤ) - 1) ω) =
        state f hf (-(k : ℤ) - 1) ω := by
      rw [ht, state_shift_neg_nat]
      congr 1
    simp only [logDerivative, Mo454667Ergodic.shift, zero_add,
      show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring]
    rw [hs]
  filter_upwards [h] with ω hω
  simpa only [he, Mo454667Ergodic.bernoulli, law] using hω

set_option maxHeartbeats 1000000 in
theorem ae_concrete_finite_path_estimates {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {K L : ℝ≥0} (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : LipschitzOnWith L f UnitInterval) (hLd : ∀ x, foldingDerivativeMagnitude f x ≤ L)
    (hLpos : 0 < L) (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᵐ ω ∂law p, ∀ᶠ n : ℕ in atTop,
      FinitePathEstimates f p μ ω (fun t ↦ (state f hf t ω : ℝ)) δ
        (∫ z, logDerivative f hf z ∂law p) η n := by
  let _ := law_probability hp
  have hstep : ∀ᵐ ω ∂law p, ∀ t : ℤ, (state f hf (t + 1) ω : ℝ) =
      realMap f (ω t) (state f hf t ω) :=
    (ae_state_step hf hL hp hMean).mono fun ω h t ↦ congrArg Subtype.val (h t)
  exact ae_finite_path_estimates (P := law p) (κ := ∫ z, logLipschitz L z ∂law p)
    (lyap := ∫ z, logDerivative f hf z ∂law p) hf hp hp' hstat hK hL hLpos
    (fun t ω ↦ ω t) (fun t ω ↦ (state f hf t ω : ℝ))
    (fun t ω ↦ (state f hf t ω).property) (fun t ↦ real_state_law hf hL hp hMean hstat t)
    hstep (integral_logLipschitz_lt_zero hp hLpos hMean).le
    (ae_logLipschitz_rate hp L) (ae_logDerivative_rate hf hK hLd hp) hδ hη

end MO454667Rates

end Mo454667Rates

section Mo454667StateShift

open scoped NNReal

namespace Mo454667Backward

open Filter

theorem backward_integer_shift {S : Type*} (T : S → I → I) (ω : ℤ → S)
    (k j : ℤ) (n : ℕ) :
    backward T (Mo454667Ergodic.shift j ω) k n = backward T ω (k + j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [backward, ih, Mo454667Ergodic.shift]
    have h : k - (n : ℤ) - 1 + j = (k + j) - (n : ℤ) - 1 := by ring
    rw [h]

theorem state_integer_shift {S : Type*} (T : S → I → I) (x : I) (ω : ℤ → S) (k j : ℤ) :
    state T x (Mo454667Ergodic.shift j ω) k = state T x ω (k + j) := by
  apply Subtype.ext
  change limsup (fun n => (backward T (Mo454667Ergodic.shift j ω) k n x : ℝ)) atTop =
    limsup (fun n => (backward T ω (k + j) n x : ℝ)) atTop
  simp_rw [backward_integer_shift]

end Mo454667Backward

namespace MO454667Realization

open OMA.S_mo_454667 MO454667Model MeasureTheory Set Filter
open scoped Topology

theorem state_integer_shift {f : ℝ → ℝ} (hf : IsFoldingMap f) (k j : ℤ) (ω : Ω) :
    state f hf k (Mo454667Ergodic.shift j ω) = state f hf (k + j) ω := by
  unfold state
  exact Mo454667Backward.state_integer_shift _ _ ω k j

end MO454667Realization

end Mo454667StateShift

section Mo454667IntervalMaximal

open MeasureTheory Set
open scoped ENNReal

namespace MO454667IntervalMaximal

/-- A finite cover of a set by open intervals has a subcover of multiplicity at most two. -/
theorem exists_interval_subcover_le_two {ι : Type*} (a b : ι → ℝ) (K : Set ℝ)
    (F : Finset ι) (hF : K ⊆ ⋃ i ∈ F, Ioo (a i) (b i)) :
    ∃ G : Finset ι, G ⊆ F ∧ (K ⊆ ⋃ i ∈ G, Ioo (a i) (b i)) ∧
      ∀ x : ℝ, (G.filter fun i => x ∈ Ioo (a i) (b i)).card ≤ 2 := by
  classical
  let covers := F.powerset.filter fun G => K ⊆ ⋃ i ∈ G, Ioo (a i) (b i)
  have hcovers : covers.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hF⟩⟩
  obtain ⟨G, hG, hmin⟩ := covers.exists_min_image Finset.card hcovers
  have hsub : G ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hG).1
  have hcover : K ⊆ ⋃ i ∈ G, Ioo (a i) (b i) := (Finset.mem_filter.mp hG).2
  refine ⟨G, hsub, hcover, fun x => ?_⟩
  let through := G.filter fun i => x ∈ Ioo (a i) (b i)
  change through.card ≤ 2
  by_contra! hlarge
  have hne : through.Nonempty := Finset.card_pos.mp (zero_lt_two.trans hlarge)
  obtain ⟨i, hi, hleft⟩ := through.exists_min_image a hne
  obtain ⟨j, hj, hright⟩ := through.exists_max_image b hne
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hnot : ¬ through ⊆ ({i, j} : Finset ι) := by
    intro h
    exact (not_le_of_gt hlarge) ((Finset.card_le_card h).trans Finset.card_le_two)
  rw [Finset.subset_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk, hkij⟩ := hnot
  have hk' := Finset.mem_filter.mp hk
  have hki : k ≠ i := fun e => hkij (by simp [e])
  have hkj : k ≠ j := fun e => hkij (by simp [e])
  have hredundant : Ioo (a k) (b k) ⊆ Ioo (a i) (b i) ∪ Ioo (a j) (b j) := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · exact Or.inl ⟨(hleft k hk).trans_lt hy.1, hyx.trans_lt hi'.2.2⟩
    · exact Or.inr ⟨hj'.2.1.trans_le hxy, hy.2.trans_le (hright k hk)⟩
  have hcoverErase : K ⊆ ⋃ m ∈ G.erase k, Ioo (a m) (b m) := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (hcover hy)
    by_cases hmk : m = k
    · subst m
      rcases hredundant hym with hyi | hyj
      · exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hki.symm, hi'.1⟩, hyi⟩
      · exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hkj.symm, hj'.1⟩, hyj⟩
    · exact mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hmk, hm⟩, hym⟩
  have herase : G.erase k ∈ covers := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hcoverErase⟩
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem hk'.1)) (hmin _ herase)

/-- Integration counts overlaps for a finite interval family. -/
theorem sum_interval_measure_le_two {ι : Type*} (a b : ι → ℝ) (F : Finset ι)
    (ρ : Measure ℝ) (hoverlap : ∀ x : ℝ, (F.filter fun i => x ∈ Ioo (a i) (b i)).card ≤ 2) :
    (∑ i ∈ F, ρ (Ioo (a i) (b i))) ≤ 2 * ρ univ := by
  classical
  let ind (i : ι) : ℝ → ℝ≥0∞ := (Ioo (a i) (b i)).indicator 1
  have hint (i : ι) : (∫⁻ x, ind i x ∂ρ) = ρ (Ioo (a i) (b i)) := by
    exact lintegral_indicator_one measurableSet_Ioo
  simp_rw [← hint]
  rw [← lintegral_finsetSum F (fun i _ => measurable_one.indicator measurableSet_Ioo)]
  calc
    _ ≤ ∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂ρ := by
      apply lintegral_mono
      intro x
      simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
      exact_mod_cast hoverlap x
    _ = _ := lintegral_const 2

/-- The uncentered interval maximal superlevel set for a pair of measures. -/
def badIntervals (α ρ : Measure ℝ) (s : ℝ≥0∞) : Set ℝ :=
  ⋃ ab : { ab : ℝ × ℝ // s * α (Ioo ab.1 ab.2) < ρ (Ioo ab.1 ab.2) }, Ioo ab.val.1 ab.val.2

theorem isOpen_badIntervals (α ρ : Measure ℝ) (s : ℝ≥0∞) :
    IsOpen (badIntervals α ρ s) := isOpen_iUnion fun _ => isOpen_Ioo

/-- The weak type estimate uses arbitrary open intervals containing the point. -/
theorem mul_measure_badIntervals_le (α ρ : Measure ℝ) [α.Regular] (s : ℝ≥0∞) :
    s * α (badIntervals α ρ s) ≤ 2 * ρ univ := by
  classical
  rw [(isOpen_badIntervals α ρ s).measure_eq_iSup_isCompact α]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le (fun K => iSup_le (fun hKU => iSup_le (fun hK => ?_)))
  let entry := { ab : ℝ × ℝ // s * α (Ioo ab.1 ab.2) < ρ (Ioo ab.1 ab.2) }
  let a : entry → ℝ := fun ab => ab.val.1
  let b : entry → ℝ := fun ab => ab.val.2
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun i : entry => Ioo (a i) (b i))
    (fun _ => isOpen_Ioo) hKU
  obtain ⟨G, _, hcover, hoverlap⟩ := exists_interval_subcover_le_two a b K F hF
  calc
    s * α K ≤ s * ∑ i ∈ G, α (Ioo (a i) (b i)) := by
      gcongr
      exact (measure_mono hcover).trans (measure_biUnion_finset_le G _)
    _ = ∑ i ∈ G, s * α (Ioo (a i) (b i)) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ G, ρ (Ioo (a i) (b i)) := Finset.sum_le_sum fun i _ => i.property.le
    _ ≤ 2 * ρ univ := sum_interval_measure_le_two a b G ρ hoverlap

theorem measure_badIntervals_le_div (α ρ : Measure ℝ) [α.Regular] {s : ℝ≥0∞}
    (hs₀ : s ≠ 0) (hs : s ≠ ∞) : α (badIntervals α ρ s) ≤ 2 * ρ univ / s := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl hs₀) (Or.inl hs)).mpr
  simpa only [mul_comm s] using mul_measure_badIntervals_le α ρ s

end MO454667IntervalMaximal

end Mo454667IntervalMaximal

section Mo454667LogDensity

open MeasureTheory Set
open scoped ENNReal

namespace MO454667IntervalMaximal

private noncomputable def levelIndicator (ν μ : Measure ℝ) (n : ℕ) : ℝ → ℝ≥0∞ :=
  (badIntervals ν μ ((2 : ℝ≥0∞) ^ n)).indicator 1

/-- The number of dyadic levels exceeded by an inverse interval density. -/
noncomputable def inverseDensityLevels (ν μ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, levelIndicator ν μ n x

private theorem measurable_levelIndicator (ν μ : Measure ℝ) (n : ℕ) :
    Measurable (levelIndicator ν μ n) :=
  measurable_one.indicator (isOpen_badIntervals _ _ _).measurableSet

theorem measurable_inverseDensityLevels (ν μ : Measure ℝ) :
    Measurable (inverseDensityLevels ν μ) := by
  exact Measurable.tsum fun n => measurable_levelIndicator ν μ n

theorem lintegral_inverseDensityLevels_le (ν μ : Measure ℝ) [ν.Regular] :
    (∫⁻ x, inverseDensityLevels ν μ x ∂ν) ≤ 4 * μ univ := by
  unfold inverseDensityLevels
  rw [lintegral_tsum fun n => (measurable_levelIndicator ν μ n).aemeasurable]
  simp only [levelIndicator, lintegral_indicator_one (isOpen_badIntervals _ _ _).measurableSet]
  calc
    _ ≤ ∑' n : ℕ, (2 * μ univ) / ((2 : ℝ≥0∞) ^ n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      exact measure_badIntervals_le_div ν μ (pow_ne_zero n (by norm_num))
        (ENNReal.pow_ne_top (by norm_num))
    _ = 4 * μ univ := by
      simp only [div_eq_mul_inv, ENNReal.inv_pow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      ring

theorem integrable_inverseDensityLevels (ν μ : Measure ℝ) [ν.Regular] [IsFiniteMeasure μ] :
    Integrable (fun x => (inverseDensityLevels ν μ x).toReal) ν := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_inverseDensityLevels ν μ).aemeasurable
  exact ne_top_of_le_ne_top (by finiteness : 4 * μ univ ≠ ∞)
    (lintegral_inverseDensityLevels_le ν μ)

theorem ae_inverseDensityLevels_lt_top (ν μ : Measure ℝ) [ν.Regular] [IsFiniteMeasure μ] :
    ∀ᵐ x ∂ν, inverseDensityLevels ν μ x < ∞ := by
  apply ae_lt_top (measurable_inverseDensityLevels ν μ)
  exact ne_top_of_le_ne_top (by finiteness : 4 * μ univ ≠ ∞)
    (lintegral_inverseDensityLevels_le ν μ)

/-- A single integrable function dominates the logs of all inverse densities at a point. -/
theorem log_inverse_density_le (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ν ≤ μ) {x a b : ℝ} (hx : x ∈ Ioo a b) (hν : 0 < ν.real (Ioo a b))
    (hfinite : inverseDensityLevels ν μ x ≠ ∞) :
    Real.log (μ.real (Ioo a b) / ν.real (Ioo a b)) ≤
      Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal) := by
  let J := Ioo a b
  let R := μ.real J / ν.real J
  have hμν : ν.real J ≤ μ.real J := ENNReal.toReal_mono (measure_lt_top μ J).ne (hle J)
  have hR : 1 ≤ R := (le_div_iff₀ hν).mpr (by simpa using hμν)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hR
  let u := Real.log R / Real.log 2
  have hu : 0 ≤ u := div_nonneg hlog hlogtwo.le
  let n := ⌊u⌋₊
  have hcount : (n : ℝ≥0∞) ≤ inverseDensityLevels ν μ x := by
    have hbad (k : ℕ) (hk : k < n) : x ∈ badIntervals ν μ ((2 : ℝ≥0∞) ^ k) := by
      have hk' : (k : ℝ) < u := (by exact_mod_cast hk : (k : ℝ) < n).trans_le (Nat.floor_le hu)
      have hpow : (2 : ℝ) ^ k < R := by
        have he := Real.exp_lt_exp.mpr ((lt_div_iff₀ hlogtwo).mp hk')
        rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hRpos] at he
      have hmul := (lt_div_iff₀ hν).mp hpow
      have hmass : (2 : ℝ≥0∞) ^ k * ν J < μ J := by
        apply (ENNReal.toReal_lt_toReal (by finiteness) (measure_lt_top μ J).ne).mp
        simpa [ENNReal.toReal_mul, Measure.real] using hmul
      exact mem_iUnion.mpr ⟨⟨(a, b), hmass⟩, hx⟩
    calc
      (n : ℝ≥0∞) = ∑ k ∈ Finset.range n, levelIndicator ν μ k x := by
        symm
        calc
          _ = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact indicator_of_mem (hbad k (Finset.mem_range.mp hk)) _
          _ = _ := by simp
      _ ≤ inverseDensityLevels ν μ x := ENNReal.sum_le_tsum _
  have hcountReal := ENNReal.toReal_mono hfinite hcount
  rw [ENNReal.toReal_natCast] at hcountReal
  have hu' : u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hden := (div_lt_iff₀ hlogtwo).mp hu'
  change Real.log R ≤ Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal)
  nlinarith only [hden, mul_le_mul_of_nonneg_left hcountReal hlogtwo.le]

end MO454667IntervalMaximal

end Mo454667LogDensity

section Mo454667IntervalDifferentiation

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MO454667IntervalMaximal

/-- Uniform small-interval bound for the mean absolute deviation from the value at `x`. -/
def SmallIntervalBound (μ : Measure ℝ) (f : ℝ → ℝ) (x c : ℝ) : Prop :=
  ∃ r > 0, ∀ a b : ℝ, x ∈ Ioo a b → Ioo a b ⊆ Metric.ball x r →
    (∫ y in Ioo a b, ‖f y - f x‖ ∂μ) ≤ c * μ.real (Ioo a b)

private theorem smallIntervalBound_of_approx (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) {g : ℝ →ᵇ ℝ} (hg : Integrable g μ)
    {c x : ℝ} (hc : 0 < c)
    (hx₁ : x ∉ badIntervals μ (μ.withDensity (fun y => ‖f y - g y‖ₑ)) (ENNReal.ofReal c))
    (hx₂ : ‖f x - g x‖ ≤ c) : SmallIntervalBound μ f x (3 * c) := by
  obtain ⟨r, hr, hnear⟩ := (Metric.continuousAt_iff.mp g.continuous.continuousAt) c hc
  refine ⟨r, hr, fun a b hxI hI => ?_⟩
  let J := Ioo a b
  have hmJ : MeasurableSet J := measurableSet_Ioo
  have hfirstInt : IntegrableOn (fun y => ‖f y - g y‖) J μ := (hf.sub hg).norm.integrableOn
  have hsecondInt : IntegrableOn (fun y => ‖g y - g x‖) J μ :=
    (hg.sub (integrable_const _)).norm.integrableOn
  have hthirdInt : IntegrableOn (fun _ : ℝ => ‖g x - f x‖) J μ := (integrable_const _).integrableOn
  have hmainInt : IntegrableOn (fun y => ‖f y - f x‖) J μ :=
    (hf.sub (integrable_const _)).norm.integrableOn
  have hno : ¬ ENNReal.ofReal c * μ J < (μ.withDensity fun y => ‖f y - g y‖ₑ) J := by
    intro hv
    exact hx₁ (mem_iUnion.mpr ⟨⟨(a, b), hv⟩, hxI⟩)
  have hfirst : (∫ y in J, ‖f y - g y‖ ∂μ) ≤ c * μ.real J := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c * μ.real J)).mp
    have hfg : Integrable (fun y => f y - g y) (μ.restrict J) := (hf.sub hg).integrableOn
    rw [ofReal_integral_norm_eq_lintegral_enorm hfg,
      ← withDensity_apply _ hmJ, ENNReal.ofReal_mul hc.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_lt_top μ J).ne]
    exact not_lt.mp hno
  have hsecond : (∫ y in J, ‖g y - g x‖ ∂μ) ≤ c * μ.real J := by
    calc
      _ ≤ ∫ _ in J, c ∂μ := by
        apply setIntegral_mono_on hsecondInt (integrable_const _).integrableOn hmJ
        intro y hy
        have h := hnear (hI hy : y ∈ Metric.ball x r)
        simpa [Real.dist_eq, Real.norm_eq_abs] using h.le
      _ = _ := by simp [mul_comm]
  have hthird : (∫ _ in J, ‖g x - f x‖ ∂μ) ≤ c * μ.real J := by
    simp only [setIntegral_const, smul_eq_mul]
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hx₂ ENNReal.toReal_nonneg |>.trans_eq (mul_comm _ _)
  have hpoint (y : ℝ) : ‖f y - f x‖ ≤ (‖f y - g y‖ + ‖g y - g x‖) + ‖g x - f x‖ := by
    have he : f y - f x = ((f y - g y) + (g y - g x)) + (g x - f x) := by ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h := integral_mono hmainInt ((hfirstInt.add hsecondInt).add hthirdInt) hpoint
  have hadd := integral_add (hfirstInt.add hsecondInt) hthirdInt
  have hsum := integral_add hfirstInt hsecondInt
  have hsplit := hadd.trans (congrArg (fun v => v + ∫ _ in J, ‖g x - f x‖ ∂μ) hsum)
  exact h.trans (hsplit.le.trans ((add_le_add (add_le_add hfirst hsecond) hthird).trans_eq (by ring)))

theorem ae_smallIntervalBound (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.Regular]
    {f : ℝ → ℝ} (hf : Integrable f μ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x ∂μ, SmallIntervalBound μ f x (3 * c) := by
  let s := ENNReal.ofReal c
  let bad := {x | ¬ SmallIntervalBound μ f x (3 * c)}
  have hs : s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hbound (ε : ℝ≥0∞) (hε : ε ≠ 0) : s * μ bad ≤ 3 * ε := by
    obtain ⟨g, hgApprox, hg⟩ := hf.exists_boundedContinuous_lintegral_sub_le hε
    let ρ := μ.withDensity (fun y => ‖f y - g y‖ₑ)
    let pointBad := {x | s ≤ ‖f x - g x‖ₑ}
    have hsubset : bad ⊆ badIntervals μ ρ s ∪ pointBad := by
      intro x hx
      by_contra! hn
      have hpoint : ‖f x - g x‖ ≤ c := by
        have hh : ‖f x - g x‖ₑ < ENNReal.ofReal c := lt_of_not_ge (fun h => hn (Or.inr h))
        rw [← ofReal_norm] at hh
        exact ((ENNReal.ofReal_lt_ofReal_iff hc).mp hh).le
      exact hx (smallIntervalBound_of_approx μ hf hg hc (fun h => hn (Or.inl h)) hpoint)
    have hrho : ρ univ ≤ ε := by
      dsimp only [ρ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hgApprox
    have hpt : s * μ pointBad ≤ ε :=
      (mul_meas_ge_le_lintegral₀ (hf.sub hg).aestronglyMeasurable.aemeasurable.enorm s).trans hgApprox
    calc
      s * μ bad ≤ s * (μ (badIntervals μ ρ s) + μ pointBad) := by
        gcongr
        exact (measure_mono hsubset).trans (measure_union_le _ _)
      _ = s * μ (badIntervals μ ρ s) + s * μ pointBad := mul_add _ _ _
      _ ≤ 2 * ε + ε := by
        exact add_le_add ((mul_measure_badIntervals_le μ ρ s).trans (by gcongr)) hpt
      _ = 3 * ε := by ring
  have hzero : s * μ bad ≤ 0 := by
    apply ENNReal.le_of_forall_pos_nnreal_lt
    intro t ht htBad
    have hε : (↑(t / 4) : ℝ≥0∞) ≠ 0 := by positivity
    have hsmall : (3 : ℝ≥0∞) * ↑(t / 4) ≤ (t : ℝ≥0∞) := by
      exact_mod_cast (show (3 : ℝ≥0) * (t / 4) ≤ t by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 4)).2
        rw [mul_comm t]
        gcongr
        norm_num)
    exact False.elim ((not_le_of_gt htBad) ((hbound _ hε).trans hsmall))
  have hz : μ bad = 0 := (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hzero)).resolve_left hs
  exact ae_iff.mpr hz

theorem ae_intervalDifferentiation (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.Regular]
    {f : ℝ → ℝ} (hf : Integrable f μ) : ∀ᵐ x ∂μ, ∀ ε > 0, SmallIntervalBound μ f x ε := by
  have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, SmallIntervalBound μ f x (3 * ((n : ℝ) + 1)⁻¹) :=
    fun n => ae_smallIntervalBound μ hf (by positivity)
  filter_upwards [ae_all_iff.mpr hn] with x hx ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  have hs : 3 * ((n : ℝ) + 1)⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    have hn' := (div_lt_iff₀ hε).mp hn
    nlinarith only [hn', hε]
  obtain ⟨r, hr, h⟩ := hx n
  refine ⟨r, hr, fun a b h₁ h₂ => (h a b h₁ h₂).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg

end MO454667IntervalMaximal

end Mo454667IntervalDifferentiation

section Mo454667RNIntervals

open MeasureTheory Set
open scoped ENNReal

namespace MO454667IntervalMaximal

noncomputable def density (ν μ : Measure ℝ) (x : ℝ) : ℝ := (ν.rnDeriv μ x).toReal

theorem measurable_density (ν μ : Measure ℝ) : Measurable (density ν μ) :=
  ENNReal.measurable_toReal.comp (ν.measurable_rnDeriv μ)

theorem integrable_log_density (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ν ≤ μ) : Integrable (fun x => Real.log (density ν μ x)) ν := by
  have hAC := Measure.absolutelyContinuous_of_le hle
  apply (integrable_toReal_rnDeriv_mul_iff hAC).mp
  have hm := (measurable_density ν μ).mul (Real.measurable_log.comp (measurable_density ν μ))
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
  let q := density ν μ x
  change ‖q * Real.log q‖ ≤ (1 : ℝ)
  have hq₀ : 0 ≤ q := ENNReal.toReal_nonneg
  have hq₁ : q ≤ 1 := by
    change (ν.rnDeriv μ x).toReal ≤ 1
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hx
  by_cases hq : q = 0
  · simp [hq]
  have hqpos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq)
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq₀ hq₁
  have hbound : -Real.log q ≤ q⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hqpos)
    rw [Real.log_inv] at h
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq₀, abs_of_nonpos hlog]
  exact (mul_le_mul_of_nonneg_left hbound hq₀).trans_eq (mul_inv_cancel₀ hq)

theorem abs_ratio_sub_density_le (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ν ≤ μ) {J : Set ℝ} (hJ : MeasurableSet J) (hJpos : 0 < μ.real J)
    {x c : ℝ} (h : (∫ y in J, ‖density ν μ y - density ν μ x‖ ∂μ) ≤ c * μ.real J) :
    |ν.real J / μ.real J - density ν μ x| ≤ c := by
  let q := density ν μ
  have hAC := Measure.absolutelyContinuous_of_le hle
  have hq : IntegrableOn q J μ := Measure.integrable_toReal_rnDeriv.integrableOn
  have hconst : Integrable (fun _ : ℝ => q x) (μ.restrict J) := integrable_const _
  have he : (∫ y in J, q y - q x ∂μ) = ν.real J - μ.real J * q x := by
    rw [integral_sub hq hconst, setIntegral_const, smul_eq_mul]
    exact congrArg (fun v => v - μ.real J * q x) (Measure.setIntegral_toReal_rnDeriv' hAC hJ)
  have hnorm := norm_integral_le_integral_norm (f := fun y => q y - q x) (μ := μ.restrict J)
  rw [he, Real.norm_eq_abs] at hnorm
  have hsub : ν.real J / μ.real J - q x = (ν.real J - μ.real J * q x) / μ.real J := by
    field_simp [hJpos.ne']
  rw [hsub, abs_div, abs_of_pos hJpos]
  exact (div_le_iff₀ hJpos).mpr (hnorm.trans h)

/-- On the branch law, logarithms of interval density ratios converge at every small scale a.e. -/
theorem ae_log_interval_density_approx (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    [μ.Regular] (hle : ν ≤ μ) : ∀ᵐ x ∂ν, ∀ ε > 0, ∃ r > 0, ∀ a b : ℝ,
      x ∈ Ioo a b → Ioo a b ⊆ Metric.ball x r →
      |Real.log (ν.real (Ioo a b) / μ.real (Ioo a b)) - Real.log (density ν μ x)| ≤ ε := by
  have hAC := Measure.absolutelyContinuous_of_le hle
  have hint : Integrable (density ν μ) μ := Measure.integrable_toReal_rnDeriv
  filter_upwards [hAC.ae_le (ae_intervalDifferentiation μ hint), Measure.rnDeriv_pos hAC,
    hAC.ae_le (ν.rnDeriv_lt_top μ), ν.support_mem_ae] with x hx hpos hfinite hsupport ε hε
  have hqpos : 0 < density ν μ x := ENNReal.toReal_pos hpos.ne' hfinite.ne
  obtain ⟨c, hc, hlog⟩ := (Metric.continuousAt_iff.mp (Real.continuousAt_log hqpos.ne')) ε hε
  obtain ⟨r, hr, h⟩ := hx (c / 2) (by positivity)
  refine ⟨r, hr, fun a b hxJ hsmall => ?_⟩
  have hνJ := ((Measure.mem_support_iff_forall x).mp hsupport) (Ioo a b) (isOpen_Ioo.mem_nhds hxJ)
  have hμJ : 0 < μ.real (Ioo a b) :=
    ENNReal.toReal_pos (hνJ.trans_le (hle _)).ne' (measure_lt_top _ _).ne
  have hratio := abs_ratio_sub_density_le ν μ hle measurableSet_Ioo hμJ (h a b hxJ hsmall)
  have hdist : dist (ν.real (Ioo a b) / μ.real (Ioo a b)) (density ν μ x) < c := by
    rw [Real.dist_eq]
    exact hratio.trans_lt (half_lt_self hc)
  exact (by simpa only [Real.dist_eq] using (hlog hdist).le)

end MO454667IntervalMaximal

end Mo454667RNIntervals

section Mo454667DensityError

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MO454667IntervalMaximal

private def Windows (ν : Measure ℝ) (r : ℝ) :=
  { ab : ℝ × ℝ // ab.2 - ab.1 < r ∧ 0 < ν.real (Ioo ab.1 ab.2) }

private def window {ν : Measure ℝ} {r : ℝ} (j : Windows ν r) : Set ℝ := Ioo j.val.1 j.val.2

private noncomputable def cost (ν μ : Measure ℝ) {r : ℝ} (j : Windows ν r) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (μ.real (window j) / ν.real (window j)))

private noncomputable def upperCost (ν μ : Measure ℝ) (r x : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ j : Windows ν r, if x ∈ window j then cost ν μ j else 0

private noncomputable def lowerCost (ν μ : Measure ℝ) (r x : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨅ j : Windows ν r, if x ∈ window j then cost ν μ j else ∞

private theorem measurable_upperCost (ν μ : Measure ℝ) (r : ℝ) :
    Measurable (upperCost ν μ r) := by
  classical
  apply measurable_of_Ioi
  intro c
  have h : upperCost ν μ r ⁻¹' Ioi c = ⋃ j : Windows ν r, ⋃ _ : c < cost ν μ j, window j := by
    ext x
    simp only [mem_preimage, mem_Ioi, upperCost, lt_iSup_iff, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hx
      · exact ⟨j, hj, hx⟩
      · exact (not_lt_of_ge bot_le hj).elim
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, by simpa [hx] using hj⟩
  rw [h]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo).measurableSet

private theorem measurable_lowerCost (ν μ : Measure ℝ) (r : ℝ) :
    Measurable (lowerCost ν μ r) := by
  classical
  apply measurable_of_Iio
  intro c
  have h : lowerCost ν μ r ⁻¹' Iio c = ⋃ j : Windows ν r, ⋃ _ : cost ν μ j < c, window j := by
    ext x
    simp only [mem_preimage, mem_Iio, lowerCost, iInf_lt_iff, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hx
      · exact ⟨j, hj, hx⟩
      · exact (not_lt_of_ge le_top hj).elim
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, by simpa [hx] using hj⟩
  rw [h]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo).measurableSet

private theorem exists_window {ν : Measure ℝ} [IsFiniteMeasure ν] {x r : ℝ}
    (hx : x ∈ ν.support) (hr : 0 < r) : ∃ j : Windows ν r, x ∈ window j := by
  have hxJ : x ∈ Ioo (x - r / 4) (x + r / 4) := ⟨by linarith, by linarith⟩
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (isOpen_Ioo.mem_nhds hxJ)
  refine ⟨⟨(x - r / 4, x + r / 4), ?_, ?_⟩, hxJ⟩
  · dsimp
    linarith
  · exact ENNReal.toReal_pos hpos.ne' (measure_lt_top _ _).ne

private theorem cost_bounds (ν μ : Measure ℝ) {r x : ℝ} {j : Windows ν r} (hj : x ∈ window j) :
    lowerCost ν μ r x ≤ cost ν μ j ∧ cost ν μ j ≤ upperCost ν μ r x := by
  classical
  constructor
  · simpa [lowerCost, hj] using iInf_le
      (fun j : Windows ν r => if x ∈ window j then cost ν μ j else ∞) j
  · simpa [upperCost, hj] using le_iSup
      (fun j : Windows ν r => if x ∈ window j then cost ν μ j else 0) j

private theorem upperCost_le_majorant (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ν ≤ μ) (r : ℝ) {x : ℝ} (hfinite : inverseDensityLevels ν μ x ≠ ∞) :
    upperCost ν μ r x ≤ ENNReal.ofReal (Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal)) := by
  classical
  apply iSup_le
  intro j
  by_cases hj : x ∈ window j
  · rw [if_pos hj]
    exact ENNReal.ofReal_le_ofReal (log_inverse_density_le ν μ hle hj j.property.2 hfinite)
  · simp [hj]

noncomputable def intervalDensityError (ν μ : Measure ℝ) (r x : ℝ) : ℝ :=
  max |(upperCost ν μ r x).toReal + Real.log (density ν μ x)|
      |(lowerCost ν μ r x).toReal + Real.log (density ν μ x)|

theorem measurable_intervalDensityError (ν μ : Measure ℝ) (r : ℝ) :
    Measurable (intervalDensityError ν μ r) := by
  have hlog := Real.measurable_log.comp (measurable_density ν μ)
  exact ((ENNReal.measurable_toReal.comp (measurable_upperCost ν μ r)).add hlog).abs.max
    ((ENNReal.measurable_toReal.comp (measurable_lowerCost ν μ r)).add hlog).abs

private theorem log_cost_eq_neg_log (ν μ : Measure ℝ) [IsFiniteMeasure μ]
    (hle : ν ≤ μ) {r : ℝ} (j : Windows ν r) :
    (cost ν μ j).toReal = -Real.log (ν.real (window j) / μ.real (window j)) := by
  have hν : 0 < ν.real (window j) := j.property.2
  have hle' : ν.real (window j) ≤ μ.real (window j) :=
    ENNReal.toReal_mono (measure_lt_top μ (window j)).ne (hle (window j))
  have hμ : 0 < μ.real (window j) := hν.trans_le hle'
  have hlog : 0 ≤ Real.log (μ.real (window j) / ν.real (window j)) :=
    Real.log_nonneg ((le_div_iff₀ hν).mpr (by simpa only [one_mul] using hle'))
  rw [cost, ENNReal.toReal_ofReal hlog, Real.log_div hμ.ne' hν.ne', Real.log_div hν.ne' hμ.ne']
  ring

theorem abs_log_ratio_le_intervalDensityError (ν μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hle : ν ≤ μ) {x a b r : ℝ} (hx : x ∈ Ioo a b) (hwidth : b - a < r)
    (hν : 0 < ν.real (Ioo a b)) (hfinite : inverseDensityLevels ν μ x ≠ ∞) :
    |Real.log (ν.real (Ioo a b) / μ.real (Ioo a b)) - Real.log (density ν μ x)| ≤
      intervalDensityError ν μ r x := by
  let j : Windows ν r := ⟨(a, b), hwidth, hν⟩
  have bounds := cost_bounds ν μ (j := j) hx
  have hup := upperCost_le_majorant ν μ hle r hfinite
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hcost := ne_top_of_le_ne_top ht bounds.2
  have hlow := ENNReal.toReal_mono hcost bounds.1
  have hhigh := ENNReal.toReal_mono ht bounds.2
  have he := log_cost_eq_neg_log ν μ hle j
  change (cost ν μ j).toReal = -Real.log (ν.real (Ioo a b) / μ.real (Ioo a b)) at he
  rw [he] at hlow hhigh
  apply abs_le.mpr
  constructor
  · have h := le_max_left |(upperCost ν μ r x).toReal + Real.log (density ν μ x)|
      |(lowerCost ν μ r x).toReal + Real.log (density ν μ x)|
    have hh := (le_abs_self ((upperCost ν μ r x).toReal + Real.log (density ν μ x))).trans h
    unfold intervalDensityError
    linarith
  · have h := le_max_right |(upperCost ν μ r x).toReal + Real.log (density ν μ x)|
      |(lowerCost ν μ r x).toReal + Real.log (density ν μ x)|
    have hh := (neg_le_abs ((lowerCost ν μ r x).toReal + Real.log (density ν μ x))).trans h
    unfold intervalDensityError
    linarith

theorem ae_intervalDensityError_le (ν μ : Measure ℝ) [IsFiniteMeasure ν] [ν.Regular]
    [IsFiniteMeasure μ] (hle : ν ≤ μ) : ∀ᵐ x ∂ν, ∀ r > 0,
      ‖intervalDensityError ν μ r x‖ ≤
        Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal) + |Real.log (density ν μ x)| := by
  filter_upwards [ν.support_mem_ae, ae_inverseDensityLevels_lt_top ν μ] with x hs hf r hr
  obtain ⟨j, hj⟩ := exists_window hs hr
  have hu := upperCost_le_majorant ν μ hle r hf.ne
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hmajor : 0 ≤ Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal) := by
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal hmajor] at hU
  have hb := cost_bounds ν μ hj
  have hh := ENNReal.toReal_mono ht (hb.1.trans hb.2)
  unfold intervalDensityError
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
  refine max_le ?_ ?_
  · apply (abs_add_le _ _).trans
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact add_le_add hU le_rfl
  · apply (abs_add_le _ _).trans
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact add_le_add (hh.trans hU) le_rfl

private theorem window_subset_ball (ν : Measure ℝ) {x r : ℝ} {j : Windows ν r}
    (hx : x ∈ window j) : window j ⊆ Metric.ball x r := by
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hw := j.property.1
  exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

private theorem intervalDensityError_le_of_close (ν μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hle : ν ≤ μ) {r x ε : ℝ} (hxs : x ∈ ν.support) (hr : 0 < r)
    (hclose : ∀ j : Windows ν r, x ∈ window j →
      |Real.log (ν.real (window j) / μ.real (window j)) - Real.log (density ν μ x)| ≤ ε) :
    intervalDensityError ν μ r x ≤ ε := by
  classical
  let v := -Real.log (density ν μ x)
  have hclose' (j : Windows ν r) (hj : x ∈ window j) : |(cost ν μ j).toReal - v| ≤ ε := by
    rw [log_cost_eq_neg_log ν μ hle j]
    dsimp only [v]
    rw [neg_sub_neg, abs_sub_comm]
    exact hclose j hj
  obtain ⟨j₀, hj₀⟩ := exists_window hxs hr
  have hleUL := cost_bounds ν μ hj₀
  have hp : 0 ≤ v + ε := by
    have h := (abs_le.mp (hclose' j₀ hj₀)).2
    linarith [ENNReal.toReal_nonneg (a := cost ν μ j₀)]
  have hu : upperCost ν μ r x ≤ ENNReal.ofReal (v + ε) := by
    apply iSup_le
    intro j
    by_cases hj : x ∈ window j
    · rw [if_pos hj, ← ENNReal.ofReal_toReal (by simp [cost] : cost ν μ j ≠ ∞)]
      apply ENNReal.ofReal_le_ofReal
      linarith [(abs_le.mp (hclose' j hj)).2]
    · simp [hj]
  have hl : ENNReal.ofReal (v - ε) ≤ lowerCost ν μ r x := by
    apply le_iInf
    intro j
    by_cases hj : x ∈ window j
    · rw [if_pos hj, ← ENNReal.ofReal_toReal (by simp [cost] : cost ν μ j ≠ ∞)]
      apply ENNReal.ofReal_le_ofReal
      linarith [(abs_le.mp (hclose' j hj)).1]
    · simp [hj]
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hUL := hleUL.1.trans hleUL.2
  have hTl := ne_top_of_le_ne_top ht hUL
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal hp] at hU
  have hL : v - ε ≤ (lowerCost ν μ r x).toReal := by
    by_cases hnonneg : 0 ≤ v - ε
    · have h := ENNReal.toReal_mono hTl hl
      rwa [ENNReal.toReal_ofReal hnonneg] at h
    · exact (le_of_lt (lt_of_not_ge hnonneg)).trans ENNReal.toReal_nonneg
  have horder := ENNReal.toReal_mono ht hUL
  have habs (z : ℝ) (hlo : v - ε ≤ z) (hhi : z ≤ v + ε) :
      |z + Real.log (density ν μ x)| ≤ ε := by
    apply abs_le.mpr
    dsimp only [v] at hlo hhi
    constructor <;> linarith
  exact max_le (habs _ (hL.trans horder) hU) (habs _ hL (horder.trans hU))

noncomputable def meshRadius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem meshRadius_pos (n : ℕ) : 0 < meshRadius n := by unfold meshRadius; positivity

private theorem tendsto_meshRadius : Tendsto meshRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem ae_tendsto_intervalDensityError (ν μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] [μ.Regular] (hle : ν ≤ μ) : ∀ᵐ x ∂ν,
      Tendsto (fun n : ℕ => intervalDensityError ν μ (meshRadius n) x) atTop (𝓝 0) := by
  filter_upwards [ν.support_mem_ae, ae_log_interval_density_approx ν μ hle] with x hxs hx
  rw [tendsto_order]
  constructor
  · intro ε hε
    exact .of_forall fun n => hε.trans_le ((abs_nonneg _).trans (le_max_left _ _))
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hx (ε / 2) (by positivity)
    filter_upwards [(tendsto_order.mp tendsto_meshRadius).2 r hr] with n hn
    apply lt_of_le_of_lt (intervalDensityError_le_of_close ν μ hle hxs (meshRadius_pos n) ?_)
      (half_lt_self hε)
    intro j hj
    apply h _ _ hj
    exact (window_subset_ball ν hj).trans (Metric.ball_subset_ball hn.le)

private noncomputable def densityMajorant (ν μ : Measure ℝ) (x : ℝ) : ℝ :=
  Real.log 2 * (1 + (inverseDensityLevels ν μ x).toReal) + |Real.log (density ν μ x)|

private theorem integrable_densityMajorant (ν μ : Measure ℝ) [IsFiniteMeasure ν] [ν.Regular]
    [IsFiniteMeasure μ] (hle : ν ≤ μ) : Integrable (densityMajorant ν μ) ν := by
  exact (((integrable_const (1 : ℝ)).add (integrable_inverseDensityLevels ν μ)).const_mul (Real.log 2)).add
    (integrable_log_density ν μ hle).abs

theorem integrable_intervalDensityError (ν μ : Measure ℝ) [IsFiniteMeasure ν] [ν.Regular]
    [IsFiniteMeasure μ] (hle : ν ≤ μ) {r : ℝ} (hr : 0 < r) :
    Integrable (intervalDensityError ν μ r) ν := by
  exact (integrable_densityMajorant ν μ hle).mono'
    (measurable_intervalDensityError ν μ r).aestronglyMeasurable
    ((ae_intervalDensityError_le ν μ hle).mono fun _ h => h r hr)

theorem tendsto_integral_intervalDensityError (ν μ : Measure ℝ) [IsFiniteMeasure ν] [ν.Regular]
    [IsFiniteMeasure μ] [μ.Regular] (hle : ν ≤ μ) :
    Tendsto (fun n : ℕ => ∫ x, intervalDensityError ν μ (meshRadius n) x ∂ν) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ => (0 : ℝ))
    (densityMajorant ν μ) (fun n => (measurable_intervalDensityError ν μ (meshRadius n)).aestronglyMeasurable)
    (integrable_densityMajorant ν μ hle)
    (fun n => (ae_intervalDensityError_le ν μ hle).mono fun _ h => h _ (meshRadius_pos n))
    (ae_tendsto_intervalDensityError ν μ hle)
  simpa using h

end MO454667IntervalMaximal

end Mo454667DensityError

section Mo454667MassAverage

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MO454667MassAverage

section FiniteLabels

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] (P : Measure Ω) (B : Ω → A) (Y : Ω → ℝ)
  (ν : A → Measure ℝ) (hB : Measurable B) (hY : Measurable Y)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
include hY in
theorem restricted_map_eq (hLaw : ∀ a (E : Set ℝ), MeasurableSet E →
    P {ω | B ω = a ∧ Y ω ∈ E} = ν a E) (a : A) :
    (P.restrict (B ⁻¹' {a})).map Y = ν a := by
  ext E hE
  rw [Measure.map_apply hY hE, Measure.restrict_apply (hY hE), inter_comm]
  exact hLaw a E hE

omit [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem composition_eq_sum (g : A → ℝ → ℝ) :
    (fun ω => g (B ω) (Y ω)) = fun ω => ∑ a : A, (B ⁻¹' {a}).indicator (g a ∘ Y) ω := by
  classical
  funext ω
  simp only [indicator_apply, mem_preimage, mem_singleton_iff, Function.comp_apply]
  rw [Finset.sum_eq_single (B ω)]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

include hB hY in
theorem integrable_and_integral_labelled (hLaw : ∀ a (E : Set ℝ), MeasurableSet E →
    P {ω | B ω = a ∧ Y ω ∈ E} = ν a E) (g : A → ℝ → ℝ)
    (hg : ∀ a, Integrable (g a) (ν a)) :
    Integrable (fun ω => g (B ω) (Y ω)) P ∧
      (∫ ω, g (B ω) (Y ω) ∂P) = ∑ a : A, ∫ y, g a y ∂ν a := by
  classical
  have hm (a : A) : MeasurePreserving Y (P.restrict (B ⁻¹' {a})) (ν a) :=
    ⟨hY, restricted_map_eq P B Y ν hY hLaw a⟩
  have hI (a : A) : Integrable ((B ⁻¹' {a}).indicator (g a ∘ Y)) P :=
    (integrable_indicator_iff (hB (measurableSet_singleton _))).mpr
      ((hm a).integrable_comp_of_integrable (hg a))
  rw [composition_eq_sum B Y g]
  refine ⟨integrable_finsetSum _ (fun a _ => hI a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hI a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (hB (measurableSet_singleton _))]
  have hh : AEStronglyMeasurable (g a) (Measure.map Y (P.restrict (B ⁻¹' {a}))) := by
    rw [(hm a).map_eq]
    exact (hg a).aestronglyMeasurable
  simp only [Function.comp_apply]
  rw [← integral_map hY.aemeasurable hh, (hm a).map_eq]

end FiniteLabels

section FiniteLabelsAE

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] (P : Measure Ω) (B : Ω → A) (Y : Ω → ℝ)
  (ν : A → Measure ℝ) (hB : Measurable B) (hY : Measurable Y)

include hB hY in
theorem ae_labelled_of_ae (hLaw : ∀ a (E : Set ℝ), MeasurableSet E →
    P {ω | B ω = a ∧ Y ω ∈ E} = ν a E) (g : A → ℝ → Prop)
    (hg : ∀ a, ∀ᵐ y ∂ν a, g a y) : ∀ᵐ ω ∂P, g (B ω) (Y ω) := by
  have hall : ∀ a, ∀ᵐ ω ∂P, B ω = a → g a (Y ω) := by
    intro a
    have hm : MeasurePreserving Y (P.restrict (B ⁻¹' {a})) (ν a) :=
      ⟨hY, restricted_map_eq P B Y ν hY hLaw a⟩
    simpa only [mem_preimage, mem_singleton_iff] using
      (ae_restrict_iff' (hB (measurableSet_singleton _))).mp (hm.quasiMeasurePreserving.ae (hg a))
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  exact hω (B ω) rfl

end FiniteLabelsAE

theorem interval_length_le_of_subset_ball {a b x r : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ Metric.ball x r) : b - a ≤ 2 * r := by
  have hc := (closure_mono hsub).trans Metric.closure_ball_subset_closedBall
  rw [closure_Ioo hab.ne] at hc
  have ha := hc (left_mem_Icc.mpr hab.le)
  have hb := hc (right_mem_Icc.mpr hab.le)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ha hb
  linarith [ha.1, hb.2]

theorem log_mass_increment (ν μ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set ℝ} {w : ℝ} (hw : 0 < w) (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (hmeasure : ν B = ENNReal.ofReal w * μ A) :
    Real.log (μ.real B) - Real.log (μ.real A) =
      Real.log w - Real.log (ν.real B / μ.real B) := by
  have hreal : ν.real B = w * μ.real A := by
    rw [measureReal_def, hmeasure, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
    rfl
  have hν : 0 < ν.real B := hreal ▸ mul_pos hw ha
  rw [Real.log_div hν.ne' hb.ne', hreal, Real.log_mul hw.ne' ha.ne']
  ring

noncomputable def average (g : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, g n k) / (n : ℝ)

/-- If each fixed dominating array has a limiting mean, and those limiting means tend to zero,
the errors for the shrinking windows have mean zero in the limit. -/
theorem tendsto_average_abs_of_eventual_domination {e : ℕ → ℕ → ℝ} {b : ℕ → ℕ → ℕ → ℝ}
    {m : ℕ → ℝ} (hb : ∀ j, ∀ᶠ n in atTop, ∀ k < n, |e n k| ≤ b j n k)
    (hmean : ∀ j, Tendsto (average (b j)) atTop (𝓝 (m j))) (hm : Tendsto m atTop (𝓝 0)) :
    Tendsto (average fun n k => |e n k|) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    exact .of_forall fun n => hc.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  · intro c hc
    obtain ⟨j, hj⟩ := ((tendsto_order.mp hm).2 c hc).exists
    filter_upwards [hb j, (tendsto_order.mp (hmean j)).2 c hj] with n hn hh
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk => hn k (Finset.mem_range.mp hk))
        (by positivity)) hh

theorem tendsto_average_of_close {a e : ℕ → ℕ → ℝ} {γ : ℝ}
    (ha : Tendsto (average a) atTop (𝓝 γ))
    (he : Tendsto (average fun n k => |e n k|) atTop (𝓝 0)) :
    Tendsto (average fun n k => a n k + e n k) atTop (𝓝 γ) := by
  have hbound (n : ℕ) : |average e n| ≤ average (fun n k => |e n k|) n := by
    unfold average
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have helim : Tendsto (average e) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => abs_nonneg _) hbound
  have h := ha.add helim
  rw [add_zero] at h
  convert h using 1
  funext n
  simp [average, Finset.sum_add_distrib, add_div]

theorem tendsto_terminal_increment {m a e : ℕ → ℕ → ℝ} {γ : ℝ}
    (hstep : ∀ᶠ n in atTop, ∀ k < n, m n (k + 1) - m n k = a n k + e n k)
    (ha : Tendsto (average a) atTop (𝓝 γ))
    (he : Tendsto (average fun n k => |e n k|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (m n n - m n 0) / (n : ℝ)) atTop (𝓝 γ) := by
  apply (tendsto_average_of_close ha he).congr'
  filter_upwards [hstep] with n h
  unfold average
  congr 1
  trans ∑ k ∈ Finset.range n, (m n (k + 1) - m n k)
  · exact Finset.sum_congr rfl fun k hk => (h k (Finset.mem_range.mp hk)).symm
  · exact Finset.sum_range_sub (m n) n

end MO454667MassAverage

end Mo454667MassAverage

section Mo454667Scales

open Filter Set MeasureTheory
open scoped Topology

namespace MO454667Scales

private theorem floor_scale_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    a * (⌊t / a⌋₊ : ℝ) ≤ t := by
  have h := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  simpa [mul_comm] using h

private theorem lt_floor_scale_add_one {a t : ℝ} (ha : 0 < a) :
    t < a * (↑(⌊t / a⌋₊ + 1) : ℝ) := by
  have h := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t / a))
  simpa [Nat.cast_add, mul_comm] using h

private theorem tendsto_floor_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ a * (⌊t / a⌋₊ : ℝ) / t) atTop (𝓝 1) := by
  have hfrac : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hleft : Tendsto (fun t : ℝ ↦ 1 - a / t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hfrac
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := lt_floor_scale_add_one (t := t) ha
    push_cast at h
    apply (le_div_iff₀ ht).mpr
    calc
      (1 - a / t) * t = t - a := by field_simp
      _ ≤ a * (⌊t / a⌋₊ : ℝ) := by linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_le_iff₀ ht).mpr (by simpa using floor_scale_le ha ht.le)

private theorem tendsto_floor_scale_add_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ a * (↑(⌊t / a⌋₊ + 1) : ℝ) / t) atTop (𝓝 1) := by
  have hfrac : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert (tendsto_floor_scale ha).add hfrac using 1
  · funext t
    push_cast
    ring
  · norm_num

private theorem tendsto_floor_parameter {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ ⌊t / a⌋₊) atTop atTop := by
  have hdiv : Tendsto (fun t : ℝ ↦ t / a) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
  exact tendsto_nat_floor_atTop.comp hdiv

/-- Lower and upper asymptotic density estimates on fixed arithmetic meshes
suffice for a monotone function to have a density along the whole ray. -/
theorem tendsto_ratio_of_geometric_samples {b : ℝ → ℝ} (hb : Monotone b) (D : ℝ)
    (h : ∀ ε > 0, ∃ a > 0, ∃ c > 0,
      (∀ᶠ n : ℕ in atTop, (D - ε) * (a * n) ≤ b (a * n)) ∧
      (∀ᶠ n : ℕ in atTop, b (c * n) ≤ (D + ε) * (c * n))) :
    Tendsto (fun t : ℝ ↦ b t / t) atTop (𝓝 D) := by
  rw [tendsto_order]
  constructor
  · intro d hd
    let ε := (D - d) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨a, ha, c, hc, hlow, hupp⟩ := h ε hε
    have hfloor := tendsto_floor_parameter ha
    have hlim : Tendsto (fun t : ℝ ↦ (D - ε) * (a * (⌊t / a⌋₊ : ℝ) / t))
        atTop (𝓝 (D - ε)) := by
      simpa using tendsto_const_nhds.mul (tendsto_floor_scale ha)
    have hless := (tendsto_order.mp hlim).1 d (by dsimp [ε]; linarith)
    filter_upwards [hfloor.eventually hlow, hless, eventually_gt_atTop (0 : ℝ)] with t hlt
      hdt ht
    exact hdt.trans_le ((le_div_iff₀ ht).mpr (by
      calc
        (D - ε) * (a * (⌊t / a⌋₊ : ℝ) / t) * t =
            (D - ε) * (a * (⌊t / a⌋₊ : ℝ)) := by field_simp
        _ ≤ b (a * (⌊t / a⌋₊ : ℝ)) := hlt
        _ ≤ b t := hb (floor_scale_le ha ht.le)))
  · intro d hd
    let ε := (d - D) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨a, ha, c, hc, hlow, hupp⟩ := h ε hε
    have hfloor := tendsto_floor_parameter hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp hupp
    have hmesh : ∀ᶠ t : ℝ in atTop, N ≤ ⌊t / c⌋₊ :=
      hfloor.eventually (eventually_ge_atTop N)
    have hlim : Tendsto (fun t : ℝ ↦ (D + ε) * (c * (↑(⌊t / c⌋₊ + 1) : ℝ) / t))
        atTop (𝓝 (D + ε)) := by
      simpa using tendsto_const_nhds.mul (tendsto_floor_scale_add_one hc)
    have hless := (tendsto_order.mp hlim).2 d (by dsimp [ε]; linarith)
    filter_upwards [hmesh, hless, eventually_gt_atTop (0 : ℝ)] with t hNt hdt ht
    have hNt' : N ≤ ⌊t / c⌋₊ + 1 := by omega
    apply lt_of_le_of_lt _ hdt
    apply (div_le_iff₀ ht).mpr
    calc
      b t ≤ b (c * (↑(⌊t / c⌋₊ + 1) : ℝ)) :=
        hb (lt_floor_scale_add_one hc).le
      _ ≤ (D + ε) * (c * (↑(⌊t / c⌋₊ + 1) : ℝ)) := hN _ hNt'
      _ = (D + ε) * (c * (↑(⌊t / c⌋₊ + 1) : ℝ) / t) * t := by field_simp

/-- The logarithmic interval estimates used in MO 454667 give a local
dimension at a point once they are available on each exponential mesh. -/
theorem tendsto_local_dimension_of_samples {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    {χ H : ℝ} (hχ : 0 < χ) (hpos : ∀ r > 0, 0 < μ.real (Metric.ball x r))
    (h : ∀ δ > 0,
      (∀ᶠ n : ℕ in atTop, (H - δ) * n ≤
        -Real.log (μ.real (Metric.ball x (Real.exp (-((χ + 2 * δ) * n)))))) ∧
      (∀ᶠ n : ℕ in atTop,
        -Real.log (μ.real (Metric.ball x (Real.exp (-(χ * n))))) ≤ (H + 3 * δ) * n)) :
    Tendsto (fun r : ℝ ↦ Real.log (μ.real (Metric.ball x r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (H / χ)) := by
  let b (t : ℝ) := -Real.log (μ.real (Metric.ball x (Real.exp (-t))))
  have hb : Monotone b := by
    intro t₁ t₂ hle
    apply neg_le_neg
    exact Real.log_le_log (hpos _ (Real.exp_pos _))
      (measureReal_mono (Metric.ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg hle))))
  have hlim : Tendsto (fun t : ℝ ↦ b t / t) atTop (𝓝 (H / χ)) := by
    apply tendsto_ratio_of_geometric_samples hb
    intro ε hε
    have hD : H / χ * χ = H := by field_simp
    have hleft : Tendsto (fun δ : ℝ ↦ (H / χ - ε) * (χ + 2 * δ) + δ)
        (𝓝[>] 0) (𝓝 ((H / χ - ε) * χ)) := by
      have hc : Continuous (fun δ : ℝ ↦ (H / χ - ε) * (χ + 2 * δ) + δ) := by fun_prop
      simpa [ContinuousWithinAt] using
        hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))
    have hright : Tendsto (fun δ : ℝ ↦ H + 3 * δ) (𝓝[>] 0) (𝓝 H) := by
      have hc : Continuous (fun δ : ℝ ↦ H + 3 * δ) := by fun_prop
      simpa [ContinuousWithinAt] using
        hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))
    have hεχ := mul_pos hε hχ
    have he₁ := (tendsto_order.mp hleft).2 H (by linarith [sub_mul (H / χ) ε χ])
    have he₂ := (tendsto_order.mp hright).2 ((H / χ + ε) * χ)
      (by linarith [add_mul (H / χ) ε χ])
    have he₃ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδ₁, hδ₂⟩ := (he₃.and (he₁.and he₂)).exists
    refine ⟨χ + 2 * δ, by linarith, χ, hχ, ?_, ?_⟩
    · filter_upwards [(h δ hδ).1] with n hn
      apply le_trans _ hn
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    · filter_upwards [(h δ hδ).2] with n hn
      apply hn.trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ₂.le (Nat.cast_nonneg n)
  have hparam : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply (hlim.comp hparam).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  simp only [Function.comp_apply, b, neg_neg, Real.exp_log (show 0 < r from hr),
    neg_div_neg_eq]

end MO454667Scales

end Mo454667Scales

section Mo454667FinalMesh

open Filter Set MeasureTheory
open scoped Topology

namespace MO454667FinalMesh

/-- The countable errors used to take simultaneous almost-sure events. -/
noncomputable def meshError (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem meshError_pos (k : ℕ) : 0 < meshError k := by
  unfold meshError
  positivity

private theorem exists_meshError_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, meshError k ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨k, (div_le_iff₀ hden).mpr ?_⟩
  calc
    1 ≤ ((k : ℝ) + 1) * δ :=
      (div_le_iff₀ hδ).mp (by linarith)
    _ = δ * ((k : ℝ) + 1) := mul_comm _ _

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The terminal set brackets two geometric ball scales and has controlled logarithmic mass. -/
def TerminalBounds (μ : Measure X) (x : X) (χ H δ : ℝ) (m : ℕ) : Prop :=
  ∃ J : Set X,
    Metric.ball x (Real.exp (-((χ + 2 * δ) * (m : ℝ)))) ⊆ J ∧
    J ⊆ Metric.ball x (Real.exp (-(χ * (m : ℝ)))) ∧
    (-H - 3 * δ) * (m : ℝ) ≤ Real.log (μ.real J) ∧
    Real.log (μ.real J) ≤ (-H + δ) * (m : ℝ)

private theorem terminal_mesh_estimates (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (hpos : ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {χ H δ Δ : ℝ} {m : ℕ} (hδ : δ ≤ Δ) (ht : TerminalBounds μ x χ H δ m) :
    (H - Δ) * (m : ℝ) ≤ -Real.log (μ.real (Metric.ball x (Real.exp (-((χ + 2 * Δ) * (m : ℝ)))))) ∧
    -Real.log (μ.real (Metric.ball x (Real.exp (-(χ * (m : ℝ)))))) ≤ (H + 3 * Δ) * (m : ℝ) := by
  obtain ⟨J, hinner, houter, hJlower, hJupper⟩ := ht
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hinner' : Metric.ball x (Real.exp (-((χ + 2 * Δ) * (m : ℝ)))) ⊆ J := by
    apply Set.Subset.trans (Metric.ball_subset_ball (Real.exp_le_exp.mpr ?_)) hinner
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_right (by linarith) hm
  have hJpos : 0 < μ.real J :=
    (hpos _ (Real.exp_pos _)).trans_le (measureReal_mono hinner')
  constructor
  · calc
      (H - Δ) * (m : ℝ) ≤ (H - δ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hm
      _ = -((-H + δ) * (m : ℝ)) := by ring
      _ ≤ -Real.log (μ.real J) := neg_le_neg hJupper
      _ ≤ -Real.log (μ.real (Metric.ball x (Real.exp (-((χ + 2 * Δ) * (m : ℝ)))))) :=
        neg_le_neg (Real.log_le_log (hpos _ (Real.exp_pos _)) (measureReal_mono hinner'))
  · calc
      -Real.log (μ.real (Metric.ball x (Real.exp (-(χ * (m : ℝ)))))) ≤ -Real.log (μ.real J) :=
        neg_le_neg (Real.log_le_log hJpos (measureReal_mono houter))
      _ ≤ -((-H - 3 * δ) * (m : ℝ)) := neg_le_neg hJlower
      _ = (H + 3 * δ) * (m : ℝ) := by ring
      _ ≤ (H + 3 * Δ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hm

section LawTransport

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

private theorem measurable_ball_real (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun x : X => μ.real (Metric.ball x r)) := by
  have hs : MeasurableSet {z : X × X | dist z.2 z.1 < r} :=
    measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal

private def BallBounds (μ : Measure X) (x : X) (χ H δ : ℝ) (m : ℕ) : Prop :=
  (H - δ) * (m : ℝ) ≤ -Real.log (μ.real (Metric.ball x (Real.exp (-((χ + 2 * δ) * (m : ℝ)))))) ∧
  -Real.log (μ.real (Metric.ball x (Real.exp (-(χ * (m : ℝ)))))) ≤ (H + 3 * δ) * (m : ℝ)

private theorem measurableSet_ballBounds (μ : Measure X) [IsFiniteMeasure μ] (χ H δ : ℝ) (m : ℕ) :
    MeasurableSet {x | BallBounds μ x χ H δ m} := by
  exact (measurableSet_le measurable_const
    (Real.measurable_log.comp (measurable_ball_real μ _)).neg).inter
    (measurableSet_le (Real.measurable_log.comp (measurable_ball_real μ _)).neg measurable_const)

private theorem measurableSet_eventual_ballBounds (μ : Measure X) [IsFiniteMeasure μ]
    (χ H δ : ℝ) : MeasurableSet {x | ∀ᶠ m : ℕ in atTop, BallBounds μ x χ H δ m} := by
  have he : {x | ∀ᶠ m : ℕ in atTop, BallBounds μ x χ H δ m}
      = ⋃ N : ℕ, ⋂ k : ℕ, {x | BallBounds μ x χ H δ (N + k)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, fun k => hN _ (Nat.le_add_right N k)⟩
    · rintro ⟨N, hN⟩
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact hN k
  rw [he]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k =>
    measurableSet_ballBounds μ χ H δ (N + k)

private theorem measurableSet_all_balls_positive (μ : Measure X) [IsFiniteMeasure μ] :
    MeasurableSet {x : X | ∀ r > 0, 0 < μ.real (Metric.ball x r)} := by
  have he : {x : X | ∀ r > 0, 0 < μ.real (Metric.ball x r)}
      = ⋂ k : ℕ, {x | 0 < μ.real (Metric.ball x (meshError k))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k
      exact h _ (meshError_pos k)
    · intro h r hr
      obtain ⟨k, hk⟩ := exists_meshError_le hr
      exact (h k).trans_le (measureReal_mono (Metric.ball_subset_ball hk))
  rw [he]
  exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_ball_real μ _)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
private theorem ballBounds_of_le (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    (hpos : ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {χ H δ Δ : ℝ} {m : ℕ} (hδ : δ ≤ Δ) (hb : BallBounds μ x χ H δ m) :
    BallBounds μ x χ H Δ m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hr : Real.exp (-((χ + 2 * Δ) * (m : ℝ))) ≤ Real.exp (-((χ + 2 * δ) * (m : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hm))
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hm).trans
      (hb.1.trans (neg_le_neg (Real.log_le_log (hpos _ (Real.exp_pos _))
        (measureReal_mono (Metric.ball_subset_ball hr))))),
    hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) hm)⟩

/-- Countable terminal bounds transfer to the marginal law without any measurability assumption
on the terminal sets or on the real-parameter limit event itself. -/
theorem ae_tendsto_local_dimension_map_of_terminal_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → X) (hY : AEMeasurable Y P)
    (μ : Measure X) [IsFiniteMeasure μ] (hLaw : P.map Y = μ)
    {χ H : ℝ} (hχ : 0 < χ)
    (hpos : ∀ᵐ ω ∂P, ∀ r > 0, 0 < μ.real (Metric.ball (Y ω) r))
    (h : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      TerminalBounds μ (Y ω) χ H (meshError k) m) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log (μ.real (Metric.ball x r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (H / χ)) := by
  have hposLaw : ∀ᵐ x ∂μ, ∀ r > 0, 0 < μ.real (Metric.ball x r) := by
    have hh := (ae_map_iff hY (measurableSet_all_balls_positive μ)).mpr hpos
    rwa [hLaw] at hh
  have hmesh (k : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, BallBounds μ x χ H (meshError k) m := by
    have hpre : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, BallBounds μ (Y ω) χ H (meshError k) m := by
      filter_upwards [hpos, h k] with ω hωpos hω
      exact hω.mono fun _ hm => terminal_mesh_estimates μ (Y ω) hωpos le_rfl hm
    have hh := (ae_map_iff hY (measurableSet_eventual_ballBounds μ χ H (meshError k))).mpr hpre
    rwa [hLaw] at hh
  filter_upwards [hposLaw, ae_all_iff.mpr hmesh] with x hxpos hx
  apply MO454667Scales.tendsto_local_dimension_of_samples μ x hχ hxpos
  intro Δ hΔ
  obtain ⟨k, hk⟩ := exists_meshError_le hΔ
  have hs := (hx k).mono fun _ hm => ballBounds_of_le μ x hxpos hk hm
  exact ⟨hs.mono fun _ hm => hm.1, hs.mono fun _ hm => hm.2⟩

omit [OpensMeasurableSpace X] in
theorem ae_ball_real_pos (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ r > 0, 0 < μ.real (Metric.ball x r) := by
  filter_upwards [μ.support_mem_ae] with x hx
  intro r hr
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)).ne'
    (measure_ne_top μ _)

/-- Support gives automatic positivity of all ball masses at almost every point of the law. -/
theorem ae_dimension_of_law_terminal_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → X) (hY : AEMeasurable Y P)
    (μ : Measure X) [IsFiniteMeasure μ] (hLaw : P.map Y = μ)
    {χ H : ℝ} (hχ : 0 < χ)
    (h : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      TerminalBounds μ (Y ω) χ H (meshError k) m) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log (μ.real (Metric.ball x r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (H / χ)) := by
  have hp : ∀ᵐ x ∂P.map Y, ∀ r > 0, 0 < μ.real (Metric.ball x r) := by
    rw [hLaw]
    exact ae_ball_real_pos μ
  exact ae_tendsto_local_dimension_map_of_terminal_bounds P Y hY μ hLaw hχ
    (ae_of_ae_map hY hp) h

end LawTransport

end MO454667FinalMesh

end Mo454667FinalMesh

section Mo454667TerminalMass

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MO454667TerminalMass

open OMA.S_mo_454667 MO454667Geometry MO454667Model MO454667Branches MO454667Realization
open MO454667Path MO454667TrajectoryPath MO454667Means MO454667Rates
open MO454667IntervalMaximal MO454667MassAverage
open MO454667FinalMesh

private theorem pathInterval_is_openInterval (f : ℝ → ℝ) (I : ℤ → Fin 3) (X : ℤ → ℝ)
    (δ : ℝ) (n k : ℕ) : ∃ a b : ℝ, pathInterval f I X δ n k = Ioo a b := by
  unfold pathInterval orbitInterval
  exact ⟨_, _, rfl⟩

set_option maxHeartbeats 1800000 in
theorem exists_ae_terminal_bounds {f : ℝ → ℝ} (hf : IsFoldingMap f)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : 15 / 16 ≤ p) (hp₁ : p < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hstat : IsStationary f p μ)
    {K L : ℝ≥0} (hK : LipschitzWith K (fun x ↦ Real.log (foldingDerivativeMagnitude f x)))
    (hL : LipschitzOnWith L f UnitInterval) (hLd : ∀ x, foldingDerivativeMagnitude f x ≤ L)
    (hLpos : 0 < L) (hMean : (∫⁻ i, (mapLipschitzConstant L i : ℝ≥0∞) ∂symbolLaw p) < 1) :
    ∃ H : ℝ, ∀ δ > 0, ∀ᵐ ω ∂law p, ∀ᶠ n : ℕ in atTop,
      TerminalBounds μ (state f hf 0 ω : ℝ) (-(∫ z, logDerivative f hf z ∂law p)) H δ n := by
  let _ := symbolLaw_probability hp
  let _ := law_probability hp
  let P := law p
  let lyap := ∫ z, logDerivative f hf z ∂P
  let label (ω : Ω) := branchCode (ω 0) (state f hf 0 ω)
  let next (ω : Ω) := realMap f (ω 0) (state f hf 0 ω)
  let ν := branchMeasure f p μ
  have hp₀ : 0 < p := lt_of_lt_of_le (by norm_num) hp'
  have hle (a : Fin 4) : ν a ≤ μ := branchMeasure_le hf hstat a
  let _ : ∀ a : Fin 4, IsFiniteMeasure (ν a) := fun a => isFiniteMeasure_of_le μ (hle a)
  have hpair := state_symbol_law hf hL hp hMean hstat 0
  have hBpair : Measurable (fun z : UnitInterval × Fin 3 => branchCode z.2 z.1) :=
    measurable_from_prod_countable_left (fun i ↦ (branchCode_measurable i).comp measurable_subtype_coe)
  have hB : Measurable label := hBpair.comp hpair.measurable
  have hY : Measurable next :=
    (measurable_subtype_coe.comp (intervalMap_joint_measurable hf)).comp hpair.measurable
  have hLaw (a : Fin 4) (E : Set ℝ) (hE : MeasurableSet E) :
      P {ω | label ω = a ∧ next ω ∈ E} = ν a E :=
    named_branch_event_law hf hp hstat hpair a hE
  let info (ω : Ω) := Real.log (branchWeight p (label ω)) - Real.log (density (ν (label ω)) μ (next ω))
  have hInfo : Integrable info P :=
    (integrable_and_integral_labelled P label next ν hB hY hLaw
      (fun a y => Real.log (branchWeight p a) - Real.log (density (ν a) μ y))
      (fun a => (integrable_const _).sub (integrable_log_density (ν a) μ (hle a)))).1
  let H := -(∫ ω, info ω ∂P)
  let err (j : ℕ) (ω : Ω) := intervalDensityError (ν (label ω)) μ (meshRadius j) (next ω)
  have hErr (j : ℕ) : Integrable (err j) P ∧
      (∫ ω, err j ω ∂P) = ∑ a : Fin 4, ∫ y, intervalDensityError (ν a) μ (meshRadius j) y ∂ν a :=
    integrable_and_integral_labelled P label next ν hB hY hLaw
      (fun a => intervalDensityError (ν a) μ (meshRadius j))
      (fun a => integrable_intervalDensityError (ν a) μ (hle a) (meshRadius_pos j))
  have hlimErr : Tendsto (fun j : ℕ => ∫ ω, err j ω ∂P) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum Finset.univ (fun a _ => tendsto_integral_intervalDensityError (ν a) μ (hle a))
    simp only [Finset.sum_const_zero] at hh
    exact hh.congr (fun j => (hErr j).2.symm)
  have hInv : ∀ᵐ ω ∂P, inverseDensityLevels (ν (label ω)) μ (next ω) ≠ ∞ :=
    ae_labelled_of_ae P label next ν hB hY hLaw
      (fun a y => inverseDensityLevels (ν a) μ y ≠ ∞)
      (fun a => (ae_inverseDensityLevels_lt_top (ν a) μ).mono fun _ h => h.ne)
  have hInvAll : ∀ᵐ ω ∂P, ∀ t : ℤ,
      inverseDensityLevels (ν (label (Mo454667Ergodic.shift t ω))) μ (next (Mo454667Ergodic.shift t ω)) ≠ ∞ :=
    Mo454667Ergodic.ae_all_shift (ν := symbolLaw p) hInv
  have hInfoRate := Mo454667Ergodic.ae_tendsto_past_average (ν := symbolLaw p) hInfo
  have hErrRate := ae_all_iff.mpr fun j : ℕ =>
    Mo454667Ergodic.ae_tendsto_past_average (ν := symbolLaw p) (hErr j).1
  have hStep := ae_state_step hf hL hp hMean
  refine ⟨H, fun δ hδ => ?_⟩
  have hpath := ae_concrete_finite_path_estimates hf hp hp' hstat hK hL hLd hLpos hMean hδ hδ
  have hrad : Tendsto (fun n : ℕ => 4 * pathRadius (δ / 2) n) atTop (𝓝 0) := by
    have h : Tendsto (pathRadius (δ / 2)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      simpa only [pathRadius, neg_mul, Function.comp_def] using
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
          (show 0 < δ / 2 by positivity)))
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  filter_upwards [hpath, hStep, hInfoRate, hErrRate, hInvAll] with ω hpω hstep hinfo herr hinv
  let X (t : ℤ) : ℝ := state f hf t ω
  let J := pathInterval f ω X δ
  let M (n k) := Real.log (μ.real (J n k))
  let named (n k) := info (Mo454667Ergodic.shift (pathTime n k) ω)
  let e (n k) := M n (k + 1) - M n k - named n k
  have hlabel (t : ℤ) : label (Mo454667Ergodic.shift t ω) = branchCode (ω t) (X t) := by
    simp [label, X, MO454667Realization.state_integer_shift, Mo454667Ergodic.shift]
  have hnext (t : ℤ) : next (Mo454667Ergodic.shift t ω) = X (t + 1) := by
    simp only [next, Mo454667Ergodic.shift, zero_add, MO454667Realization.state_integer_shift]
    exact (congrArg Subtype.val (hstep t)).symm
  have hshift (n k : ℕ) : pathTime n (k + 1) = pathTime n k + 1 := by
    simp [pathTime, Nat.cast_add, add_assoc]
  have hbound (j : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ k < n,
      |e n k| ≤ err j (Mo454667Ergodic.shift (pathTime n k) ω) := by
    filter_upwards [hpω, (tendsto_order.mp hrad).2 _ (meshRadius_pos j)] with n hpₙ hn k hk
    let a := branchCode (ω (pathTime n k)) (X (pathTime n k))
    have hk' : k + 1 ≤ n := by omega
    have h0 := hpₙ.interval_positive k hk.le
    have h1 := hpₙ.interval_positive (k + 1) hk'
    have hw := branchWeight_pos hp₀ hp₁ a
    have hM := hpₙ.branch_step k hk
    change ν a (J n (k + 1)) = ENNReal.ofReal (branchWeight p a) * μ (J n k) at hM
    have hInc := log_mass_increment (ν a) μ hw h0 h1 hM
    have hmass : 0 < (ν a).real (J n (k + 1)) := by
      rw [measureReal_def, hM, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
      exact mul_pos hw h0
    have hname : named n k = Real.log (branchWeight p a) -
        Real.log (density (ν a) μ (X (pathTime n (k + 1)))) := by
      unfold named info
      rw [hlabel, hnext, hshift]
    have he : e n k = Real.log (density (ν a) μ (X (pathTime n (k + 1)))) -
        Real.log ((ν a).real (J n (k + 1)) / μ.real (J n (k + 1))) := by
      unfold e M
      rw [hInc, hname]
      ring
    obtain ⟨l, u, hlu⟩ := pathInterval_is_openInterval f ω X δ n (k + 1)
    have hc := hpₙ.interval_center (k + 1) hk'
    have hs := hpₙ.interval_small (k + 1) hk'
    change X (pathTime n (k + 1)) ∈ J n (k + 1) at hc
    change J n (k + 1) ⊆ Metric.ball (X (pathTime n (k + 1))) (2 * pathRadius (δ / 2) n) at hs
    change J n (k + 1) = Ioo l u at hlu
    rw [hlu] at hc hs hmass
    have hwid := interval_length_le_of_subset_ball (hc.1.trans hc.2) hs
    have hwid' : u - l < meshRadius j := by linarith
    have hf' := hinv (pathTime n k)
    rw [hlabel, hnext, ← hshift n k] at hf'
    rw [he, hlu, abs_sub_comm]
    unfold err
    rw [hlabel, hnext, ← hshift n k]
    exact abs_log_ratio_le_intervalDensityError (ν a) μ (hle a) hc hwid' hmass hf'
  have herrlim := tendsto_average_abs_of_eventual_domination (e := e)
    (b := fun j n k => err j (Mo454667Ergodic.shift (pathTime n k) ω))
    hbound (fun j => herr j) hlimErr
  have htel : Tendsto (fun n : ℕ => (M n n - M n 0) / (n : ℝ)) atTop (𝓝 (-H)) := by
    apply tendsto_terminal_increment (a := named) (e := e)
    · exact .of_forall fun n k _ => by simp [e]
    · change Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, named n k) / (n : ℝ))
        atTop (𝓝 (-H))
      simpa only [H, neg_neg, named, pathTime,
        Mo454667Ergodic.bernoulli, P, law] using hinfo
    · exact herrlim
  have hnear := (Metric.tendsto_nhds.mp htel) δ hδ
  filter_upwards [hpω, hnear, eventually_gt_atTop (0 : ℕ)] with n hpₙ hn hpos
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hpos
  rw [Real.dist_eq, abs_lt] at hn
  have h₁ : -H - δ < (M n n - M n 0) / (n : ℝ) := by linarith [hn.1]
  have h₂ : (M n n - M n 0) / (n : ℝ) < -H + δ := by linarith [hn.2]
  have h₁' := (lt_div_iff₀ hnpos).mp h₁
  have h₂' := (div_lt_iff₀ hnpos).mp h₂
  have h₀ := hpₙ.initial_mass
  have hterm := hpₙ.terminal_sandwich
  have hlow : (-H - 3 * δ) * (n : ℝ) ≤ M n n := by
    have hh : -2 * δ * (n : ℝ) ≤ M n 0 := h₀.1
    nlinarith only [hh, h₁']
  have hupp : M n n ≤ (-H + δ) * (n : ℝ) := by
    have hh : M n 0 ≤ 0 := h₀.2
    linarith
  refine ⟨J n n, ?_, ?_, hlow, hupp⟩
  · convert hterm.1 using 3 <;> ring
  · convert hterm.2 using 3 <;> ring

end MO454667TerminalMass

end Mo454667TerminalMass

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

open OMA.S_mo_454667 MO454667Geometry MO454667Model MO454667Realization MO454667Means
open MO454667TerminalMass MO454667FinalMesh MO454667Frostman

theorem OMA.solution : type_of% @OMA.S_mo_454667.main := by
  intro f hf
  obtain ⟨K, hK⟩ := exists_lipschitz_folding_derivative hf
  obtain ⟨L, hL₂, hL, hLd⟩ := exists_folding_lipschitz_constant hf
  obtain ⟨ε, hε, hcontract⟩ := exists_near_one_contractivity hL₂
  refine ⟨ε, hε, fun p hp hp₀ hpSmall μ _ hstat => ?_⟩
  obtain ⟨hp', hmean⟩ := hcontract p hp hpSmall
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL₂
  have hp₁ : p < 1 := by linarith
  have hχ : 0 < -(∫ ω, logDerivative f hf ω ∂law p) :=
    neg_pos.mpr (integral_logDerivative_lt_zero hf hK hLd hLpos hp hmean)
  obtain ⟨H, hterm⟩ := exists_ae_terminal_bounds hf hp hp' hp₁ hstat hK hL hLd hLpos hmean
  have hLaw := real_state_law hf hL hp hmean hstat 0
  have hlimit := ae_dimension_of_law_terminal_bounds (law p)
    (fun ω => (state f hf 0 ω : ℝ)) hLaw.measurable.aemeasurable μ hLaw.map_eq hχ
    (fun k => hterm (meshError k) (meshError_pos k))
  exact ⟨_, (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (stationary_dimension_ge_half hf hp hp' hstat hlimit), hlimit⟩
