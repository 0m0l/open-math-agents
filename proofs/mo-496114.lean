import OMAStatements.S_mo_496114
import Mathlib

open Set Filter Topology
open scoped Manifold ContDiff
namespace T496
abbrev ι := Fin 1 × Bool
abbrev E1 := ι → ℝ
abbrev M := ι → AddCircle (1:ℝ)
instance factOne : Fact ((0:ℝ) < 1) := ⟨one_pos⟩

noncomputable def chart (b : E1) : OpenPartialHomeomorph M E1 :=
  OpenPartialHomeomorph.pi (fun i => (AddCircle.openPartialHomeomorphCoe (1:ℝ) (b i)).symm)

def q (v : E1) : M := fun i => ((v i : ℝ) : AddCircle (1:ℝ))

theorem chart_q (b v : E1) : chart b (q v) = fun i => toIcoMod one_pos (b i) (v i) := by
  ext i
  simp [chart, q]
  rfl

theorem chart_source (b : E1) : (chart b).source = {m | ∀ i, m i ≠ ((b i : ℝ) : AddCircle (1:ℝ))} := by
  ext m; simp [chart]

theorem chart_symm (b : E1) (v : E1) : (chart b).symm v = q v := by
  ext i; simp [chart, q]

theorem key {X : Type*} [TopologicalSpace X] (b : E1) (g : X → E1) (x : X) (hg : ContinuousAt g x)
    (hx : ∀ i, ((g x i : ℝ) : AddCircle (1:ℝ)) ≠ ((b i : ℝ) : AddCircle (1:ℝ))) :
    ∃ n : E1, (fun y => chart b (q (g y))) =ᶠ[𝓝 x] fun y => g y - n := by
  have h1 : ∀ i, ∀ᶠ y in 𝓝 x, toIcoDiv one_pos (b i) (g y i) = toIcoDiv one_pos (b i) (g x i) := by
    intro i
    have hm : ¬ (g x i) ≡ (b i) [PMOD (1:ℝ)] :=
      AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr (hx i)
    have := eventuallyEq_toIcoDiv_nhds one_pos (b i) hm
    exact Filter.Tendsto.eventually ((continuous_apply i).continuousAt.comp hg) this
  refine ⟨fun i => (toIcoDiv one_pos (b i) (g x i) : ℝ), ?_⟩
  filter_upwards [Filter.eventually_all.2 h1] with y hy
  rw [chart_q]
  ext i
  rw [← self_sub_toIcoDiv_zsmul, hy i]
  simp

theorem symp_of_local (F : E1 → E1) (s : Set E1) (A : E1 →L[ℝ] E1) (c : E1)
    (hA : ∀ u v, OMA.S_mo_496114.form (k := 1) (A u) (A v) = OMA.S_mo_496114.form (k := 1) u v)
    (h : ∀ x ∈ s, ∃ n : E1, F =ᶠ[𝓝 x] fun y => c + A y - n) :
    OMA.S_mo_496114.IsSymplecticOn (k := 1) F s := by
  have hd : ∀ n : E1, ContDiff ℝ ∞ (fun y : E1 => c + A y - n) := fun n =>
    (contDiff_const.add A.contDiff).sub contDiff_const
  have hf : ∀ (n : E1) (x : E1), HasFDerivAt (fun y : E1 => c + A y - n) A x := by
    intro n x
    have := ((hasFDerivAt_const c x).add A.hasFDerivAt).sub_const n
    simpa using this
  refine ⟨fun x hx => ?_, fun x hx u v => ?_⟩
  · obtain ⟨n, hn⟩ := h x hx
    exact ((hd n).contDiffAt.congr_of_eventuallyEq hn).contDiffWithinAt
  · obtain ⟨n, hn⟩ := h x hx
    have : fderiv ℝ F x = A := by
      rw [hn.fderiv_eq]; exact (hf n x).fderiv
    rw [this]; exact hA u v


theorem half_ne : ((1/2 : ℝ) : AddCircle (1:ℝ)) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; simp at hn; linarith
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

noncomputable def base (m : M) : E1 := fun i => (AddCircle.equivIco (1:ℝ) 0 (m i) : ℝ) + 1/2

theorem mem_base (m : M) : m ∈ (chart (base m)).source := by
  rw [chart_source]
  intro i h
  simp only [base, AddCircle.coe_add, AddCircle.coe_equivIco] at h
  exact half_ne (by
    have := congrArg (fun z => z - m i) h
    simpa using this.symm)

noncomputable instance cs : ChartedSpace E1 M where
  atlas := range chart
  chartAt m := chart (base m)
  mem_chart_source m := mem_base m
  chart_mem_atlas m := ⟨_, rfl⟩

theorem trans_ok : ∀ e ∈ atlas (OMA.S_mo_496114.E 1) M, ∀ e' ∈ atlas (OMA.S_mo_496114.E 1) M,
      OMA.S_mo_496114.IsSymplecticOn (fun x => e' (e.symm x)) (e.symm.trans e').source := by
  rintro e ⟨b, rfl⟩ e' ⟨b', rfl⟩
  apply symp_of_local _ _ (ContinuousLinearMap.id ℝ E1) 0 (fun u v => rfl)
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hx2 := hx.2
  simp only [mem_preimage, chart_symm, chart_source, mem_setOf_eq] at hx2
  obtain ⟨n, hn⟩ := key b' (fun y => y) x continuousAt_id hx2
  refine ⟨n, ?_⟩
  filter_upwards [hn] with y hy
  simp only [chart_symm]
  simpa using hy


noncomputable def v0 : E1 := fun i => if i.2 then 0 else 1/2

noncomputable def path (t : ℝ) : M := q (t • v0)

theorem q_cont : Continuous q := continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

theorem path_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, OMA.S_mo_496114.E 1) ∞ path (Icc 0 1) := by
  intro t ht
  rw [contMDiffWithinAt_iff]
  refine ⟨(q_cont.comp (continuous_id.smul continuous_const)).continuousWithinAt, ?_⟩
  have hx : ∀ i, (((t • v0) i : ℝ) : AddCircle (1:ℝ)) ≠ ((base (path t) i : ℝ) : AddCircle (1:ℝ)) := by
    have := mem_base (path t)
    rw [chart_source] at this
    exact this
  obtain ⟨n, hn⟩ := key (base (path t)) (fun s : ℝ => s • v0) t
    (continuous_id.smul continuous_const).continuousAt hx
  have hd : ContDiffAt ℝ ∞ (fun s : ℝ => s • v0 - n) t :=
    ((contDiff_id.smul contDiff_const).sub contDiff_const).contDiffAt
  have : ContDiffAt ℝ ∞ (fun s => chart (base (path t)) (q (s • v0))) t :=
    hd.congr_of_eventuallyEq hn
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Set.preimage_id, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ, extChartAt_coe,
    Function.comp_id, id_eq]
  exact this.contDiffWithinAt

theorem path_nonconst : ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, path s ≠ path t := by
  refine ⟨0, by norm_num, 1, by norm_num, fun h => ?_⟩
  have := congrFun h (0, false)
  simp [path, q, v0] at this
  exact half_ne (by simpa using this.symm)


noncomputable def coef (r : ℝ) (i : ι) : ℝ := if i.2 then (2 / (5 * r))⁻¹ else 2 / (5 * r)

noncomputable def Amap (r : ℝ) : E1 →L[ℝ] E1 :=
  ContinuousLinearMap.pi (fun i => coef r i • ContinuousLinearMap.proj i)

theorem Amap_apply (r : ℝ) (x : E1) (i : ι) : Amap r x i = coef r i * x i := by
  simp [Amap]

noncomputable def c0 : E1 := fun i => if i.2 then 0 else 1/4

noncomputable def phi (r : ℝ) (x : E1) : M := q (c0 + Amap r x)

theorem coef_ne (r : ℝ) (hr : 0 < r) (i : ι) : coef r i ≠ 0 := by
  unfold coef; split_ifs <;> positivity

theorem coef_bd (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/10) (i : ι) : |coef r i| * r ≤ 2/5 := by
  unfold coef
  split_ifs
  · rw [inv_div, abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith
  · rw [abs_of_pos (by positivity)]
    field_simp
    norm_num

theorem form_A (r : ℝ) (hr : 0 < r) (u v : E1) :
    OMA.S_mo_496114.form (k := 1) (Amap r u) (Amap r v) = OMA.S_mo_496114.form (k := 1) u v := by
  simp only [OMA.S_mo_496114.form, Amap_apply, coef]
  simp
  have : (2 / (5 * r)) ≠ 0 := by positivity
  field_simp
  try ring

theorem ball_abs (r : ℝ) (x : E1) (hx : x ∈ OMA.S_mo_496114.stdBall 1 r) (hr : 0 < r) (j : ι) :
    |x j| < r := by
  have h1 : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ i, x i ^ 2 < r ^ 2 := hx
  exact abs_lt_of_sq_lt_sq (by linarith) hr.le

theorem A_small (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/10) (x : E1)
    (hx : x ∈ OMA.S_mo_496114.stdBall 1 r) (j : ι) : |Amap r x j| < 1/2 := by
  rw [Amap_apply, abs_mul]
  have h1 := ball_abs r x hx hr j
  have h2 := coef_bd r hr hr1 j
  have h3 : 0 < |coef r j| := abs_pos.2 (coef_ne r hr j)
  nlinarith

theorem phi_ball (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/10) :
    OMA.S_mo_496114.IsSymplecticBall (M := M) (k := 1) r (phi r) := by
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    funext j
    have h := congrFun hxy j
    simp only [phi, q] at h
    have hx' := A_small r hr hr1 x hx j
    have hy' := A_small r hr hr1 y hy j
    rw [abs_lt] at hx' hy'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := c0 j - 1/2)
      (x := (c0 + Amap r x) j) (y := (c0 + Amap r y) j)
      ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; linarith, by simp; linarith⟩).1 h
    simp only [Pi.add_apply, add_right_inj, Amap_apply] at this
    exact mul_left_cancel₀ (coef_ne r hr j) this
  · exact (q_cont.comp (continuous_const.add (Amap r).continuous)).continuousOn
  · rintro e ⟨b, rfl⟩
    apply symp_of_local _ _ (Amap r) c0 (form_A r hr)
    intro x hx
    have hx2 := hx.2
    simp only [mem_preimage, chart_source, mem_setOf_eq] at hx2
    exact key b (fun y => c0 + Amap r y) x
      (continuous_const.add (Amap r).continuous).continuousAt hx2

theorem cover (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/10) :
    path '' Icc 0 1 ⊆ ⋃ i : Fin 1, (fun _ => phi r) i '' OMA.S_mo_496114.stdBall 1 ((fun _ => r) i) := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_iUnion]
  refine ⟨0, fun i => if i.2 then 0 else (t/2 - 1/4) / (2 / (5 * r)), ?_, ?_⟩
  · simp only [OMA.S_mo_496114.stdBall, mem_setOf_eq]
    simp [Fintype.sum_prod_type]
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have : (t/2 - 1/4)^2 ≤ 1/16 := by nlinarith [ht.1, ht.2]
    have h5 : (2 / (5 * r)) ^ 2 = 4 / (25 * r^2) := by field_simp; ring
    rw [h5, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  · simp only [phi, path]
    congr 1
    funext i
    simp only [Pi.add_apply, Amap_apply, c0, coef, v0, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp
    · field_simp
      ring

theorem vol_bd (r : ℝ) (hr : 0 < r) :
    (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ≤ 4 * r ^ 2 := by
  have hsub : OMA.S_mo_496114.stdBall 1 r ⊆ Set.pi univ (fun _ : ι => Ioo (-r) r) := by
    intro x hx j _
    have := ball_abs r x hx hr j
    rw [abs_lt] at this
    exact this
  have hv : MeasureTheory.volume (Set.pi univ (fun _ : ι => Ioo (-r) r)) = ENNReal.ofReal (4 * r ^ 2) := by
    rw [Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by linarith)]
    congr 1
    rw [show Fintype.card ι = 2 from rfl]
    ring
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hv] at this
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

end T496

open T496 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro h
  have hpos := h 1 one_pos M trans_ok path path_smooth path_nonconst
  set S := OMA.S_mo_496114.coverSums 1 path with hS
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro L ⟨N, r, φ, -, -, rfl⟩
    exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hle : ∀ r : ℝ, 0 < r → r ≤ 1/10 → sInf S ≤ 2 * r := by
    intro r hr hr1
    have hmem : (∑ _i : Fin 1, (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ^
        ((2 * (1:ℕ) : ℝ))⁻¹) ∈ S :=
      ⟨1, fun _ => r, fun _ => phi r, fun _ => phi_ball r hr hr1, cover r hr hr1, rfl⟩
    refine (csInf_le hb hmem).trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, mul_one]
    have h1 := vol_bd r hr
    have h2 : (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ^ (2:ℝ)⁻¹ ≤
        (4 * r ^ 2) ^ (2:ℝ)⁻¹ :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by norm_num)
    have h3 : (4 * r ^ 2) ^ (2:ℝ)⁻¹ = 2 * r := by
      rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
        show 4 * r ^ 2 = (2 * r) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith
  have := hle (min (1/10) (sInf S / 4)) (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
  have := min_le_right (1/10 : ℝ) (sInf S / 4)
  linarith
