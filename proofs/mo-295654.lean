import OMAStatements.S_mo_295654

open MeasureTheory Filter Set
open scoped Topology Laplacian ContDiff ENNReal

namespace HeatProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Spatial integration by parts against a compactly supported test function.
private noncomputable def dir (w : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x w

private theorem dir_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f) (w : E) :
    ContDiff ℝ 1 (dir w f) := by
  unfold dir
  exact (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hf.fderiv_right (by norm_num))

private theorem dir_cts {f : E → ℝ} (hf : ContDiff ℝ 1 f) (w : E) :
    Continuous (dir w f) := by
  unfold dir
  exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hf.continuous_fderiv (by norm_num))

private theorem dir_dir {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x w : E) :
    dir w (dir w f) x = fderiv ℝ (fderiv ℝ f) x w w := by
  have hd := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
    (show (1 : WithTop ℕ∞) ≠ 0 by norm_num) x
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ f) x w = _
  rw [((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private theorem lap_dir {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    Δ f = fun x ↦ ∑ i, dir (e i) (dir (e i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  ext x
  apply Finset.sum_congr rfl
  intro i hi
  rw [dir_dir hf, iteratedFDeriv_two_apply]
  rfl

private theorem ibp_dir {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (w : E) :
    (∫ x, u x * dir w v x) = -(∫ x, dir w u x * v x) := by
  have hc := hvc.fderiv_apply ℝ w
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((dir_cts hu w).mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  · exact (hu.continuous.mul (dir_cts hv w)).integrable_of_hasCompactSupport hc.mul_left
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  · exact fun x _ ↦ hu.differentiable (by norm_num) x
  · exact fun x _ ↦ hv.differentiable (by norm_num) x

private theorem ibp_lap {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) :
    (∫ x, (Δ u) x * v x) = ∫ x, u x * (Δ v) x := by
  classical
  let e := stdOrthonormalBasis ℝ E
  have hvd (w : E) : HasCompactSupport (dir w v) := hvc.fderiv_apply ℝ w
  have huv (w : E) : (∫ x, dir w (dir w u) x * v x) =
      ∫ x, u x * dir w (dir w v) x := by
    rw [ibp_dir (hu.of_le (by norm_num)) (dir_contDiff hv w) (hvd w) w]
    have h := ibp_dir (dir_contDiff hu w) (hv.of_le (by norm_num)) hvc w
    rw [h, neg_neg]
  simp_rw [lap_dir hu e, lap_dir hv e, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ huv (e i)
  · intro i _
    exact (hu.continuous.mul (dir_cts (dir_contDiff hv (e i)) (e i))).integrable_of_hasCompactSupport
      ((hvd (e i)).fderiv_apply ℝ (e i)).mul_left
  · intro i _
    exact ((dir_cts (dir_contDiff hu (e i)) (e i)).mul hv.continuous).integrable_of_hasCompactSupport
      hvc.mul_left

private theorem cts_slice {I : Set ℝ} {F : Type*} [TopologicalSpace F] {u : ℝ → E → F}
    (hu : ContinuousOn (fun p : ℝ × E ↦ u p.1 p.2) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) : Continuous (u t) := by
  rw [← continuousOn_univ]
  exact hu.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩

-- Differentiate the moment using a common compact spatial support.
private theorem moment_diff {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {u d : ℝ → E → ℝ}
    (huc : ∀ s ∈ I, Continuous (u s))
    (hdc : ContinuousOn (fun p : ℝ × E ↦ d p.1 p.2) (I ×ˢ univ))
    {K : Set E} (hK : IsCompact K)
    (hus : ∀ s ∈ I, ∀ x ∉ K, u s x = 0)
    (hds : ∀ s ∈ I, ∀ x ∉ K, d s x = 0)
    (hder : ∀ s ∈ I, ∀ x, HasDerivAt (u · x) (d s x) s) :
    HasDerivAt (fun s ↦ ∫ x, u s x) (∫ x, d t x) t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let J := Metric.closedBall t (ε / 2)
  have hJI : J ⊆ I := fun s hs ↦ hsub (Metric.closedBall_subset_ball (by linarith) hs)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (ε / 2)).prod hK).exists_bound_of_continuousOn
    (hdc.mono (prod_mono hJI (subset_univ _)))
  have huK : HasCompactSupport (u t) := by
    apply HasCompactSupport.intro hK
    exact hus t ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (u s) (volume : Measure E) :=
    (show ∀ᶠ s in 𝓝 t, s ∈ I from hI.mem_nhds ht).mono fun s hs ↦ (huc s hs).aestronglyMeasurable
  have hdK : Integrable (K.indicator (fun _ ↦ C)) (volume : Measure E) := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_ne_top
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t (by linarith : 0 < ε / 2)) hm
    ((huc t ht).integrable_of_hasCompactSupport huK) (cts_slice hdc ht).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ by
      by_cases hx : x ∈ K
      · simpa [hx] using hC (s, x) ⟨hs, hx⟩
      · simp [hx, hds s (hJI hs) x hx])
    hdK (Eventually.of_forall fun x s hs ↦ hder s (hJI hs) x)).2

private theorem lap_cts {v : E → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (Δ v) := by
  classical
  rw [lap_dir hv (stdOrthonormalBasis ℝ E)]
  exact continuous_finsetSum _ fun i _ ↦ dir_cts (dir_contDiff hv _) _

private theorem lap_cpt {v : E → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    HasCompactSupport (Δ v) := by
  refine HasCompactSupport.intro hvc fun x hx ↦ ?_
  have hh : ∀ᶠ y in 𝓝 x, y ∈ (tsupport v)ᶜ := isClosed_closure.isOpen_compl.mem_nhds hx
  have hz : v =ᶠ[𝓝 x] (fun _ ↦ 0) := hh.mono fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  simpa using (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds

private theorem dual_diff {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {u v d : ℝ → E → ℝ}
    (huc : ContinuousOn (fun p : ℝ × E ↦ u p.1 p.2) (I ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (I ×ˢ univ))
    (hudc : ContinuousOn (fun p : ℝ × E ↦ (Δ (u p.1)) p.2) (I ×ˢ univ))
    (hvdc : ContinuousOn (fun p : ℝ × E ↦ d p.1 p.2) (I ×ˢ univ))
    (hu : ∀ s ∈ I, ContDiff ℝ 2 (u s))
    (hv : ∀ s ∈ I, ContDiff ℝ 2 (v s))
    (hud : ∀ s ∈ I, ∀ x, HasDerivAt (u · x) ((Δ (u s)) x) s)
    (hvd : ∀ s ∈ I, ∀ x, HasDerivAt (v · x) (d s x) s)
    {K : Set E} (hK : IsCompact K)
    (hvs : ∀ s ∈ I, ∀ x ∉ K, v s x = 0) :
    HasDerivAt (fun s ↦ ∫ x, u s x * v s x) (∫ x, u t x * ((Δ (v t)) x + d t x)) t := by
  have hs (s : ℝ) (hs : s ∈ I) : HasCompactSupport (v s) :=
    HasCompactSupport.intro hK (hvs s hs)
  have hdz (s : ℝ) (hs : s ∈ I) (x : E) (hx : x ∉ K) : d s x = 0 := by
    have hz : (v · x) =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (show ∀ᶠ z in 𝓝 s, z ∈ I from hI.mem_nhds hs).mono fun z hz ↦ hvs z hz x hx
    exact (hvd s hs x).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hz)
  have hdiff := moment_diff hI ht
    (fun s hs ↦ (cts_slice huc hs).mul (cts_slice hvc hs))
    ((hudc.mul hvc).add (huc.mul hvdc)) hK
    (fun s hs x hx ↦ by simp [hvs s hs x hx])
    (fun s hs x hx ↦ by simp [hvs s hs x hx, hdz s hs x hx])
    (fun s hs x ↦ (hud s hs x).mul (hvd s hs x))
  refine hdiff.congr_deriv ?_
  have hvds : HasCompactSupport (d t) := HasCompactSupport.intro hK (hdz t ht)
  have i₁ := ((cts_slice (u := fun s ↦ Δ (u s)) hudc ht).mul (hv t ht).continuous).integrable_of_hasCompactSupport
    (μ := (volume : Measure E)) (hs t ht).mul_left
  have i₂ := ((hu t ht).continuous.mul (cts_slice hvdc ht)).integrable_of_hasCompactSupport
    (μ := (volume : Measure E)) hvds.mul_left
  have i₃ := ((hu t ht).continuous.mul (lap_cts (hv t ht))).integrable_of_hasCompactSupport
    (μ := (volume : Measure E)) (lap_cpt (hv t ht) (hs t ht)).mul_left
  simp_rw [mul_add]
  have ha := integral_add i₁ i₂
  have hb := integral_add i₃ i₂
  simp only [Pi.mul_apply] at ha hb
  rw [ha, hb, ibp_lap (hu t ht) (hv t ht) (hs t ht)]

-- Radial differentiation for a function of the squared distance.
private noncomputable def q (c x : E) : ℝ := ‖x - c‖ ^ 2

private theorem q_cd (c : E) : ContDiff ℝ 2 (q c) := by
  unfold q
  exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

private theorem q_fd (c x : E) :
    HasFDerivAt (q c) (2 • innerSL ℝ (x - c)) x := by
  have hd := ((contDiff_norm_sq ℝ (n := 1) (E := E)).differentiable (by norm_num)
    (x - c)).hasFDerivAt
  rw [fderiv_norm_sq] at hd
  have j := hd.comp x ((hasFDerivAt_id x).sub_const c)
  have he : (fun z : E ↦ ‖z‖^2) ∘ (fun z ↦ id z - c) = q c := rfl
  rw [he, ContinuousLinearMap.comp_id] at j
  exact j

private theorem radial_dir {f f' : ℝ → ℝ} (h : ∀ s, HasDerivAt f (f' s) s)
    (c x w : E) :
    dir w (fun z ↦ f (q c z)) x = 2 * f' (q c x) * inner ℝ (x - c) w := by
  change fderiv ℝ (f ∘ q c) x w = _
  rw [((h _).comp_hasFDerivAt x (q_fd c x)).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private theorem radial_dir2 {f f' f'' : ℝ → ℝ}
    (h : ∀ s, HasDerivAt f (f' s) s) (h' : ∀ s, HasDerivAt f' (f'' s) s) (c x w : E) :
    dir w (dir w (fun z ↦ f (q c z))) x =
      4 * f'' (q c x) * (inner ℝ (x - c) w)^2 + 2 * f' (q c x) * ‖w‖^2 := by
  rw [show dir w (fun z ↦ f (q c z)) = fun z ↦ 2 * f' (q c z) * inner ℝ (z - c) w from
    funext fun z ↦ radial_dir h c z w]
  have hL : HasFDerivAt (fun z ↦ inner ℝ (z-c) w) (innerSL ℝ w) x := by
    have hlin := (innerSL ℝ w).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    have he : (⇑(innerSL ℝ w)) ∘ (fun z ↦ id z - c) = fun z ↦ inner ℝ (z-c) w := by
      ext z; exact real_inner_comm _ _
    rw [he, ContinuousLinearMap.comp_id] at hlin
    exact hlin
  have hd := (((h' _).comp_hasFDerivAt x (q_fd c x)).const_mul 2).mul hL
  change fderiv ℝ ((fun z ↦ 2 * (f' ∘ q c) z) * (fun z ↦ inner ℝ (z - c) w)) x w = _
  rw [hd.fderiv]
  simp only [Function.comp_apply]
  simp only [add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

private theorem radial_lap {f f' f'' : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h : ∀ s, HasDerivAt f (f' s) s) (h' : ∀ s, HasDerivAt f' (f'' s) s) (c x : E) :
    (Δ (fun z ↦ f (q c z))) x =
      4 * f'' (q c x) * q c x + 2 * (Module.finrank ℝ E : ℝ) * f' (q c x) := by
  classical
  let e := stdOrthonormalBasis ℝ E
  have hh : ContDiff ℝ 2 (fun z ↦ f (q c z)) := hf.comp (q_cd c)
  rw [lap_dir hh e]
  simp only [radial_dir2 h h', OrthonormalBasis.norm_eq_one, one_pow, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum := e.sum_sq_norm_inner_left (x - c)
  simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq] at hsum
  rw [hsum]
  unfold q
  ring

private noncomputable def posPow (m : ℕ) (s : ℝ) : ℝ := (max s 0) ^ m

private theorem posPow_der {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    HasDerivAt (posPow m) ((m : ℝ) * (max s 0) ^ (m-1)) s := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  rcases lt_trichotomy s 0 with h | rfl | h
  · have he : posPow m =ᶠ[𝓝 s] fun _ ↦ 0 :=
      (show ∀ᶠ x in 𝓝 s, x ∈ Iio (0 : ℝ) from Iio_mem_nhds h).mono fun x hx ↦
        by simp [posPow, max_eq_right (mem_Iio.mp hx).le, hm0]
    simpa [max_eq_right h.le, hm1] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  · have hp : HasDerivWithinAt (posPow m) 0 (Ici (0 : ℝ)) 0 := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ m) 0 0 := by
        simpa [hm1] using hasDerivAt_pow m (0 : ℝ)
      exact hd.hasDerivWithinAt.congr (fun x hx ↦ by simp [posPow, max_eq_left (mem_Ici.mp hx)]) (by simp [posPow])
    have hn : HasDerivWithinAt (posPow m) 0 (Iic (0 : ℝ)) 0 := by
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx ↦ by simp [posPow, max_eq_right (mem_Iic.mp hx), hm0]) (by simp [posPow, hm0])
    simpa [hm1, ← hasDerivWithinAt_univ] using hp.union hn
  · have he : posPow m =ᶠ[𝓝 s] fun x ↦ x ^ m :=
      (show ∀ᶠ x in 𝓝 s, x ∈ Ioi (0 : ℝ) from Ioi_mem_nhds h).mono fun x hx ↦
        by simp [posPow, max_eq_left (mem_Ioi.mp hx).le]
    simpa [max_eq_left h.le] using (hasDerivAt_pow m s).congr_of_eventuallyEq he

private theorem posPow_cd : ContDiff ℝ 2 (posPow 3) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (posPow_der (m := 3) (by decide) s).differentiableAt, by norm_num, ?_⟩
  have hD : deriv (posPow 3) = fun s ↦ 3 * posPow 2 s :=
    funext fun s ↦ (posPow_der (by decide) s).deriv
  rw [hD]
  apply ContDiff.mul contDiff_const
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiff_succ_iff_deriv, contDiff_zero]
  refine ⟨fun s ↦ (posPow_der (m := 2) (by decide) s).differentiableAt, by norm_num, ?_⟩
  have hD : deriv (posPow 2) = fun s ↦ 2 * max s 0 := by
    funext s
    simpa using (posPow_der (m := 2) (by decide) s).deriv
  rw [hD]
  fun_prop

-- The cube of the positive part is twice continuously differentiable.
private noncomputable def cut (a : ℝ) (x : E) : ℝ := posPow 3 (1 - a ^ 2 * q 0 x)

private theorem cut_cd (a : ℝ) : ContDiff ℝ 2 (cut a : E → ℝ) := by
  unfold cut
  exact posPow_cd.comp (contDiff_const.sub (ContDiff.mul contDiff_const (q_cd (0 : E))))

private theorem cut_nonneg (a : ℝ) (x : E) : 0 ≤ cut a x := by
  unfold cut posPow; positivity

private theorem cut_le_one (a : ℝ) (x : E) : cut a x ≤ 1 := by
  unfold cut posPow
  apply pow_le_one₀ (le_max_right _ _)
  exact max_le (sub_le_self _ (by unfold q; positivity)) zero_le_one

private theorem cut_zero {a : ℝ} (ha : 0 < a) (x : E) (hx : x ∉ Metric.closedBall 0 a⁻¹) :
    cut a x = 0 := by
  have hn : a⁻¹ < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
  have h : 1 < a * ‖x‖ := by
    rwa [inv_eq_one_div, div_lt_iff₀ ha, mul_comm] at hn
  unfold cut posPow q
  simp only [sub_zero]
  rw [← mul_pow, max_eq_right (by nlinarith)]
  norm_num

private theorem cut_cpt {a : ℝ} (ha : 0 < a) : HasCompactSupport (cut a : E → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 a⁻¹) (fun x hx ↦ cut_zero ha x hx)

private theorem cut_1 {x : E} : Tendsto (fun a : ℝ ↦ cut a x) (𝓝 0) (𝓝 1) := by
  have h : Continuous (fun a : ℝ ↦ cut a x) := by unfold cut posPow; fun_prop
  simpa [ContinuousAt, cut, posPow] using h.continuousAt (x := 0)

private theorem cut_scalar {a : ℝ} :
    ContDiff ℝ 2 (fun s : ℝ ↦ posPow 3 (1 - a^2 * s)) ∧
    (∀ s : ℝ, HasDerivAt (fun z ↦ posPow 3 (1 - a^2 * z))
      (-3 * a^2 * (max (1 - a^2 * s) 0)^2) s) ∧
    (∀ s : ℝ, HasDerivAt (fun z ↦ -3 * a^2 * (max (1 - a^2 * z) 0)^2)
      (6 * a^4 * max (1 - a^2 * s) 0) s) := by
  have h (s : ℝ) : HasDerivAt (fun z : ℝ ↦ 1 - a^2 * z) (-(a^2)) s := by
    have hd := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (a^2))
    change HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - fun z ↦ a^2*z) (-(a^2)) s
    simpa only [id_eq, mul_one, zero_sub] using hd
  refine ⟨posPow_cd.comp (by fun_prop), ?_, ?_⟩
  · intro s
    convert (posPow_der (m := 3) (by decide) _).comp s (h s) using 1
    all_goals try rfl
    ring
  · intro s
    convert ((posPow_der (m := 2) (by decide) _).comp s (h s)).const_mul (-3*a^2) using 1
    all_goals first | rfl | norm_num; ring

private theorem cut_lap (a : ℝ) (x : E) :
    let z := max (1 - a^2 * q 0 x) 0
    (Δ (cut a : E → ℝ)) x = 24 * a^4 * q 0 x * z - 6 * (Module.finrank ℝ E : ℝ) * a^2 * z^2 := by
  obtain ⟨hc, h, h'⟩ := cut_scalar (a := a)
  unfold cut
  rw [radial_lap hc h h']
  ring

private theorem cut_dir (a : ℝ) (x w : E) :
    dir w (cut a) x = -6 * a^2 * (max (1 - a^2 * q 0 x) 0)^2 * inner ℝ x w := by
  obtain ⟨_, h, _⟩ := cut_scalar (a := a)
  unfold cut
  rw [radial_dir h]
  simp only [sub_zero]
  ring

private noncomputable def decay (a : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
    (6 * (Module.finrank ℝ E : ℝ) + 24)^2 * a^2

private theorem cut_lower (a : ℝ) (x : E) :
    -decay a E * cut a x ≤ (Δ (cut a : E → ℝ)) x := by
  rw [cut_lap]
  unfold cut posPow decay
  let b : ℝ := 6 * (Module.finrank ℝ E : ℝ) + 24
  by_cases h : 1 - a^2 * q 0 x ≤ 0
  · simp [max_eq_right h]
  simp only [max_eq_left (le_of_lt (lt_of_not_ge h))]
  have hz : 0 ≤ 1 - a^2 * q 0 x := le_of_lt (lt_of_not_ge h)
  have hk : 0 ≤ (b * (1 - a^2 * q 0 x))^2 - b * (1 - a^2 * q 0 x) + 24 := by
    nlinarith [sq_nonneg (b * (1 - a^2 * q 0 x) - 1)]
  have hp := mul_nonneg (mul_nonneg (sq_nonneg a) hz) hk
  unfold b at hp
  linear_combination hp

private theorem cut_lap_bound (a : ℝ) (x : E) :
    |(Δ (cut a : E → ℝ)) x| ≤ (6 * (Module.finrank ℝ E : ℝ) + 24) * a^2 := by
  rw [cut_lap]
  by_cases h : 1 - a^2 * q 0 x ≤ 0
  · simp [max_eq_right h]; positivity
  rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
  have hq : 0 ≤ a^2 * q 0 x := by unfold q; positivity
  have hq1 : a^2 * q 0 x ≤ 1 := by linarith
  have hz : 0 ≤ 1 - a^2 * q 0 x := by linarith
  have hz1 : 1 - a^2 * q 0 x ≤ 1 := by linarith
  have hp : a^2 * q 0 x * (1 - a^2 * q 0 x) ≤ 1 := mul_le_one₀ hq1 hz hz1
  have hz2 := pow_le_one₀ hz hz1 (n := 2)
  have hpos : 0 ≤ (Module.finrank ℝ E : ℝ) := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (24 : ℝ)) (sq_nonneg a))
      (mul_nonneg hq hz), mul_nonneg (mul_nonneg hpos (sq_nonneg a)) (sub_nonneg.mpr hz2)]
  · nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hp),
      mul_nonneg (mul_nonneg hpos (sq_nonneg a)) (sq_nonneg (1 - a^2 * q 0 x))]

private theorem cut_dir_bound {a : ℝ} (ha : 0 < a) (x w : E) :
    |dir w (cut a) x| ≤ 6 * a * ‖w‖ := by
  rw [cut_dir]
  by_cases h : 1 - a^2 * q 0 x ≤ 0
  · simp [max_eq_right h]; positivity
  have hz : 0 ≤ 1 - a^2 * q 0 x := by linarith
  have hq : 0 ≤ a^2 * q 0 x := by unfold q; positivity
  have hz1 : 1 - a^2 * q 0 x ≤ 1 := by linarith
  have ho : a * ‖x‖ ≤ 1 := by
    unfold q at h
    rw [sub_zero, ← mul_pow] at h
    nlinarith [mul_nonneg ha.le (norm_nonneg x)]
  rw [max_eq_left hz]
  simp only [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num),
    abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg (1 - a^2 * q 0 x))]
  calc
    6 * a^2 * (1 - a^2 * q 0 x)^2 * |inner ℝ x w| ≤
        6 * a^2 * 1 * (‖x‖ * ‖w‖) := by
      gcongr
      · exact pow_le_one₀ hz hz1
      · exact abs_real_inner_le_norm x w
    _ = 6 * a * (a * ‖x‖) * ‖w‖ := by ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ho (show 0 ≤ 6 * a by positivity)) (norm_nonneg w)

private structure HeatData (u : ℝ → E → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × E ↦ u p.1 p.2) (Ioi 0 ×ˢ univ)
  continuous_dt : ContinuousOn (fun p : ℝ × E ↦ (Δ (u p.1)) p.2) (Ioi 0 ×ˢ univ)
  space : ∀ t > 0, ContDiff ℝ 2 (u t)
  heat : ∀ t > 0, ∀ x, HasDerivAt (u · x) ((Δ (u t)) x) t
  nonneg : ∀ t > 0, ∀ x, 0 ≤ u t x
  finite : ∀ t > 0, Integrable (u t)

private theorem cut_limit {f : E → ℝ} (hf : Continuous f) (hi : Integrable f)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝 0) :
    Tendsto (fun a : ℝ ↦ ∫ x, f x * cut a x) l (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
  · exact Eventually.of_forall fun a ↦ (hf.mul (cut_cd a).continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (cut_nonneg a x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (cut_le_one a x)
  · exact hi.norm
  · exact ae_of_all _ fun x ↦ by
      simpa using (cut_1.mono_left hl).const_mul (f x)

private theorem cut_mass_der {u : ℝ → E → ℝ} (hu : HeatData u) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, u s x * cut a x)
      (∫ x, u t x * (Δ (cut a : E → ℝ)) x) t := by
  have hv : ContinuousOn (fun p : ℝ × E ↦ cut a p.2) (Ioi 0 ×ˢ univ) :=
    ((cut_cd a).continuous.comp continuous_snd).continuousOn
  simpa using dual_diff isOpen_Ioi ht hu.continuous hv hu.continuous_dt continuousOn_const
    hu.space (fun _ _ ↦ cut_cd a) hu.heat (fun s _ x ↦ hasDerivAt_const s (cut a x))
    (isCompact_closedBall 0 a⁻¹) (fun _ _ x hx ↦ cut_zero ha x hx)

-- A lower bound for the cutoff Laplacian gives a mass bound from a later slice.
private theorem mass_mono {u : ℝ → E → ℝ} (hu : HeatData u) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : (∫ x, u s x) ≤ ∫ x, u t x := by
  have ht := hs.trans_le hst
  let m : ℝ → ℝ → ℝ := fun a r ↦ ∫ x, u r x * cut a x
  let w : ℝ → ℝ → ℝ := fun a r ↦ Real.exp (decay a E * r) * m a r
  have hw (a : ℝ) (ha : 0 < a) : MonotoneOn (w a) (Ioi 0) := by
    have hD (r : ℝ) (hr : 0 < r) :
        HasDerivAt (w a)
        (Real.exp (decay a E * r) * (decay a E * m a r +
          ∫ x, u r x * (Δ (cut a : E → ℝ)) x)) r := by
      have h := ((hasDerivAt_id r).const_mul (decay a E)).exp.mul (cut_mass_der hu ha hr)
      change HasDerivAt
        ((fun r ↦ Real.exp (decay a E * id r)) * fun r ↦ ∫ x, u r x * cut a x) _ r
      apply h.congr_deriv
      simp only [m, id_eq, mul_one]
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' : 0 < r := interior_subset hr
    rw [(hD r hr').deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hI₁ : Integrable (fun x ↦ -decay a E * (u r x * cut a x)) :=
      (((hu.space r hr').continuous.mul (cut_cd a).continuous).integrable_of_hasCompactSupport
        (cut_cpt (E := E) ha).mul_left).const_mul _
    have hI₂ : Integrable (fun x ↦ u r x * (Δ (cut a : E → ℝ)) x) :=
      ((hu.space r hr').continuous.mul (lap_cts (cut_cd a))).integrable_of_hasCompactSupport
        (lap_cpt (cut_cd a) (cut_cpt ha)).mul_left
    have hle := integral_mono hI₁ hI₂ fun x ↦ by
      dsimp
      calc
        -decay a E * (u r x * cut a x) = u r x * (-decay a E * cut a x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cut_lower a x) (hu.nonneg r hr' x)
    rw [integral_const_mul, neg_mul] at hle
    dsimp [m]
    linarith
  have hlim (r : ℝ) (hr : 0 < r) :
      Tendsto (fun a ↦ w a r) (𝓝[>] 0) (𝓝 (∫ x, u r x)) := by
    have h₁ : Continuous (fun a ↦ Real.exp (decay a E * r)) := by unfold decay; fun_prop
    have h₂ : Tendsto (fun a ↦ Real.exp (decay a E * r)) (𝓝[>] 0) (𝓝 1) := by
      simpa [ContinuousAt, decay] using (h₁.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    simpa [w, m] using h₂.mul (cut_limit (hu.space r hr).continuous (hu.finite r hr) nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto (hlim s hs) (hlim t ht) ?_
  exact (show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi 0 from self_mem_nhdsWithin).mono fun a ha ↦ hw a ha hs ht hst

-- The Gaussian and its derivatives at positive times.
private noncomputable def dimHalf (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
    (Module.finrank ℝ E : ℝ) / 2

private noncomputable def pref (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) : ℝ := (4 * Real.pi * t) ^ (-dimHalf E)

private noncomputable def gauss (t : ℝ) (c x : E) : ℝ :=
    pref E t * Real.exp (-(4*t)⁻¹ * q c x)

private noncomputable def gaussD (t : ℝ) (c x : E) : ℝ :=
    gauss t c x * (q c x / (4*t^2) - dimHalf E / t)

private theorem dimHalf_nonneg : 0 ≤ dimHalf E := by unfold dimHalf; positivity

private theorem pref_pos {t : ℝ} (ht : 0 < t) : 0 < pref E t := by unfold pref; positivity

private theorem pref_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : pref E t ≤ pref E s := by
  unfold pref
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr dimHalf_nonneg)

private theorem gauss_cd (t : ℝ) (c : E) : ContDiff ℝ 2 (gauss t c) := by
  unfold gauss
  exact contDiff_const.mul ((contDiff_const.mul (q_cd c)).exp)

private theorem gauss_gaussD_cont (c : E) :
    ContinuousOn (fun p : ℝ × E ↦ gauss p.1 c p.2) (Ioi 0 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × E ↦ gaussD p.1 c p.2) (Ioi 0 ×ˢ univ) := by
  let I : Set (ℝ × E) := Ioi 0 ×ˢ univ
  have ht (p : ℝ × E) (hp : p ∈ I) : 0 < p.1 := hp.1
  have h₁ : ContinuousOn (fun p : ℝ × E ↦ pref E p.1) I :=
    (show ContinuousOn (fun p : ℝ × E ↦ 4 * Real.pi * p.1) I by fun_prop).rpow_const
      fun p hp ↦ Or.inl (by have := ht p hp; positivity)
  have hq : ContinuousOn (fun p : ℝ × E ↦ q c p.2) I :=
    ((q_cd c).continuous.comp continuous_snd).continuousOn
  have h₂ : ContinuousOn (fun p : ℝ × E ↦ -(4*p.1)⁻¹) I :=
    ((show ContinuousOn (fun p : ℝ × E ↦ 4 * p.1) I by fun_prop).inv₀
      fun p hp ↦ by have := ht p hp; positivity).neg
  have hG : ContinuousOn (fun p : ℝ × E ↦ gauss p.1 c p.2) I :=
    h₁.mul (Real.continuous_exp.comp_continuousOn (h₂.mul hq))
  have hqD : ContinuousOn (fun p : ℝ × E ↦ q c p.2 / (4*p.1^2)) I :=
    hq.div (by fun_prop) fun p hp ↦ by have := ht p hp; positivity
  have hdD : ContinuousOn (fun p : ℝ × E ↦ dimHalf E / p.1) I :=
    continuousOn_const.div continuous_fst.continuousOn fun p hp ↦ (ht p hp).ne'
  exact ⟨hG, hG.mul (hqD.sub hdD)⟩

private theorem gauss_der (c x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ gauss r c x) (gaussD t c x) t := by
  have h₁ : HasDerivAt (fun r : ℝ ↦ 4 * Real.pi * r) (4 * Real.pi) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have hpp := h₁.rpow_const (p := -dimHalf E) (Or.inl (by positivity))
  have hP : HasDerivAt (pref E) (pref E t * (-dimHalf E / t)) t := by
    apply hpp.congr_deriv
    unfold pref
    rw [Real.rpow_sub_one (show 4 * Real.pi * t ≠ 0 by positivity)]
    field_simp [ht.ne', Real.pi_ne_zero]
  have h₂ : HasDerivAt (fun r : ℝ ↦ 4 * r) 4 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
  have hB : HasDerivAt (fun r : ℝ ↦ -(4*r)⁻¹ * q c x) (q c x / (4*t^2)) t := by
    apply ((h₂.inv (by positivity)).neg.mul_const (q c x)).congr_deriv
    field_simp [ht.ne']
  apply (hP.mul hB.exp).congr_deriv
  unfold gaussD gauss
  ring

private theorem gauss_scalar (t : ℝ) :
    let B := -(4*t)⁻¹
    let f := fun r : ℝ ↦ pref E t * Real.exp (B * r)
    ContDiff ℝ 2 f ∧
    (∀ r, HasDerivAt f (B * f r) r) ∧
    (∀ r, HasDerivAt (fun z ↦ B * f z) (B^2 * f r) r) := by
  dsimp only
  let B := -(4*t)⁻¹
  have h₁ (r : ℝ) : HasDerivAt (fun z ↦ Real.exp (B*z)) (Real.exp (B*r)*B) r := by
    have h : HasDerivAt (fun z : ℝ ↦ B * z) B r := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul B
    exact h.exp
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro r
    apply ((h₁ r).const_mul (pref E t)).congr_deriv
    ring
  · intro r
    apply (((h₁ r).const_mul (pref E t)).const_mul B).congr_deriv
    ring

private theorem gauss_lap (c x : E) {t : ℝ} (ht : 0 < t) :
    (Δ (gauss t c)) x = gaussD t c x := by
  obtain ⟨hf, h, h'⟩ := gauss_scalar (E := E) t
  unfold gauss at *
  rw [radial_lap hf h h']
  simp only [gaussD, gauss, dimHalf]
  field_simp [ht.ne']
  ring

private theorem gauss_dir (t : ℝ) (c x w : E) :
    dir w (gauss t c) x = -(2*t)⁻¹ * gauss t c x * inner ℝ (x-c) w := by
  obtain ⟨_, h, _⟩ := gauss_scalar (E := E) t
  unfold gauss
  rw [radial_dir h]
  rw [mul_inv, mul_inv]
  norm_num1
  ring

private theorem gauss_nonneg (c x : E) {t : ℝ} (ht : 0 < t) : 0 ≤ gauss t c x :=
  mul_nonneg (pref_pos ht).le (Real.exp_pos _).le

private theorem gauss_bound (c x : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    gauss t c x ≤ pref E s := by
  have ht := hs.trans_le hst
  have h : Real.exp (-(4*t)⁻¹ * q c x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.mpr (by positivity)
    · unfold q; positivity
  exact (mul_le_of_le_one_right (pref_pos ht).le h).trans (pref_mono hs hst)

private theorem gauss_q_bound (c x : E) {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t) (htL : t ≤ L) :
    q c x * gauss t c x ≤ 4 * L * pref E s := by
  have ht := hs.trans_le hst
  let b := q c x / (4*t)
  have he : b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  have hb : b * Real.exp (-b) ≤ 1 := by
    calc
      _ ≤ Real.exp b * Real.exp (-b) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hg : q c x * Real.exp (-(4*t)⁻¹ * q c x) ≤ 4*t := by
    have eq₁ : -(4*t)⁻¹ * q c x = -b := by dsimp [b]; ring
    have eq₂ : 4*t*b = q c x := by dsimp [b]; field_simp [ht.ne']
    rw [eq₁]
    calc
      _ = 4*t*(b * Real.exp (-b)) := by rw [← mul_assoc, eq₂]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hb
  unfold gauss
  calc
    _ = (q c x * Real.exp (-(4*t)⁻¹ * q c x)) * pref E t := by ring
    _ ≤ (4*t) * pref E t := mul_le_mul_of_nonneg_right hg (pref_pos ht).le
    _ ≤ _ := mul_le_mul (by linarith) (pref_mono hs hst) (pref_pos ht).le (by linarith)

private theorem gauss_dir_bound (c x w : E) {s t L : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (htL : t ≤ L) :
    |dir w (gauss t c) x| ≤ ((1+4*L)*pref E s / (2*s)) * ‖w‖ := by
  have ht := hs.trans_le hst
  have hng := gauss_nonneg c x ht
  have hr : ‖x-c‖ ≤ 1 + q c x := by unfold q; nlinarith [sq_nonneg (‖x-c‖ - 1)]
  have A : ‖x-c‖ * gauss t c x ≤ (1 + 4*L) * pref E s := by
    have hh := mul_le_mul_of_nonneg_right hr hng
    nlinarith [gauss_bound c x hs hst, gauss_q_bound c x hs hst htL]
  have htinv : (2*t)⁻¹ ≤ (2*s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  rw [gauss_dir, abs_mul, abs_mul, abs_neg, abs_of_nonneg hng,
    abs_of_nonneg (show 0 ≤ (2*t)⁻¹ by positivity)]
  calc
    _ ≤ (2*t)⁻¹ * gauss t c x * (‖x-c‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = (2*t)⁻¹ * (‖x-c‖ * gauss t c x) * ‖w‖ := by ring
    _ ≤ (2*s)⁻¹ * ((1+4*L)*pref E s) * ‖w‖ := by
      gcongr
    _ = _ := by ring

private theorem gaussD_bound (c x : E) {s t L : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (htL : t ≤ L) :
    |gaussD t c x| ≤ (4*L*pref E s)/(4*s^2) + pref E s * dimHalf E / s := by
  have ht := hs.trans_le hst
  have hq : 0 ≤ q c x := by unfold q; positivity
  have hng := gauss_nonneg c x ht
  have hd : 0 ≤ dimHalf E := dimHalf_nonneg
  unfold gaussD
  rw [abs_mul, abs_of_nonneg hng]
  calc
    _ ≤ gauss t c x * (q c x / (4*t^2) + dimHalf E / t) := by
      refine mul_le_mul_of_nonneg_left ?_ hng
      rw [abs_le]
      have h₁ : 0 ≤ q c x / (4*t^2) := div_nonneg hq (by positivity)
      have h₂ : 0 ≤ dimHalf E / t := div_nonneg hd ht.le
      constructor <;> linarith
    _ = (q c x * gauss t c x) / (4*t^2) + gauss t c x * dimHalf E / t := by ring
    _ ≤ _ := by
      apply add_le_add
      · exact div_le_div₀ (by have := ht.trans_le htL; have := pref_pos (E := E) hs; positivity)
          (gauss_q_bound c x hs hst htL) (by positivity) (by gcongr)
      · apply div_le_div₀ (mul_nonneg (pref_pos hs).le hd)
          (mul_le_mul_of_nonneg_right (gauss_bound c x hs hst) hd) hs hst

private theorem dir_mul {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x w : E) : dir w (fun z ↦ f z * g z) x = f x * dir w g x + g x * dir w f x := by
  unfold dir
  rw [fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
  rfl

private theorem dir_add {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x w : E) : dir w (fun z ↦ f z + g z) x = dir w f x + dir w g x := by
  unfold dir
  rw [fderiv_fun_add (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
  rfl

private theorem dir2_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x w : E) :
    dir w (dir w (fun z ↦ f z * g z)) x =
      f x * dir w (dir w g) x + g x * dir w (dir w f) x + 2 * (dir w f x * dir w g x) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [show dir w (fun z ↦ f z * g z) = fun z ↦ f z * dir w g z + g z * dir w f z from
    funext fun z ↦ dir_mul hf₁ hg₁ z w]
  rw [dir_add (hf₁.mul (dir_contDiff hg w)) (hg₁.mul (dir_contDiff hf w)),
    dir_mul hf₁ (dir_contDiff hg w), dir_mul hg₁ (dir_contDiff hf w)]
  ring

private theorem lap_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) :
    (Δ (fun z ↦ f z * g z)) x = f x * (Δ g) x + g x * (Δ f) x +
      2 * ∑ i, dir ((stdOrthonormalBasis ℝ E) i) f x * dir ((stdOrthonormalBasis ℝ E) i) g x := by
  classical
  let e := stdOrthonormalBasis ℝ E
  rw [lap_dir (hf.mul hg) e, lap_dir hf e, lap_dir hg e]
  simp only [dir2_mul hf hg, Finset.sum_add_distrib, Finset.mul_sum, e]

private noncomputable def err (a s L : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
    pref E s * ((6 * (Module.finrank ℝ E : ℝ) + 24) * a^2) +
      2 * (Module.finrank ℝ E : ℝ) * (((1+4*L)*pref E s/(2*s)) * (6*a))

private theorem residual_bound {a s t L : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hst : s ≤ t) (htL : t ≤ L) (c x : E) :
    |(Δ (fun z ↦ gauss t c z * cut a z)) x - gaussD t c x * cut a x| ≤ err a s L E := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let B := (1+4*L)*pref E s/(2*s)
  have hB : 0 ≤ B := by
    have := hs.trans_le (hst.trans htL)
    have := pref_pos (E := E) hs
    dsimp [B]; positivity
  have hcross : |∑ i, dir (e i) (gauss t c) x * dir (e i) (cut a) x| ≤
      (Module.finrank ℝ E : ℝ) * (B * (6*a)) := by
    calc
      _ ≤ ∑ i, |dir (e i) (gauss t c) x * dir (e i) (cut a) x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), B * (6*a) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h₁ := gauss_dir_bound c x (e i) hs hst htL
        have h₂ := cut_dir_bound ha x (e i)
        simp only [e, OrthonormalBasis.norm_eq_one, mul_one] at h₁ h₂
        exact mul_le_mul h₁ h₂ (abs_nonneg _) hB
      _ = _ := by simp
  rw [lap_mul (gauss_cd t c) (cut_cd a), gauss_lap c x (hs.trans_le hst)]
  change |gauss t c x * (Δ (cut a : E → ℝ)) x + cut a x * gaussD t c x +
    2 * (∑ i, dir (e i) (gauss t c) x * dir (e i) (cut a) x) - gaussD t c x * cut a x| ≤ _
  rw [show ∀ A B C D : ℝ, A+B*C+D-C*B=A+D from fun A B C D ↦ by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (gauss_nonneg c x (hs.trans_le hst)), abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  unfold err
  have h := mul_le_mul (gauss_bound c x hs hst) (cut_lap_bound a x) (abs_nonneg _) (pref_pos hs).le
  dsimp [B] at hcross
  linarith

private theorem integrable_mul_bound {u f : E → ℝ} (hu : Integrable u) (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable (fun x ↦ u x * f x) := by
  refine (hu.norm.const_mul C).mono' (hu.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

private theorem integral_abs_bound {u f : E → ℝ} (hu : Integrable u) (hu₀ : ∀ x, 0 ≤ u x)
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, u x * f x| ≤ C * ∫ x, u x := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (integrable_mul_bound hu hf hb).norm (hu.const_mul C) fun x ↦ ?_
  change ‖u x * f x‖ ≤ C * u x
  rw [norm_mul, Real.norm_of_nonneg (hu₀ x), Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb x) (hu₀ x)

private theorem backwards_der {u : ℝ → E → ℝ} (hu : HeatData u)
    {a L r : ℝ} (ha : 0 < a) (hr : 0 < r) (hrL : r < L) (c : E) :
    HasDerivAt (fun t ↦ ∫ x, u t x * (gauss (L-t) c x * cut a x))
      (∫ x, u r x * ((Δ (fun z ↦ gauss (L-r) c z * cut a z)) x -
        gaussD (L-r) c x * cut a x)) r := by
  let I := Ioo (0 : ℝ) L
  let j : ℝ × E → ℝ × E := fun p ↦ (L-p.1, p.2)
  have hdom : I ×ˢ (univ : Set E) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (fun _ hs ↦ hs.1) subset_rfl
  have hj : MapsTo j (I ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp ↦ ⟨sub_pos.mpr hp.1.2, mem_univ _⟩
  have hjc : Continuous j := by dsimp [j]; fun_prop
  have hv : ContinuousOn (fun p : ℝ × E ↦ gauss (L-p.1) c p.2 * cut a p.2) (I ×ˢ univ) :=
    ((gauss_gaussD_cont c).1.comp hjc.continuousOn hj).mul
      ((cut_cd a).continuous.comp continuous_snd).continuousOn
  have hd : ContinuousOn (fun p : ℝ × E ↦ -gaussD (L-p.1) c p.2 * cut a p.2) (I ×ˢ univ) :=
    (((gauss_gaussD_cont c).2.comp hjc.continuousOn hj).neg).mul
      ((cut_cd a).continuous.comp continuous_snd).continuousOn
  have hD (t : ℝ) (ht : t ∈ I) (x : E) :
      HasDerivAt (fun z ↦ gauss (L-z) c x * cut a x) (-gaussD (L-t) c x * cut a x) t := by
    have htL : 0 < L-t := sub_pos.mpr ht.2
    have hd₀ : HasDerivAt (fun z : ℝ ↦ L-z) (-1) t := by
      change HasDerivAt ((fun _ : ℝ ↦ L) - id) (-1) t
      simpa only [zero_sub] using (hasDerivAt_const t L).sub (hasDerivAt_id t)
    have ht' := ((gauss_der c x htL).comp t hd₀).mul_const (cut a x)
    change HasDerivAt (fun z ↦ ((fun r ↦ gauss r c x) ∘ (L - ·)) z * cut a x)
      (-gaussD (L-t) c x * cut a x) t
    simpa only [mul_neg, mul_one] using ht'
  have h := dual_diff (u := u) (I := I) isOpen_Ioo ⟨hr, hrL⟩
    (hu.continuous.mono hdom) hv (hu.continuous_dt.mono hdom) hd
    (fun t ht ↦ hu.space t ht.1) (fun t _ ↦ (gauss_cd (L-t) c).mul (cut_cd a))
    (fun t ht ↦ hu.heat t ht.1) hD
    (isCompact_closedBall 0 a⁻¹) (fun t _ x hx ↦ by rw [cut_zero ha x hx, mul_zero])
  simpa only [sub_eq_add_neg, neg_mul] using h

private theorem forwards_difference (c x : E) {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htL : t ≤ L) :
    |gauss L c x - gauss t c x| ≤
      (((4*L*pref E s)/(4*s^2) + pref E s * dimHalf E / s)) * (L-t) := by
  rw [← Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr ↦ (gauss_der c x (hs.trans_le (hst.trans hr.1))).hasDerivWithinAt)
    (fun r hr ↦ by
      simpa only [Real.norm_eq_abs] using gaussD_bound c x hs (hst.trans hr.1) hr.2.le) L ⟨htL, le_rfl⟩

-- Pair the solution with a backward Gaussian times the cutoff.
-- First take the initial trace, then let the cutoff tend to one.
private theorem backwards_identity {u : ℝ → E → ℝ} (hu : HeatData u) {y : E}
    (htrace : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 (φ y)))
    {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (c : E) :
    (∫ x, u T x * gauss s c x) = gauss (T+s) c y := by
  let L := T+s
  let M := ∫ x, u T x
  let F : ℝ → ℝ → ℝ := fun a r ↦ ∫ x, u r x * (gauss (L-r) c x * cut a x)
  have hzero : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hTL : T < L := by dsimp [L]; linarith
  have hts : L-T = s := by dsimp [L]; ring
  have hm (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) : (∫ x, u r x) ≤ M := mass_mono hu hr hrT
  have hlim (a : ℝ) (ha : 0 < a) :
      Tendsto (F a) (𝓝[>] 0) (𝓝 (gauss L c y * cut a y)) := by
    let G : ℝ → ℝ := fun r ↦ ∫ x, u r x * (gauss L c x * cut a x)
    have hG := htrace (fun x ↦ gauss L c x * cut a x)
      ((gauss_cd L c).continuous.mul (cut_cd a).continuous) (cut_cpt ha).mul_left
    suffices hh : Tendsto (fun r ↦ F a r - G r) (𝓝[>] 0) (𝓝 0) by
      simpa [G] using hh.add hG
    let D := (4*L*pref E s)/(4*s^2) + pref E s * dimHalf E / s
    have hD : 0 ≤ D := by
      have h := pref_pos (E := E) hs
      have hd := dimHalf_nonneg (E := E)
      have hL := hT.trans hTL
      dsimp [D]; positivity
    refine squeeze_zero_norm' ?_ (show Tendsto (fun r : ℝ ↦ D * r * M) (𝓝[>] 0) (𝓝 0) by
      simpa using hzero.const_mul D |>.mul_const M)
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hr₀ : 0 < r := hr.1
    have hrT : r ≤ T := hr.2.le
    have hτ : s ≤ L-r := by dsimp [L]; linarith
    have hLr : L-r ≤ L := sub_le_self _ hr₀.le
    have hcd := (cut_cd a : ContDiff ℝ 2 (cut a : E → ℝ)).continuous
    have hcc (t : ℝ) :
        Integrable (fun x ↦ u r x * (gauss t c x * cut a x)) :=
      ((hu.space r hr₀).continuous.mul ((gauss_cd t c).continuous.mul hcd)).integrable_of_hasCompactSupport
        ((cut_cpt ha).mul_left (f := gauss t c)).mul_left
    have hdiff : F a r - G r = ∫ x, u r x * ((gauss (L-r) c x - gauss L c x) * cut a x) := by
      rw [show F a r = ∫ x, u r x * (gauss (L-r) c x * cut a x) from rfl]
      change _ - (∫ x, u r x * (gauss L c x * cut a x)) = _
      rw [← integral_sub (hcc _) (hcc _)]
      congr with x
      try simp only [Pi.sub_apply]
      ring
    rw [hdiff, Real.norm_eq_abs]
    have hh := integral_abs_bound (hu.finite r hr₀) (hu.nonneg r hr₀)
      (((gauss_cd (L-r) c).continuous.sub (gauss_cd L c).continuous).mul hcd)
      (C := D*r) (fun x ↦ by
        change |(gauss (L-r) c x - gauss L c x) * cut a x| ≤ D*r
        rw [abs_mul, abs_of_nonneg (cut_nonneg a x)]
        calc
          _ ≤ |gauss (L-r) c x - gauss L c x| :=
            mul_le_of_le_one_right (abs_nonneg _) (cut_le_one a x)
          _ ≤ D*r := by
            rw [abs_sub_comm]
            simpa only [D, sub_sub_cancel] using forwards_difference c x hs hτ hLr)
    exact hh.trans (mul_le_mul_of_nonneg_left (hm r hr₀ hrT) (mul_nonneg hD hr₀.le))
  have hF (a : ℝ) (ha : 0 < a) :
      |F a T - gauss L c y * cut a y| ≤ (err a s L E * M) * T := by
    have he : 0 ≤ err a s L E := by
      have hh := pref_pos (E := E) hs
      have hL := hT.trans hTL
      unfold err; positivity
    have hZ (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :=
      backwards_der hu ha hr (hrT.trans_lt hTL) c
    have hR (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :
        ‖∫ x, u r x * ((Δ (fun z ↦ gauss (L-r) c z * cut a z)) x -
          gaussD (L-r) c x * cut a x)‖ ≤ err a s L E * M := by
      have hc : Continuous (gaussD (L-r) c) :=
        cts_slice (u := fun t ↦ gaussD t c) (gauss_gaussD_cont c).2
          (sub_pos.mpr (hrT.trans_lt hTL))
      rw [Real.norm_eq_abs]
      refine (integral_abs_bound (hu.finite r hr) (hu.nonneg r hr)
        ((lap_cts ((gauss_cd (L-r) c).mul (cut_cd a))).sub (hc.mul (cut_cd a).continuous))
        (residual_bound ha hs (by dsimp [L]; linarith) (sub_le_self _ hr.le) c)).trans ?_
      exact mul_le_mul_of_nonneg_left (hm r hr hrT) he
    have hdiff (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :
        |F a T - F a r| ≤ (err a s L E * M) * (T-r) := by
      rw [← Real.norm_eq_abs]
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun z hz ↦ (hZ z (hr.trans_le hz.1) hz.2).hasDerivWithinAt)
        (fun z hz ↦ hR z (hr.trans_le hz.1) hz.2.le) T ⟨hrT, le_rfl⟩
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hlim a ha)).abs)
      (show Tendsto (fun r : ℝ ↦ (err a s L E * M) * (T-r)) (𝓝[>] 0) (𝓝 ((err a s L E * M) * T)) by
        simpa using ((tendsto_const_nhds (x := T)).sub hzero).const_mul (err a s L E * M))
    exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 T from Ioo_mem_nhdsGT hT).mono
      fun r hr ↦ hdiff r hr.1 hr.2.le
  have hInt : Tendsto (fun a ↦ F a T) (𝓝[>] 0) (𝓝 (∫ x, u T x * gauss s c x)) := by
    simp only [F, hts, mul_assoc]
    have hgc := (gauss_cd s c).continuous
    have hgb (x : E) : |gauss s c x| ≤ pref E s := by
      rw [abs_of_nonneg (gauss_nonneg c x hs)]
      exact gauss_bound c x hs le_rfl
    simpa only [Pi.mul_apply, mul_assoc] using
      cut_limit ((hu.space T hT).continuous.mul hgc)
        (integrable_mul_bound (hu.finite T hT) hgc hgb) (l := 𝓝[>] 0) nhdsWithin_le_nhds
  have htc : Tendsto (fun a ↦ gauss L c y * cut a y) (𝓝[>] 0) (𝓝 (gauss L c y)) := by
    simpa using (cut_1.mono_left nhdsWithin_le_nhds).const_mul (gauss L c y)
  have hte : Tendsto (fun a : ℝ ↦ err a s L E * M * T) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun a : ℝ ↦ err a s L E * M * T) := by unfold err; fun_prop
    simpa [ContinuousAt, err] using (h.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
  have hh := le_of_tendsto_of_tendsto (hInt.sub htc).abs hte
    ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi 0 from self_mem_nhdsWithin).mono fun a ha ↦ hF a ha)
  exact sub_eq_zero.mp ((abs_eq_zero).mp (le_antisymm hh (abs_nonneg _)))

-- Recover the pointwise value by the Gaussian approximate identity.
private theorem gauss_one_mass : (∫ x : E, gauss 1 0 x) = 1 := by
  simp only [gauss, q, sub_zero, mul_one]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  unfold pref dimHalf
  rw [mul_one, Real.rpow_neg (by positivity)]
  have h : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [h, inv_mul_cancel₀ (by positivity)]

private theorem gauss_one_decay :
    Tendsto (fun x : E ↦ ‖x‖ ^ Module.finrank ℝ E * gauss 1 0 x)
      (Bornology.cobounded E) (𝓝 0) := by
  have h₁ : Tendsto (fun x : E ↦ ‖x‖^2) (Bornology.cobounded E) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have h₂ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (dimHalf E) (4 : ℝ)⁻¹
    (by norm_num)).comp h₁).const_mul (pref E 1)
  rw [mul_zero] at h₂
  apply h₂.congr'
  filter_upwards with x
  have h : (‖x‖^2) ^ dimHalf E = ‖x‖ ^ Module.finrank ℝ E := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    rw [show ((2 : ℕ) : ℝ) * dimHalf E = (Module.finrank ℝ E : ℝ) by unfold dimHalf; push_cast; ring]
    rw [Real.rpow_natCast]
  simp only [Function.comp_apply, h, gauss, mul_one, q, sub_zero]
  ring

private theorem gauss_scale {a : ℝ} (ha : 0 < a) (c x : E) :
    gauss (a⁻¹^2) c x = a ^ Module.finrank ℝ E * gauss 1 0 (a • (c-x)) := by
  unfold gauss pref q
  simp only [mul_one, sub_zero, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
  rw [norm_sub_rev c x]
  have h₁ : ((4 : ℝ) * (a⁻¹)^2)⁻¹ = 4⁻¹*a^2 := by
    field_simp [ha.ne']
  rw [h₁, Real.mul_rpow (show 0 ≤ 4 * Real.pi by positivity) (by positivity)]
  have h₂ : (a⁻¹^2) ^ (-dimHalf E) = a ^ Module.finrank ℝ E := by
    rw [← Real.rpow_natCast a⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr ha.le)]
    rw [show ((2 : ℕ) : ℝ) * (-dimHalf E) = -(Module.finrank ℝ E : ℝ) by unfold dimHalf; push_cast; ring]
    rw [← Real.rpow_neg_eq_inv_rpow, neg_neg, Real.rpow_natCast]
  rw [h₂]
  ring_nf

private theorem gauss_unique {u : ℝ → E → ℝ} (hu : HeatData u) {y : E}
    (htrace : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ x, u t x * φ x) (𝓝[>] 0) (𝓝 (φ y)))
    {T : ℝ} (hT : 0 < T) (c : E) : u T c = gauss T c y := by
  have hi := (tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure E))
    (fun x : E ↦ gauss_nonneg 0 x zero_lt_one) gauss_one_mass gauss_one_decay
    (hu.finite T hT) ((hu.space T hT).continuous.continuousAt (x := c)))
  have hj : Tendsto (fun a : ℝ ↦ ∫ x, u T x * gauss (a⁻¹^2) c x) atTop (𝓝 (u T c)) := by
    apply hi.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with a ha
    congr with x
    rw [gauss_scale ha, smul_eq_mul, mul_comm]
  have ht : Tendsto (fun a : ℝ ↦ T + a⁻¹^2) atTop (𝓝 T) := by
    simpa only [zero_pow two_ne_zero, add_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.const_add T
  have hcts : ContinuousAt (fun t ↦ gauss t c y) T := by
    have h : ContinuousOn (fun t ↦ gauss t c y) (Ioi 0) :=
      (gauss_gaussD_cont c).1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, mem_univ y⟩
    exact h.continuousAt (Ioi_mem_nhds hT)
  have hk := hcts.tendsto.comp ht
  exact tendsto_nhds_unique hj (hk.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with a ha
    exact (backwards_identity hu htrace hT (pow_pos (inv_pos.mpr ha) 2) c).symm))

end HeatProof

theorem OMA.solution : type_of% @OMA.S_mo_295654.main := by
  intro n _ p hp htrace hfinite hnonneg t ht x y
  let X := EuclideanSpace ℝ (Fin n)
  let u : ℝ → X → ℝ := fun t x ↦ p t x y
  have hc : OMA.S_mo_295654.IsClassicalHeatSolution u := hp y
  let e := stdOrthonormalBasis ℝ X
  have hdc : ContinuousOn (fun p : ℝ × X ↦ (Δ (u p.1)) p.2) (Ioi 0 ×ˢ univ) := by
    classical
    simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
      iteratedFDeriv_two_apply]
    apply continuousOn_finsetSum _ fun i _ ↦ ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (e i)).continuous.comp_continuousOn
        hc.continuous_spaceDeriv₂)
  have hu : HeatProof.HeatData u :=
    ⟨hc.continuous, hdc, hc.space, hc.heat, hnonneg y, hfinite y⟩
  have h := HeatProof.gauss_unique hu (htrace y) ht x
  change u t x = _
  rw [h]
  unfold HeatProof.gauss HeatProof.q HeatProof.pref HeatProof.dimHalf
  rw [finrank_euclideanSpace_fin, Real.rpow_neg (by positivity), norm_sub_rev y x]
  simp only [one_div, div_eq_mul_inv, neg_mul, one_mul]
  rw [mul_comm ((4 * t)⁻¹) (‖x - y‖ ^ 2)]
