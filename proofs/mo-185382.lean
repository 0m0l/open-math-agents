import OMAStatements.S_mo_185382

-- Problem: mo-185382 (statement written in this run, statements/mo-185382.lean)
-- Credit: @julianibarz

open Set MeasureTheory
open OMA.S_mo_185382

namespace DiskCounterexample

noncomputable def radSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

noncomputable def a (s : ℝ) : ℝ := 1 + (1 - s) ^ 2

noncomputable def da (s : ℝ) : ℝ := 2 * (s - 1)

noncomputable def phi (s : ℝ) : ℝ := a s ^ 2

noncomputable def dphi (s : ℝ) : ℝ := 2 * a s * da s

noncomputable def ddphi (s : ℝ) : ℝ := 2 * da s ^ 2 + 4 * a s

noncomputable def pert (t s : ℝ) : ℝ := a s ^ 2 + t * a s ^ 3

noncomputable def dpert (t s : ℝ) : ℝ := (2 * a s + 3 * t * a s ^ 2) * da s

noncomputable def ddpert (t s : ℝ) : ℝ :=
  (2 + 6 * t * a s) * da s ^ 2 + 2 * (2 * a s + 3 * t * a s ^ 2)

theorem a_pos (s : ℝ) : 0 < a s := by unfold a; positivity

theorem pert_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < pert t s := by
  have := a_pos s
  unfold pert
  positivity


theorem hasDerivAt_a (s : ℝ) : HasDerivAt a (da s) s := by
  convert ((hasDerivAt_const s (1 : ℝ)).add
    (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2)) using 1 <;>
      first | rfl | (simp [da]; ring)

theorem hasDerivAt_da (s : ℝ) : HasDerivAt da 2 s := by
  convert (((hasDerivAt_id s).sub_const 1).const_mul 2) using 1 <;>
    first | rfl | norm_num [da, id]

theorem hasDerivAt_phi (s : ℝ) : HasDerivAt phi (dphi s) s := by
  convert (hasDerivAt_a s).pow 2 using 1 <;> first | rfl | simp [dphi]

theorem hasDerivAt_dphi (s : ℝ) : HasDerivAt dphi (ddphi s) s := by
  convert (((hasDerivAt_a s).const_mul 2).mul (hasDerivAt_da s)) using 1 <;>
    first | rfl | (unfold ddphi; ring)

theorem hasDerivAt_pert (t s : ℝ) : HasDerivAt (pert t) (dpert t s) s := by
  convert ((hasDerivAt_a s).pow 2).add (((hasDerivAt_a s).pow 3).const_mul t) using 1 <;>
    first | rfl | (simp [dpert]; ring)

theorem hasDerivAt_dpert (t s : ℝ) : HasDerivAt (dpert t) (ddpert t s) s := by
  convert (((hasDerivAt_a s).const_mul 2).add
    (((hasDerivAt_a s).pow 2).const_mul (3 * t))).mul (hasDerivAt_da s) using 1 <;>
    first | rfl | (simp [ddpert]; ring)

theorem laplacian_radial {f df ddf : ℝ → ℝ}
    (h : ∀ s, HasDerivAt f (df s) s) (hh : ∀ s, HasDerivAt df (ddf s) s) (p : ℝ × ℝ) :
    laplacian (f ∘ radSq) p = 4 * (df (radSq p) + radSq p * ddf (radSq p)) := by
  have hx (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 + p.2 ^ 2) (2 * x) x := by
    simpa using (((hasDerivAt_id x).pow 2).add_const (p.2 ^ 2))
  have hy (y : ℝ) : HasDerivAt (fun y : ℝ => p.1 ^ 2 + y ^ 2) (2 * y) y := by
    simpa using (((hasDerivAt_id y).pow 2).const_add (p.1 ^ 2))
  unfold laplacian
  have ex (x : ℝ) : deriv (fun z => (f ∘ radSq) (z, p.2)) x =
      df (x ^ 2 + p.2 ^ 2) * (2 * x) := (h _ |>.comp x (hx x)).deriv
  have ey (y : ℝ) : deriv (fun z => (f ∘ radSq) (p.1, z)) y =
      df (p.1 ^ 2 + y ^ 2) * (2 * y) := (h _ |>.comp y (hy y)).deriv
  simp_rw [ex, ey]
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => 2 * z) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have ex2 : deriv (fun x => df (x ^ 2 + p.2 ^ 2) * (2 * x)) p.1 = _ :=
    ((hh _ |>.comp p.1 (hx p.1)).mul (hd p.1)).deriv
  have ey2 : deriv (fun y => df (p.1 ^ 2 + y ^ 2) * (2 * y)) p.2 = _ :=
    ((hh _ |>.comp p.2 (hy p.2)).mul (hd p.2)).deriv
  rw [ex2, ey2]
  simp only [Function.comp_apply, radSq]
  ring

theorem radial_neumann {f df : ℝ → ℝ} (h : ∀ s, HasDerivAt f (df s) s)
    (hd : df 1 = 0) (hc : ContDiff ℝ 2 (f ∘ radSq)) : NeumannC2 (f ∘ radSq) := by
  refine ⟨hc, fun p hp => ?_⟩
  change radSq p = 1 at hp
  have hr : DifferentiableAt ℝ radSq p := by unfold radSq; fun_prop
  rw [((h (radSq p)).comp_hasFDerivAt p hr.hasFDerivAt).fderiv, hp, hd]
  simp

theorem contDiff_phi : ContDiff ℝ 2 (phi ∘ radSq) := by
  change ContDiff ℝ 2 (fun p => phi (radSq p))
  unfold phi a radSq
  fun_prop

theorem contDiff_pert (t : ℝ) : ContDiff ℝ 2 (pert t ∘ radSq) := by
  change ContDiff ℝ 2 (fun p => pert t (radSq p))
  unfold pert a radSq
  fun_prop

theorem neumann_phi : NeumannC2 (phi ∘ radSq) :=
  radial_neumann hasDerivAt_phi (by norm_num [dphi, da]) contDiff_phi

theorem neumann_pert (t : ℝ) : NeumannC2 (pert t ∘ radSq) :=
  radial_neumann (hasDerivAt_pert t) (by norm_num [dpert, da]) (contDiff_pert t)

theorem arbitrarily_close {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ p ∈ closedUnitDisk,
      |(pert t ∘ radSq) p - (phi ∘ radSq) p| +
        ‖fderiv ℝ (pert t ∘ radSq) p - fderiv ℝ (phi ∘ radSq) p‖ < δ := by
  let v : ℝ × ℝ → ℝ := fun p => a (radSq p) ^ 3
  have hv : ContDiff ℝ 2 v := by unfold v a radSq; fun_prop
  have hd : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  have hcont : Continuous (fun p => |v p| + ‖fderiv ℝ v p‖) :=
    hv.continuous.abs.add hd.norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t := δ / (2 * M)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t, ht, fun p hp => ?_⟩
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  have hpball : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hb : |v p| + ‖fderiv ℝ v p‖ ≤ M := by
    have := hC p hpball
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)
  have hpert : pert t ∘ radSq = fun p => (phi ∘ radSq) p + t • v p := rfl
  have hdiff : fderiv ℝ (pert t ∘ radSq) p - fderiv ℝ (phi ∘ radSq) p =
      t • fderiv ℝ v p := by
    have h₁ := contDiff_phi.differentiable (by norm_num) p
    have h₂ := hv.differentiable (by norm_num) p
    have h' : pert t ∘ radSq = phi ∘ radSq + t • v := rfl
    rw [h', fderiv_add h₁ (h₂.const_smul t), fderiv_const_smul h₂, add_sub_cancel_left]
  rw [hdiff, hpert]
  simp only [smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_pos ht, norm_smul,
    Real.norm_eq_abs, ← mul_add]
  calc
    t * (|v p| + ‖fderiv ℝ v p‖) ≤ t * M := mul_le_mul_of_nonneg_left hb ht.le
    _ = δ / 2 := by dsimp [t]; field_simp
    _ < δ := by linarith


theorem radSq_polar (p : ℝ × ℝ) : radSq (polarCoord.symm p) = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

-- Integrate the angular variable after changing to polar coordinates.
theorem radial_integral (g : ℝ → ℝ) :
    (∫ p in openUnitDisk, g (radSq p)) =
      (∫ r in (0 : ℝ)..1, r * g (r ^ 2)) * (2 * Real.pi) := by
  have hd : MeasurableSet openUnitDisk :=
    (isOpen_lt (show Continuous radSq by unfold radSq; fun_prop) continuous_const).measurableSet
  let s : Set (ℝ × ℝ) := {p | p.1 < 1}
  have hs : MeasurableSet s := (isOpen_lt continuous_fst continuous_const).measurableSet
  have hi : polarCoord.target ∩ s = Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    change ((0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ∧ p.1 < 1) ↔
      (0 < p.1 ∧ p.1 < 1) ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    tauto
  have hcongr : (∫ p in polarCoord.target,
      p.1 • (openUnitDisk.indicator (fun q => g (radSq q)) (polarCoord.symm p))) =
      ∫ p in polarCoord.target, s.indicator (fun q => q.1 * g (q.1 ^ 2)) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have he : polarCoord.symm p ∈ openUnitDisk ↔ p ∈ s := by
      change radSq (polarCoord.symm p) < 1 ↔ p.1 < 1
      rw [radSq_polar]
      constructor <;> intro h
      · by_contra! hbad
        nlinarith
      · nlinarith [mul_pos hp0 (sub_pos.mpr h)]
    change p.1 • openUnitDisk.indicator (fun q => g (radSq q)) (polarCoord.symm p) = _
    by_cases h : p ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (he.mpr h), radSq_polar, smul_eq_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt he.mp h), smul_zero]
  rw [← integral_indicator hd, ← integral_comp_polarCoord_symm, hcongr,
    setIntegral_indicator hs, hi]
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => r * g (r ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) (Ioo (-Real.pi) Real.pi)
  simp only [mul_one] at hprod
  change (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 * g (p.1 ^ 2) ∂(volume.prod volume)) = _
  rw [hprod, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc]
  have hangle : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hangle]


noncomputable def ratio (t s : ℝ) : ℝ := 1 + t * a s

noncomputable def radialValue (t s : ℝ) : ℝ :=
  4 * (ratio t s * (dphi s + s * ddphi s) +
    (dpert t s + s * ddpert t s) / ratio t s)

noncomputable def flux (t r : ℝ) : ℝ :=
  2 * r ^ 2 * (ratio t (r ^ 2) * dphi (r ^ 2) + dpert t (r ^ 2) / ratio t (r ^ 2))

noncomputable def loss (t r : ℝ) : ℝ :=
  4 * r ^ 3 * t ^ 2 * a (r ^ 2) ^ 2 * da (r ^ 2) ^ 2 *
    (1 + 2 * t * a (r ^ 2)) / ratio t (r ^ 2) ^ 2

theorem ratio_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < ratio t s := by
  have := a_pos s
  unfold ratio
  positivity

-- The integrand after the radial change of variables is the flux derivative minus loss.
theorem hasDerivAt_flux {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (flux t) (r * radialValue t (r ^ 2) + loss t r) r := by
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    convert (hasDerivAt_id r).pow 2 using 1 <;> first | rfl | simp
  have hr (s : ℝ) : HasDerivAt (ratio t) (t * da s) s := by
    exact ((hasDerivAt_a s).const_mul t).const_add 1
  let s := r ^ 2
  have hne := (ratio_pos ht s).ne'
  have hfun := (((hr s).mul (hasDerivAt_dphi s)).add
    ((hasDerivAt_dpert t s).div (hr s) hne)).comp_of_eq r hs
      (show s = (fun x : ℝ => x ^ 2) r from rfl)
  convert (hs.const_mul 2).mul hfun using 1 <;> try rfl
  change r * radialValue t s + loss t r =
    (2 * (2 * r)) * (ratio t s * dphi s + dpert t s / ratio t s) +
    2 * s * ((t * da s * dphi s + ratio t s * ddphi s +
      (ddpert t s * ratio t s - dpert t s * (t * da s)) / ratio t s ^ 2) * (2 * r))
  dsimp [s] at hne ⊢
  unfold radialValue loss
  field_simp [hne]
  unfold dphi dpert ratio
  ring

theorem loss_pos {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ioc (0 : ℝ) 1) (hne : r ≠ 1) :
    0 < loss t r := by
  have hr0 := hr.1
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 hne
  have ha := a_pos (r ^ 2)
  have hb : da (r ^ 2) ≠ 0 := by
    unfold da
    have := mul_pos hr0 (sub_pos.mpr hr1)
    nlinarith
  have hc := sq_pos_of_ne_zero hb
  have hd := ratio_pos ht (r ^ 2)
  unfold loss
  positivity

theorem radial_integral_neg {t : ℝ} (ht : 0 < t) :
    (∫ r in (0 : ℝ)..1, r * radialValue t (r ^ 2)) < 0 := by
  have hnorm (r : ℝ) : ratio t (r ^ 2) ≠ 0 := (ratio_pos ht _).ne'
  have hv : Continuous (fun r => r * radialValue t (r ^ 2)) := by
    unfold radialValue dphi ddphi dpert ddpert da
    have hratio : Continuous (fun r => ratio t (r ^ 2)) := by unfold ratio a; fun_prop
    unfold a
    fun_prop
  have hl : Continuous (loss t) := by
    have hpow (r : ℝ) : ratio t (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (hnorm r)
    unfold loss da
    have hratio : Continuous (fun r => ratio t (r ^ 2)) := by unfold ratio a; fun_prop
    unfold a
    fun_prop
  -- The boundary terms vanish at the center and the unit circle.
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun r _ => hasDerivAt_flux ht r)
    ((hv.add hl).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hv.intervalIntegrable 0 1) (hl.intervalIntegrable 0 1)] at hftc
  have he (r : ℝ) : r = 0 ∨ r = 1 → flux t r = 0 := by
    rintro (rfl | rfl) <;> norm_num [flux, dphi, dpert, da]
  rw [he 0 (Or.inl rfl), he 1 (Or.inr rfl), sub_zero] at hftc
  have hpos : 0 < ∫ r in (0 : ℝ)..1, loss t r := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have haep : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 < loss t r := by
      filter_upwards [hae] with r hr
      exact loss_pos ht ⟨hr.1, hr.2.le⟩ hr.2.ne
    have hsupport : Function.support (loss t) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] univ := by
      filter_upwards [haep] with r hr
      change (loss t r ≠ 0) = True
      simp [hr.ne']
    refine (integral_pos_iff_support_of_nonneg_ae
      (haep.mono fun _ h => h.le) (hl.integrableOn_Ioc)).2 ?_
    rw [measure_congr hsupport, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  linarith


theorem disk_integral_neg {t : ℝ} (ht : 0 < t) :
    (∫ p in openUnitDisk,
      ((pert t ∘ radSq) p * laplacian (phi ∘ radSq) p / (phi ∘ radSq) p +
      (phi ∘ radSq) p * laplacian (pert t ∘ radSq) p / (pert t ∘ radSq) p)) < 0 := by
  have hcomp (p : ℝ × ℝ) :
      (pert t ∘ radSq) p * laplacian (phi ∘ radSq) p / (phi ∘ radSq) p +
      (phi ∘ radSq) p * laplacian (pert t ∘ radSq) p / (pert t ∘ radSq) p =
      radialValue t (radSq p) := by
    rw [laplacian_radial hasDerivAt_phi hasDerivAt_dphi,
      laplacian_radial (hasDerivAt_pert t) (hasDerivAt_dpert t)]
    let s := radSq p
    change pert t s * (4 * (dphi s + s * ddphi s)) / phi s +
      phi s * (4 * (dpert t s + s * ddpert t s)) / pert t s = radialValue t s
    have he : pert t s = phi s * ratio t s := by unfold pert phi ratio; ring
    have hp : phi s ≠ 0 := pow_ne_zero _ (a_pos s).ne'
    have hr := (ratio_pos ht s).ne'
    rw [he]
    unfold radialValue
    field_simp [hp, hr]
  simp_rw [hcomp]
  rw [radial_integral]
  exact mul_neg_of_neg_of_pos (radial_integral_neg ht) (by positivity)

end DiskCounterexample

open DiskCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185382.main) := by
  intro h
  have hpositive (p : ℝ × ℝ) (_ : p ∈ closedUnitDisk) : 0 < (phi ∘ radSq) p :=
    pow_pos (a_pos _) _
  obtain ⟨δ, hδ, hnonneg⟩ := h (phi ∘ radSq) neumann_phi hpositive
  obtain ⟨t, ht, hclose⟩ := arbitrarily_close hδ
  have hn := hnonneg (pert t ∘ radSq) (neumann_pert t) hclose (fun p _ => pert_pos ht (radSq p))
  exact (not_lt_of_ge hn) (disk_integral_neg ht)
