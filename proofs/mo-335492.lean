import OMAStatements.S_mo_335492

open OMA.S_mo_335492 MeasureTheory Set Metric

namespace OMA.P_mo_335492

open scoped UpperHalfPlane ComplexConjugate MatrixGroups Pointwise

/-! ### Section 1: Hyperbolic geometry foundations -/

noncomputable def mkH (x y : ℝ) (hy : 0 < y) : Plane := ⟨⟨x, y⟩, hy⟩

@[simp] lemma mkH_re (x y : ℝ) (hy : 0 < y) : (mkH x y hy).re = x := rfl
@[simp] lemma mkH_im (x y : ℝ) (hy : 0 < y) : (mkH x y hy).im = y := rfl

lemma plane_ext {z w : Plane} (hre : z.re = w.re) (him : z.im = w.im) : z = w :=
  UpperHalfPlane.ext_re_im hre him

noncomputable def shiftIso (a : ℝ) : Plane ≃ᵢ Plane where
  toFun z := a +ᵥ z
  invFun z := (-a) +ᵥ z
  left_inv z := by apply plane_ext <;> simp
  right_inv z := by apply plane_ext <;> simp
  isometry_toFun := UpperHalfPlane.isometry_real_vadd a

@[simp] lemma shiftIso_re (a : ℝ) (z : Plane) : (shiftIso a z).re = a + z.re := by
  simp [shiftIso]

@[simp] lemma shiftIso_im (a : ℝ) (z : Plane) : (shiftIso a z).im = z.im := by
  simp [shiftIso]

noncomputable def scaleIso (a : ℝ) (ha : 0 < a) : Plane ≃ᵢ Plane where
  toFun z := (⟨a, ha⟩ : {x : ℝ // 0 < x}) • z
  invFun z := (⟨a⁻¹, inv_pos.mpr ha⟩ : {x : ℝ // 0 < x}) • z
  left_inv z := by
    apply plane_ext <;> simp [ha.ne']
  right_inv z := by
    apply plane_ext <;> simp [ha.ne']
  isometry_toFun := UpperHalfPlane.isometry_pos_mul ⟨a, ha⟩

@[simp] lemma scaleIso_re (a : ℝ) (ha : 0 < a) (z : Plane) :
    (scaleIso a ha z).re = a * z.re := by
  simp [scaleIso]

@[simp] lemma scaleIso_im (a : ℝ) (ha : 0 < a) (z : Plane) :
    (scaleIso a ha z).im = a * z.im := by
  simp [scaleIso]

noncomputable def reflectIso : Plane ≃ᵢ Plane where
  toFun z := mkH (-z.re) z.im z.im_pos
  invFun z := mkH (-z.re) z.im z.im_pos
  left_inv z := by apply plane_ext <;> simp
  right_inv z := by apply plane_ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    have h1 : Real.cosh (dist (mkH (-z.re) z.im z.im_pos) (mkH (-w.re) w.im w.im_pos)) =
        Real.cosh (dist z w) := by
      rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
      simp only [mkH_re, mkH_im]
      congr 1; ring
    exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h1

@[simp] lemma reflectIso_re (z : Plane) : (reflectIso z).re = -z.re := rfl
@[simp] lemma reflectIso_im (z : Plane) : (reflectIso z).im = z.im := rfl

noncomputable def sl2Iso (g : SL(2, ℝ)) : Plane ≃ᵢ Plane where
  toFun z := g • z
  invFun z := g⁻¹ • z
  left_inv z := inv_smul_smul g z
  right_inv z := smul_inv_smul g z
  isometry_toFun := isometry_smul Plane g

lemma smallerAngle_map (g : Plane ≃ᵢ Plane) (a b c : Plane) :
    smallerAngle (g a) (g b) (g c) = smallerAngle a b c := by
  simp only [smallerAngle, g.dist_eq]

lemma segment_map (g : Plane ≃ᵢ Plane) (x y : Plane) :
    segment (g x) (g y) = g '' segment x y := by
  ext z
  simp only [OMA.S_mo_335492.segment, mem_setOf_eq, mem_image]
  constructor
  · intro hz
    refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
    have h1 : dist x (g.symm z) = dist (g x) z := by
      rw [← g.dist_eq, g.apply_symm_apply]
    have h2 : dist (g.symm z) y = dist z (g y) := by
      rw [← g.dist_eq, g.apply_symm_apply]
    rw [h1, h2]
    rw [g.dist_eq x y] at hz
    exact hz
  · rintro ⟨w, hw, rfl⟩
    simpa [g.dist_eq] using hw

lemma segment_comm (x y : Plane) : segment x y = segment y x := by
  ext z
  simp only [OMA.S_mo_335492.segment, mem_setOf_eq]
  rw [dist_comm y z, dist_comm z x, dist_comm y x, add_comm]

lemma segment_vertical {x y : Plane} (hre : x.re = y.re) (him : x.im ≤ y.im) :
    segment x y = {z : Plane | z.re = x.re ∧ x.im ≤ z.im ∧ z.im ≤ y.im} := by
  ext z
  simp only [OMA.S_mo_335492.segment, mem_setOf_eq]
  constructor
  · intro h
    have hxy : dist x y = Real.log y.im - Real.log x.im := by
      rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (Real.log_le_log x.im_pos him)
    have hxz_ge : |Real.log x.im - Real.log z.im| ≤ dist x z := by
      simpa [Real.dist_eq] using UpperHalfPlane.dist_log_im_le x z
    have hzy_ge : |Real.log z.im - Real.log y.im| ≤ dist z y := by
      simpa [Real.dist_eq] using UpperHalfPlane.dist_log_im_le z y
    have htri : Real.log y.im - Real.log x.im ≤
        |Real.log x.im - Real.log z.im| + |Real.log z.im - Real.log y.im| := by
      have := abs_add_le (Real.log x.im - Real.log z.im) (Real.log z.im - Real.log y.im)
      have hsub : (Real.log x.im - Real.log z.im) + (Real.log z.im - Real.log y.im) =
          -(Real.log y.im - Real.log x.im) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log x.im_pos him))] at this
      exact this
    have hxz_eq : dist x z = |Real.log x.im - Real.log z.im| := by linarith
    have hzy_eq : dist z y = |Real.log z.im - Real.log y.im| := by linarith
    have hre_eq : z.re = x.re := by
      have hc : Real.cosh (dist x z) = Real.cosh (Real.log x.im - Real.log z.im) := by
        rw [hxz_eq, Real.cosh_abs]
      rw [UpperHalfPlane.cosh_dist', ← Real.log_div x.im_ne_zero z.im_ne_zero,
        Real.cosh_log (div_pos x.im_pos z.im_pos)] at hc
      have hne : 2 * x.im * z.im ≠ 0 := by positivity
      have hsq : (x.re - z.re) ^ 2 = 0 := by
        field_simp at hc
        nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    have hlog1 : Real.log x.im ≤ Real.log z.im := by
      by_contra hlt
      push_neg at hlt
      have h1 : |Real.log x.im - Real.log z.im| = Real.log x.im - Real.log z.im :=
        abs_of_pos (sub_pos.mpr hlt)
      have h2 : |Real.log z.im - Real.log y.im| = Real.log y.im - Real.log z.im := by
        rw [abs_of_neg]
        · ring
        · linarith [Real.log_le_log x.im_pos him]
      linarith
    have hlog2 : Real.log z.im ≤ Real.log y.im := by
      by_contra hlt
      push_neg at hlt
      have h1 : |Real.log x.im - Real.log z.im| = Real.log z.im - Real.log x.im := by
        rw [abs_of_neg]; · ring
        linarith [Real.log_le_log x.im_pos him]
      have h2 : |Real.log z.im - Real.log y.im| = Real.log z.im - Real.log y.im :=
        abs_of_pos (sub_pos.mpr hlt)
      linarith
    exact ⟨hre_eq, (Real.log_le_log_iff x.im_pos z.im_pos).mp hlog1,
      (Real.log_le_log_iff z.im_pos y.im_pos).mp hlog2⟩
  · rintro ⟨hzre, h1, h2⟩
    rw [UpperHalfPlane.dist_of_re_eq hzre.symm,
      UpperHalfPlane.dist_of_re_eq (hzre.trans hre),
      UpperHalfPlane.dist_of_re_eq hre]
    simp only [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log x.im_pos h1)),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log z.im_pos h2)),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log x.im_pos him))]
    ring

noncomputable def semiSL2 (c R : ℝ) (hR : 0 < R) : SL(2, ℝ) :=
  ⟨!![1 / Real.sqrt (2 * R), -(c - R) / Real.sqrt (2 * R);
      -1 / Real.sqrt (2 * R), (c + R) / Real.sqrt (2 * R)], by
    simp only [Matrix.det_fin_two_of]
    have h2R : 0 < 2 * R := by positivity
    have hsq : Real.sqrt (2 * R) * Real.sqrt (2 * R) = 2 * R :=
      Real.mul_self_sqrt h2R.le
    have hne : Real.sqrt (2 * R) ≠ 0 := (Real.sqrt_pos.mpr h2R).ne'
    field_simp
    nlinarith⟩

lemma semiSL2_apply_re_im (c R : ℝ) (hR : 0 < R) (z : Plane) :
    let d := (c + R - z.re) ^ 2 + z.im ^ 2
    ((semiSL2 c R hR) • z).re = (R ^ 2 - (z.re - c) ^ 2 - z.im ^ 2) / d ∧
    ((semiSL2 c R hR) • z).im = (2 * R * z.im) / d := by
  intro d
  have h2R : 0 < 2 * R := by positivity
  have hsq : Real.sqrt (2 * R) ≠ 0 := (Real.sqrt_pos.mpr h2R).ne'
  have hd_pos : 0 < d := by
    have : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
    positivity
  have hcoe : (((semiSL2 c R hR) • z : Plane) : ℂ) =
      ((z : ℂ) - ((c - R : ℝ) : ℂ)) / (((c + R : ℝ) : ℂ) - (z : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [semiSL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hne : (((c + R : ℝ) : ℂ) - (z : ℂ)) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp at him
      linarith [z.im_pos]
    have hsqC : (Real.sqrt (2 * R) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    rw [div_eq_div_iff ?_ hne]
    · push_cast
      field_simp
      ring
    · intro h0
      apply hne
      have h1 := congrArg (fun t : ℂ => t * (Real.sqrt (2 * R) : ℂ)) h0
      push_cast at h1 ⊢
      field_simp at h1
      linear_combination h1
  have hre : (((semiSL2 c R hR) • z : Plane) : ℂ).re =
      (R ^ 2 - (z.re - c) ^ 2 - z.im ^ 2) / d := by
    rw [hcoe, Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.normSq_apply, zero_sub, sub_zero]
    have hd_eq : (c + R - z.re) * (c + R - z.re) + (-z.im) * (-z.im) = d := by
      dsimp [d]; ring
    rw [hd_eq]
    ring
  have him : (((semiSL2 c R hR) • z : Plane) : ℂ).im = (2 * R * z.im) / d := by
    rw [hcoe, Complex.div_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.normSq_apply, zero_sub, sub_zero]
    have hd_eq : (c + R - z.re) * (c + R - z.re) + (-z.im) * (-z.im) = d := by
      dsimp [d]; ring
    rw [hd_eq]
    ring
  exact ⟨hre, him⟩

lemma segment_semicircle {x y : Plane} {c R : ℝ} (hR : 0 < R)
    (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hy : (y.re - c) ^ 2 + y.im ^ 2 = R ^ 2)
    (hxy : x.re ≤ y.re) :
    segment x y = {z : Plane | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 ∧ x.re ≤ z.re ∧ z.re ≤ y.re} := by
  let g : Plane ≃ᵢ Plane := sl2Iso (semiSL2 c R hR)
  have hg_re : ∀ z : Plane, (g z).re = 0 ↔ (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 := fun z => by
    obtain ⟨hre, _⟩ := semiSL2_apply_re_im c R hR z
    have hd : 0 < (c + R - z.re) ^ 2 + z.im ^ 2 := by
      have : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos; positivity
    change ((semiSL2 c R hR) • z).re = 0 ↔ _
    rw [hre, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h; left; linarith
  have hg_im_on : ∀ z : Plane, (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 →
      (g z).im = z.im / (c + R - z.re) ∧ 0 < c + R - z.re ∧ 0 < z.re - (c - R) := fun z hz => by
    obtain ⟨_, him⟩ := semiSL2_apply_re_im c R hR z
    have hlt : (z.re - c) ^ 2 < R ^ 2 := by nlinarith [z.im_pos]
    have habs : |z.re - c| < R := by
      exact abs_lt_of_sq_lt_sq hlt hR.le
    have h1 : 0 < c + R - z.re := by linarith [(abs_lt.mp habs).2]
    have h2 : 0 < z.re - (c - R) := by linarith [(abs_lt.mp habs).1]
    have hd : (c + R - z.re) ^ 2 + z.im ^ 2 = 2 * R * (c + R - z.re) := by nlinarith
    refine ⟨?_, h1, h2⟩
    change ((semiSL2 c R hR) • z).im = _
    rw [him, hd]
    field_simp
  have him_mono : ∀ z w : Plane, (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 →
      (w.re - c) ^ 2 + w.im ^ 2 = R ^ 2 → ((g z).im ≤ (g w).im ↔ z.re ≤ w.re) := fun z w hz hw => by
    obtain ⟨hzim, hz1, hz2⟩ := hg_im_on z hz
    obtain ⟨hwim, hw1, hw2⟩ := hg_im_on w hw
    rw [hzim, hwim]
    have hsq_z : (z.im / (c + R - z.re)) ^ 2 = (z.re - (c - R)) / (c + R - z.re) := by
      rw [div_pow]
      have : z.im ^ 2 = (z.re - (c - R)) * (c + R - z.re) := by nlinarith
      rw [this]; field_simp
    have hsq_w : (w.im / (c + R - w.re)) ^ 2 = (w.re - (c - R)) / (c + R - w.re) := by
      rw [div_pow]
      have : w.im ^ 2 = (w.re - (c - R)) * (c + R - w.re) := by nlinarith
      rw [this]; field_simp
    have hpos_z : 0 ≤ z.im / (c + R - z.re) := div_nonneg z.im_pos.le hz1.le
    have hpos_w : 0 ≤ w.im / (c + R - w.re) := div_nonneg w.im_pos.le hw1.le
    rw [← sq_le_sq₀ hpos_z hpos_w, hsq_z, hsq_w, div_le_div_iff₀ hz1 hw1]
    constructor <;> intro h <;> nlinarith
  have hgx : (g x).re = 0 := (hg_re x).mpr hx
  have hgy : (g y).re = 0 := (hg_re y).mpr hy
  have hgxy : (g x).im ≤ (g y).im := (him_mono x y hx hy).mpr hxy
  ext z
  have hmem : z ∈ segment x y ↔ g z ∈ segment (g x) (g y) := by
    rw [segment_map]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, hweq⟩ => by rwa [g.injective hweq] at hw⟩
  rw [hmem, segment_vertical (hgx.trans hgy.symm) hgxy]
  simp only [mem_setOf_eq, hgx, hg_re]
  constructor
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, (him_mono x z hx hz).mp h1, (him_mono z y hz hy).mp h2⟩
  · rintro ⟨hz, h1, h2⟩
    exact ⟨hz, (him_mono x z hx hz).mpr h1, (him_mono z y hz hy).mpr h2⟩

/-! ### Classification of isometries of `UpperHalfPlane` and volume preservation -/

noncomputable def glShift (a : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp)

noncomputable def glScale (a : ℝ) (ha : 0 < a) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simp [ha.ne'])

noncomputable def glRot (θ : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
    (by
      rw [Matrix.det_fin_two_of]
      have h := Real.cos_sq_add_sin_sq θ
      intro h0
      nlinarith)

noncomputable def glReflect : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by simp)

lemma glRot_det_pos (θ : ℝ) : (0 : ℝ) < (glRot θ).val.det := by
  have h : (glRot θ).val.det = 1 := by
    change Matrix.det !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] = 1
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [h]; exact one_pos

lemma glShift_smul (a : ℝ) (z : Plane) : glShift a • z = shiftIso a z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  have hdet : (0 : ℝ) < (glShift a).val.det := by simp [glShift]
  simp [UpperHalfPlane.smulAux', UpperHalfPlane.σ, hdet, UpperHalfPlane.num,
    UpperHalfPlane.denom, glShift, shiftIso, add_comm]

lemma glScale_smul (a : ℝ) (ha : 0 < a) (z : Plane) : glScale a ha • z = scaleIso a ha z := by
  apply UpperHalfPlane.ext
  have hdet : (0 : ℝ) < (glScale a ha).val.det := by simp [glScale, ha]
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num,
    UpperHalfPlane.denom, glScale, scaleIso]

lemma glReflect_smul (z : Plane) : glReflect • z = reflectIso z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  have hdet : (glReflect).val.det < 0 := by simp [glReflect]
  simp only [UpperHalfPlane.smulAux', UpperHalfPlane.σ, hdet, ↓reduceIte,
    UpperHalfPlane.num, UpperHalfPlane.denom, glReflect, Matrix.GeneralLinearGroup.mkOfDetNeZero,
    Units.val_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const, reflectIso, mkH]
  have hf : ¬ ((1 : ℝ) < 0) := by norm_num
  apply Complex.ext <;> simp [hf]

lemma glRot_isometry (θ : ℝ) : Isometry (fun z : Plane => glRot θ • z) := by
  let g : SL(2, ℝ) := ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ⟩
  have h : (fun z : Plane => glRot θ • z) = (fun z : Plane => g • z) := by
    funext z
    apply UpperHalfPlane.ext
    have hdet : (0 : ℝ) < (glRot θ).val.det := glRot_det_pos θ
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [UpperHalfPlane.num,
      UpperHalfPlane.denom, glRot, g]
  rw [h]
  exact isometry_smul Plane g

lemma glRot_smul_I (θ : ℝ) : glRot θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  have hdet : (0 : ℝ) < (glRot θ).val.det := glRot_det_pos θ
  have hden : (Real.sin θ : ℂ) * Complex.I + (Real.cos θ : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    have hc : Real.cos θ = 0 := by linarith
    have hs : Real.sin θ = 0 := by linarith
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hc, hs] at h1
    norm_num at h1
  have hcoe : ((glRot θ • UpperHalfPlane.I : Plane) : ℂ) =
      ((Real.cos θ : ℂ) * Complex.I + -(Real.sin θ : ℂ)) /
        ((Real.sin θ : ℂ) * Complex.I + (Real.cos θ : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, glRot]
  rw [hcoe, UpperHalfPlane.coe_I, div_eq_iff hden]
  apply Complex.ext <;> simp

lemma glRot_smul_re (θ : ℝ) (z : Plane) :
    (glRot θ • z).re =
      (((z.re ^ 2 + z.im ^ 2 - 1) / 2) * Real.sin (2 * θ) + z.re * Real.cos (2 * θ)) /
      ((Real.sin θ * z.re + Real.cos θ) ^ 2 + (Real.sin θ * z.im) ^ 2) := by
  have hdet : (0 : ℝ) < (glRot θ).val.det := glRot_det_pos θ
  have hcoe : ((glRot θ • z : Plane) : ℂ) =
      ((Real.cos θ : ℂ) * (z : ℂ) + (-(Real.sin θ) : ℂ)) /
      ((Real.sin θ : ℂ) * (z : ℂ) + (Real.cos θ : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num,
      UpperHalfPlane.denom, glRot]
  change ((glRot θ • z : Plane) : ℂ).re = _
  rw [hcoe, Complex.div_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.normSq_apply,
    zero_mul, sub_zero, add_zero, zero_add]
  rw [Real.sin_two_mul, Real.cos_two_mul']
  have hd : (Real.sin θ * z.re + Real.cos θ) * (Real.sin θ * z.re + Real.cos θ) +
      Real.sin θ * z.im * (Real.sin θ * z.im) =
      (Real.sin θ * z.re + Real.cos θ) ^ 2 + (Real.sin θ * z.im) ^ 2 := by ring
  rw [hd]
  ring

lemma exists_gl2_eq (g : Plane ≃ᵢ Plane) : ∃ M : GL (Fin 2) ℝ, ∀ z : Plane, g z = M • z := by
  let I : Plane := UpperHalfPlane.I
  let I2 : Plane := mkH 0 2 two_pos
  -- Step 1: move g I to I
  let a := (g I).re
  let b := (g I).im
  have hb : 0 < b := (g I).im_pos
  let M1 : GL (Fin 2) ℝ := glScale b⁻¹ (inv_pos.mpr hb) * glShift (-a)
  let g1 : Plane ≃ᵢ Plane :=
    g.trans ((shiftIso (-a)).trans (scaleIso b⁻¹ (inv_pos.mpr hb)))
  have hg1_eq : ∀ z, g1 z = M1 • g z := fun z => by
    simp only [g1, IsometryEquiv.trans_apply, M1, mul_smul, glShift_smul, glScale_smul]
  have hg1_I : g1 I = I := by
    apply plane_ext
    · simp [g1, a, I]
    · have hb1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
      simpa [g1, b, I] using hb1
  -- Step 2: rotate g1 I2 to I2
  let w := g1 I2
  have hw_dist : dist w I = dist I2 I := by
    calc dist w I = dist (g1 I2) (g1 I) := by rw [hg1_I]
      _ = dist I2 I := g1.dist_eq I2 I
  have hw_ne_I : w ≠ I := by
    intro h
    rw [h, dist_self] at hw_dist
    have hne : I2 ≠ I := fun h' => by
      have := congr_arg UpperHalfPlane.im h'
      simp [I2, I] at this
    exact (dist_pos.mpr hne).ne' hw_dist.symm
  let u : ℝ := (w.re ^ 2 + w.im ^ 2 - 1) / 2
  let v : ℝ := w.re
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h0
    have hu : u = 0 := by nlinarith
    have hv : v = 0 := by nlinarith
    have hre : w.re = 0 := hv
    have him : w.im = 1 := by
      have : w.im ^ 2 = 1 := by dsimp [u] at hu; nlinarith
      nlinarith [w.im_pos]
    exact hw_ne_I (plane_ext hre him)
  let c0 : ℂ := ⟨-u, v⟩
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    have h1 := congr_arg Complex.re h0
    have h2 := congr_arg Complex.im h0
    simp [c0] at h1 h2
    exact huv_ne (by nlinarith)
  let θ0 : ℝ := Complex.arg c0 / 2
  have hrot_re : ∀ θ, θ = θ0 ∨ θ = θ0 + Real.pi / 2 → (glRot θ • w).re = 0 := by
    intro θ hθ
    rw [glRot_smul_re]
    have hnum : u * Real.sin (2 * θ) + v * Real.cos (2 * θ) = 0 := by
      have harg : Real.cos (2 * θ0) = -u / ‖c0‖ ∧ Real.sin (2 * θ0) = v / ‖c0‖ := by
        have h2 : 2 * θ0 = Complex.arg c0 := by dsimp [θ0]; ring
        rw [h2, Complex.cos_arg hc0_ne, Complex.sin_arg]
        exact ⟨rfl, rfl⟩
      rcases hθ with rfl | rfl
      · rw [harg.1, harg.2]; ring
      · have h2 : 2 * (θ0 + Real.pi / 2) = 2 * θ0 + Real.pi := by ring
        rw [h2, Real.sin_add_pi, Real.cos_add_pi, harg.1, harg.2]; ring
    change (u * Real.sin (2 * θ) + v * Real.cos (2 * θ)) / _ = 0
    rw [hnum, zero_div]
  have hrot_im : ∀ θ, (glRot θ • w).re = 0 → (glRot θ • w).im = 2 ∨ (glRot θ • w).im = 1 / 2 := by
    intro θ hre0
    have hd : dist (glRot θ • w) I = dist I2 I := by
      calc dist (glRot θ • w) I = dist (glRot θ • w) (glRot θ • I) := by
            rw [show glRot θ • I = I from glRot_smul_I θ]
        _ = dist w I := (glRot_isometry θ).dist_eq w I
        _ = dist I2 I := hw_dist
    have hc : Real.cosh (dist (glRot θ • w) I) = Real.cosh (dist I2 I) := congr_arg Real.cosh hd
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hre0] at hc
    simp only [I, I2, UpperHalfPlane.I_re, UpperHalfPlane.I_im, mkH_re, mkH_im] at hc
    have him_pos : 0 < (glRot θ • w).im := (glRot θ • w).im_pos
    have hquad : (2 * (glRot θ • w).im - 1) * ((glRot θ • w).im - 2) = 0 := by
      field_simp at hc
      nlinarith
    rcases mul_eq_zero.mp hquad with h1 | h2
    · right; linarith
    · left; linarith
  have hex_θ : ∃ θ : ℝ, glRot θ • w = I2 := by
    rcases hrot_im θ0 (hrot_re θ0 (Or.inl rfl)) with h2 | hhalf
    · exact ⟨θ0, plane_ext (hrot_re θ0 (Or.inl rfl)) h2⟩
    · refine ⟨θ0 + Real.pi / 2, plane_ext (hrot_re _ (Or.inr rfl)) ?_⟩
      -- glRot (θ0 + π/2) = glRot (π/2) * glRot θ0, and glRot (π/2) sends (1/2)i to 2i
      have hmul : glRot (θ0 + Real.pi / 2) = glRot (Real.pi / 2) * glRot θ0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [glRot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
      rw [hmul, mul_smul]
      have hw0 : glRot θ0 • w = mkH 0 (1 / 2) (by positivity) :=
        plane_ext (hrot_re θ0 (Or.inl rfl)) hhalf
      rw [hw0]
      have hdet : (0 : ℝ) < (glRot (Real.pi / 2)).val.det := by
        simp [glRot, Matrix.det_fin_two_of]
      change ((glRot (Real.pi / 2) • mkH 0 (1 / 2) (by positivity) : Plane) : ℂ).im = 2
      rw [UpperHalfPlane.coe_smul]
      simp only [UpperHalfPlane.smulAux', UpperHalfPlane.σ, hdet, ↓reduceIte,
        UpperHalfPlane.num, UpperHalfPlane.denom, glRot, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Units.val_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const, Real.cos_pi_div_two, Real.sin_pi_div_two,
        mkH, UpperHalfPlane.coe_mk]
      norm_num [Complex.div_im, Complex.normSq_apply]
  obtain ⟨θ, hθ⟩ := hex_θ
  let rotIso : Plane ≃ᵢ Plane :=
    { toFun := fun z => glRot θ • z
      invFun := fun z => (glRot θ)⁻¹ • z
      left_inv := inv_smul_smul (glRot θ)
      right_inv := smul_inv_smul (glRot θ)
      isometry_toFun := glRot_isometry θ }
  let g2 : Plane ≃ᵢ Plane := g1.trans rotIso
  have hg2_I : g2 I = I := by
    change glRot θ • g1 I = I
    rw [hg1_I]; exact glRot_smul_I θ
  have hg2_I2 : g2 I2 = I2 := hθ
  -- Step 3: any isometry fixing I and I2 is id or reflectIso
  have hg2_im : ∀ z : Plane, (g2 z).im = z.im := fun z => by
    have h1 : Real.cosh (dist (g2 z) I) = Real.cosh (dist z I) := by
      have h0 := g2.dist_eq z I
      rw [hg2_I] at h0
      rw [h0]
    have h2 : Real.cosh (dist (g2 z) I2) = Real.cosh (dist z I2) := by
      have h0 := g2.dist_eq z I2
      rw [hg2_I2] at h0
      rw [h0]
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at h1 h2
    simp only [I, I2, UpperHalfPlane.I_re, UpperHalfPlane.I_im, mkH_re, mkH_im] at h1 h2
    have hz1 : 0 < z.im := z.im_pos
    have hz2 : 0 < (g2 z).im := (g2 z).im_pos
    field_simp at h1 h2
    nlinarith
  have hg2_re_sq : ∀ z : Plane, (g2 z).re ^ 2 = z.re ^ 2 := fun z => by
    have h1 : Real.cosh (dist (g2 z) I) = Real.cosh (dist z I) := by
      have h0 := g2.dist_eq z I
      rw [hg2_I] at h0
      rw [h0]
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hg2_im z] at h1
    simp only [I, UpperHalfPlane.I_re, UpperHalfPlane.I_im] at h1
    have hz1 : 0 < z.im := z.im_pos
    field_simp at h1
    nlinarith
  let z0 : Plane := mkH 1 1 one_pos
  have hz0_re : (g2 z0).re = 1 ∨ (g2 z0).re = -1 := by
    have h0 := hg2_re_sq z0
    have h1 : z0.re = 1 := rfl
    rw [h1, one_pow] at h0
    have h2 : ((g2 z0).re - 1) * ((g2 z0).re + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linarith
    · right; linarith
  rcases hz0_re with hpos | hneg
  · have hg2_id : ∀ z, g2 z = z := fun z => by
      have hz0_fix : g2 z0 = z0 := plane_ext hpos (by simpa [z0] using hg2_im z0)
      have hc : Real.cosh (dist (g2 z) z0) = Real.cosh (dist z z0) := by
        have h0 := g2.dist_eq z z0
        rw [hz0_fix] at h0
        rw [h0]
      rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hg2_im z] at hc
      simp only [z0, mkH_re, mkH_im] at hc
      have hz1 : 0 < z.im := z.im_pos
      have hsq := hg2_re_sq z
      field_simp at hc
      exact plane_ext (by nlinarith) (hg2_im z)
    refine ⟨(glRot θ * M1)⁻¹, fun z => ?_⟩
    have h : (glRot θ * M1) • g z = z := by
      rw [mul_smul, ← hg1_eq z]
      change g2 z = z
      exact hg2_id z
    exact eq_inv_smul_iff.mpr h
  · have hg2_ref : ∀ z, g2 z = glReflect • z := fun z => by
      have hz0_ref : g2 z0 = mkH (-1) 1 one_pos :=
        plane_ext hneg (by simpa [z0] using hg2_im z0)
      have hc : Real.cosh (dist (g2 z) (g2 z0)) = Real.cosh (dist z z0) := by
        rw [g2.dist_eq]
      rw [hz0_ref, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hg2_im z] at hc
      simp only [z0, mkH_re, mkH_im] at hc
      have hz1 : 0 < z.im := z.im_pos
      have hsq := hg2_re_sq z
      field_simp at hc
      rw [glReflect_smul]
      exact plane_ext (by rw [reflectIso_re]; nlinarith) (by rw [reflectIso_im]; exact hg2_im z)
    refine ⟨(glRot θ * M1)⁻¹ * glReflect, fun z => ?_⟩
    have h : (glRot θ * M1) • g z = glReflect • z := by
      rw [mul_smul, ← hg1_eq z]
      change g2 z = glReflect • z
      exact hg2_ref z
    rw [mul_smul]; exact eq_inv_smul_iff.mpr h

lemma isometryEquiv_measurePreserving (g : Plane ≃ᵢ Plane) :
    MeasurePreserving g volume volume := by
  obtain ⟨M, hM⟩ := exists_gl2_eq g
  have hfun : (g : Plane → Plane) = (M • ·) := funext hM
  rw [hfun]
  exact measurePreserving_smul M volume

lemma isometryEquiv_volume_image (g : Plane ≃ᵢ Plane) (s : Set Plane) :
    volume (g '' s) = volume s := by
  obtain ⟨M, hM⟩ := exists_gl2_eq g
  have himg : g '' s = M • s := by
    ext z; simp only [mem_image, Set.mem_smul_set, hM]
  rw [himg]
  exact MeasureTheory.measure_smul (μ := volume) M s

lemma isometryEquiv_volume_real_image (g : Plane ≃ᵢ Plane) (s : Set Plane) :
    volume.real (g '' s) = volume.real s := by
  simp only [Measure.real, isometryEquiv_volume_image]

/-! ### Section 2: The 14-gon with rational angles and rational area -/

noncomputable def phi : ℝ := Real.pi / 6
noncomputable def psi : ℝ := 33 * Real.pi / 80
noncomputable def y0 : ℝ := 11 / 10

lemma sin_seven_pi_80_bounds :
    271 / 1000 < Real.sin (7 * Real.pi / 80) ∧ Real.sin (7 * Real.pi / 80) < 272 / 1000 := by
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  set t := 7 * Real.pi / 80
  have ht1 : (0.27488 : ℝ) < t := by dsimp [t]; linarith
  have ht2 : t < (0.27490 : ℝ) := by dsimp [t]; linarith
  have habs : |t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hb := Real.sin_bound habs
  rw [abs_le] at hb
  have hat : |t| = t := abs_of_pos (by linarith)
  rw [hat] at hb
  have h3l : (0.27488 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht1.le 3
  have h3u : t ^ 3 ≤ (0.27490 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht2.le 3
  have h5u : t ^ 5 ≤ (0.27490 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  norm_num at h3l h3u h5u ht1 ht2 ⊢
  constructor <;> linarith [hb.1, hb.2]

lemma cos_seven_pi_80_bounds :
    962 / 1000 < Real.cos (7 * Real.pi / 80) ∧ Real.cos (7 * Real.pi / 80) < 963 / 1000 := by
  have hs := sin_seven_pi_80_bounds
  have hc : 0 < Real.cos (7 * Real.pi / 80) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 := Real.cos_sq_add_sin_sq (7 * Real.pi / 80)
  constructor <;> nlinarith [hs.1, hs.2]

lemma sin_psi_eq : Real.sin psi = Real.cos (7 * Real.pi / 80) := by
  have h : psi = Real.pi / 2 - 7 * Real.pi / 80 := by unfold psi; ring
  rw [h, Real.sin_pi_div_two_sub]

lemma cos_psi_eq : Real.cos psi = Real.sin (7 * Real.pi / 80) := by
  have h : psi = Real.pi / 2 - 7 * Real.pi / 80 := by unfold psi; ring
  rw [h, Real.cos_pi_div_two_sub]

lemma sin_psi_bounds : 962 / 1000 < Real.sin psi ∧ Real.sin psi < 963 / 1000 := by
  rw [sin_psi_eq]; exact cos_seven_pi_80_bounds

lemma cos_psi_bounds : 271 / 1000 < Real.cos psi ∧ Real.cos psi < 272 / 1000 := by
  rw [cos_psi_eq]; exact sin_seven_pi_80_bounds

lemma sin_phi_div_two_bounds :
    2586 / 10000 < Real.sin (phi / 2) ∧ Real.sin (phi / 2) < 2590 / 10000 := by
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ht : phi / 2 = Real.pi / 12 := by unfold phi; ring
  rw [ht]
  set t := Real.pi / 12
  have ht1 : (0.26179 : ℝ) < t := by dsimp [t]; linarith
  have ht2 : t < (0.26181 : ℝ) := by dsimp [t]; linarith
  have habs : |t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hb := Real.sin_bound habs
  rw [abs_le] at hb
  have hat : |t| = t := abs_of_pos (by linarith)
  rw [hat] at hb
  have h3l : (0.26179 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht1.le 3
  have h3u : t ^ 3 ≤ (0.26181 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) ht2.le 3
  have h5u : t ^ 5 ≤ (0.26181 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht2.le 5
  norm_num at h3l h3u h5u ht1 ht2 ⊢
  constructor <;> linarith [hb.1, hb.2]

lemma cos_phi_div_two_bounds :
    9658 / 10000 < Real.cos (phi / 2) ∧ Real.cos (phi / 2) < 9661 / 10000 := by
  have hs := sin_phi_div_two_bounds
  have hc : 0 < Real.cos (phi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by unfold phi; linarith [Real.pi_pos], by unfold phi; linarith [Real.pi_pos]⟩
  have h1 := Real.cos_sq_add_sin_sq (phi / 2)
  constructor <;> nlinarith [hs.1, hs.2]

lemma one_lt_cosh_halfB_val : 1 < Real.cos (phi / 2) / Real.sin psi := by
  have h1 := cos_phi_div_two_bounds.1
  have h2 := sin_psi_bounds.2
  have hpos : 0 < Real.sin psi := by linarith [sin_psi_bounds.1]
  rw [one_lt_div hpos]; linarith

lemma one_lt_cosh_hNotch_val : 1 < Real.cos psi / Real.sin (phi / 2) := by
  have h1 := cos_psi_bounds.1
  have h2 := sin_phi_div_two_bounds.2
  have hpos : 0 < Real.sin (phi / 2) := by linarith [sin_phi_div_two_bounds.1]
  rw [one_lt_div hpos]; linarith

noncomputable def halfB : ℝ := Real.arcosh (Real.cos (phi / 2) / Real.sin psi)
noncomputable def hNotch : ℝ := Real.arcosh (Real.cos psi / Real.sin (phi / 2))

lemma cosh_halfB : Real.cosh halfB = Real.cos (phi / 2) / Real.sin psi :=
  Real.cosh_arcosh one_lt_cosh_halfB_val.le

lemma cosh_hNotch : Real.cosh hNotch = Real.cos psi / Real.sin (phi / 2) :=
  Real.cosh_arcosh one_lt_cosh_hNotch_val.le

lemma halfB_pos : 0 < halfB := by
  by_contra h
  push_neg at h
  have h0 : halfB = 0 := le_antisymm h (Real.arcosh_nonneg one_lt_cosh_halfB_val.le)
  have := cosh_halfB
  rw [h0, Real.cosh_zero] at this
  linarith [one_lt_cosh_halfB_val]

lemma hNotch_pos : 0 < hNotch := by
  by_contra h
  push_neg at h
  have h0 : hNotch = 0 := le_antisymm h (Real.arcosh_nonneg one_lt_cosh_hNotch_val.le)
  have := cosh_hNotch
  rw [h0, Real.cosh_zero] at this
  linarith [one_lt_cosh_hNotch_val]

lemma cosh_halfB_bounds : 1002 / 1000 < Real.cosh halfB ∧ Real.cosh halfB < 1005 / 1000 := by
  rw [cosh_halfB]
  have h1 := cos_phi_div_two_bounds
  have h2 := sin_psi_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma cosh_hNotch_bounds : 1046 / 1000 < Real.cosh hNotch ∧ Real.cosh hNotch < 1052 / 1000 := by
  rw [cosh_hNotch]
  have h1 := cos_psi_bounds
  have h2 := sin_phi_div_two_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma sinh_halfB_bounds : 6 / 100 < Real.sinh halfB ∧ Real.sinh halfB < 11 / 100 := by
  have hpos : 0 < Real.sinh halfB := Real.sinh_pos_iff.mpr halfB_pos
  have hsq : Real.sinh halfB ^ 2 = Real.cosh halfB ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq halfB]
  have hc := cosh_halfB_bounds
  constructor <;> nlinarith

lemma sinh_hNotch_bounds : 30 / 100 < Real.sinh hNotch ∧ Real.sinh hNotch < 33 / 100 := by
  have hpos : 0 < Real.sinh hNotch := Real.sinh_pos_iff.mpr hNotch_pos
  have hsq : Real.sinh hNotch ^ 2 = Real.cosh hNotch ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq hNotch]
  have hc := cosh_hNotch_bounds
  constructor <;> nlinarith

lemma tanh_hNotch_bounds : 28 / 100 < Real.tanh hNotch ∧ Real.tanh hNotch < 32 / 100 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hs := sinh_hNotch_bounds
  have hc := cosh_hNotch_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma exp_halfB_bounds : 106 / 100 < Real.exp halfB ∧ Real.exp halfB < 112 / 100 := by
  rw [← Real.sinh_add_cosh]
  constructor <;> linarith [sinh_halfB_bounds, cosh_halfB_bounds]

lemma exp_neg_halfB_bounds : 89 / 100 < Real.exp (-halfB) ∧ Real.exp (-halfB) < 95 / 100 := by
  rw [Real.exp_neg]
  have he := exp_halfB_bounds
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (by linarith)]; exact he.2.trans (by norm_num)
  · rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith

/-! ### The Mobius map `M0` taking semicircle `(1, √2)` to the imaginary axis -/

noncomputable def M0 : SL(2, ℝ) := semiSL2 1 (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos)
noncomputable def M0Iso : Plane ≃ᵢ Plane := sl2Iso M0

lemma mob_alg (a b s d : ℝ) (hs : s ^ 2 = 2) (hd : a ^ 2 + b ^ 2 = d) (hdp : 0 < d) :
    (s ^ 2 - ((1 + s - 2 * s * a / d) - 1) ^ 2 - (2 * s * b / d) ^ 2) /
      ((1 + s - (1 + s - 2 * s * a / d)) ^ 2 + (2 * s * b / d) ^ 2) = a - 1 ∧
    2 * s * (2 * s * b / d) /
      ((1 + s - (1 + s - 2 * s * a / d)) ^ 2 + (2 * s * b / d) ^ 2) = b := by
  have hne : d ≠ 0 := hdp.ne'
  have e : 4 * 2 * d / d ^ 2 = 8 / d := by
    rw [div_eq_div_iff (by positivity) hne]; ring
  have hD : (1 + s - (1 + s - 2 * s * a / d)) ^ 2 + (2 * s * b / d) ^ 2 = 8 / d := by
    have h1 : (1 + s - (1 + s - 2 * s * a / d)) ^ 2 + (2 * s * b / d) ^ 2 =
        4 * s ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 := by ring
    rw [h1, hs, hd, e]
  have h8 : 8 / d ≠ 0 := by positivity
  rw [hD]
  constructor
  · rw [div_eq_iff h8]
    have h2 : s ^ 2 - ((1 + s - 2 * s * a / d) - 1) ^ 2 - (2 * s * b / d) ^ 2 =
        4 * s ^ 2 * a / d - 4 * s ^ 2 * (a ^ 2 + b ^ 2) / d ^ 2 := by ring
    rw [h2, hs, hd, e]; ring
  · rw [div_eq_iff h8]
    have h2 : 2 * s * (2 * s * b / d) = 4 * s ^ 2 * b / d := by ring
    rw [h2, hs]; ring

lemma M0Iso_symm_re_im (w : Plane) :
    let d := (w.re + 1) ^ 2 + w.im ^ 2
    (M0Iso.symm w).re = 1 + Real.sqrt 2 - 2 * Real.sqrt 2 * (w.re + 1) / d ∧
    (M0Iso.symm w).im = 2 * Real.sqrt 2 * w.im / d := by
  intro d
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hd_pos : 0 < d := by
    have : 0 < w.im ^ 2 := sq_pos_of_pos w.im_pos; positivity
  have h1 : 0 < 2 * Real.sqrt 2 * w.im / d := by positivity
  let z : Plane := mkH (1 + Real.sqrt 2 - 2 * Real.sqrt 2 * (w.re + 1) / d)
    (2 * Real.sqrt 2 * w.im / d) h1
  have hMz : M0Iso z = w := by
    obtain ⟨hre, him⟩ := semiSL2_apply_re_im 1 (Real.sqrt 2) hs2 z
    apply plane_ext
    · change ((semiSL2 1 (Real.sqrt 2) hs2) • z).re = w.re
      rw [hre]
      exact (mob_alg (w.re + 1) w.im (Real.sqrt 2) d hs2_sq rfl hd_pos).1.trans (by ring)
    · change ((semiSL2 1 (Real.sqrt 2) hs2) • z).im = w.im
      rw [him]
      exact (mob_alg (w.re + 1) w.im (Real.sqrt 2) d hs2_sq rfl hd_pos).2
  have hsymm : M0Iso.symm w = z := by
    rw [← hMz, M0Iso.symm_apply_apply]
  rw [hsymm]
  exact ⟨rfl, rfl⟩

/-! ### The notch vertices in the w-plane and in `Plane` -/

noncomputable def w1 : Plane := mkH 0 (y0 * Real.exp (-halfB)) (by unfold y0; positivity)
noncomputable def w2 : Plane := mkH 0 (y0 * Real.exp halfB) (by unfold y0; positivity)
noncomputable def wq : Plane :=
  mkH (-y0 * Real.tanh hNotch) (y0 / Real.cosh hNotch)
    (by unfold y0; exact div_pos (by norm_num) (Real.cosh_pos _))

noncomputable def u1 : Plane := M0Iso.symm w1
noncomputable def q1 : Plane := M0Iso.symm wq
noncomputable def u2 : Plane := M0Iso.symm w2

lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma u1_on_C0 : (u1.re - 1) ^ 2 + u1.im ^ 2 = 2 := by
  obtain ⟨hre, him⟩ := M0Iso_symm_re_im w1
  change u1.re = _ at hre
  change u1.im = _ at him
  rw [hre, him]
  simp only [w1, mkH_re, mkH_im, zero_add, one_pow]
  have hd : 0 < 1 + (y0 * Real.exp (-halfB)) ^ 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  nlinarith [hs2]

lemma u2_on_C0 : (u2.re - 1) ^ 2 + u2.im ^ 2 = 2 := by
  obtain ⟨hre, him⟩ := M0Iso_symm_re_im w2
  change u2.re = _ at hre
  change u2.im = _ at him
  rw [hre, him]
  simp only [w2, mkH_re, mkH_im, zero_add, one_pow]
  have hd : 0 < 1 + (y0 * Real.exp halfB) ^ 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  nlinarith [hs2]

lemma u1_re_bounds : 9 / 10 < u1.re ∧ u1.re < 11 / 10 := by
  obtain ⟨hre, _⟩ := M0Iso_symm_re_im w1
  change u1.re = _ at hre
  rw [hre]
  simp only [w1, mkH_re, mkH_im, zero_add, one_pow]
  have he := exp_neg_halfB_bounds
  have hs := sqrt_two_bounds
  have hy1 : (968 / 1000 : ℝ) < y0 * Real.exp (-halfB) := by unfold y0; linarith
  have hy2 : y0 * Real.exp (-halfB) < (1045 / 1000 : ℝ) := by unfold y0; linarith
  have hd1 : (193 / 100 : ℝ) < 1 + (y0 * Real.exp (-halfB)) ^ 2 := by nlinarith
  have hd2 : 1 + (y0 * Real.exp (-halfB)) ^ 2 < (210 / 100 : ℝ) := by nlinarith
  have hdpos : 0 < 1 + (y0 * Real.exp (-halfB)) ^ 2 := by linarith
  constructor
  · have : 2 * Real.sqrt 2 * 1 / (1 + (y0 * Real.exp (-halfB)) ^ 2) < 15 / 10 := by
      rw [div_lt_iff₀ hdpos]; nlinarith
    linarith
  · have : 132 / 100 < 2 * Real.sqrt 2 * 1 / (1 + (y0 * Real.exp (-halfB)) ^ 2) := by
      rw [lt_div_iff₀ hdpos]; nlinarith
    linarith

lemma u2_re_bounds : 121 / 100 < u2.re ∧ u2.re < 15 / 10 := by
  obtain ⟨hre, _⟩ := M0Iso_symm_re_im w2
  change u2.re = _ at hre
  rw [hre]
  simp only [w2, mkH_re, mkH_im, zero_add, one_pow]
  have he := exp_halfB_bounds
  have hs := sqrt_two_bounds
  have hy1 : (1166 / 1000 : ℝ) < y0 * Real.exp halfB := by unfold y0; linarith
  have hy2 : y0 * Real.exp halfB < (124 / 100 : ℝ) := by unfold y0; linarith
  have hd1 : (2359 / 1000 : ℝ) < 1 + (y0 * Real.exp halfB) ^ 2 := by nlinarith
  have hd2 : 1 + (y0 * Real.exp halfB) ^ 2 < (254 / 100 : ℝ) := by nlinarith
  have hdpos : 0 < 1 + (y0 * Real.exp halfB) ^ 2 := by linarith
  constructor
  · have : 2 * Real.sqrt 2 * 1 / (1 + (y0 * Real.exp halfB) ^ 2) < 120 / 100 := by
      rw [div_lt_iff₀ hdpos]; nlinarith
    linarith
  · have : 111 / 100 < 2 * Real.sqrt 2 * 1 / (1 + (y0 * Real.exp halfB) ^ 2) := by
      rw [lt_div_iff₀ hdpos]; nlinarith
    linarith

lemma q1_bounds :
    11 / 10 < q1.re ∧ q1.re < 121 / 100 ∧ 15 / 10 < q1.im ∧ q1.im < 199 / 100 := by
  obtain ⟨hre, him⟩ := M0Iso_symm_re_im wq
  change q1.re = _ at hre
  change q1.im = _ at him
  have hnorm : wq.re ^ 2 + wq.im ^ 2 = y0 ^ 2 := by
    simp only [wq, mkH_re, mkH_im]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq hNotch
    field_simp
    nlinarith
  have hd_eq : (wq.re + 1) ^ 2 + wq.im ^ 2 = 1 + y0 ^ 2 + 2 * wq.re := by linarith
  rw [hd_eq] at hre him
  have hth := tanh_hNotch_bounds
  have hch := cosh_hNotch_bounds
  have hs := sqrt_two_bounds
  have hwre1 : (-352 / 1000 : ℝ) < wq.re := by
    simp only [wq, mkH_re]; unfold y0; linarith
  have hwre2 : wq.re < (-308 / 1000 : ℝ) := by
    simp only [wq, mkH_re]; unfold y0; linarith
  have hwim1 : (1045 / 1000 : ℝ) < wq.im := by
    simp only [wq, mkH_im]; unfold y0
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hwim2 : wq.im < (1052 / 1000 : ℝ) := by
    simp only [wq, mkH_im]; unfold y0
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hd1 : (1506 / 1000 : ℝ) < 1 + y0 ^ 2 + 2 * wq.re := by unfold y0; linarith
  have hd2 : 1 + y0 ^ 2 + 2 * wq.re < (1594 / 1000 : ℝ) := by unfold y0; linarith
  have hdpos : 0 < 1 + y0 ^ 2 + 2 * wq.re := by linarith
  have hre_simp : q1.re = 1 + Real.sqrt 2 * (y0 ^ 2 - 1) / (1 + y0 ^ 2 + 2 * wq.re) := by
    rw [hre]; field_simp; ring
  rw [hre_simp, him]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 1 / 10 < Real.sqrt 2 * (y0 ^ 2 - 1) / (1 + y0 ^ 2 + 2 * wq.re) := by
      rw [lt_div_iff₀ hdpos]; unfold y0; nlinarith
    linarith
  · have : Real.sqrt 2 * (y0 ^ 2 - 1) / (1 + y0 ^ 2 + 2 * wq.re) < 21 / 100 := by
      rw [div_lt_iff₀ hdpos]; unfold y0; nlinarith
    linarith
  · rw [lt_div_iff₀ hdpos]; nlinarith
  · rw [div_lt_iff₀ hdpos]; nlinarith

lemma u1_im_bounds : 13 / 10 < u1.im ∧ u1.im ^ 2 ≤ 2 := by
  have h0 := u1_on_C0
  have hr := u1_re_bounds
  have hp := u1.im_pos
  constructor <;> nlinarith

lemma u2_im_bounds : 13 / 10 < u2.im ∧ u2.im ^ 2 ≤ 2 := by
  have h0 := u2_on_C0
  have hr := u2_re_bounds
  have hp := u2.im_pos
  constructor <;> nlinarith

lemma notch_re_order : 0 < u1.re ∧ u1.re < q1.re ∧ q1.re < u2.re ∧ u2.re < 2 := by
  have h1 := u1_re_bounds
  have h2 := q1_bounds
  have h3 := u2_re_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

noncomputable def c1 : ℝ :=
  (q1.re ^ 2 + q1.im ^ 2 - u1.re ^ 2 - u1.im ^ 2) / (2 * (q1.re - u1.re))

noncomputable def R1 : ℝ := Real.sqrt ((u1.re - c1) ^ 2 + u1.im ^ 2)

noncomputable def c2 : ℝ :=
  (u2.re ^ 2 + u2.im ^ 2 - q1.re ^ 2 - q1.im ^ 2) / (2 * (u2.re - q1.re))

noncomputable def R2 : ℝ := Real.sqrt ((q1.re - c2) ^ 2 + q1.im ^ 2)

lemma R1_pos : 0 < R1 := Real.sqrt_pos.mpr (by have := u1.im_pos; positivity)
lemma R2_pos : 0 < R2 := Real.sqrt_pos.mpr (by have := q1.im_pos; positivity)

lemma u1_on_C1 : (u1.re - c1) ^ 2 + u1.im ^ 2 = R1 ^ 2 :=
  (Real.sq_sqrt (by positivity)).symm

lemma q1_on_C1 : (q1.re - c1) ^ 2 + q1.im ^ 2 = R1 ^ 2 := by
  rw [← u1_on_C1]
  have hne : q1.re - u1.re ≠ 0 := by linarith [notch_re_order.2.1]
  unfold c1
  field_simp
  ring

lemma q1_on_C2 : (q1.re - c2) ^ 2 + q1.im ^ 2 = R2 ^ 2 :=
  (Real.sq_sqrt (by positivity)).symm

lemma u2_on_C2 : (u2.re - c2) ^ 2 + u2.im ^ 2 = R2 ^ 2 := by
  rw [← q1_on_C2]
  have hne : u2.re - q1.re ≠ 0 := by linarith [notch_re_order.2.2.1]
  unfold c2
  field_simp
  ring

lemma q1_re_lt_c1 : q1.re < c1 := by
  unfold c1
  have hpos : 0 < 2 * (q1.re - u1.re) := by linarith [notch_re_order.2.1]
  rw [lt_div_iff₀ hpos]
  have h1 := u1_re_bounds
  have h2 := q1_bounds
  have h3 := u1_im_bounds
  nlinarith

lemma c2_lt_q1_re : c2 < q1.re := by
  unfold c2
  have hpos : 0 < 2 * (u2.re - q1.re) := by linarith [notch_re_order.2.2.1]
  rw [div_lt_iff₀ hpos]
  have h2 := q1_bounds
  have h3 := u2_im_bounds
  have h4 := u2_re_bounds
  have h5 : (u2.re - q1.re) ^ 2 < 17 / 100 := by nlinarith [notch_re_order.2.2.1]
  have h6 : 225 / 100 < q1.im ^ 2 := by nlinarith
  nlinarith

/-! ### The piecewise semicircle boundary function `yBot02`, `yBot`, `yTop`, and polygon `P` -/

noncomputable def yBot02 (x : ℝ) : ℝ :=
  if x ≤ u1.re then Real.sqrt (2 - (x - 1) ^ 2)
  else if x ≤ q1.re then Real.sqrt (R1 ^ 2 - (x - c1) ^ 2)
  else if x ≤ u2.re then Real.sqrt (R2 ^ 2 - (x - c2) ^ 2)
  else Real.sqrt (2 - (x - 1) ^ 2)

noncomputable def yBot (x : ℝ) : ℝ :=
  yBot02 (x - 2 * ⌊x / 2⌋)

noncomputable def yTop (x : ℝ) : ℝ :=
  2 * yBot (x / 2)

lemma yBot02_at_zero : yBot02 0 = 1 := by
  unfold yBot02
  rw [if_pos notch_re_order.1.le]
  norm_num

lemma yBot02_at_two : yBot02 2 = 1 := by
  unfold yBot02
  have h := notch_re_order
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  norm_num

lemma yBot02_at_u1 : yBot02 u1.re = u1.im := by
  unfold yBot02
  rw [if_pos le_rfl]
  have h : 2 - (u1.re - 1) ^ 2 = u1.im ^ 2 := by linarith [u1_on_C0]
  rw [h, Real.sqrt_sq u1.im_pos.le]

lemma yBot02_at_q1 : yBot02 q1.re = q1.im := by
  unfold yBot02
  rw [if_neg (not_le.mpr notch_re_order.2.1), if_pos le_rfl]
  have h : R1 ^ 2 - (q1.re - c1) ^ 2 = q1.im ^ 2 := by linarith [q1_on_C1]
  rw [h, Real.sqrt_sq q1.im_pos.le]

lemma yBot02_at_u2 : yBot02 u2.re = u2.im := by
  unfold yBot02
  have h := notch_re_order
  rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
  have hsq : R2 ^ 2 - (u2.re - c2) ^ 2 = u2.im ^ 2 := by linarith [u2_on_C2]
  rw [hsq, Real.sqrt_sq u2.im_pos.le]

lemma yBot02_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    1 ≤ yBot02 x ∧ yBot02 x ≤ q1.im := by
  have ho := notch_re_order
  have hq := q1_bounds
  unfold yBot02
  split_ifs with h1 h2 h3
  · constructor
    · rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    · rw [Real.sqrt_le_left (by linarith)]; nlinarith
  · have hc1 := q1_re_lt_c1
    have hu1 := u1_on_C1
    have hq1 := q1_on_C1
    have hrad1 : u1.im ^ 2 ≤ R1 ^ 2 - (x - c1) ^ 2 := by nlinarith
    have hrad2 : R1 ^ 2 - (x - c1) ^ 2 ≤ q1.im ^ 2 := by nlinarith
    constructor
    · rw [Real.le_sqrt (by norm_num) (by nlinarith [u1_im_bounds.1])]
      nlinarith [u1_im_bounds.1]
    · rw [Real.sqrt_le_left (by linarith)]; exact hrad2
  · have hc2 := c2_lt_q1_re
    have hq2 := q1_on_C2
    have hu2 := u2_on_C2
    have hrad1 : u2.im ^ 2 ≤ R2 ^ 2 - (x - c2) ^ 2 := by nlinarith
    have hrad2 : R2 ^ 2 - (x - c2) ^ 2 ≤ q1.im ^ 2 := by nlinarith
    constructor
    · rw [Real.le_sqrt (by norm_num) (by nlinarith [u2_im_bounds.1])]
      nlinarith [u2_im_bounds.1]
    · rw [Real.sqrt_le_left (by linarith)]; exact hrad2
  · constructor
    · rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    · rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma yBot_periodic (x : ℝ) : yBot (x + 2) = yBot x := by
  unfold yBot
  have h : (x + 2) / 2 = x / 2 + 1 := by ring
  rw [h, Int.floor_add_one]
  push_cast
  congr 1; ring

lemma yBot_eq_on_02 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : yBot x = yBot02 x := by
  rcases eq_or_lt_of_le hx2 with rfl | hlt
  · unfold yBot
    have hfl : ⌊(2 : ℝ) / 2⌋ = 1 := by norm_num
    rw [hfl]; norm_num [yBot02_at_zero, yBot02_at_two]
  · unfold yBot
    have hfl : ⌊x / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl]; simp

lemma yBot_eq_on_24 {x : ℝ} (hx2 : 2 ≤ x) (hx4 : x ≤ 4) : yBot x = yBot02 (x - 2) := by
  have h := yBot_periodic (x - 2)
  rw [sub_add_cancel] at h
  rw [h, yBot_eq_on_02 (by linarith) (by linarith)]

lemma yBot_bounds (x : ℝ) : 1 ≤ yBot x ∧ yBot x ≤ q1.im := by
  unfold yBot
  have h1 : 0 ≤ x - 2 * ⌊x / 2⌋ := by
    have := Int.floor_le (x / 2); linarith
  have h2 : x - 2 * ⌊x / 2⌋ ≤ 2 := by
    have := Int.lt_floor_add_one (x / 2); linarith
  exact yBot02_bounds h1 h2

lemma yBot_lt_yTop (x : ℝ) : yBot x < yTop x := by
  have h1 := (yBot_bounds x).2
  have h2 := (yBot_bounds (x / 2)).1
  have hq := q1_bounds.2.2.2
  unfold yTop
  linarith

lemma yBot02_continuousOn : ContinuousOn yBot02 (Icc 0 2) := by
  have h1 : ContinuousOn (fun x => Real.sqrt (2 - (x - 1) ^ 2)) (Icc 0 2) := by fun_prop
  have h2 : ContinuousOn (fun x => Real.sqrt (R1 ^ 2 - (x - c1) ^ 2)) (Icc 0 2) := by fun_prop
  have h3 : ContinuousOn (fun x => Real.sqrt (R2 ^ 2 - (x - c2) ^ 2)) (Icc 0 2) := by fun_prop
  have ho := notch_re_order
  have heq_u1 : Real.sqrt (2 - (u1.re - 1) ^ 2) = Real.sqrt (R1 ^ 2 - (u1.re - c1) ^ 2) := by
    congr 1; linarith [u1_on_C0, u1_on_C1]
  have heq_q1 : Real.sqrt (R1 ^ 2 - (q1.re - c1) ^ 2) = Real.sqrt (R2 ^ 2 - (q1.re - c2) ^ 2) := by
    congr 1; linarith [q1_on_C1, q1_on_C2]
  have heq_u2 : Real.sqrt (R2 ^ 2 - (u2.re - c2) ^ 2) = Real.sqrt (2 - (u2.re - 1) ^ 2) := by
    congr 1; linarith [u2_on_C2, u2_on_C0]
  have hstep1 : ContinuousOn
      (fun x => if x ≤ u2.re then Real.sqrt (R2 ^ 2 - (x - c2) ^ 2)
                else Real.sqrt (2 - (x - 1) ^ 2)) (Icc 0 2) := by
    refine ContinuousOn.if ?_ (h3.mono inter_subset_left) (h1.mono inter_subset_left)
    intro x hx
    have hxeq : x = u2.re := by
      have hfr : frontier {y : ℝ | y ≤ u2.re} = {u2.re} := by
        simpa [Iic] using frontier_Iic (a := u2.re)
      simpa [hfr] using hx.2
    rw [hxeq, heq_u2]
  have hstep2 : ContinuousOn
      (fun x => if x ≤ q1.re then Real.sqrt (R1 ^ 2 - (x - c1) ^ 2)
                else if x ≤ u2.re then Real.sqrt (R2 ^ 2 - (x - c2) ^ 2)
                else Real.sqrt (2 - (x - 1) ^ 2)) (Icc 0 2) := by
    refine ContinuousOn.if ?_ (h2.mono inter_subset_left) (hstep1.mono inter_subset_left)
    intro x hx
    have hxeq : x = q1.re := by
      have hfr : frontier {y : ℝ | y ≤ q1.re} = {q1.re} := by
        simpa [Iic] using frontier_Iic (a := q1.re)
      simpa [hfr] using hx.2
    rw [hxeq, if_pos ho.2.2.1.le, heq_q1]
  refine ContinuousOn.if ?_ (h1.mono inter_subset_left) (hstep2.mono inter_subset_left)
  intro x hx
  have hxeq : x = u1.re := by
    have hfr : frontier {y : ℝ | y ≤ u1.re} = {u1.re} := by
      simpa [Iic] using frontier_Iic (a := u1.re)
    simpa [hfr] using hx.2
  rw [hxeq, if_pos ho.2.1.le, heq_u1]

lemma yBot_continuous : Continuous yBot := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x / 2⌋
  have hshift : ∀ y, yBot y = yBot (y - 2 * k) := fun y => by
    have hper : ∀ (n : ℤ) (z : ℝ), yBot (z + 2 * n) = yBot z := by
      intro n z
      unfold yBot
      have hdiv : (z + 2 * n) / 2 = z / 2 + n := by ring
      rw [hdiv, Int.floor_add_intCast]
      push_cast; congr 1; ring
    have := hper k (y - 2 * k)
    rw [sub_add_cancel] at this
    exact this
  have hcomp : ContinuousAt yBot x ↔ ContinuousAt (fun y => yBot (y - 2 * k)) x := by
    rw [← (funext hshift : yBot = fun y => yBot (y - 2 * k))]
  rw [hcomp]
  have h0 : 0 ≤ x - 2 * k := by have := Int.floor_le (x / 2); linarith
  have h2 : x - 2 * k < 2 := by have := Int.lt_floor_add_one (x / 2); linarith
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · -- x - 2*k = 0: check continuity at 0 using [0, 2] on the right and [-2, 0] on the left
    have hright : ContinuousWithinAt yBot (Ici 0) 0 := by
      have hsub : Icc (0 : ℝ) 2 ∈ nhdsWithin (0 : ℝ) (Ici 0) :=
        Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 2)
      exact ((yBot02_continuousOn 0 ⟨le_rfl, by norm_num⟩).congr
        (fun y hy => yBot_eq_on_02 hy.1 hy.2) (yBot_eq_on_02 le_rfl (by norm_num))).mono_of_mem_nhdsWithin hsub
    have hleft : ContinuousWithinAt yBot (Iic 0) 0 := by
      have hsub : Icc (-2 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Iic 0) :=
        Icc_mem_nhdsLE (by norm_num : (-2 : ℝ) < 0)
      have hc : ContinuousOn (fun y => yBot02 (y + 2)) (Icc (-2) 0) :=
        yBot02_continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have heq : EqOn yBot (fun y => yBot02 (y + 2)) (Icc (-2) 0) := fun y hy => by
        rw [← yBot_periodic y, yBot_eq_on_02 (by linarith [hy.1]) (by linarith [hy.2])]
      exact ((hc 0 ⟨by norm_num, le_rfl⟩).congr heq (heq ⟨by norm_num, le_rfl⟩)).mono_of_mem_nhdsWithin hsub
    have hcont0 : ContinuousAt yBot 0 := continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    have hsub_cont : ContinuousAt (fun y : ℝ => y - 2 * k) x :=
      continuousAt_id.sub continuousAt_const
    exact hcont0.comp_of_eq hsub_cont hzero.symm
  · have hmem : Icc (0 : ℝ) 2 ∈ nhds (x - 2 * k) := Icc_mem_nhds hpos h2
    have hcont_pt : ContinuousAt yBot (x - 2 * k) :=
      ((yBot02_continuousOn (x - 2 * k) ⟨hpos.le, h2.le⟩).congr
        (fun y hy => yBot_eq_on_02 hy.1 hy.2)
        (yBot_eq_on_02 hpos.le h2.le)).continuousAt hmem
    exact ContinuousAt.comp (g := yBot) (f := fun y : ℝ => y - 2 * (k : ℝ)) hcont_pt (by fun_prop)

lemma yTop_continuous : Continuous yTop := by
  unfold yTop
  exact continuous_const.mul (yBot_continuous.comp (continuous_id.div_const 2))

/-! ### The polygon `P` and its 14 vertices `v` -/

def P : Set Plane :=
  {z : Plane | 0 ≤ z.re ∧ z.re ≤ 4 ∧ yBot z.re ≤ z.im ∧ z.im ≤ yTop z.re}

noncomputable def v : Fin 14 → Plane
  | ⟨0, _⟩  => mkH 0 1 one_pos
  | ⟨1, _⟩  => u1
  | ⟨2, _⟩  => q1
  | ⟨3, _⟩  => u2
  | ⟨4, _⟩  => mkH 2 1 one_pos
  | ⟨5, _⟩  => shiftIso 2 u1
  | ⟨6, _⟩  => shiftIso 2 q1
  | ⟨7, _⟩  => shiftIso 2 u2
  | ⟨8, _⟩  => mkH 4 1 one_pos
  | ⟨9, _⟩  => mkH 4 2 two_pos
  | ⟨10, _⟩ => scaleIso 2 two_pos u2
  | ⟨11, _⟩ => scaleIso 2 two_pos q1
  | ⟨12, _⟩ => scaleIso 2 two_pos u1
  | ⟨13, _⟩ => mkH 0 2 two_pos

set_option maxHeartbeats 4000000 in
lemma v_injective : Function.Injective v := by
  intro i j hij
  have hre : (v i).re = (v j).re := congr_arg UpperHalfPlane.re hij
  have him : (v i).im = (v j).im := congr_arg UpperHalfPlane.im hij
  have ho := notch_re_order
  have hu1 := u1_im_bounds
  have hu2 := u2_im_bounds
  have hq := q1_bounds
  have hu1b : u1.im < 3 / 2 := by nlinarith [hu1.1, hu1.2]
  have hu2b : u2.im < 3 / 2 := by nlinarith [hu2.1, hu2.2]
  have hr1 := u1_re_bounds
  have hr2 := u2_re_bounds
  fin_cases i <;> fin_cases j <;>
    simp [v, shiftIso_re, shiftIso_im, scaleIso_re, scaleIso_im] at hre him ⊢ <;>
    try linarith

/-! ### Section 3: `IsPolygon v P` and rational `smallerAngle` -/

lemma interior_P :
    interior P = {z : Plane | 0 < z.re ∧ z.re < 4 ∧ yBot z.re < z.im ∧ z.im < yTop z.re} := by
  let U : Set Plane := {z : Plane | 0 < z.re ∧ z.re < 4 ∧ yBot z.re < z.im ∧ z.im < yTop z.re}
  have hU_open : IsOpen U := by
    have hre : Continuous (fun z : Plane => z.re) := UpperHalfPlane.continuous_re
    have him : Continuous (fun z : Plane => z.im) := UpperHalfPlane.continuous_im
    have h1 : IsOpen {z : Plane | 0 < z.re} := isOpen_lt continuous_const hre
    have h2 : IsOpen {z : Plane | z.re < 4} := isOpen_lt hre continuous_const
    have h3 : IsOpen {z : Plane | yBot z.re < z.im} := isOpen_lt (yBot_continuous.comp hre) him
    have h4 : IsOpen {z : Plane | z.im < yTop z.re} := isOpen_lt him (yTop_continuous.comp hre)
    exact h1.inter (h2.inter (h3.inter h4))
  have hU_sub : U ⊆ P := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  apply subset_antisymm
  · intro z hz
    have hmem : P ∈ nhds z := mem_interior_iff_mem_nhds.mp hz
    have hcoe : ((↑) : Plane → ℂ) '' P ∈ nhds (z : ℂ) := by
      have hopen := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap
      obtain ⟨V, hVP, hVo, hzV⟩ := mem_interior.mp hz
      exact mem_nhds_iff.mpr ⟨(↑) '' V, image_mono hVP, hopen V hVo, mem_image_of_mem _ hzV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hcoe
    have hε' : 0 < min (ε / 2) (z.im / 2) := lt_min (by linarith) (by linarith [z.im_pos])
    set δ := min (ε / 2) (z.im / 2)
    have hmk : ∀ dx dy : ℝ, ∀ hxy : dx ^ 2 + dy ^ 2 < δ ^ 2,
        mkH (z.re + dx) (z.im + dy) (by
          have : |dy| < δ := by
            exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg dx]) hε'.le
          have hle : δ ≤ z.im / 2 := min_le_right _ _
          linarith [(abs_lt.mp this).1]) ∈ P := by
      intro dx dy hxy
      have hdist : dist (⟨z.re + dx, z.im + dy⟩ : ℂ) (z : ℂ) < ε := by
        rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hε]
        have hsq : Complex.normSq (⟨z.re + dx, z.im + dy⟩ - (z : ℂ)) = dx ^ 2 + dy ^ 2 := by
          simp [Complex.normSq_apply]; ring
        rw [hsq]
        have hle : δ ≤ ε / 2 := min_le_left _ _
        nlinarith
      obtain ⟨w, hwP, hw_eq⟩ := hball hdist
      have hyy : 0 < z.im + dy := by
        have h1 : w.im = z.im + dy := congr_arg Complex.im hw_eq
        linarith [w.im_pos]
      have : w = mkH (z.re + dx) (z.im + dy) hyy := by
        apply plane_ext
        · exact congr_arg Complex.re hw_eq
        · exact congr_arg Complex.im hw_eq
      rwa [← this]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hmk (-δ / 2) 0 (by nlinarith)
      simp only [P, mem_setOf_eq, mkH_re] at h; linarith
    · have h := hmk (δ / 2) 0 (by nlinarith)
      simp only [P, mem_setOf_eq, mkH_re] at h; linarith
    · have h := hmk 0 (-δ / 2) (by nlinarith)
      simp only [P, mem_setOf_eq, mkH_re, mkH_im, add_zero] at h; linarith
    · have h := hmk 0 (δ / 2) (by nlinarith)
      simp only [P, mem_setOf_eq, mkH_re, mkH_im, add_zero] at h; linarith
  · exact interior_maximal hU_sub hU_open

lemma P_isClosed : IsClosed P := by
  have hre : Continuous (fun z : Plane => z.re) := UpperHalfPlane.continuous_re
  have him : Continuous (fun z : Plane => z.im) := UpperHalfPlane.continuous_im
  have h1 : IsClosed {z : Plane | 0 ≤ z.re} := isClosed_le continuous_const hre
  have h2 : IsClosed {z : Plane | z.re ≤ 4} := isClosed_le hre continuous_const
  have h3 : IsClosed {z : Plane | yBot z.re ≤ z.im} := isClosed_le (yBot_continuous.comp hre) him
  have h4 : IsClosed {z : Plane | z.im ≤ yTop z.re} := isClosed_le him (yTop_continuous.comp hre)
  exact h1.inter (h2.inter (h3.inter h4))

lemma P_isCompact : IsCompact P := by
  have hcoe : ((↑) : Plane → ℂ) '' P ⊆ Metric.closedBall (⟨2, 2⟩ : ℂ) 5 := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [Metric.mem_closedBall, Complex.dist_eq]
    have h1 := hz.1
    have h2 := hz.2.1
    have h3 : 1 ≤ z.im := le_trans (yBot_bounds z.re).1 hz.2.2.1
    have h4 : z.im ≤ 4 := by
      have := (yBot_bounds (z.re / 2)).2
      have hq := q1_bounds.2.2.2
      have h5 : z.im ≤ yTop z.re := hz.2.2.2
      unfold yTop at h5
      linarith
    rw [Complex.norm_def, Real.sqrt_le_left (by norm_num)]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith
  have hbd : Bornology.IsBounded P := by
    refine Metric.isBounded_iff_subset_closedBall (mkH 2 2 two_pos) |>.mpr ⟨10, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall]
    have h1 := hz.1
    have h2 := hz.2.1
    have h3 : 1 ≤ z.im := le_trans (yBot_bounds z.re).1 hz.2.2.1
    have h4 : z.im ≤ 4 := by
      have := (yBot_bounds (z.re / 2)).2
      have hq := q1_bounds.2.2.2
      have h5 : z.im ≤ yTop z.re := hz.2.2.2
      unfold yTop at h5
      linarith
    have hc : Real.cosh (dist z (mkH 2 2 two_pos)) ≤ Real.cosh 10 := by
      rw [UpperHalfPlane.cosh_dist']
      simp only [mkH_re, mkH_im]
      have hnum : ((z.re - 2) ^ 2 + z.im ^ 2 + 2 ^ 2) / (2 * z.im * 2) ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hcosh10 : (6 : ℝ) ≤ Real.cosh 10 := by
        rw [Real.cosh_eq]
        have hexp : (12 : ℝ) ≤ Real.exp 10 := by
          have h5 := Real.add_one_le_exp (5 : ℝ)
          have h6 : Real.exp 10 = Real.exp 5 * Real.exp 5 := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        have hpos : 0 < Real.exp (-10) := Real.exp_pos _
        linarith
      linarith
    have h7 := Real.cosh_le_cosh.mp hc
    rw [abs_of_nonneg dist_nonneg, abs_of_pos (by norm_num)] at h7
    exact h7
  exact Metric.isCompact_of_isClosed_isBounded P_isClosed hbd

lemma P_interior_nonempty : (interior P).Nonempty := by
  rw [interior_P]
  refine ⟨mkH 2 2 two_pos, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [mkH_re, mkH_im]
    rw [yBot_eq_on_02 (by norm_num) le_rfl, yBot02_at_two]; norm_num
  · simp only [mkH_re, mkH_im, yTop]
    norm_num
    rw [yBot_eq_on_02 (by norm_num) (by norm_num)]
    unfold yBot02
    have h1 := u1_re_bounds
    have h2 := q1_bounds
    have h3 := u2_re_bounds
    split_ifs with ha hb hc
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · have : 13 / 10 < u1.im := u1_im_bounds.1
      have hc1 := q1_re_lt_c1
      have hrad : u1.im ^ 2 ≤ R1 ^ 2 - (1 - c1) ^ 2 := by nlinarith [u1_on_C1, q1_on_C1]
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    · linarith
    · linarith

lemma cont_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (⟨f t, g t⟩ : ℂ)) := by
  have h : (fun t => (⟨f t, g t⟩ : ℂ)) = fun t => (f t : ℂ) + (g t : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp
  rw [h]; fun_prop

lemma P_eq_closure_interior : P = closure (interior P) := by
  apply subset_antisymm
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- move slightly toward (2, (yBot + yTop)/2)
    have hgap : yBot z.re < yTop z.re := yBot_lt_yTop z.re
    have hcont : Continuous (fun t : ℝ =>
        (⟨(1 - t) * z.re + t * 2,
          (1 - t) * z.im + t * ((yBot ((1 - t) * z.re + t * 2) + yTop ((1 - t) * z.re + t * 2)) / 2)⟩ : ℂ)) := by
      have hx : Continuous (fun t : ℝ => (1 - t) * z.re + t * 2) := by fun_prop
      have hy : Continuous (fun t : ℝ => (1 - t) * z.im +
          t * ((yBot ((1 - t) * z.re + t * 2) + yTop ((1 - t) * z.re + t * 2)) / 2)) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul (((yBot_continuous.comp hx).add (yTop_continuous.comp hx)).div_const 2))
      exact cont_mk hx hy
    -- simpler: pick t in (0, 1) small enough that the point is in interior P and within ε of z
    have hpos_mid : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 < (1 - t) * z.re + t * 2 ∧ (1 - t) * z.re + t * 2 < 4 := fun t ht => by
      constructor <;> nlinarith [hz.1, hz.2.1, ht.1, ht.2]
    -- At t → 0, x(t) = (1-t)z.re + 2t → z.re, so y(t) = ... wait: if z.im = yBot z.re,
    -- yBot(x(t)) could increase faster than t if we are not careful!
    -- Instead, move ONLY in y first when 0 < z.re < 4, or pick x(t) so close to z.re that
    -- yBot(x(t)) < (yBot(z.re) + yTop(z.re))/2 < yTop(x(t))!
    -- Even better: for ANY t ∈ (0, 1], let x_t = (1-t)z.re + 2t, and let
    -- y_t = max (min z.im (yTop x_t - δ)) (yBot x_t + δ) — or just convex combination of
    -- z.im (clamped into [yBot x_t, yTop x_t]) and (yBot x_t + yTop x_t)/2!
    let x_of : ℝ → ℝ := fun t => (1 - t) * z.re + t * 2
    let y_clamp : ℝ → ℝ := fun t => max (yBot (x_of t)) (min (yTop (x_of t)) z.im)
    let y_of : ℝ → ℝ := fun t => (1 - t) * y_clamp t + t * ((yBot (x_of t) + yTop (x_of t)) / 2)
    have hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y_of t := fun t ht => by
      have h1 : 1 ≤ yBot (x_of t) := (yBot_bounds _).1
      have h2 : yBot (x_of t) < yTop (x_of t) := yBot_lt_yTop _
      have h3 : 1 ≤ y_clamp t := le_max_of_le_left h1
      dsimp [y_of]; nlinarith [ht.1, ht.2]
    have hpt_at_0 : x_of 0 = z.re ∧ y_of 0 = z.im := by
      refine ⟨by simp [x_of], ?_⟩
      simp only [y_of, sub_zero, one_mul, zero_mul, add_zero, y_clamp, x_of, mul_zero, add_zero]
      rw [min_eq_right hz.2.2.2, max_eq_right hz.2.2.1]
    have hcont_x : Continuous x_of := by unfold x_of; fun_prop
    have hcont_yc : Continuous y_clamp :=
      (yBot_continuous.comp hcont_x).max ((yTop_continuous.comp hcont_x).min continuous_const)
    have hcont_y : Continuous y_of :=
      ((continuous_const.sub continuous_id).mul hcont_yc).add
        (continuous_id.mul (((yBot_continuous.comp hcont_x).add (yTop_continuous.comp hcont_x)).div_const 2))
    -- Near t = 0, (x_of t, y_of t) is close to z in ℂ, hence in ℍ!
    have hcont_dist : ContinuousAt (fun t => dist (⟨x_of t, y_of t⟩ : ℂ) (z : ℂ)) 0 :=
      (cont_mk hcont_x hcont_y).continuousAt.dist continuousAt_const
    have hdist0 : dist (⟨x_of 0, y_of 0⟩ : ℂ) (z : ℂ) = 0 := by
      rw [hpt_at_0.1, hpt_at_0.2]; exact dist_eq_zero.mpr (Complex.ext rfl rfl)
    have hδ_pos : 0 < z.im * (1 - Real.exp (-ε)) := by
      have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have := z.im_pos
      nlinarith
    have hmem_nhds : {t : ℝ | dist (⟨x_of t, y_of t⟩ : ℂ) (z : ℂ) < z.im * (1 - Real.exp (-ε))} ∈ nhds (0 : ℝ) :=
      hcont_dist.eventually (Iio_mem_nhds (lt_of_eq_of_lt hdist0 hδ_pos))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    let t := min (r / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_in : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith)
    let w : Plane := mkH (x_of t) (y_of t) (hy_pos t ⟨ht0.le, ht1.le⟩)
    refine ⟨w, ?_, ?_⟩
    · rw [interior_P]
      have hx := hpos_mid t ⟨ht0, ht1⟩
      have hgap_t : yBot (x_of t) < yTop (x_of t) := yBot_lt_yTop (x_of t)
      have hyc1 : yBot (x_of t) ≤ y_clamp t := le_max_left _ _
      have hyc2 : y_clamp t ≤ yTop (x_of t) := max_le hgap_t.le (min_le_left _ _)
      refine ⟨hx.1, hx.2, ?_, ?_⟩
      · simp only [w, mkH_re, mkH_im, y_of]; nlinarith
      · simp only [w, mkH_re, mkH_im, y_of]; nlinarith
    · rw [dist_comm]
      by_contra hge
      push_neg at hge
      have h1 : z.im * (1 - Real.exp (-ε)) ≤ z.im * (1 - Real.exp (-dist w z)) := by
        have : Real.exp (-dist w z) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [z.im_pos]
      have h2 := UpperHalfPlane.le_dist_coe w z
      have h3 : dist (w : ℂ) (z : ℂ) < z.im * (1 - Real.exp (-ε)) := hball ht_in
      linarith
  · exact P_isClosed.closure_subset_iff.mpr interior_subset

/-! ### Explicit descriptions of the 14 sides and `IsPolygon v P` -/

lemma side_0 : side v ⟨0, by decide⟩ =
    {z : Plane | 0 ≤ z.re ∧ z.re ≤ u1.re ∧ z.im = yBot z.re} := by
  have h0 : (v ⟨0, by decide⟩).re = 0 := rfl
  have h1 : (v ⟨1, by decide⟩).re = u1.re := rfl
  have hnext : nextVertex (⟨0, by decide⟩ : Fin 14) = ⟨1, by decide⟩ := by decide
  rw [side, hnext]
  have hc0 : ((v ⟨0, by decide⟩).re - 1) ^ 2 + (v ⟨0, by decide⟩).im ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt two_pos.le]; norm_num [v]
  have hc1 : (u1.re - 1) ^ 2 + u1.im ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0
  change OMA.S_mo_335492.segment (v ⟨0, by decide⟩) u1 = _
  rw [segment_semicircle (Real.sqrt_pos.mpr two_pos) hc0 hc1 notch_re_order.1.le]
  ext z
  simp only [mem_setOf_eq, v, mkH_re, Real.sq_sqrt two_pos.le]
  constructor
  · rintro ⟨hsq, hlo, hhi⟩
    refine ⟨hlo, hhi, ?_⟩
    rw [yBot_eq_on_02 hlo (hhi.trans (notch_re_order.2.1.trans (notch_re_order.2.2.1.trans notch_re_order.2.2.2)).le)]
    unfold yBot02
    rw [if_pos hhi]
    have : 2 - (z.re - 1) ^ 2 = z.im ^ 2 := by linarith
    rw [this, Real.sqrt_sq z.im_pos.le]
  · rintro ⟨hlo, hhi, him⟩
    rw [yBot_eq_on_02 hlo (hhi.trans (notch_re_order.2.1.trans (notch_re_order.2.2.1.trans notch_re_order.2.2.2)).le)] at him
    unfold yBot02 at him
    rw [if_pos hhi] at him
    have hnn : 0 ≤ 2 - (z.re - 1) ^ 2 := by
      have := notch_re_order; nlinarith
    have hsq : z.im ^ 2 = 2 - (z.re - 1) ^ 2 := by rw [him, Real.sq_sqrt hnn]
    exact ⟨by linarith, hlo, hhi⟩

lemma side_1 : side v ⟨1, by decide⟩ =
    {z : Plane | u1.re ≤ z.re ∧ z.re ≤ q1.re ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨1, by decide⟩ : Fin 14) = ⟨2, by decide⟩ := by decide
  rw [side, hnext]
  change segment u1 q1 = _
  rw [segment_semicircle R1_pos u1_on_C1 q1_on_C1 notch_re_order.2.1.le]
  ext z
  simp only [mem_setOf_eq]
  have ho := notch_re_order
  constructor
  · rintro ⟨hsq, hlo, hhi⟩
    refine ⟨hlo, hhi, ?_⟩
    rw [yBot_eq_on_02 (by linarith) (by linarith)]
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_u1]
      have : z.im ^ 2 = u1.im ^ 2 := by rw [← heq] at hsq; linarith [u1_on_C1]
      nlinarith [z.im_pos, u1.im_pos]
    · unfold yBot02
      rw [if_neg (not_le.mpr hgt), if_pos hhi]
      have : R1 ^ 2 - (z.re - c1) ^ 2 = z.im ^ 2 := by linarith
      rw [this, Real.sqrt_sq z.im_pos.le]
  · rintro ⟨hlo, hhi, him⟩
    rw [yBot_eq_on_02 (by linarith) (by linarith)] at him
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_u1] at him
      exact ⟨by rw [← heq, him]; exact u1_on_C1, hlo, hhi⟩
    · unfold yBot02 at him
      rw [if_neg (not_le.mpr hgt), if_pos hhi] at him
      have hnn : 0 ≤ R1 ^ 2 - (z.re - c1) ^ 2 := by
        have := q1_re_lt_c1; nlinarith [u1_on_C1, q1_on_C1, u1.im_pos]
      have hsq : z.im ^ 2 = R1 ^ 2 - (z.re - c1) ^ 2 := by rw [him, Real.sq_sqrt hnn]
      exact ⟨by linarith, hlo, hhi⟩

lemma side_2 : side v ⟨2, by decide⟩ =
    {z : Plane | q1.re ≤ z.re ∧ z.re ≤ u2.re ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨2, by decide⟩ : Fin 14) = ⟨3, by decide⟩ := by decide
  rw [side, hnext]
  change segment q1 u2 = _
  rw [segment_semicircle R2_pos q1_on_C2 u2_on_C2 notch_re_order.2.2.1.le]
  ext z
  simp only [mem_setOf_eq]
  have ho := notch_re_order
  constructor
  · rintro ⟨hsq, hlo, hhi⟩
    refine ⟨hlo, hhi, ?_⟩
    rw [yBot_eq_on_02 (by linarith) (by linarith)]
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_q1]
      have : z.im ^ 2 = q1.im ^ 2 := by rw [← heq] at hsq; linarith [q1_on_C2]
      nlinarith [z.im_pos, q1.im_pos]
    · unfold yBot02
      rw [if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos hhi]
      have : R2 ^ 2 - (z.re - c2) ^ 2 = z.im ^ 2 := by linarith
      rw [this, Real.sqrt_sq z.im_pos.le]
  · rintro ⟨hlo, hhi, him⟩
    rw [yBot_eq_on_02 (by linarith) (by linarith)] at him
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_q1] at him
      exact ⟨by rw [← heq, him]; exact q1_on_C2, hlo, hhi⟩
    · unfold yBot02 at him
      rw [if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos hhi] at him
      have hnn : 0 ≤ R2 ^ 2 - (z.re - c2) ^ 2 := by
        have := c2_lt_q1_re; nlinarith [q1_on_C2, u2_on_C2, u2.im_pos]
      have hsq : z.im ^ 2 = R2 ^ 2 - (z.re - c2) ^ 2 := by rw [him, Real.sq_sqrt hnn]
      exact ⟨by linarith, hlo, hhi⟩

lemma side_3 : side v ⟨3, by decide⟩ =
    {z : Plane | u2.re ≤ z.re ∧ z.re ≤ 2 ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨3, by decide⟩ : Fin 14) = ⟨4, by decide⟩ := by decide
  rw [side, hnext]
  have hc0 : (u2.re - 1) ^ 2 + u2.im ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0
  have hc1 : ((v ⟨4, by decide⟩).re - 1) ^ 2 + (v ⟨4, by decide⟩).im ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt two_pos.le]; norm_num [v]
  change OMA.S_mo_335492.segment u2 (v ⟨4, by decide⟩) = _
  rw [segment_semicircle (Real.sqrt_pos.mpr two_pos) hc0 hc1 notch_re_order.2.2.2.le]
  ext z
  simp only [mem_setOf_eq, v, mkH_re, Real.sq_sqrt two_pos.le]
  have ho := notch_re_order
  constructor
  · rintro ⟨hsq, hlo, hhi⟩
    refine ⟨hlo, hhi, ?_⟩
    rw [yBot_eq_on_02 (by linarith) hhi]
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_u2]
      have : z.im ^ 2 = u2.im ^ 2 := by rw [← heq] at hsq; linarith [u2_on_C0]
      nlinarith [z.im_pos, u2.im_pos]
    · unfold yBot02
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt)]
      have : 2 - (z.re - 1) ^ 2 = z.im ^ 2 := by linarith
      rw [this, Real.sqrt_sq z.im_pos.le]
  · rintro ⟨hlo, hhi, him⟩
    rw [yBot_eq_on_02 (by linarith) hhi] at him
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq, yBot02_at_u2] at him
      exact ⟨by rw [← heq, him]; exact u2_on_C0, hlo, hhi⟩
    · unfold yBot02 at him
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt)] at him
      have hnn : 0 ≤ 2 - (z.re - 1) ^ 2 := by nlinarith
      have hsq : z.im ^ 2 = 2 - (z.re - 1) ^ 2 := by rw [him, Real.sq_sqrt hnn]
      exact ⟨by linarith, hlo, hhi⟩

lemma side_shift_helper {a b : ℝ} {x y : Plane}
    (h : segment x y = {z : Plane | a ≤ z.re ∧ z.re ≤ b ∧ z.im = yBot z.re}) :
    segment (shiftIso 2 x) (shiftIso 2 y) =
      {z : Plane | a + 2 ≤ z.re ∧ z.re ≤ b + 2 ∧ z.im = yBot z.re} := by
  rw [segment_map, h]
  ext z
  simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simp only [shiftIso_im, shiftIso_re]
    rw [add_comm 2 w.re, yBot_periodic, h3]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨shiftIso (-2) z, ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
    · simp only [shiftIso_im, shiftIso_re]
      have hper := yBot_periodic (-2 + z.re)
      have heq : -2 + z.re + 2 = z.re := by ring
      rw [heq] at hper
      rw [← hper, h3]
    · apply plane_ext <;> simp

lemma side_4 : side v ⟨4, by decide⟩ =
    {z : Plane | 2 ≤ z.re ∧ z.re ≤ u1.re + 2 ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨4, by decide⟩ : Fin 14) = ⟨5, by decide⟩ := by decide
  rw [side, hnext]
  have hv4 : v ⟨4, by decide⟩ = shiftIso 2 (v ⟨0, by decide⟩) := by
    apply plane_ext <;> simp [v]
  rw [hv4]
  have h := side_shift_helper (by simpa [side, nextVertex] using side_0)
  simpa [v] using h

lemma side_5 : side v ⟨5, by decide⟩ =
    {z : Plane | u1.re + 2 ≤ z.re ∧ z.re ≤ q1.re + 2 ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨5, by decide⟩ : Fin 14) = ⟨6, by decide⟩ := by decide
  rw [side, hnext]
  exact side_shift_helper (a := u1.re) (b := q1.re) (x := u1) (y := q1) side_1

lemma side_6 : side v ⟨6, by decide⟩ =
    {z : Plane | q1.re + 2 ≤ z.re ∧ z.re ≤ u2.re + 2 ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨6, by decide⟩ : Fin 14) = ⟨7, by decide⟩ := by decide
  rw [side, hnext]
  exact side_shift_helper (a := q1.re) (b := u2.re) (x := q1) (y := u2) side_2

lemma side_7 : side v ⟨7, by decide⟩ =
    {z : Plane | u2.re + 2 ≤ z.re ∧ z.re ≤ 4 ∧ z.im = yBot z.re} := by
  have hnext : nextVertex (⟨7, by decide⟩ : Fin 14) = ⟨8, by decide⟩ := by decide
  rw [side, hnext]
  have hv8 : v ⟨8, by decide⟩ = shiftIso 2 (v ⟨4, by decide⟩) := by
    apply plane_ext <;> simp [v] <;> norm_num
  rw [hv8]
  have h := side_shift_helper (a := u2.re) (b := 2) (x := u2) (y := mkH 2 1 one_pos) side_3
  rw [show (2 : ℝ) + 2 = 4 by norm_num] at h
  exact h

lemma side_8 : side v ⟨8, by decide⟩ =
    {z : Plane | z.re = 4 ∧ 1 ≤ z.im ∧ z.im ≤ 2} := by
  have hnext : nextVertex (⟨8, by decide⟩ : Fin 14) = ⟨9, by decide⟩ := by decide
  rw [side, hnext]
  exact segment_vertical (by simp [v]) (by simp [v])

lemma side_scale_helper {a b : ℝ} {x y : Plane}
    (h : segment x y = {z : Plane | a ≤ z.re ∧ z.re ≤ b ∧ z.im = yBot z.re}) :
    segment (scaleIso 2 two_pos y) (scaleIso 2 two_pos x) =
      {z : Plane | 2 * a ≤ z.re ∧ z.re ≤ 2 * b ∧ z.im = yTop z.re} := by
  rw [segment_comm, segment_map, h]
  ext z
  simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simp only [scaleIso_im, scaleIso_re, yTop]
    have : 2 * w.re / 2 = w.re := by ring
    rw [this, h3]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨scaleIso (1 / 2) (by norm_num) z, ⟨by simp; linarith, by simp; linarith, ?_⟩, ?_⟩
    · simp only [scaleIso_im, scaleIso_re]
      unfold yTop at h3
      have : 1 / 2 * z.re = z.re / 2 := by ring
      rw [this]; linarith
    · apply plane_ext <;> simp

lemma side_9 : side v ⟨9, by decide⟩ =
    {z : Plane | 2 * u2.re ≤ z.re ∧ z.re ≤ 4 ∧ z.im = yTop z.re} := by
  have hnext : nextVertex (⟨9, by decide⟩ : Fin 14) = ⟨10, by decide⟩ := by decide
  rw [side, hnext]
  have hv9 : v ⟨9, by decide⟩ = scaleIso 2 two_pos (v ⟨4, by decide⟩) := by
    apply plane_ext <;> simp [v] <;> norm_num
  rw [hv9]
  have h := side_scale_helper (a := u2.re) (b := 2) (x := u2) (y := mkH 2 1 one_pos) side_3
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h

lemma side_10 : side v ⟨10, by decide⟩ =
    {z : Plane | 2 * q1.re ≤ z.re ∧ z.re ≤ 2 * u2.re ∧ z.im = yTop z.re} := by
  have hnext : nextVertex (⟨10, by decide⟩ : Fin 14) = ⟨11, by decide⟩ := by decide
  rw [side, hnext]
  exact side_scale_helper (a := q1.re) (b := u2.re) (x := q1) (y := u2) side_2

lemma side_11 : side v ⟨11, by decide⟩ =
    {z : Plane | 2 * u1.re ≤ z.re ∧ z.re ≤ 2 * q1.re ∧ z.im = yTop z.re} := by
  have hnext : nextVertex (⟨11, by decide⟩ : Fin 14) = ⟨12, by decide⟩ := by decide
  rw [side, hnext]
  exact side_scale_helper (a := u1.re) (b := q1.re) (x := u1) (y := q1) side_1

lemma side_12 : side v ⟨12, by decide⟩ =
    {z : Plane | 0 ≤ z.re ∧ z.re ≤ 2 * u1.re ∧ z.im = yTop z.re} := by
  have hnext : nextVertex (⟨12, by decide⟩ : Fin 14) = ⟨13, by decide⟩ := by decide
  rw [side, hnext]
  have hv13 : v ⟨13, by decide⟩ = scaleIso 2 two_pos (v ⟨0, by decide⟩) := by
    apply plane_ext <;> simp [v]
  rw [hv13]
  have h := side_scale_helper (by simpa [side, nextVertex] using side_0)
  simpa [v] using h

lemma side_13 : side v ⟨13, by decide⟩ =
    {z : Plane | z.re = 0 ∧ 1 ≤ z.im ∧ z.im ≤ 2} := by
  have hnext : nextVertex (⟨13, by decide⟩ : Fin 14) = ⟨0, by decide⟩ := by decide
  rw [side, hnext, segment_comm]
  exact segment_vertical (by simp [v]) (by simp [v])

lemma yBot_zero : yBot 0 = 1 := by rw [yBot_eq_on_02 le_rfl (by norm_num), yBot02_at_zero]
lemma yBot_four : yBot 4 = 1 := by rw [yBot_eq_on_24 (by norm_num) le_rfl]; norm_num [yBot02_at_two]
lemma yTop_zero : yTop 0 = 2 := by unfold yTop; norm_num [yBot_zero]
lemma yTop_four : yTop 4 = 2 := by
  unfold yTop; norm_num [yBot_eq_on_02 (by norm_num : (0 : ℝ) ≤ 2) le_rfl, yBot02_at_two]

lemma frontier_P_eq : frontier P = ⋃ i : Fin 14, side v i := by
  rw [frontier, P_isClosed.closure_eq, interior_P]
  ext z
  simp only [mem_diff, P, mem_setOf_eq, mem_iUnion]
  have ho := notch_re_order
  constructor
  · rintro ⟨⟨hx0, hx4, hyb, hyt⟩, hnot⟩
    by_cases hre0 : z.re = 0
    · refine ⟨⟨13, by decide⟩, ?_⟩
      rw [side_13]; exact ⟨hre0, by rwa [hre0, yBot_zero] at hyb, by rwa [hre0, yTop_zero] at hyt⟩
    by_cases hre4 : z.re = 4
    · refine ⟨⟨8, by decide⟩, ?_⟩
      rw [side_8]; exact ⟨hre4, by rwa [hre4, yBot_four] at hyb, by rwa [hre4, yTop_four] at hyt⟩
    have hx0' : 0 < z.re := lt_of_le_of_ne hx0 (Ne.symm hre0)
    have hx4' : z.re < 4 := lt_of_le_of_ne hx4 hre4
    by_cases hyb_eq : z.im = yBot z.re
    · by_cases c0 : z.re ≤ u1.re
      · exact ⟨⟨0, by decide⟩, by rw [side_0]; exact ⟨hx0, c0, hyb_eq⟩⟩
      by_cases c1' : z.re ≤ q1.re
      · exact ⟨⟨1, by decide⟩, by rw [side_1]; exact ⟨le_of_not_ge c0, c1', hyb_eq⟩⟩
      by_cases c2' : z.re ≤ u2.re
      · exact ⟨⟨2, by decide⟩, by rw [side_2]; exact ⟨le_of_not_ge c1', c2', hyb_eq⟩⟩
      by_cases c3 : z.re ≤ 2
      · exact ⟨⟨3, by decide⟩, by rw [side_3]; exact ⟨le_of_not_ge c2', c3, hyb_eq⟩⟩
      by_cases c4 : z.re ≤ u1.re + 2
      · exact ⟨⟨4, by decide⟩, by rw [side_4]; exact ⟨le_of_not_ge c3, c4, hyb_eq⟩⟩
      by_cases c5 : z.re ≤ q1.re + 2
      · exact ⟨⟨5, by decide⟩, by rw [side_5]; exact ⟨le_of_not_ge c4, c5, hyb_eq⟩⟩
      by_cases c6 : z.re ≤ u2.re + 2
      · exact ⟨⟨6, by decide⟩, by rw [side_6]; exact ⟨le_of_not_ge c5, c6, hyb_eq⟩⟩
      exact ⟨⟨7, by decide⟩, by rw [side_7]; exact ⟨le_of_not_ge c6, hx4, hyb_eq⟩⟩
    · have hyt_eq : z.im = yTop z.re := by
        by_contra hne
        exact hnot ⟨hx0', hx4', lt_of_le_of_ne hyb (Ne.symm hyb_eq), lt_of_le_of_ne hyt hne⟩
      by_cases t0 : z.re ≤ 2 * u1.re
      · exact ⟨⟨12, by decide⟩, by rw [side_12]; exact ⟨hx0, t0, hyt_eq⟩⟩
      by_cases t1 : z.re ≤ 2 * q1.re
      · exact ⟨⟨11, by decide⟩, by rw [side_11]; exact ⟨le_of_not_ge t0, t1, hyt_eq⟩⟩
      by_cases t2 : z.re ≤ 2 * u2.re
      · exact ⟨⟨10, by decide⟩, by rw [side_10]; exact ⟨le_of_not_ge t1, t2, hyt_eq⟩⟩
      exact ⟨⟨9, by decide⟩, by rw [side_9]; exact ⟨le_of_not_ge t2, hx4, hyt_eq⟩⟩
  · rintro ⟨i, hi⟩
    have hlt := yBot_lt_yTop z.re
    fin_cases i
    · rw [side_0] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨hi.1, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_1] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_2] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_3] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_4] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_5] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_6] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_7] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, hi.2.1, hi.2.2.ge, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
    · rw [side_8] at hi; simp only [mem_setOf_eq] at hi
      exact ⟨⟨by linarith, by linarith, by rw [hi.1, yBot_four]; exact hi.2.1,
        by rw [hi.1, yTop_four]; exact hi.2.2⟩, fun h => by linarith [h.2.1]⟩
    · rw [side_9] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, hi.2.1, by linarith, hi.2.2.le⟩, fun h => by linarith [h.2.2.2]⟩
    · rw [side_10] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, by linarith, hi.2.2.le⟩, fun h => by linarith [h.2.2.2]⟩
    · rw [side_11] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨by linarith, by linarith, by linarith, hi.2.2.le⟩, fun h => by linarith [h.2.2.2]⟩
    · rw [side_12] at hi; simp only [mem_setOf_eq] at hi; exact ⟨⟨hi.1, by linarith, by linarith, hi.2.2.le⟩, fun h => by linarith [h.2.2.2]⟩
    · rw [side_13] at hi; simp only [mem_setOf_eq] at hi
      exact ⟨⟨by linarith, by linarith, by rw [hi.1, yBot_zero]; exact hi.2.1,
        by rw [hi.1, yTop_zero]; exact hi.2.2⟩, fun h => by linarith [h.1]⟩

lemma side_inter_subset :
    ∀ i j : Fin 14, i ≠ j → side v i ∩ side v j ⊆
      ({v i, v (nextVertex i)} : Set Plane) ∩ {v j, v (nextVertex j)} := by
  have ho := notch_re_order
  have hv5 : (v ⟨5, by decide⟩).re = u1.re + 2 := by
    change (shiftIso 2 u1).re = _; rw [shiftIso_re, add_comm]
  have hv6 : (v ⟨6, by decide⟩).re = q1.re + 2 := by
    change (shiftIso 2 q1).re = _; rw [shiftIso_re, add_comm]
  have hv7 : (v ⟨7, by decide⟩).re = u2.re + 2 := by
    change (shiftIso 2 u2).re = _; rw [shiftIso_re, add_comm]
  have hv10 : (v ⟨10, by decide⟩).re = 2 * u2.re := scaleIso_re 2 two_pos u2
  have hv11 : (v ⟨11, by decide⟩).re = 2 * q1.re := scaleIso_re 2 two_pos q1
  have hv12 : (v ⟨12, by decide⟩).re = 2 * u1.re := scaleIso_re 2 two_pos u1
  have hbot_side : ∀ i : Fin 14, i.val ≤ 7 →
      side v i = {z : Plane | (v i).re ≤ z.re ∧ z.re ≤ (v (nextVertex i)).re ∧ z.im = yBot z.re} := by
    intro i hi
    fin_cases i
    · exact side_0
    · exact side_1
    · exact side_2
    · exact side_3
    · have h := side_4; rw [← hv5] at h; exact h
    · have h := side_5; rw [← hv5, ← hv6] at h; exact h
    · have h := side_6; rw [← hv6, ← hv7] at h; exact h
    · have h := side_7; rw [← hv7] at h; exact h
    all_goals exact absurd hi (by decide)
  have htop_side : ∀ i : Fin 14, 9 ≤ i.val → i.val ≤ 12 →
      side v i = {z : Plane | (v (nextVertex i)).re ≤ z.re ∧ z.re ≤ (v i).re ∧ z.im = yTop z.re} := by
    intro i h1 h2
    fin_cases i
    iterate 9 exact absurd h1 (by decide)
    · have h := side_9; rw [← hv10] at h; exact h
    · have h := side_10; rw [← hv11, ← hv10] at h; exact h
    · have h := side_11; rw [← hv12, ← hv11] at h; exact h
    · have h := side_12; rw [← hv12] at h; exact h
    · exact absurd h2 (by decide)
  have hbot_mono : ∀ i j : Fin 14, i.val < j.val → j.val ≤ 8 → (v i).re < (v j).re := by
    intro i j hij hj
    have hstep : ∀ k : ℕ, (hk : k < 8) → (v ⟨k, by omega⟩).re < (v ⟨k + 1, by omega⟩).re := by
      intro k hk
      interval_cases k <;> simp [v] <;> linarith
    have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d ≤ 8) → d > 0 →
        (v ⟨k, by omega⟩).re < (v ⟨k + d, by omega⟩).re := by
      intro d
      induction d with
      | zero => intro _ _ hd; omega
      | succ d ih =>
        intro k hk _
        by_cases hd0 : d = 0
        · subst hd0; exact hstep k (by omega)
        · exact lt_trans (ih k (by omega) (by omega)) (hstep (k + d) (by omega))
    have h := hrec (j.val - i.val) i.val (by omega) (by omega)
    have e : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 14) = j :=
      Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
    rw [e] at h
    exact h
  have htop_anti : ∀ i j : Fin 14, 9 ≤ i.val → i.val < j.val → (v j).re < (v i).re := by
    intro i j hi hij
    have hstep : ∀ k : ℕ, (hk1 : 9 ≤ k) → (hk2 : k < 13) →
        (v ⟨k + 1, by omega⟩).re < (v ⟨k, by omega⟩).re := by
      intro k hk1 hk2
      interval_cases k <;> simp [v] <;> linarith
    have hrec : ∀ d : ℕ, ∀ k : ℕ, (hk1 : 9 ≤ k) → (hk2 : k + d ≤ 13) → d > 0 →
        (v ⟨k + d, by omega⟩).re < (v ⟨k, by omega⟩).re := by
      intro d
      induction d with
      | zero => intro _ _ _ hd; omega
      | succ d ih =>
        intro k hk1 hk2 _
        by_cases hd0 : d = 0
        · subst hd0; exact hstep k hk1 (by omega)
        · exact lt_trans (hstep (k + d) (by omega) (by omega)) (ih k hk1 (by omega) (by omega))
    have h := hrec (j.val - i.val) i.val hi (by omega) (by omega)
    have e : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 14) = j :=
      Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
    rw [e] at h
    exact h
  have hyu1 : yBot u1.re = u1.im := by
    rw [yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_u1]
  have hyq1 : yBot q1.re = q1.im := by
    rw [yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1]
  have hyu2 : yBot u2.re = u2.im := by
    rw [yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_u2]
  have hsh : ∀ w : Plane, yBot w.re = w.im → (shiftIso 2 w).im = yBot (shiftIso 2 w).re := by
    intro w hw
    rw [shiftIso_re, shiftIso_im, add_comm, yBot_periodic, hw]
  have hsc : ∀ w : Plane, yBot w.re = w.im →
      (scaleIso 2 two_pos w).im = yTop (scaleIso 2 two_pos w).re := by
    intro w hw
    rw [scaleIso_re, scaleIso_im]
    unfold yTop
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), hw]
  have hv_bot_im : ∀ i : Fin 14, i.val ≤ 8 → (v i).im = yBot (v i).re := by
    intro i hi
    fin_cases i
    · exact yBot_zero.symm
    · exact hyu1.symm
    · exact hyq1.symm
    · exact hyu2.symm
    · change (1 : ℝ) = yBot 2
      rw [yBot_eq_on_02 (by norm_num) le_rfl, yBot02_at_two]
    · exact hsh u1 hyu1
    · exact hsh q1 hyq1
    · exact hsh u2 hyu2
    · exact yBot_four.symm
    all_goals exact absurd hi (by decide)
  have hv_top_im : ∀ i : Fin 14, 9 ≤ i.val → (v i).im = yTop (v i).re := by
    intro i hi
    fin_cases i
    iterate 9 exact absurd hi (by decide)
    · exact yTop_four.symm
    · exact hsc u2 hyu2
    · exact hsc q1 hyq1
    · exact hsc u1 hyu1
    · exact yTop_zero.symm
  have hmain : ∀ i j : Fin 14, i.val < j.val → ∀ z, z ∈ side v i → z ∈ side v j →
      z ∈ ({v i, v (nextVertex i)} : Set Plane) ∧ z ∈ ({v j, v (nextVertex j)} : Set Plane) := by
    intro i j hij z hi hj
    have hlt := yBot_lt_yTop z.re
    by_cases hi7 : i.val ≤ 7
    · rw [hbot_side i hi7] at hi; simp only [mem_setOf_eq] at hi
      by_cases hj7 : j.val ≤ 7
      · rw [hbot_side j hj7] at hj; simp only [mem_setOf_eq] at hj
        have hni : (nextVertex i).val = i.val + 1 := by simp [nextVertex]; omega
        by_cases hne : i.val + 1 = j.val
        · have hnext_eq : nextVertex i = j := Fin.ext (by omega)
          rw [hnext_eq] at hi ⊢
          have hzeq : z = v j := plane_ext (by linarith) (by rw [hi.2.2, show z.re = (v j).re by linarith, hv_bot_im j (by omega)])
          simp [hzeq]
        · have := hbot_mono (nextVertex i) j (by omega) (by omega)
          linarith
      · by_cases hj8 : j.val = 8
        · have hj_eq : j = ⟨8, by decide⟩ := Fin.ext hj8
          subst hj_eq; rw [side_8] at hj; simp only [mem_setOf_eq] at hj
          have hi_eq : i.val = 7 := by
            by_contra hne
            have hlt8 := hbot_mono (nextVertex i) ⟨8, by decide⟩ (by simp [nextVertex]; omega) (by decide)
            have hv8 : (v ⟨8, by decide⟩).re = 4 := rfl
            rw [hv8] at hlt8; linarith
          have hi7' : i = ⟨7, by decide⟩ := Fin.ext hi_eq
          subst hi7'
          have hnext : nextVertex (⟨7, by decide⟩ : Fin 14) = ⟨8, by decide⟩ := by decide
          have hzeq : z = v ⟨8, by decide⟩ := plane_ext hj.1 (by rw [hi.2.2, hj.1, yBot_four]; rfl)
          exact ⟨Or.inr (by rw [hzeq, hnext]; rfl), Or.inl hzeq⟩
        · by_cases hj12 : j.val ≤ 12
          · rw [htop_side j (by omega) hj12] at hj; simp only [mem_setOf_eq] at hj; linarith
          · have hj_eq : j = ⟨13, by decide⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            subst hj_eq; rw [side_13] at hj; simp only [mem_setOf_eq] at hj
            have hi0 : i.val = 0 := by
              by_contra hne
              have hgt0 := hbot_mono ⟨0, by decide⟩ i (by dsimp; omega) (by omega)
              have hv0 : (v ⟨0, by decide⟩).re = 0 := rfl
              rw [hv0] at hgt0; linarith
            have hi0' : i = ⟨0, by decide⟩ := Fin.ext hi0
            subst hi0'
            have hnext : nextVertex (⟨13, by decide⟩ : Fin 14) = ⟨0, by decide⟩ := by decide
            have hzeq : z = v ⟨0, by decide⟩ := plane_ext hj.1 (by rw [hi.2.2, hj.1, yBot_zero]; rfl)
            exact ⟨Or.inl hzeq, Or.inr (by rw [hzeq, hnext]; rfl)⟩
    · by_cases hi8 : i.val = 8
      · have hi_eq : i = ⟨8, by decide⟩ := Fin.ext hi8
        subst hi_eq; rw [side_8] at hi; simp only [mem_setOf_eq] at hi
        by_cases hj12 : j.val ≤ 12
        · rw [htop_side j (by omega) hj12] at hj; simp only [mem_setOf_eq] at hj
          have hj9 : j.val = 9 := by
            by_contra hne
            have hlt4 := htop_anti ⟨9, by decide⟩ j (by decide) (by dsimp; omega)
            have hv9 : (v ⟨9, by decide⟩).re = 4 := rfl
            rw [hv9] at hlt4; linarith
          have hj9' : j = ⟨9, by decide⟩ := Fin.ext hj9
          subst hj9'
          have hnext : nextVertex (⟨8, by decide⟩ : Fin 14) = ⟨9, by decide⟩ := by decide
          have hzeq : z = v ⟨9, by decide⟩ := plane_ext hi.1 (by rw [hj.2.2, hi.1, yTop_four]; rfl)
          exact ⟨Or.inr (by rw [hzeq, hnext]; rfl), Or.inl hzeq⟩
        · have hj_eq : j = ⟨13, by decide⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          subst hj_eq; rw [side_13] at hj; simp only [mem_setOf_eq] at hj; linarith
      · rw [htop_side i (by omega) (by omega)] at hi; simp only [mem_setOf_eq] at hi
        by_cases hj12 : j.val ≤ 12
        · rw [htop_side j (by omega) hj12] at hj; simp only [mem_setOf_eq] at hj
          have hni : (nextVertex i).val = i.val + 1 := by simp [nextVertex]; omega
          by_cases hne : i.val + 1 = j.val
          · have hnext_eq : nextVertex i = j := Fin.ext (by omega)
            rw [hnext_eq] at hi ⊢
            have hzeq : z = v j := plane_ext (by linarith) (by rw [hi.2.2, show z.re = (v j).re by linarith, hv_top_im j (by omega)])
            exact ⟨Or.inr (by rw [hzeq]; rfl), Or.inl hzeq⟩
          · have := htop_anti (nextVertex i) j (by omega) (by omega)
            linarith
        · have hj_eq : j = ⟨13, by decide⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          subst hj_eq; rw [side_13] at hj; simp only [mem_setOf_eq] at hj
          have hi12 : i.val = 12 := by
            by_contra hne
            have hgt0 := htop_anti (nextVertex i) ⟨13, by decide⟩ (by simp [nextVertex]; omega) (by simp [nextVertex]; omega)
            have hv13 : (v ⟨13, by decide⟩).re = 0 := rfl
            rw [hv13] at hgt0; linarith
          have hi12' : i = ⟨12, by decide⟩ := Fin.ext hi12
          subst hi12'
          have hnext : nextVertex (⟨12, by decide⟩ : Fin 14) = ⟨13, by decide⟩ := by decide
          have hzeq : z = v ⟨13, by decide⟩ := plane_ext hj.1 (by rw [hi.2.2, hj.1, yTop_zero]; rfl)
          exact ⟨Or.inr (by rw [hzeq, hnext]; rfl), Or.inl hzeq⟩
  intro i j hij z ⟨hi, hj⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hmain i j hlt z hi hj
  · exact (hmain j i hgt z hj hi).symm

lemma P_isPolygon : IsPolygon v P :=
  ⟨by norm_num, v_injective, P_isCompact, P_interior_nonempty,
    P_eq_closure_interior, frontier_P_eq, side_inter_subset⟩

/-! ### All 14 interior angles are rational in units of π -/

lemma smallerAngle_comm (a b c : Plane) : smallerAngle a b c = smallerAngle c b a := by
  simp only [smallerAngle, dist_comm a c, mul_comm]

lemma angle_wq : smallerAngle w1 wq w2 = phi := by
  have hnorm : wq.re ^ 2 + wq.im ^ 2 = y0 ^ 2 := by
    simp only [wq, mkH_re, mkH_im]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq hNotch
    field_simp; nlinarith
  have hc1 : Real.cosh (dist wq w1) = Real.cosh hNotch * Real.cosh halfB := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [w1, mkH_re, mkH_im, sub_zero]
    have h1 : wq.re ^ 2 + wq.im ^ 2 + (y0 * Real.exp (-halfB)) ^ 2 =
        y0 ^ 2 * (1 + Real.exp (-halfB) ^ 2) := by linarith
    rw [h1]
    simp only [wq, mkH_im]
    have hy0 : y0 ≠ 0 := by unfold y0; norm_num
    have hch : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp (-halfB) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.cosh_eq halfB]
    have hinv : Real.exp halfB = (Real.exp (-halfB))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    field_simp
  have hc2 : Real.cosh (dist wq w2) = Real.cosh hNotch * Real.cosh halfB := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [w2, mkH_re, mkH_im, sub_zero]
    have h1 : wq.re ^ 2 + wq.im ^ 2 + (y0 * Real.exp halfB) ^ 2 =
        y0 ^ 2 * (1 + Real.exp halfB ^ 2) := by linarith
    rw [h1]
    simp only [wq, mkH_im]
    have hy0 : y0 ≠ 0 := by unfold y0; norm_num
    have hch : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp halfB ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.cosh_eq halfB, Real.exp_neg]
    field_simp
    ring
  have hc12 : Real.cosh (dist w1 w2) = 2 * Real.cosh halfB ^ 2 - 1 := by
    have hd : dist w1 w2 = 2 * halfB := by
      rw [UpperHalfPlane.dist_of_re_eq (by simp [w1, w2]), Real.dist_eq]
      simp only [w1, w2, mkH_im]
      rw [Real.log_mul (by unfold y0; norm_num) (Real.exp_pos _).ne',
        Real.log_mul (by unfold y0; norm_num) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      have : Real.log y0 + -halfB - (Real.log y0 + halfB) = -(2 * halfB) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith [halfB_pos])]
    rw [hd, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq halfB]
  have hs_sq : Real.sinh (dist wq w1) ^ 2 = (Real.cosh hNotch * Real.cosh halfB) ^ 2 - 1 := by
    rw [← hc1]; linarith [Real.cosh_sq_sub_sinh_sq (dist wq w1)]
  have hs_eq : Real.sinh (dist wq w1) * Real.sinh (dist wq w2) =
      (Real.cosh hNotch * Real.cosh halfB) ^ 2 - 1 := by
    have hd_eq : dist wq w2 = dist wq w1 :=
      Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg (hc2.trans hc1.symm)
    rw [hd_eq, ← sq, hs_sq]
  unfold smallerAngle
  rw [hc1, hc2, hc12, hs_eq, cosh_hNotch, cosh_halfB]
  have hsp : Real.sin psi ≠ 0 := (by linarith [sin_psi_bounds.1] : 0 < Real.sin psi).ne'
  have hsf : Real.sin (phi / 2) ≠ 0 := (by linarith [sin_phi_div_two_bounds.1] : 0 < Real.sin (phi / 2)).ne'
  have hden : (Real.cos psi / Real.sin (phi / 2) * (Real.cos (phi / 2) / Real.sin psi)) ^ 2 - 1 ≠ 0 := by
    have h1 := cosh_hNotch_bounds.1
    have h2 := cosh_halfB_bounds.1
    rw [← cosh_hNotch, ← cosh_halfB]
    have hprod : 1 < Real.cosh hNotch * Real.cosh halfB := by nlinarith
    nlinarith
  have hratio : (Real.cos psi / Real.sin (phi / 2) * (Real.cos (phi / 2) / Real.sin psi) *
        (Real.cos psi / Real.sin (phi / 2) * (Real.cos (phi / 2) / Real.sin psi)) -
        (2 * (Real.cos (phi / 2) / Real.sin psi) ^ 2 - 1)) /
      ((Real.cos psi / Real.sin (phi / 2) * (Real.cos (phi / 2) / Real.sin psi)) ^ 2 - 1) =
      Real.cos phi := by
    rw [div_eq_iff hden]
    have hcos_phi : Real.cos phi = 1 - 2 * Real.sin (phi / 2) ^ 2 := by
      have : phi = 2 * (phi / 2) := by ring
      conv_lhs => rw [this, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (phi / 2)]
    rw [hcos_phi]
    have h1 : Real.cos psi ^ 2 = 1 - Real.sin psi ^ 2 := by linarith [Real.cos_sq_add_sin_sq psi]
    have h2 : Real.cos (phi / 2) ^ 2 = 1 - Real.sin (phi / 2) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (phi / 2)]
    field_simp
    rw [h1, h2]
    ring
  rw [hratio, Real.arccos_cos (by unfold phi; linarith [Real.pi_pos]) (by unfold phi; linarith [Real.pi_pos])]

lemma angle_w1_base {y : ℝ} (hy : 0 < y) (hylt : y < y0 * Real.exp (-halfB)) :
    smallerAngle (mkH 0 y hy) w1 wq = Real.pi - psi := by
  have hnorm : wq.re ^ 2 + wq.im ^ 2 = y0 ^ 2 := by
    simp only [wq, mkH_re, mkH_im]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq hNotch
    field_simp; nlinarith
  set a := dist w1 (mkH 0 y hy)
  have ha_eq : a = Real.log (y0 * Real.exp (-halfB)) - Real.log y := by
    dsimp [a]
    rw [UpperHalfPlane.dist_of_re_eq (by simp [w1]), Real.dist_eq]
    simp only [w1, mkH_im]
    exact abs_of_pos (sub_pos.mpr (Real.log_lt_log hy hylt))
  have ha_pos : 0 < a := by rw [ha_eq]; exact sub_pos.mpr (Real.log_lt_log hy hylt)
  set r := y0 * Real.exp (-halfB) / y
  have hr_gt : 1 < r := (one_lt_div hy).mpr hylt
  have hca : Real.cosh a = (r + r⁻¹) / 2 := by
    rw [ha_eq, ← Real.log_div (by unfold y0; positivity) hy.ne', Real.cosh_log (by linarith)]
  have hsa : Real.sinh a = (r - r⁻¹) / 2 := by
    rw [ha_eq, ← Real.log_div (by unfold y0; positivity) hy.ne', Real.sinh_log (by linarith)]
  have hcb : Real.cosh (dist w1 wq) = Real.cosh hNotch * Real.cosh halfB := by
    rw [dist_comm, UpperHalfPlane.cosh_dist']
    simp only [w1, mkH_re, mkH_im, sub_zero]
    have h1 : wq.re ^ 2 + wq.im ^ 2 + (y0 * Real.exp (-halfB)) ^ 2 =
        y0 ^ 2 * (1 + Real.exp (-halfB) ^ 2) := by linarith
    rw [h1]
    simp only [wq, mkH_im]
    have hy0 : y0 ≠ 0 := by unfold y0; norm_num
    have hch : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp (-halfB) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.cosh_eq halfB]
    have hinv : Real.exp halfB = (Real.exp (-halfB))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]; field_simp
  have hcc : Real.cosh (dist (mkH 0 y hy) wq) =
      Real.cosh hNotch * (r * Real.exp halfB + (r * Real.exp halfB)⁻¹) / 2 := by
    rw [dist_comm, UpperHalfPlane.cosh_dist']
    simp only [mkH_re, mkH_im, sub_zero]
    have h1 : wq.re ^ 2 + wq.im ^ 2 + y ^ 2 = y0 ^ 2 + y ^ 2 := by linarith
    rw [h1]
    simp only [wq, mkH_im]
    dsimp [r]
    have hy0 : y0 ≠ 0 := by unfold y0; norm_num
    have hch : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp halfB ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (-halfB) * Real.exp halfB = 1 := by rw [← Real.exp_add]; simp
    have hmul2 : Real.exp (-halfB) ^ 2 * Real.exp halfB ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
    field_simp
    linear_combination (y0 ^ 2 + y ^ 2) * hmul - y0 ^ 2 * hmul2
  have hnum : Real.cosh a * Real.cosh (dist w1 wq) - Real.cosh (dist (mkH 0 y hy) wq) =
      -(Real.sinh a * Real.cosh hNotch * Real.sinh halfB) := by
    rw [hca, hsa, hcb, hcc, Real.cosh_eq halfB, Real.sinh_eq halfB]
    have hrne : r ≠ 0 := by linarith
    have hexp : Real.exp halfB ≠ 0 := (Real.exp_pos _).ne'
    have hneg : Real.exp (-halfB) = (Real.exp halfB)⁻¹ := Real.exp_neg _
    rw [hneg]
    field_simp
    ring
  have hsb_pos : 0 < Real.sinh (dist w1 wq) := by
    refine Real.sinh_pos_iff.mpr (dist_pos.mpr fun heq => ?_)
    have := congr_arg UpperHalfPlane.re heq
    simp only [w1, wq, mkH_re] at this
    have ht := tanh_hNotch_bounds.1
    unfold y0 at this; linarith
  have hsb_sq : Real.sinh (dist w1 wq) ^ 2 = (Real.cosh hNotch * Real.sinh halfB / Real.cos psi) ^ 2 := by
    have h1 : Real.sinh (dist w1 wq) ^ 2 = (Real.cosh hNotch * Real.cosh halfB) ^ 2 - 1 := by
      rw [← hcb]; linarith [Real.cosh_sq_sub_sinh_sq (dist w1 wq)]
    have h2 : Real.sinh halfB ^ 2 = Real.cosh halfB ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq halfB]
    rw [h1, div_pow, mul_pow, mul_pow, h2, cosh_hNotch, cosh_halfB]
    have hcp : Real.cos psi ≠ 0 := (by linarith [cos_psi_bounds.1] : 0 < Real.cos psi).ne'
    have hsp : Real.sin psi ≠ 0 := (by linarith [sin_psi_bounds.1] : 0 < Real.sin psi).ne'
    have hsf : Real.sin (phi / 2) ≠ 0 := (by linarith [sin_phi_div_two_bounds.1] : 0 < Real.sin (phi / 2)).ne'
    have hcs1 : Real.cos psi ^ 2 = 1 - Real.sin psi ^ 2 := by linarith [Real.cos_sq_add_sin_sq psi]
    have hcs2 : Real.cos (phi / 2) ^ 2 = 1 - Real.sin (phi / 2) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (phi / 2)]
    field_simp
    rw [hcs1, hcs2]
    ring
  have hsb : Real.sinh (dist w1 wq) = Real.cosh hNotch * Real.sinh halfB / Real.cos psi := by
    have hrhs_pos : 0 ≤ Real.cosh hNotch * Real.sinh halfB / Real.cos psi :=
      div_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr halfB_pos).le)
        (by linarith [cos_psi_bounds.1])
    nlinarith [hsb_sq, hsb_pos, hrhs_pos]
  unfold smallerAngle
  change Real.arccos ((Real.cosh a * Real.cosh (dist w1 wq) - Real.cosh (dist (mkH 0 y hy) wq)) /
    (Real.sinh a * Real.sinh (dist w1 wq))) = Real.pi - psi
  rw [hnum, hsb]
  have hsa_ne : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha_pos).ne'
  have hch_ne : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
  have hsh_ne : Real.sinh halfB ≠ 0 := (Real.sinh_pos_iff.mpr halfB_pos).ne'
  have hcp_ne : Real.cos psi ≠ 0 := (by linarith [cos_psi_bounds.1] : 0 < Real.cos psi).ne'
  have hdiv : -(Real.sinh a * Real.cosh hNotch * Real.sinh halfB) /
      (Real.sinh a * (Real.cosh hNotch * Real.sinh halfB / Real.cos psi)) = -Real.cos psi := by
    field_simp
  rw [hdiv, ← Real.cos_pi_sub, Real.arccos_cos (by unfold psi; linarith [Real.pi_pos])
    (by unfold psi; linarith [Real.pi_pos])]

lemma angle_w2_base {y : ℝ} (hy : 0 < y) (hygt : y0 * Real.exp halfB < y) :
    smallerAngle wq w2 (mkH 0 y hy) = Real.pi - psi := by
  -- Use the isometry z ↦ y0^2 / (-z̄) which swaps w1 ↔ w2, fixes wq, and sends (0, y) to (0, y0^2 / y) < w1.im!
  let y' := y0 ^ 2 / y
  have hy' : 0 < y' := div_pos (by unfold y0; positivity) hy
  have hy'lt : y' < y0 * Real.exp (-halfB) := by
    dsimp [y']
    rw [div_lt_iff₀ hy, Real.exp_neg]
    have hpos : 0 < Real.exp halfB := Real.exp_pos _
    have hy0_pos : 0 < y0 := by unfold y0; norm_num
    have : y0 * (Real.exp halfB)⁻¹ * y = y0 * (y / Real.exp halfB) := by ring
    rw [this, sq]
    gcongr
    rwa [lt_div_iff₀ hpos]
  let g : Plane ≃ᵢ Plane :=
    (sl2Iso (ModularGroup.S.map (Int.castRingHom ℝ))).trans
      (reflectIso.trans (scaleIso (y0 ^ 2) (by unfold y0; positivity)))
  have hS_coe : ∀ z : Plane, ((ModularGroup.S.map (Int.castRingHom ℝ) • z : Plane) : ℂ) = -(z : ℂ)⁻¹ := by
    intro z
    have h := congr_arg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)
    simpa [inv_neg, UpperHalfPlane.specialLinearGroup_apply] using h
  have hg_vert : ∀ t (ht : 0 < t), g (mkH 0 t ht) = mkH 0 (y0 ^ 2 / t) (div_pos (by unfold y0; positivity) ht) := by
    intro t ht
    apply plane_ext
    · simp only [g, IsometryEquiv.trans_apply, sl2Iso, reflectIso_re, scaleIso_re, mkH_re]
      have hS : (ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane).re = 0 := by
        change ((ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane) : ℂ).re = 0
        rw [hS_coe]
        simp [Complex.inv_re, Complex.normSq_apply, mkH]
      change y0 ^ 2 * -(ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane).re = 0
      rw [hS]; ring
    · simp only [g, IsometryEquiv.trans_apply, sl2Iso, reflectIso_im, scaleIso_im, mkH_im]
      have hS : (ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane).im = 1 / t := by
        change ((ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane) : ℂ).im = 1 / t
        rw [hS_coe]
        simp [Complex.inv_im, Complex.normSq_apply, mkH, div_eq_mul_inv, ht.ne']
      change y0 ^ 2 * (ModularGroup.S.map (Int.castRingHom ℝ) • mkH 0 t ht : Plane).im = y0 ^ 2 / t
      rw [hS]; ring
  have hgw2 : g w2 = w1 := by
    rw [w2, hg_vert]
    apply plane_ext
    · simp [w1]
    · simp only [w1, mkH_im, Real.exp_neg]
      have hy0 : y0 ≠ 0 := by unfold y0; norm_num
      field_simp
  have hgwq : g wq = wq := by
    have hnorm : wq.re ^ 2 + wq.im ^ 2 = y0 ^ 2 := by
      simp only [wq, mkH_re, mkH_im]
      rw [Real.tanh_eq_sinh_div_cosh]
      have hc : Real.cosh hNotch ≠ 0 := (Real.cosh_pos _).ne'
      have hsq := Real.cosh_sq_sub_sinh_sq hNotch
      field_simp; nlinarith
    have hS := hS_coe wq
    have hSre : (ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane).re = -wq.re / y0 ^ 2 := by
      change ((ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane) : ℂ).re = _
      rw [hS, Complex.neg_re, Complex.inv_re, Complex.normSq_apply]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have : wq.re * wq.re + wq.im * wq.im = y0 ^ 2 := by linarith
      rw [this]; ring
    have hSim : (ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane).im = wq.im / y0 ^ 2 := by
      change ((ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane) : ℂ).im = _
      rw [hS, Complex.neg_im, Complex.inv_im, Complex.normSq_apply]
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have : wq.re * wq.re + wq.im * wq.im = y0 ^ 2 := by linarith
      rw [this]; ring
    apply plane_ext
    · simp only [g, IsometryEquiv.trans_apply, sl2Iso, reflectIso_re, scaleIso_re]
      change y0 ^ 2 * -(ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane).re = wq.re
      rw [hSre]
      have hy0 : y0 ≠ 0 := by unfold y0; norm_num
      field_simp
    · simp only [g, IsometryEquiv.trans_apply, sl2Iso, reflectIso_im, scaleIso_im]
      change y0 ^ 2 * (ModularGroup.S.map (Int.castRingHom ℝ) • wq : Plane).im = wq.im
      rw [hSim]
      have hy0 : y0 ≠ 0 := by unfold y0; norm_num
      field_simp
  rw [← smallerAngle_map g, hgwq, hgw2, hg_vert y hy, smallerAngle_comm]
  exact angle_w1_base hy' hy'lt

lemma angle_v0 : smallerAngle (v ⟨13, by decide⟩) (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) = Real.pi / 4 := by
  change smallerAngle (mkH 0 2 two_pos) (mkH 0 1 one_pos) u1 = Real.pi / 4
  have hd0 : dist (mkH 0 1 one_pos) (mkH 0 2 two_pos) = Real.log 2 := by
    rw [UpperHalfPlane.dist_of_re_eq (by simp : (mkH 0 1 one_pos).re = (mkH 0 2 two_pos).re), Real.dist_eq]
    simp [Real.log_one, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  have hch0 : Real.cosh (dist (mkH 0 1 one_pos) (mkH 0 2 two_pos)) = 5 / 4 := by
    rw [hd0, Real.cosh_log two_pos]; norm_num
  have hsh0 : Real.sinh (dist (mkH 0 1 one_pos) (mkH 0 2 two_pos)) = 3 / 4 := by
    rw [hd0, Real.sinh_log two_pos]; norm_num
  have hc1 : Real.cosh (dist (mkH 0 1 one_pos) u1) = (u1.re + 1) / u1.im := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im]
    have h0 := u1_on_C0
    have him := u1.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist (mkH 0 2 two_pos) u1) = (2 * u1.re + 5) / (4 * u1.im) := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im]
    have h0 := u1_on_C0
    have him := u1.im_pos.ne'
    field_simp; nlinarith
  have hs1 : Real.sinh (dist (mkH 0 1 one_pos) u1) = Real.sqrt 2 * u1.re / u1.im := by
    have hsq : Real.sinh (dist (mkH 0 1 one_pos) u1) ^ 2 = (Real.sqrt 2 * u1.re / u1.im) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist (mkH 0 1 one_pos) u1)
      rw [hc1] at this
      have h0 := u1_on_C0
      have him := u1.im_pos.ne'
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [div_pow, mul_pow, hs2]
      field_simp at this ⊢; nlinarith
    have hpos1 : 0 ≤ Real.sinh (dist (mkH 0 1 one_pos) u1) := Real.sinh_nonneg_iff.mpr dist_nonneg
    have hpos2 : 0 ≤ Real.sqrt 2 * u1.re / u1.im := by
      have := notch_re_order.1; have := u1.im_pos; positivity
    nlinarith
  unfold smallerAngle
  rw [hch0, hsh0, hc1, hc2, hs1]
  have him : u1.im ≠ 0 := u1.im_pos.ne'
  have hre : u1.re ≠ 0 := notch_re_order.1.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : (5 / 4 * ((u1.re + 1) / u1.im) - (2 * u1.re + 5) / (4 * u1.im)) /
      (3 / 4 * (Real.sqrt 2 * u1.re / u1.im)) = Real.sqrt 2 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp; rw [hsq2]; ring
  rw [hdiv, ← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma angle_v13 : smallerAngle (v ⟨12, by decide⟩) (v ⟨13, by decide⟩) (v ⟨0, by decide⟩) = 3 * Real.pi / 4 := by
  change smallerAngle (scaleIso 2 two_pos u1) (mkH 0 2 two_pos) (mkH 0 1 one_pos) = 3 * Real.pi / 4
  have hd0 : dist (mkH 0 2 two_pos) (mkH 0 1 one_pos) = Real.log 2 := by
    rw [dist_comm, UpperHalfPlane.dist_of_re_eq (by simp : (mkH 0 1 one_pos).re = (mkH 0 2 two_pos).re), Real.dist_eq]
    simp [Real.log_one, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  have hch0 : Real.cosh (dist (mkH 0 2 two_pos) (mkH 0 1 one_pos)) = 5 / 4 := by
    rw [hd0, Real.cosh_log two_pos]; norm_num
  have hsh0 : Real.sinh (dist (mkH 0 2 two_pos) (mkH 0 1 one_pos)) = 3 / 4 := by
    rw [hd0, Real.sinh_log two_pos]; norm_num
  have hc1 : Real.cosh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos u1)) = (u1.re + 1) / u1.im := by
    have : mkH 0 2 two_pos = scaleIso 2 two_pos (mkH 0 1 one_pos) := by
      apply plane_ext <;> simp
    rw [this, (scaleIso 2 two_pos).dist_eq, UpperHalfPlane.cosh_dist']
    simp only [mkH_re, mkH_im]
    have h0 := u1_on_C0
    have him := u1.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist (scaleIso 2 two_pos u1) (mkH 0 1 one_pos)) = (8 * u1.re + 5) / (4 * u1.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [scaleIso_re, scaleIso_im, mkH_re, mkH_im]
    have h0 := u1_on_C0
    have him := u1.im_pos.ne'
    field_simp; nlinarith
  have hs1 : Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos u1)) = Real.sqrt 2 * u1.re / u1.im := by
    have hsq : Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos u1)) ^ 2 = (Real.sqrt 2 * u1.re / u1.im) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos u1))
      rw [hc1] at this
      have h0 := u1_on_C0
      have him := u1.im_pos.ne'
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [div_pow, mul_pow, hs2]
      field_simp at this ⊢; nlinarith
    have hpos1 : 0 ≤ Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos u1)) :=
      Real.sinh_nonneg_iff.mpr dist_nonneg
    have hpos2 : 0 ≤ Real.sqrt 2 * u1.re / u1.im := by
      have := notch_re_order.1; have := u1.im_pos; positivity
    nlinarith
  unfold smallerAngle
  rw [hch0, hsh0, hc1, hc2, hs1]
  have him : u1.im ≠ 0 := u1.im_pos.ne'
  have hre : u1.re ≠ 0 := notch_re_order.1.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : ((u1.re + 1) / u1.im * (5 / 4) - (8 * u1.re + 5) / (4 * u1.im)) /
      (Real.sqrt 2 * u1.re / u1.im * (3 / 4)) = -(Real.sqrt 2 / 2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp; rw [hsq2]; ring
  rw [hdiv]
  have hcos : -(Real.sqrt 2 / 2) = Real.cos (3 * Real.pi / 4) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma angle_v4 : smallerAngle (v ⟨3, by decide⟩) (v ⟨4, by decide⟩) (v ⟨5, by decide⟩) = Real.pi / 2 := by
  change smallerAngle u2 (mkH 2 1 one_pos) (shiftIso 2 u1) = Real.pi / 2
  have hc1 : Real.cosh (dist (mkH 2 1 one_pos) u2) = (3 - u2.re) / u2.im := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im]
    have h0 := u2_on_C0; have him := u2.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist (mkH 2 1 one_pos) (shiftIso 2 u1)) = (u1.re + 1) / u1.im := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im, shiftIso_re, shiftIso_im]
    have h0 := u1_on_C0; have him := u1.im_pos.ne'
    field_simp; nlinarith
  have hc12 : Real.cosh (dist u2 (shiftIso 2 u1)) = (3 - u2.re) * (u1.re + 1) / (u2.im * u1.im) := by
    rw [UpperHalfPlane.cosh_dist']; simp only [shiftIso_re, shiftIso_im]
    have h1 := u1_on_C0; have h2 := u2_on_C0
    have him1 := u1.im_pos.ne'; have him2 := u2.im_pos.ne'
    field_simp; nlinarith
  unfold smallerAngle
  rw [hc1, hc2, hc12]
  have hnum : (3 - u2.re) / u2.im * ((u1.re + 1) / u1.im) -
      (3 - u2.re) * (u1.re + 1) / (u2.im * u1.im) = 0 := by ring
  rw [hnum, zero_div, Real.arccos_zero]

lemma angle_v8 : smallerAngle (v ⟨7, by decide⟩) (v ⟨8, by decide⟩) (v ⟨9, by decide⟩) = Real.pi / 4 := by
  -- Reflect x ↦ 4 - x: sends (4,1) → (0,1), (4,2) → (0,2), u2+2 → (2 - u2.re, u2.im) on C0!
  let z := mkH (2 - u2.re) u2.im u2.im_pos
  have hz_on_C0 : (z.re - 1) ^ 2 + z.im ^ 2 = 2 := by
    simp only [z, mkH_re, mkH_im]; linarith [u2_on_C0]
  have hz_re_pos : 0 < z.re := by simp only [z, mkH_re]; linarith [notch_re_order.2.2.2]
  let g : Plane ≃ᵢ Plane := reflectIso.trans (shiftIso 4)
  have hgv7 : g (v ⟨7, by decide⟩) = z := by
    apply plane_ext <;> simp [g, v, z] <;> ring
  have hgv8 : g (v ⟨8, by decide⟩) = mkH 0 1 one_pos := by
    apply plane_ext <;> simp [g, v]
  have hgv9 : g (v ⟨9, by decide⟩) = mkH 0 2 two_pos := by
    apply plane_ext <;> simp [g, v]
  rw [← smallerAngle_map g, hgv7, hgv8, hgv9, smallerAngle_comm]
  have hd0 : dist (mkH 0 1 one_pos) (mkH 0 2 two_pos) = Real.log 2 := by
    rw [UpperHalfPlane.dist_of_re_eq (by simp : (mkH 0 1 one_pos).re = (mkH 0 2 two_pos).re), Real.dist_eq]
    simp [Real.log_one, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  have hch0 : Real.cosh (dist (mkH 0 1 one_pos) (mkH 0 2 two_pos)) = 5 / 4 := by
    rw [hd0, Real.cosh_log two_pos]; norm_num
  have hsh0 : Real.sinh (dist (mkH 0 1 one_pos) (mkH 0 2 two_pos)) = 3 / 4 := by
    rw [hd0, Real.sinh_log two_pos]; norm_num
  have hc1 : Real.cosh (dist (mkH 0 1 one_pos) z) = (z.re + 1) / z.im := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im]
    have him := z.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist (mkH 0 2 two_pos) z) = (2 * z.re + 5) / (4 * z.im) := by
    rw [UpperHalfPlane.cosh_dist']; simp only [mkH_re, mkH_im]
    have him := z.im_pos.ne'
    field_simp; nlinarith
  have hs1 : Real.sinh (dist (mkH 0 1 one_pos) z) = Real.sqrt 2 * z.re / z.im := by
    have hsq : Real.sinh (dist (mkH 0 1 one_pos) z) ^ 2 = (Real.sqrt 2 * z.re / z.im) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist (mkH 0 1 one_pos) z)
      rw [hc1] at this
      have him := z.im_pos.ne'
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [div_pow, mul_pow, hs2]
      field_simp at this ⊢; nlinarith
    have hpos1 : 0 ≤ Real.sinh (dist (mkH 0 1 one_pos) z) := Real.sinh_nonneg_iff.mpr dist_nonneg
    have hpos2 : 0 ≤ Real.sqrt 2 * z.re / z.im := by have := z.im_pos; positivity
    nlinarith
  unfold smallerAngle
  rw [hch0, hsh0, hc1, hc2, hs1]
  have him : z.im ≠ 0 := z.im_pos.ne'
  have hre : z.re ≠ 0 := hz_re_pos.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : (5 / 4 * ((z.re + 1) / z.im) - (2 * z.re + 5) / (4 * z.im)) /
      (3 / 4 * (Real.sqrt 2 * z.re / z.im)) = Real.sqrt 2 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp; rw [hsq2]; ring
  rw [hdiv, ← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma angle_v9 : smallerAngle (v ⟨8, by decide⟩) (v ⟨9, by decide⟩) (v ⟨10, by decide⟩) = 3 * Real.pi / 4 := by
  let z := mkH (2 - u2.re) u2.im u2.im_pos
  have hz_on_C0 : (z.re - 1) ^ 2 + z.im ^ 2 = 2 := by
    simp only [z, mkH_re, mkH_im]; linarith [u2_on_C0]
  have hz_re_pos : 0 < z.re := by simp only [z, mkH_re]; linarith [notch_re_order.2.2.2]
  let g : Plane ≃ᵢ Plane := reflectIso.trans (shiftIso 4)
  have hgv8 : g (v ⟨8, by decide⟩) = mkH 0 1 one_pos := by apply plane_ext <;> simp [g, v]
  have hgv9 : g (v ⟨9, by decide⟩) = mkH 0 2 two_pos := by apply plane_ext <;> simp [g, v]
  have hgv10 : g (v ⟨10, by decide⟩) = scaleIso 2 two_pos z := by
    apply plane_ext <;> simp [g, v, z] <;> ring
  rw [← smallerAngle_map g, hgv8, hgv9, hgv10, smallerAngle_comm]
  have hd0 : dist (mkH 0 2 two_pos) (mkH 0 1 one_pos) = Real.log 2 := by
    rw [dist_comm, UpperHalfPlane.dist_of_re_eq (by simp : (mkH 0 1 one_pos).re = (mkH 0 2 two_pos).re), Real.dist_eq]
    simp [Real.log_one, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  have hch0 : Real.cosh (dist (mkH 0 2 two_pos) (mkH 0 1 one_pos)) = 5 / 4 := by
    rw [hd0, Real.cosh_log two_pos]; norm_num
  have hsh0 : Real.sinh (dist (mkH 0 2 two_pos) (mkH 0 1 one_pos)) = 3 / 4 := by
    rw [hd0, Real.sinh_log two_pos]; norm_num
  have hc1 : Real.cosh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos z)) = (z.re + 1) / z.im := by
    have : mkH 0 2 two_pos = scaleIso 2 two_pos (mkH 0 1 one_pos) := by apply plane_ext <;> simp
    rw [this, (scaleIso 2 two_pos).dist_eq, UpperHalfPlane.cosh_dist']
    simp only [mkH_re, mkH_im]
    have him := z.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist (scaleIso 2 two_pos z) (mkH 0 1 one_pos)) = (8 * z.re + 5) / (4 * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [scaleIso_re, scaleIso_im, mkH_re, mkH_im]
    have him := z.im_pos.ne'
    field_simp; nlinarith
  have hs1 : Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos z)) = Real.sqrt 2 * z.re / z.im := by
    have hsq : Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos z)) ^ 2 = (Real.sqrt 2 * z.re / z.im) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos z))
      rw [hc1] at this
      have him := z.im_pos.ne'
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [div_pow, mul_pow, hs2]
      field_simp at this ⊢; nlinarith
    have hpos1 : 0 ≤ Real.sinh (dist (mkH 0 2 two_pos) (scaleIso 2 two_pos z)) :=
      Real.sinh_nonneg_iff.mpr dist_nonneg
    have hpos2 : 0 ≤ Real.sqrt 2 * z.re / z.im := by have := z.im_pos; positivity
    nlinarith
  unfold smallerAngle
  rw [hch0, hsh0, hc1, hc2, hs1]
  have him : z.im ≠ 0 := z.im_pos.ne'
  have hre : z.re ≠ 0 := hz_re_pos.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : ((z.re + 1) / z.im * (5 / 4) - (8 * z.re + 5) / (4 * z.im)) /
      (Real.sqrt 2 * z.re / z.im * (3 / 4)) = -(Real.sqrt 2 / 2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp; rw [hsq2]; ring
  rw [hdiv]
  have hcos : -(Real.sqrt 2 / 2) = Real.cos (3 * Real.pi / 4) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma M0Iso_at_01 : M0Iso (mkH 0 1 one_pos) = mkH 0 (Real.sqrt 2 - 1) (by linarith [sqrt_two_bounds.1]) := by
  obtain ⟨hre, him⟩ := semiSL2_apply_re_im 1 (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos) (mkH 0 1 one_pos)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  apply plane_ext
  · change (M0 • mkH 0 1 one_pos).re = 0
    unfold M0; rw [hre]; simp only [mkH_re, mkH_im]; rw [hs2]; norm_num
  · change (M0 • mkH 0 1 one_pos).im = Real.sqrt 2 - 1
    unfold M0; rw [him]; simp only [mkH_re, mkH_im]
    have hd : (1 + Real.sqrt 2 - 0) ^ 2 + 1 ^ 2 ≠ 0 := by positivity
    field_simp; nlinarith

lemma M0Iso_at_21 : M0Iso (mkH 2 1 one_pos) = mkH 0 (Real.sqrt 2 + 1) (by linarith [sqrt_two_bounds.1]) := by
  obtain ⟨hre, him⟩ := semiSL2_apply_re_im 1 (Real.sqrt 2) (Real.sqrt_pos.mpr two_pos) (mkH 2 1 one_pos)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  apply plane_ext
  · change (M0 • mkH 2 1 one_pos).re = 0
    unfold M0; rw [hre]; simp only [mkH_re, mkH_im]; rw [hs2]; norm_num
  · change (M0 • mkH 2 1 one_pos).im = Real.sqrt 2 + 1
    unfold M0; rw [him]; simp only [mkH_re, mkH_im]
    have hd : (1 + Real.sqrt 2 - 2) ^ 2 + 1 ^ 2 ≠ 0 := by positivity
    field_simp; nlinarith

lemma angle_u1 : smallerAngle (mkH 0 1 one_pos) u1 q1 = Real.pi - psi := by
  rw [← smallerAngle_map M0Iso, M0Iso_at_01]
  have h1 : M0Iso u1 = w1 := M0Iso.apply_symm_apply w1
  have h2 : M0Iso q1 = wq := M0Iso.apply_symm_apply wq
  rw [h1, h2]
  apply angle_w1_base
  have hs := sqrt_two_bounds.2
  have he := exp_neg_halfB_bounds.1
  unfold y0; linarith

lemma angle_u2 : smallerAngle q1 u2 (mkH 2 1 one_pos) = Real.pi - psi := by
  rw [← smallerAngle_map M0Iso, M0Iso_at_21]
  have h1 : M0Iso q1 = wq := M0Iso.apply_symm_apply wq
  have h2 : M0Iso u2 = w2 := M0Iso.apply_symm_apply w2
  rw [h1, h2]
  apply angle_w2_base
  have hs := sqrt_two_bounds.1
  have he := exp_halfB_bounds.2
  unfold y0; linarith

lemma angle_q1 : smallerAngle u1 q1 u2 = phi := by
  rw [← smallerAngle_map M0Iso]
  have h1 : M0Iso u1 = w1 := M0Iso.apply_symm_apply w1
  have h2 : M0Iso q1 = wq := M0Iso.apply_symm_apply wq
  have h3 : M0Iso u2 = w2 := M0Iso.apply_symm_apply w2
  rw [h1, h2, h3]
  exact angle_wq

lemma all_angles_rational :
    ∀ i : Fin 14, RationalInPi (smallerAngle (v (previousVertex i)) (v i) (v (nextVertex i))) := by
  intro i
  fin_cases i
  · refine ⟨1 / 4, ?_⟩
    rw [show previousVertex (⟨0, by decide⟩ : Fin 14) = ⟨13, by decide⟩ by decide,
      show nextVertex (⟨0, by decide⟩ : Fin 14) = ⟨1, by decide⟩ by decide, angle_v0]
    push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨1, by decide⟩ : Fin 14) = ⟨0, by decide⟩ by decide,
      show nextVertex (⟨1, by decide⟩ : Fin 14) = ⟨2, by decide⟩ by decide]
    change smallerAngle (mkH 0 1 one_pos) u1 q1 = _
    rw [angle_u1]; unfold psi; push_cast; ring
  · refine ⟨1 / 6, ?_⟩
    rw [show previousVertex (⟨2, by decide⟩ : Fin 14) = ⟨1, by decide⟩ by decide,
      show nextVertex (⟨2, by decide⟩ : Fin 14) = ⟨3, by decide⟩ by decide]
    change smallerAngle u1 q1 u2 = _
    rw [angle_q1]; unfold phi; push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨3, by decide⟩ : Fin 14) = ⟨2, by decide⟩ by decide,
      show nextVertex (⟨3, by decide⟩ : Fin 14) = ⟨4, by decide⟩ by decide]
    change smallerAngle q1 u2 (mkH 2 1 one_pos) = _
    rw [angle_u2]; unfold psi; push_cast; ring
  · refine ⟨1 / 2, ?_⟩
    rw [show previousVertex (⟨4, by decide⟩ : Fin 14) = ⟨3, by decide⟩ by decide,
      show nextVertex (⟨4, by decide⟩ : Fin 14) = ⟨5, by decide⟩ by decide, angle_v4]
    push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨5, by decide⟩ : Fin 14) = ⟨4, by decide⟩ by decide,
      show nextVertex (⟨5, by decide⟩ : Fin 14) = ⟨6, by decide⟩ by decide]
    have hv4 : v ⟨4, by decide⟩ = shiftIso 2 (mkH 0 1 one_pos) := by apply plane_ext <;> simp [v]
    rw [hv4]; change smallerAngle (shiftIso 2 (mkH 0 1 one_pos)) (shiftIso 2 u1) (shiftIso 2 q1) = _
    rw [smallerAngle_map, angle_u1]; unfold psi; push_cast; ring
  · refine ⟨1 / 6, ?_⟩
    rw [show previousVertex (⟨6, by decide⟩ : Fin 14) = ⟨5, by decide⟩ by decide,
      show nextVertex (⟨6, by decide⟩ : Fin 14) = ⟨7, by decide⟩ by decide]
    change smallerAngle (shiftIso 2 u1) (shiftIso 2 q1) (shiftIso 2 u2) = _
    rw [smallerAngle_map, angle_q1]; unfold phi; push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨7, by decide⟩ : Fin 14) = ⟨6, by decide⟩ by decide,
      show nextVertex (⟨7, by decide⟩ : Fin 14) = ⟨8, by decide⟩ by decide]
    have hv8 : v ⟨8, by decide⟩ = shiftIso 2 (mkH 2 1 one_pos) := by apply plane_ext <;> simp [v] <;> norm_num
    rw [hv8]; change smallerAngle (shiftIso 2 q1) (shiftIso 2 u2) (shiftIso 2 (mkH 2 1 one_pos)) = _
    rw [smallerAngle_map, angle_u2]; unfold psi; push_cast; ring
  · refine ⟨1 / 4, ?_⟩
    rw [show previousVertex (⟨8, by decide⟩ : Fin 14) = ⟨7, by decide⟩ by decide,
      show nextVertex (⟨8, by decide⟩ : Fin 14) = ⟨9, by decide⟩ by decide, angle_v8]
    push_cast; ring
  · refine ⟨3 / 4, ?_⟩
    rw [show previousVertex (⟨9, by decide⟩ : Fin 14) = ⟨8, by decide⟩ by decide,
      show nextVertex (⟨9, by decide⟩ : Fin 14) = ⟨10, by decide⟩ by decide, angle_v9]
    push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨10, by decide⟩ : Fin 14) = ⟨9, by decide⟩ by decide,
      show nextVertex (⟨10, by decide⟩ : Fin 14) = ⟨11, by decide⟩ by decide]
    have hv9 : v ⟨9, by decide⟩ = scaleIso 2 two_pos (mkH 2 1 one_pos) := by apply plane_ext <;> simp [v] <;> norm_num
    rw [hv9]; change smallerAngle (scaleIso 2 two_pos (mkH 2 1 one_pos)) (scaleIso 2 two_pos u2) (scaleIso 2 two_pos q1) = _
    rw [smallerAngle_map, smallerAngle_comm, angle_u2]; unfold psi; push_cast; ring
  · refine ⟨1 / 6, ?_⟩
    rw [show previousVertex (⟨11, by decide⟩ : Fin 14) = ⟨10, by decide⟩ by decide,
      show nextVertex (⟨11, by decide⟩ : Fin 14) = ⟨12, by decide⟩ by decide]
    change smallerAngle (scaleIso 2 two_pos u2) (scaleIso 2 two_pos q1) (scaleIso 2 two_pos u1) = _
    rw [smallerAngle_map, smallerAngle_comm, angle_q1]; unfold phi; push_cast; ring
  · refine ⟨47 / 80, ?_⟩
    rw [show previousVertex (⟨12, by decide⟩ : Fin 14) = ⟨11, by decide⟩ by decide,
      show nextVertex (⟨12, by decide⟩ : Fin 14) = ⟨13, by decide⟩ by decide]
    have hv13 : v ⟨13, by decide⟩ = scaleIso 2 two_pos (mkH 0 1 one_pos) := by apply plane_ext <;> simp [v]
    rw [hv13]; change smallerAngle (scaleIso 2 two_pos q1) (scaleIso 2 two_pos u1) (scaleIso 2 two_pos (mkH 0 1 one_pos)) = _
    rw [smallerAngle_map, smallerAngle_comm, angle_u1]; unfold psi; push_cast; ring
  · refine ⟨3 / 4, ?_⟩
    rw [show previousVertex (⟨13, by decide⟩ : Fin 14) = ⟨12, by decide⟩ by decide,
      show nextVertex (⟨13, by decide⟩ : Fin 14) = ⟨0, by decide⟩ by decide, angle_v13]
    push_cast; ring

/-! ### Section 4: `RationalInPi (volume.real P)` -/

lemma cos_smallerAngle_semicircles {p1 p2 p3 : Plane} {ca Ra cb Rb : ℝ}
    (hRa : 0 < Ra) (hRb : 0 < Rb)
    (hp1 : (p1.re - ca) ^ 2 + p1.im ^ 2 = Ra ^ 2)
    (hp2a : (p2.re - ca) ^ 2 + p2.im ^ 2 = Ra ^ 2)
    (hp2b : (p2.re - cb) ^ 2 + p2.im ^ 2 = Rb ^ 2)
    (hp3 : (p3.re - cb) ^ 2 + p3.im ^ 2 = Rb ^ 2)
    (h12 : p1.re < p2.re) (h23 : p2.re < p3.re) :
    Real.cos (smallerAngle p1 p2 p3) =
      -(p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)) / (Ra * Rb) := by
  have hc1 : Real.cosh (dist p2 p1) = (Ra ^ 2 - (p1.re - ca) * (p2.re - ca)) / (p2.im * p1.im) := by
    rw [UpperHalfPlane.cosh_dist']
    have h1 := p1.im_pos.ne'; have h2 := p2.im_pos.ne'
    field_simp; nlinarith
  have hc2 : Real.cosh (dist p2 p3) = (Rb ^ 2 - (p3.re - cb) * (p2.re - cb)) / (p2.im * p3.im) := by
    rw [UpperHalfPlane.cosh_dist']
    have h2 := p2.im_pos.ne'; have h3 := p3.im_pos.ne'
    field_simp; nlinarith
  have hs1 : Real.sinh (dist p2 p1) = Ra * (p2.re - p1.re) / (p2.im * p1.im) := by
    have hsq : Real.sinh (dist p2 p1) ^ 2 = (Ra * (p2.re - p1.re) / (p2.im * p1.im)) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist p2 p1)
      rw [hc1] at this
      have h1 := p1.im_pos.ne'; have h2 := p2.im_pos.ne'
      field_simp at this ⊢; nlinarith
    have hnn1 : 0 ≤ Real.sinh (dist p2 p1) := Real.sinh_nonneg_iff.mpr dist_nonneg
    have hnn2 : 0 ≤ Ra * (p2.re - p1.re) / (p2.im * p1.im) := by
      exact div_nonneg (mul_nonneg hRa.le (by linarith)) (mul_pos p2.im_pos p1.im_pos).le
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
  have hs2 : Real.sinh (dist p2 p3) = Rb * (p3.re - p2.re) / (p2.im * p3.im) := by
    have hsq : Real.sinh (dist p2 p3) ^ 2 = (Rb * (p3.re - p2.re) / (p2.im * p3.im)) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (dist p2 p3)
      rw [hc2] at this
      have h2 := p2.im_pos.ne'; have h3 := p3.im_pos.ne'
      field_simp at this ⊢; nlinarith
    have hnn1 : 0 ≤ Real.sinh (dist p2 p3) := Real.sinh_nonneg_iff.mpr dist_nonneg
    have hnn2 : 0 ≤ Rb * (p3.re - p2.re) / (p2.im * p3.im) := by
      exact div_nonneg (mul_nonneg hRb.le (by linarith)) (mul_pos p2.im_pos p3.im_pos).le
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
  have hval : (Real.cosh (dist p2 p1) * Real.cosh (dist p2 p3) - Real.cosh (dist p1 p3)) /
      (Real.sinh (dist p2 p1) * Real.sinh (dist p2 p3)) =
      -(p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)) / (Ra * Rb) := by
    rw [hc1, hc2, hs1, hs2, UpperHalfPlane.cosh_dist']
    have h1 := p1.im_pos.ne'; have h2 := p2.im_pos.ne'; have h3 := p3.im_pos.ne'
    have hne1 : p2.re - p1.re ≠ 0 := by linarith
    have hne2 : p3.re - p2.re ≠ 0 := by linarith
    have key : (Ra ^ 2 - (p1.re - ca) * (p2.re - ca)) * (Rb ^ 2 - (p3.re - cb) * (p2.re - cb)) -
        p2.im ^ 2 * ((p1.re - p3.re) ^ 2 + p1.im ^ 2 + p3.im ^ 2) / 2 =
        -(p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)) * ((p2.re - p1.re) * (p3.re - p2.re)) := by
      have e1 : Ra ^ 2 - (p1.re - ca) * (p2.re - ca) =
          p2.im ^ 2 + (p2.re - ca) * (p2.re - p1.re) := by linear_combination (-1) * hp2a
      have e2 : Rb ^ 2 - (p3.re - cb) * (p2.re - cb) =
          p2.im ^ 2 + (p2.re - cb) * (p2.re - p3.re) := by linear_combination (-1) * hp2b
      have e3 : p1.im ^ 2 = p2.im ^ 2 + 2 * (p2.re - ca) * (p2.re - p1.re) -
          (p2.re - p1.re) ^ 2 := by linear_combination hp1 - hp2a
      have e4 : p3.im ^ 2 = p2.im ^ 2 + 2 * (p2.re - cb) * (p2.re - p3.re) -
          (p2.re - p3.re) ^ 2 := by linear_combination hp3 - hp2b
      rw [e1, e2, e3, e4]; ring
    have hE : p2.im ^ 2 * p1.im * p3.im ≠ 0 := by positivity
    have hnum : (Ra ^ 2 - (p1.re - ca) * (p2.re - ca)) / (p2.im * p1.im) *
        ((Rb ^ 2 - (p3.re - cb) * (p2.re - cb)) / (p2.im * p3.im)) -
        ((p1.re - p3.re) ^ 2 + p1.im ^ 2 + p3.im ^ 2) / (2 * p1.im * p3.im) =
        ((Ra ^ 2 - (p1.re - ca) * (p2.re - ca)) * (Rb ^ 2 - (p3.re - cb) * (p2.re - cb)) -
        p2.im ^ 2 * ((p1.re - p3.re) ^ 2 + p1.im ^ 2 + p3.im ^ 2) / 2) /
          (p2.im ^ 2 * p1.im * p3.im) := by
      generalize (Ra ^ 2 - (p1.re - ca) * (p2.re - ca)) = X
      generalize (Rb ^ 2 - (p3.re - cb) * (p2.re - cb)) = Y
      generalize ((p1.re - p3.re) ^ 2 + p1.im ^ 2 + p3.im ^ 2) = Z
      field_simp
    have hden : Ra * (p2.re - p1.re) / (p2.im * p1.im) * (Rb * (p3.re - p2.re) / (p2.im * p3.im)) =
        Ra * Rb * ((p2.re - p1.re) * (p3.re - p2.re)) / (p2.im ^ 2 * p1.im * p3.im) := by
      generalize p2.re - p1.re = X
      generalize p3.re - p2.re = Y
      field_simp
    rw [hnum, hden, key, div_div_div_cancel_right₀ hE, mul_div_mul_right _ _ (mul_ne_zero hne1 hne2)]
  unfold smallerAngle
  rw [hval, Real.cos_arccos]
  · have hcs : (p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)) ^ 2 ≤ (Ra * Rb) ^ 2 := by
      rw [mul_pow, ← hp2a, ← hp2b]
      nlinarith [mul_nonneg (sq_nonneg p2.im) (sq_nonneg (ca - cb))]
    have hle : |p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)| ≤ Ra * Rb := abs_le_of_sq_le_sq hcs (mul_pos hRa hRb).le
    rw [le_div_iff₀ (mul_pos hRa hRb)]
    linarith [(abs_le.mp hle).2]
  · have hcs : (p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)) ^ 2 ≤ (Ra * Rb) ^ 2 := by
      rw [mul_pow, ← hp2a, ← hp2b]
      nlinarith [mul_nonneg (sq_nonneg p2.im) (sq_nonneg (ca - cb))]
    have hle : |p2.im ^ 2 + (p2.re - ca) * (p2.re - cb)| ≤ Ra * Rb := abs_le_of_sq_le_sq hcs (mul_pos hRa hRb).le
    rw [div_le_iff₀ (mul_pos hRa hRb)]
    linarith [(abs_le.mp hle).1]

lemma arcsin_sub_of_semicircles {p : Plane} {ca Ra cb Rb α : ℝ}
    (hRa : 0 < Ra) (hRb : 0 < Rb)
    (ha : (p.re - ca) ^ 2 + p.im ^ 2 = Ra ^ 2)
    (hb : (p.re - cb) ^ 2 + p.im ^ 2 = Rb ^ 2)
    (hcb_gt : ca < cb) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hcos : (p.im ^ 2 + (p.re - ca) * (p.re - cb)) / (Ra * Rb) = Real.cos α) :
    Real.arcsin ((p.re - ca) / Ra) - Real.arcsin ((p.re - cb) / Rb) = α := by
  set θa := Real.arcsin ((p.re - ca) / Ra)
  set θb := Real.arcsin ((p.re - cb) / Rb)
  have h1 : |p.re - ca| < Ra := by
    exact abs_lt_of_sq_lt_sq (by nlinarith [p.im_pos]) hRa.le
  have h2 : |p.re - cb| < Rb := by
    exact abs_lt_of_sq_lt_sq (by nlinarith [p.im_pos]) hRb.le
  have ha_mem : (p.re - ca) / Ra ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hRa, div_le_iff₀ hRa]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hb_mem : (p.re - cb) / Rb ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hRb, div_le_iff₀ hRb]
    exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
  have hsin_a : Real.sin θa = (p.re - ca) / Ra := Real.sin_arcsin ha_mem.1 ha_mem.2
  have hsin_b : Real.sin θb = (p.re - cb) / Rb := Real.sin_arcsin hb_mem.1 hb_mem.2
  have hcos_a : Real.cos θa = p.im / Ra := by
    rw [Real.cos_arcsin]
    have hsq : 1 - ((p.re - ca) / Ra) ^ 2 = (p.im / Ra) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg p.im_pos.le hRa.le)]
  have hcos_b : Real.cos θb = p.im / Rb := by
    rw [Real.cos_arcsin]
    have hsq : 1 - ((p.re - cb) / Rb) ^ 2 = (p.im / Rb) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg p.im_pos.le hRb.le)]
  have hcos_diff : Real.cos (θa - θb) = Real.cos α := by
    rw [Real.cos_sub, hcos_a, hcos_b, hsin_a, hsin_b, ← hcos]
    ring
  have hsin_diff_pos : 0 < Real.sin (θa - θb) := by
    rw [Real.sin_sub, hsin_a, hcos_b, hcos_a, hsin_b]
    have : (p.re - ca) / Ra * (p.im / Rb) - p.im / Ra * ((p.re - cb) / Rb) =
        p.im * (cb - ca) / (Ra * Rb) := by ring
    rw [this]
    have : 0 < cb - ca := by linarith
    have := p.im_pos
    positivity
  have hdiff_lt_pi : θa - θb < Real.pi := by
    have hta : θa < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by rw [div_lt_one hRa]; linarith [(abs_lt.mp h1).2])
    have htb : -(Real.pi / 2) < θb := Real.neg_pi_div_two_lt_arcsin.mpr (by rw [lt_div_iff₀ hRb]; linarith [(abs_lt.mp h2).1])
    linarith
  have hdiff_pos : 0 < θa - θb := by
    by_contra hle
    push_neg at hle
    have hge : -Real.pi < θa - θb := by
      have hta : -(Real.pi / 2) < θa := Real.neg_pi_div_two_lt_arcsin.mpr (by rw [lt_div_iff₀ hRa]; linarith [(abs_lt.mp h1).1])
      have htb : θb < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by rw [div_lt_one hRb]; linarith [(abs_lt.mp h2).2])
      linarith
    have hsin_nonpos : Real.sin (θa - θb) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θa - θb)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  exact Real.injOn_cos ⟨hdiff_pos.le, hdiff_lt_pi.le⟩ ⟨hα0, hαpi⟩ hcos_diff

lemma integral_inv_sqrt_semicircle {c R a b : ℝ} (hR : 0 < R)
    (ha : c - R < a) (hb : b < c + R) (hab : a ≤ b) :
    ∫ x in a..b, (Real.sqrt (R ^ 2 - (x - c) ^ 2))⁻¹ =
      Real.arcsin ((b - c) / R) - Real.arcsin ((a - c) / R) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arcsin ((x - c) / R))
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hlt1 : c - R < x := lt_of_lt_of_le ha hx.1
    have hlt2 : x < c + R := lt_of_le_of_lt hx.2 hb
    have h1 : (x - c) / R ≠ -1 := by
      intro h; have : x - c = -R := by rw [div_eq_iff hR.ne'] at h; linarith
      linarith
    have h2 : (x - c) / R ≠ 1 := by
      intro h; have : x - c = R := by rw [div_eq_iff hR.ne'] at h; linarith
      linarith
    have hlin : HasDerivAt (fun t : ℝ => (t - c) / R) (1 / R) x := by
      simpa using ((hasDerivAt_id x).sub_const c).div_const R
    have hcomp := (Real.hasDerivAt_arcsin h1 h2).comp x hlin
    have hpos : 0 < R ^ 2 - (x - c) ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - ((x - c) / R) ^ 2) = Real.sqrt (R ^ 2 - (x - c) ^ 2) / R := by
      have e : 1 - ((x - c) / R) ^ 2 = (R ^ 2 - (x - c) ^ 2) / R ^ 2 := by field_simp
      rw [e, Real.sqrt_div hpos.le, Real.sqrt_sq hR.le]
    have hne : Real.sqrt (R ^ 2 - (x - c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine HasDerivAt.congr_deriv hcomp ?_
    change _ = (Real.sqrt (R ^ 2 - (x - c) ^ 2))⁻¹
    rw [hsq]
    field_simp
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
    exact (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'

lemma integral_inv_yBot02 : ∫ x in (0 : ℝ)..2, (yBot02 x)⁻¹ = 59 * Real.pi / 120 := by
  have ho := notch_re_order
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hcont : ContinuousOn (fun x => (yBot02 x)⁻¹) (Icc 0 2) :=
    yBot02_continuousOn.inv₀ fun x hx => by linarith [(yBot02_bounds hx.1 hx.2).1]
  have hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 → IntervalIntegrable (fun x => (yBot02 x)⁻¹) volume a b :=
    fun a b ha hab hb => (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 u1.re le_rfl ho.1.le (by linarith))
    (hint u1.re 2 ho.1.le (by linarith) le_rfl)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint u1.re q1.re ho.1.le ho.2.1.le (by linarith))
    (hint q1.re 2 (by linarith) (by linarith) le_rfl)).symm
  have hsplit3 := (intervalIntegral.integral_add_adjacent_intervals
    (hint q1.re u2.re (by linarith) ho.2.2.1.le ho.2.2.2.le)
    (hint u2.re 2 (by linarith) ho.2.2.2.le le_rfl)).symm
  rw [hsplit1, hsplit2, hsplit3]
  have hI0 : ∫ x in (0 : ℝ)..u1.re, (yBot02 x)⁻¹ =
      Real.arcsin ((u1.re - 1) / Real.sqrt 2) - Real.arcsin ((0 - 1) / Real.sqrt 2) := by
    have hcongr : EqOn (fun x => (yBot02 x)⁻¹) (fun x => (Real.sqrt (Real.sqrt 2 ^ 2 - (x - 1) ^ 2))⁻¹) (Icc 0 u1.re) := by
      intro x hx
      change (yBot02 x)⁻¹ = (Real.sqrt (Real.sqrt 2 ^ 2 - (x - 1) ^ 2))⁻¹
      unfold yBot02; rw [if_pos hx.2, Real.sq_sqrt two_pos.le]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le ho.1.le]; exact hcongr)]
    exact integral_inv_sqrt_semicircle hs2 (by linarith [sqrt_two_bounds.1])
      (by linarith [sqrt_two_bounds.1, ho.2.1, ho.2.2.1, ho.2.2.2]) ho.1.le
  have hI1 : ∫ x in u1.re..q1.re, (yBot02 x)⁻¹ =
      Real.arcsin ((q1.re - c1) / R1) - Real.arcsin ((u1.re - c1) / R1) := by
    have hcongr : ∀ x ∈ Ioo u1.re q1.re, (yBot02 x)⁻¹ = (Real.sqrt (R1 ^ 2 - (x - c1) ^ 2))⁻¹ := by
      intro x hx; unfold yBot02; rw [if_neg (not_le.mpr hx.1), if_pos hx.2.le]
    have hca : c1 - R1 < u1.re := by
      have : |u1.re - c1| < R1 := abs_lt_of_sq_lt_sq (by nlinarith [u1_on_C1, u1.im_pos]) R1_pos.le
      linarith [(abs_lt.mp this).1]
    have hcb : q1.re < c1 + R1 := by
      have : |q1.re - c1| < R1 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C1, q1.im_pos]) R1_pos.le
      linarith [(abs_lt.mp this).2]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)]
    · exact integral_inv_sqrt_semicircle R1_pos hca hcb ho.2.1.le
    · rw [Set.uIoc_of_le ho.2.1.le] at hx
      unfold yBot02; rw [if_neg (not_le.mpr hx.1), if_pos hx.2]
  have hI2 : ∫ x in q1.re..u2.re, (yBot02 x)⁻¹ =
      Real.arcsin ((u2.re - c2) / R2) - Real.arcsin ((q1.re - c2) / R2) := by
    have hca : c2 - R2 < q1.re := by
      have : |q1.re - c2| < R2 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C2, q1.im_pos]) R2_pos.le
      linarith [(abs_lt.mp this).1]
    have hcb : u2.re < c2 + R2 := by
      have : |u2.re - c2| < R2 := abs_lt_of_sq_lt_sq (by nlinarith [u2_on_C2, u2.im_pos]) R2_pos.le
      linarith [(abs_lt.mp this).2]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)]
    · exact integral_inv_sqrt_semicircle R2_pos hca hcb ho.2.2.1.le
    · rw [Set.uIoc_of_le ho.2.2.1.le] at hx
      unfold yBot02; rw [if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1), if_pos hx.2]
  have hI3 : ∫ x in u2.re..2, (yBot02 x)⁻¹ =
      Real.arcsin ((2 - 1) / Real.sqrt 2) - Real.arcsin ((u2.re - 1) / Real.sqrt 2) := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)]
    · exact integral_inv_sqrt_semicircle hs2 (by linarith [sqrt_two_bounds.1])
        (by linarith [sqrt_two_bounds.1]) ho.2.2.2.le
    · rw [Set.uIoc_of_le ho.2.2.2.le] at hx
      unfold yBot02; rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
        if_neg (not_le.mpr hx.1), Real.sq_sqrt two_pos.le]
  rw [hI0, hI1, hI2, hI3]
  -- Now evaluate the 4 telescoping differences!
  have hd_ends : Real.arcsin ((2 - 1) / Real.sqrt 2) - Real.arcsin ((0 - 1) / Real.sqrt 2) = Real.pi / 2 := by
    have h1 : (2 - 1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [div_eq_div_iff hs2.ne' two_ne_zero]; nlinarith [hsq]
    have h2 : (0 - 1 : ℝ) / Real.sqrt 2 = -(Real.sqrt 2 / 2) := by
      rw [show (0 - 1 : ℝ) / Real.sqrt 2 = -((2 - 1) / Real.sqrt 2) by ring, h1]
    rw [h1, h2, Real.arcsin_neg, ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have hd_u1 : Real.arcsin ((u1.re - 1) / Real.sqrt 2) - Real.arcsin ((u1.re - c1) / R1) = psi := by
    have hcos := cos_smallerAngle_semicircles hs2 R1_pos
      (by rw [Real.sq_sqrt two_pos.le]; norm_num : ((mkH 0 1 one_pos).re - 1) ^ 2 + (mkH 0 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
      (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1 q1_on_C1 ho.1 ho.2.1
    rw [angle_u1, Real.cos_pi_sub] at hcos
    exact arcsin_sub_of_semicircles hs2 R1_pos
      (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1
      (by linarith [q1_re_lt_c1, q1_bounds.1]) (by unfold psi; linarith [Real.pi_pos])
      (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
  have hd_q1 : Real.arcsin ((q1.re - c2) / R2) - Real.arcsin ((q1.re - c1) / R1) = Real.pi - phi := by
    have hcos := cos_smallerAngle_semicircles R1_pos R2_pos u1_on_C1 q1_on_C1 q1_on_C2 u2_on_C2
      ho.2.1 ho.2.2.1
    rw [angle_q1] at hcos
    have hcos' : (q1.im ^ 2 + (q1.re - c2) * (q1.re - c1)) / (R2 * R1) = Real.cos (Real.pi - phi) := by
      rw [Real.cos_pi_sub, hcos, neg_div, neg_neg, mul_comm R2 R1, mul_comm (q1.re - c2)]
    exact arcsin_sub_of_semicircles R2_pos R1_pos q1_on_C2 q1_on_C1
      (by linarith [c2_lt_q1_re, q1_re_lt_c1]) (by unfold phi; linarith [Real.pi_pos])
      (by unfold phi; linarith [Real.pi_pos]) hcos'
  have hd_u2 : Real.arcsin ((u2.re - c2) / R2) - Real.arcsin ((u2.re - 1) / Real.sqrt 2) = psi := by
    have hcos := cos_smallerAngle_semicircles R2_pos hs2 q1_on_C2 u2_on_C2
      (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0)
      (by rw [Real.sq_sqrt two_pos.le]; norm_num : ((mkH 2 1 one_pos).re - 1) ^ 2 + (mkH 2 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
      ho.2.2.1 ho.2.2.2
    rw [angle_u2, Real.cos_pi_sub] at hcos
    have hc2_lt_1 : c2 < 1 := by
      unfold c2
      have hpos : 0 < 2 * (u2.re - q1.re) := by linarith [ho.2.2.1]
      rw [div_lt_iff₀ hpos]
      have h1 := q1_bounds; have h2 := u2_re_bounds; have h3 := u2_im_bounds
      have hu2_sq : u2.re ^ 2 + u2.im ^ 2 = 2 * u2.re + 1 := by linarith [u2_on_C0]
      nlinarith
    exact arcsin_sub_of_semicircles R2_pos hs2 u2_on_C2
      (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0) hc2_lt_1
      (by unfold psi; linarith [Real.pi_pos]) (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
  have hphi : phi = Real.pi / 6 := rfl
  have hpsi : psi = 33 * Real.pi / 80 := rfl
  rw [hpsi] at hd_u1 hd_u2
  rw [hphi] at hd_q1
  linarith

lemma P_volume_eq : volume.real P = 59 * Real.pi / 120 := by
  have hvol := UpperHalfPlane.volume_eq_lintegral P
  -- Express as an integral over ℝ × ℝ via Complex.volume_preserving_equivRealProd
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ yBot p.1 ≤ p.2 ∧ p.2 ≤ yTop p.1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 4} := measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | yBot p.1 ≤ p.2} :=
      measurableSet_le (yBot_continuous.measurable.comp measurable_fst) measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ yTop p.1} :=
      measurableSet_le measurable_snd (yTop_continuous.measurable.comp measurable_fst)
    exact h1.inter (h2.inter (h3.inter h4))
  have himg : Complex.equivRealProd '' (((↑) : Plane → ℂ) '' P) = S := by
    ext ⟨x, y⟩
    simp only [mem_image, S, mem_setOf_eq, P]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hxy⟩
      have hx : z.re = x := congr_arg Prod.fst hxy
      have hy : z.im = y := congr_arg Prod.snd hxy
      rw [← hx, ← hy]; exact hz
    · rintro ⟨h1, h2, h3, h4⟩
      have hypos : 0 < y := by linarith [(yBot_bounds x).1]
      refine ⟨(mkH x y hypos : ℂ), ⟨mkH x y hypos, ⟨h1, h2, h3, h4⟩, rfl⟩, rfl⟩
  have hmp : MeasurePreserving Complex.equivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hlint : volume P = ∫⁻ p : ℝ × ℝ in S, ENNReal.ofReal ((p.2 ^ 2)⁻¹) := by
    have hemb : MeasurableEmbedding Complex.equivRealProd :=
      Complex.measurableEquivRealProd.measurableEmbedding
    rw [hvol, ← himg, ← hmp.setLIntegral_comp_preimage_emb hemb]
    rw [Set.preimage_image_eq _ Complex.equivRealProd.injective]
    apply setLIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr P_isClosed.measurableSet)
    rintro _ ⟨z, -, rfl⟩
    simp only [Function.comp_apply, Complex.equivRealProd_apply, UpperHalfPlane.coe_im,
      ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (z.im ^ 2)⁻¹)]
    congr 1; ext
    simp [Real.nnnorm_of_nonneg z.im_pos.le, one_div, inv_pow]
  -- Apply Tonelli's theorem on S
  have htonelli : ∫⁻ p : ℝ × ℝ in S, ENNReal.ofReal ((p.2 ^ 2)⁻¹) =
      ∫⁻ x in Icc (0 : ℝ) 4, ENNReal.ofReal ((yBot x)⁻¹ - (yTop x)⁻¹) := by
    have hm : Measurable (S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)).indicator hS_meas
    rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 4
    · rw [indicator_of_mem hx]
      have hsec : ∀ y, S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x, y) =
          (Icc (yBot x) (yTop x)).indicator (fun y : ℝ => ENNReal.ofReal ((y ^ 2)⁻¹)) y := fun y => by
        by_cases hy : y ∈ Icc (yBot x) (yTop x)
        · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ S from ⟨hx.1, hx.2, hy.1, hy.2⟩)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ⟨h.2.2.1, h.2.2.2⟩)]
      simp_rw [hsec, lintegral_indicator measurableSet_Icc]
      have hle : yBot x ≤ yTop x := (yBot_lt_yTop x).le
      have hpos : 0 < yBot x := by linarith [(yBot_bounds x).1]
      have hint_y : ∫ y in yBot x..yTop x, (y ^ 2)⁻¹ = (yBot x)⁻¹ - (yTop x)⁻¹ := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -y⁻¹)
          (f' := fun y : ℝ => (y ^ 2)⁻¹) (a := yBot x) (b := yTop x)
          (fun y hy => by
            rw [Set.uIcc_of_le hle] at hy
            have hyne : y ≠ 0 := by linarith [hy.1]
            have h1 := (hasDerivAt_inv hyne).neg
            rw [neg_neg] at h1
            exact h1)
          (ContinuousOn.intervalIntegrable (μ := volume) (by
            rw [Set.uIcc_of_le hle]
            exact ContinuousOn.inv₀ (by fun_prop) fun y hy => pow_ne_zero 2 (lt_of_lt_of_le hpos hy.1).ne'))
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hint_y]
      · exact (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ (by fun_prop)
          fun y hy => pow_ne_zero 2 (lt_of_lt_of_le hpos hy.1).ne'))
      · exact ae_of_all _ fun y => by positivity
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y, S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x, y) = 0 := fun y =>
        indicator_of_notMem (fun h => hx ⟨h.1, h.2.1⟩) _
      simp_rw [hzero, lintegral_zero]
  have hreal_eq : volume.real P = ∫ x in (0 : ℝ)..4, ((yBot x)⁻¹ - (yTop x)⁻¹) := by
    rw [Measure.real, hlint, htonelli]
    have hcont : ContinuousOn (fun x => (yBot x)⁻¹ - (yTop x)⁻¹) (Icc 0 4) :=
      (yBot_continuous.continuousOn.inv₀ fun x _ => by linarith [(yBot_bounds x).1]).sub
        (yTop_continuous.continuousOn.inv₀ fun x _ => by linarith [(yBot_bounds x).1, yBot_lt_yTop x])
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_of_all _ fun x => sub_nonneg.mpr (inv_anti₀ (by linarith [(yBot_bounds x).1]) (yBot_lt_yTop x).le))]
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ =>
      sub_nonneg.mpr (inv_anti₀ (by linarith [(yBot_bounds x).1]) (yBot_lt_yTop x).le))]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  rw [hreal_eq]
  have hi1 : IntervalIntegrable (fun x => (yBot x)⁻¹) volume 0 4 :=
    (yBot_continuous.inv₀ fun x => by linarith [(yBot_bounds x).1]).intervalIntegrable (μ := volume) 0 4
  have hi2 : IntervalIntegrable (fun x => (yTop x)⁻¹) volume 0 4 :=
    (yTop_continuous.inv₀ fun x => by linarith [(yBot_bounds x).1, yBot_lt_yTop x]).intervalIntegrable (μ := volume) 0 4
  rw [intervalIntegral.integral_sub hi1 hi2]
  have hbot_int : ∫ x in (0 : ℝ)..4, (yBot x)⁻¹ = 2 * ∫ x in (0 : ℝ)..2, (yBot02 x)⁻¹ := by
    have h1 : (∫ x in (0 : ℝ)..4, (yBot x)⁻¹) =
        (∫ x in (0 : ℝ)..2, (yBot x)⁻¹) + ∫ x in (2 : ℝ)..4, (yBot x)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals
      ((yBot_continuous.inv₀ fun x => by linarith [(yBot_bounds x).1]).intervalIntegrable (μ := volume) 0 2)
      ((yBot_continuous.inv₀ fun x => by linarith [(yBot_bounds x).1]).intervalIntegrable (μ := volume) 2 4)).symm
    rw [h1]
    have h02 : ∫ x in (0 : ℝ)..2, (yBot x)⁻¹ = ∫ x in (0 : ℝ)..2, (yBot02 x)⁻¹ :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
        rw [yBot_eq_on_02 hx.1 hx.2]
    have h24 : ∫ x in (2 : ℝ)..4, (yBot x)⁻¹ = ∫ x in (0 : ℝ)..2, (yBot02 x)⁻¹ := by
      have hcomp : (∫ x in (0 : ℝ)..2, (yBot (x + 2))⁻¹) = ∫ x in (2 : ℝ)..4, (yBot x)⁻¹ := by
        have h := intervalIntegral.integral_comp_add_right (fun x => (yBot x)⁻¹) (2 : ℝ) (a := 0) (b := 2)
        first
          | (rw [h]; norm_num; done)
          | (norm_num at h ⊢; exact h)
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
        change (yBot (x + 2))⁻¹ = (yBot02 x)⁻¹
        rw [yBot_periodic, yBot_eq_on_02 hx.1 hx.2]
    rw [h02, h24]; ring
  have htop_int : ∫ x in (0 : ℝ)..4, (yTop x)⁻¹ = ∫ x in (0 : ℝ)..2, (yBot02 x)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_div (f := fun u => (yBot u)⁻¹) (a := (0 : ℝ)) (b := 4) (c := 2) (by norm_num)
    norm_num at hcomp
    have hfun : (fun x : ℝ => (yTop x)⁻¹) = fun x => 2⁻¹ * (yBot (x / 2))⁻¹ := by
      funext x; unfold yTop; rw [mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul, hcomp]
    have : 2⁻¹ * (2 * ∫ u in (0 : ℝ)..2, (yBot u)⁻¹) = ∫ u in (0 : ℝ)..2, (yBot u)⁻¹ := by ring
    rw [this]
    exact intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
      rw [yBot_eq_on_02 hx.1 hx.2]
  rw [hbot_int, htop_int, integral_inv_yBot02]
  ring

lemma P_volume_rational : RationalInPi (volume.real P) :=
  ⟨59 / 120, by rw [P_volume_eq]; push_cast; ring⟩

/-! ### Section 5: `∃ T, IsTiling P T` (the binary tiling) -/

noncomputable def tileIso (k m : ℤ) : Plane ≃ᵢ Plane :=
  (shiftIso (4 * (m : ℝ))).trans (scaleIso ((2 : ℝ) ^ k) (zpow_pos two_pos k))

@[simp] lemma tileIso_re (k m : ℤ) (z : Plane) :
    (tileIso k m z).re = (2 : ℝ) ^ k * (4 * (m : ℝ) + z.re) := by
  simp [tileIso]

@[simp] lemma tileIso_im (k m : ℤ) (z : Plane) :
    (tileIso k m z).im = (2 : ℝ) ^ k * z.im := by
  simp [tileIso]

lemma mem_tileIso_P (k m : ℤ) (z : Plane) :
    z ∈ tileIso k m '' P ↔
      4 * (m : ℝ) * (2 : ℝ) ^ k ≤ z.re ∧ z.re ≤ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k * yBot (z.re / (2 : ℝ) ^ k) ≤ z.im ∧
      z.im ≤ (2 : ℝ) ^ (k + 1) * yBot (z.re / (2 : ℝ) ^ (k + 1)) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hper : ∀ (n : ℤ) (x : ℝ), yBot (x + 2 * (n : ℝ)) = yBot x := fun n x => by
    unfold yBot
    have hdiv : (x + 2 * (n : ℝ)) / 2 = x / 2 + n := by ring
    rw [hdiv, Int.floor_add_intCast]; push_cast; congr 1; ring
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [tileIso_re, tileIso_im]
    have hdiv1 : (2 : ℝ) ^ k * (4 * (m : ℝ) + w.re) / (2 : ℝ) ^ k = w.re + 2 * ((2 * m : ℤ) : ℝ) := by
      field_simp; push_cast; ring
    have hdiv2 : (2 : ℝ) ^ k * (4 * (m : ℝ) + w.re) / (2 : ℝ) ^ (k + 1) = w.re / 2 + 2 * (m : ℝ) := by
      rw [zpow_add_one₀ two_ne_zero]; field_simp; ring
    refine ⟨by nlinarith [hw.1], by nlinarith [hw.2.1], ?_, ?_⟩
    · rw [hdiv1, hper]; nlinarith [hw.2.2.1]
    · rw [hdiv2, hper, zpow_add_one₀ two_ne_zero]
      have := hw.2.2.2; unfold yTop at this; nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    let w : Plane := (tileIso k m).symm z
    have hw_re : w.re = z.re / (2 : ℝ) ^ k - 4 * (m : ℝ) := by
      have := congr_arg UpperHalfPlane.re ((tileIso k m).apply_symm_apply z)
      rw [tileIso_re] at this
      have hk' := hk.ne'
      field_simp at this ⊢; linarith
    have hw_im : w.im = z.im / (2 : ℝ) ^ k := by
      have := congr_arg UpperHalfPlane.im ((tileIso k m).apply_symm_apply z)
      rw [tileIso_im] at this
      have hk' := hk.ne'
      field_simp at this ⊢; linarith
    refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, (tileIso k m).apply_symm_apply z⟩
    · rw [hw_re, sub_nonneg, le_div_iff₀ hk]; linarith
    · rw [hw_re, sub_le_iff_le_add, div_le_iff₀ hk]; linarith
    · rw [hw_im, le_div_iff₀ hk]
      have : w.re + 2 * ((2 * m : ℤ) : ℝ) = z.re / (2 : ℝ) ^ k := by
        rw [hw_re]; push_cast; ring
      rw [← hper (2 * m) w.re, this]; linarith
    · rw [hw_im, div_le_iff₀ hk]
      unfold yTop
      have : w.re / 2 + 2 * (m : ℝ) = z.re / (2 : ℝ) ^ (k + 1) := by
        rw [hw_re, zpow_add_one₀ two_ne_zero]; field_simp; ring
      rw [← hper m (w.re / 2), this]
      have e : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := zpow_add_one₀ two_ne_zero k
      have h5 : z.im ≤ ((2 : ℝ) ^ k * 2) * yBot (z.re / (2 : ℝ) ^ (k + 1)) := by
        rw [← e]; exact h4
      linarith

lemma P_tiles : ∃ T, IsTiling P T := by
  let T : Set (Set Plane) := {A | ∃ k m : ℤ, A = tileIso k m '' P}
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨k, m, rfl⟩
    exact ⟨tileIso k m, rfl⟩
  · ext z
    simp only [mem_sUnion, mem_univ, iff_true]
    -- Find k : ℤ such that 2^k * yBot(z.re / 2^k) ≤ z.im < 2^(k+1) * yBot(z.re / 2^(k+1))
    -- Note: f(k) = 2^k * yBot(z.re / 2^k) is strictly increasing!
    -- Wait: yBot(u) ≤ q1.im < 2 ≤ 2 * yBot(u/2), so f(k) < f(k+1) for ALL k : ℤ!
    -- And f(k) → 0 as k → -∞, f(k) → ∞ as k → +∞!
    let f : ℤ → ℝ := fun k => (2 : ℝ) ^ k * yBot (z.re / (2 : ℝ) ^ k)
    have hf_strict : ∀ k : ℤ, f k < f (k + 1) := fun k => by
      dsimp [f]
      rw [zpow_add_one₀ two_ne_zero]
      have hk : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      have h1 := (yBot_bounds (z.re / (2 : ℝ) ^ k)).2
      have h2 := (yBot_bounds (z.re / ((2 : ℝ) ^ k * 2))).1
      have hq := q1_bounds.2.2.2
      nlinarith
    have hf_mono : StrictMono f := strictMono_int_of_lt_succ hf_strict
    have hex_lo : ∃ k : ℤ, f k ≤ z.im := by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / z.im)
      refine ⟨-(n : ℤ), ?_⟩
      dsimp [f]
      rw [zpow_neg, zpow_natCast]
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 := (yBot_bounds (z.re / ((2 : ℝ) ^ n)⁻¹)).2
      have hq := q1_bounds.2.2.2
      have hlt : 2 / z.im < (2 : ℝ) ^ n := lt_trans hn h2n
      rw [div_lt_iff₀ z.im_pos] at hlt
      rw [inv_mul_le_iff₀ hpos]
      nlinarith
    have hex_hi : ∃ k : ℤ, z.im < f k := by
      obtain ⟨n, hn⟩ := exists_nat_gt z.im
      refine ⟨(n : ℤ), ?_⟩
      dsimp [f]
      rw [zpow_natCast]
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h1 := (yBot_bounds (z.re / (2 : ℝ) ^ n)).1
      nlinarith
    obtain ⟨k0, hk0⟩ := hex_lo
    obtain ⟨k1, hk1⟩ := hex_hi
    -- Greatest k such that f k ≤ z.im
    have hbdd : BddAbove {k : ℤ | f k ≤ z.im} := ⟨k1, fun k hk =>
      le_of_lt (hf_mono.lt_iff_lt.mp (lt_of_le_of_lt hk hk1))⟩
    obtain ⟨k, hk_le, hk_max⟩ := Int.exists_greatest_of_bdd hbdd ⟨k0, hk0⟩
    have hk_next : z.im < f (k + 1) := by
      by_contra h
      push_neg at h
      have := hk_max (k + 1) h
      omega
    let m : ℤ := ⌊z.re / (4 * (2 : ℝ) ^ k)⌋
    refine ⟨tileIso k m '' P, ⟨k, m, rfl⟩, ?_⟩
    rw [mem_tileIso_P]
    have h4k : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
    have hm1 : (m : ℝ) ≤ z.re / (4 * (2 : ℝ) ^ k) := Int.floor_le _
    have hm2 : z.re / (4 * (2 : ℝ) ^ k) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h4k] at hm1
    rw [div_lt_iff₀ h4k] at hm2
    exact ⟨by linarith, by linarith, hk_le, hk_next.le⟩
  · rintro A ⟨k1, m1, rfl⟩ B ⟨k2, m2, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have himg1 : interior (tileIso k1 m1 '' P) = tileIso k1 m1 '' interior P :=
      (tileIso k1 m1).toHomeomorph.image_interior P |>.symm
    have himg2 : interior (tileIso k2 m2 '' P) = tileIso k2 m2 '' interior P :=
      (tileIso k2 m2).toHomeomorph.image_interior P |>.symm
    rw [himg1] at hz1; rw [himg2] at hz2
    obtain ⟨w1, hw1, hzw1⟩ := hz1
    obtain ⟨w2, hw2, hzw2⟩ := hz2
    rw [interior_P] at hw1 hw2
    have h1 : 4 * (m1 : ℝ) * (2 : ℝ) ^ k1 < z.re ∧ z.re < 4 * ((m1 : ℝ) + 1) * (2 : ℝ) ^ k1 ∧
        (2 : ℝ) ^ k1 * yBot (z.re / (2 : ℝ) ^ k1) < z.im ∧
        z.im < (2 : ℝ) ^ (k1 + 1) * yBot (z.re / (2 : ℝ) ^ (k1 + 1)) := by
      have hper : ∀ (n : ℤ) (x : ℝ), yBot (x + 2 * (n : ℝ)) = yBot x := fun n x => by
        unfold yBot
        have hdiv : (x + 2 * (n : ℝ)) / 2 = x / 2 + n := by ring
        rw [hdiv, Int.floor_add_intCast]; push_cast; congr 1; ring
      rw [← hzw1]; simp only [tileIso_re, tileIso_im]
      have hk : (0 : ℝ) < (2 : ℝ) ^ k1 := zpow_pos two_pos k1
      have hdiv1 : (2 : ℝ) ^ k1 * (4 * (m1 : ℝ) + w1.re) / (2 : ℝ) ^ k1 = w1.re + 2 * ((2 * m1 : ℤ) : ℝ) := by
        field_simp; push_cast; ring
      have hdiv2 : (2 : ℝ) ^ k1 * (4 * (m1 : ℝ) + w1.re) / (2 : ℝ) ^ (k1 + 1) = w1.re / 2 + 2 * (m1 : ℝ) := by
        rw [zpow_add_one₀ two_ne_zero]; field_simp; ring
      refine ⟨by nlinarith [hw1.1], by nlinarith [hw1.2.1], ?_, ?_⟩
      · rw [hdiv1, hper]; nlinarith [hw1.2.2.1]
      · rw [hdiv2, hper, zpow_add_one₀ two_ne_zero]; unfold yTop at hw1; nlinarith [hw1.2.2.2]
    have h2 : 4 * (m2 : ℝ) * (2 : ℝ) ^ k2 < z.re ∧ z.re < 4 * ((m2 : ℝ) + 1) * (2 : ℝ) ^ k2 ∧
        (2 : ℝ) ^ k2 * yBot (z.re / (2 : ℝ) ^ k2) < z.im ∧
        z.im < (2 : ℝ) ^ (k2 + 1) * yBot (z.re / (2 : ℝ) ^ (k2 + 1)) := by
      have hper : ∀ (n : ℤ) (x : ℝ), yBot (x + 2 * (n : ℝ)) = yBot x := fun n x => by
        unfold yBot
        have hdiv : (x + 2 * (n : ℝ)) / 2 = x / 2 + n := by ring
        rw [hdiv, Int.floor_add_intCast]; push_cast; congr 1; ring
      rw [← hzw2]; simp only [tileIso_re, tileIso_im]
      have hk : (0 : ℝ) < (2 : ℝ) ^ k2 := zpow_pos two_pos k2
      have hdiv1 : (2 : ℝ) ^ k2 * (4 * (m2 : ℝ) + w2.re) / (2 : ℝ) ^ k2 = w2.re + 2 * ((2 * m2 : ℤ) : ℝ) := by
        field_simp; push_cast; ring
      have hdiv2 : (2 : ℝ) ^ k2 * (4 * (m2 : ℝ) + w2.re) / (2 : ℝ) ^ (k2 + 1) = w2.re / 2 + 2 * (m2 : ℝ) := by
        rw [zpow_add_one₀ two_ne_zero]; field_simp; ring
      refine ⟨by nlinarith [hw2.1], by nlinarith [hw2.2.1], ?_, ?_⟩
      · rw [hdiv1, hper]; nlinarith [hw2.2.2.1]
      · rw [hdiv2, hper, zpow_add_one₀ two_ne_zero]; unfold yTop at hw2; nlinarith [hw2.2.2.2]
    let f : ℤ → ℝ := fun k => (2 : ℝ) ^ k * yBot (z.re / (2 : ℝ) ^ k)
    have hf_mono : StrictMono f := strictMono_int_of_lt_succ fun k => by
      dsimp [f]; rw [zpow_add_one₀ two_ne_zero]
      have hk : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      have hb1 := (yBot_bounds (z.re / (2 : ℝ) ^ k)).2
      have hb2 := (yBot_bounds (z.re / ((2 : ℝ) ^ k * 2))).1
      have hq := q1_bounds.2.2.2
      nlinarith
    have hk_eq : k1 = k2 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : k1 + 1 ≤ k2 := by omega
        have : f (k1 + 1) ≤ f k2 := hf_mono.monotone hle
        linarith [h1.2.2.2, h2.2.2.1]
      · have hle : k2 + 1 ≤ k1 := by omega
        have : f (k2 + 1) ≤ f k1 := hf_mono.monotone hle
        linarith [h2.2.2.2, h1.2.2.1]
    subst hk_eq
    have hm_eq : m1 = m2 := by
      have h4k : (0 : ℝ) < 4 * (2 : ℝ) ^ k1 := by positivity
      have hm12 : (m1 : ℝ) < (m2 : ℝ) + 1 := by nlinarith [h1.1, h2.2.1]
      have hm21 : (m2 : ℝ) < (m1 : ℝ) + 1 := by nlinarith [h2.1, h1.2.1]
      have : m1 < m2 + 1 := by exact_mod_cast hm12
      have : m2 < m1 + 1 := by exact_mod_cast hm21
      omega
    subst hm_eq
    exact hne rfl
  · intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    -- K is compact, so z.re is bounded in [-M, M] and z.im is bounded in [c_lo, c_hi] with c_lo > 0
    have hre_bd : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, |z.re| ≤ M := by
      obtain ⟨M, hM⟩ := (hK.image UpperHalfPlane.continuous_re).isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max M 1, by positivity, fun z hz => ?_⟩
      have := hM (mem_image_of_mem _ hz)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      exact this.trans (le_max_left _ _)
    have him_bd : ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ ∀ z ∈ K, c_lo ≤ z.im ∧ z.im ≤ c_hi := by
      obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hKne UpperHalfPlane.continuous_im.continuousOn
      obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hKne UpperHalfPlane.continuous_im.continuousOn
      exact ⟨zmin.im, zmax.im, zmin.im_pos, fun z hz => ⟨hmin hz, hmax hz⟩⟩
    obtain ⟨M, hMpos, hM⟩ := hre_bd
    obtain ⟨c_lo, c_hi, hclo_pos, hclo_hi⟩ := him_bd
    -- Only finitely many (k, m) can have (tileIso k m '' P ∩ K).Nonempty
    obtain ⟨K1, hK1⟩ := exists_nat_gt (4 / c_lo)
    obtain ⟨K2, hK2⟩ := exists_nat_gt c_hi
    let kLo : ℤ := -(K1 : ℤ)
    let kHi : ℤ := (K2 : ℤ)
    let mBound : ℤ := ⌈M / (4 * (2 : ℝ) ^ kLo)⌉ + 2
    have hsub : {A ∈ T | (A ∩ K).Nonempty} ⊆
        (fun p : ℤ × ℤ => tileIso p.1 p.2 '' P) ''
          ((Icc kLo kHi) ×ˢ (Icc (-mBound) mBound)) := by
      rintro A ⟨⟨k, m, rfl⟩, z, hzP, hzK⟩
      rw [mem_tileIso_P] at hzP
      obtain ⟨hlo, hhi⟩ := hclo_hi z hzK
      have hre := abs_le.mp (hM z hzK)
      have hk_ge : kLo ≤ k := by
        by_contra hlt
        push_neg at hlt
        have hk_le : k ≤ -(K1 : ℤ) - 1 := by omega
        have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (-(K1 : ℤ)) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        have h2K1 : (K1 : ℝ) < (2 : ℝ) ^ K1 := by exact_mod_cast Nat.lt_two_pow_self
        have hbot_hi := (yBot_bounds (z.re / (2 : ℝ) ^ (k + 1))).2
        have hq := q1_bounds.2.2.2
        have h4 : 4 / c_lo < (2 : ℝ) ^ K1 := lt_trans hK1 h2K1
        rw [div_lt_iff₀ hclo_pos] at h4
        rw [zpow_neg, zpow_natCast] at h2k
        have hinv : (2 : ℝ) ^ (k + 1) * yBot (z.re / (2 : ℝ) ^ (k + 1)) < c_lo := by
          have : (2 : ℝ) ^ (k + 1) * 2 ≤ ((2 : ℝ) ^ K1)⁻¹ * 2 := by linarith
          have hpos : (0 : ℝ) < (2 : ℝ) ^ K1 := by positivity
          have : ((2 : ℝ) ^ K1)⁻¹ * 2 < c_lo := by
            rw [inv_mul_lt_iff₀ hpos]; linarith
          nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) (k + 1)]
        linarith [hzP.2.2.2]
      have hk_le : k ≤ kHi := by
        by_contra hgt
        push_neg at hgt
        have h2k : (2 : ℝ) ^ K2 ≤ (2 : ℝ) ^ k := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)
        have h2K2 : (K2 : ℝ) < (2 : ℝ) ^ K2 := by exact_mod_cast Nat.lt_two_pow_self
        have hbot_lo := (yBot_bounds (z.re / (2 : ℝ) ^ k)).1
        nlinarith [hzP.2.2.1]
      have hm_bd : -mBound ≤ m ∧ m ≤ mBound := by
        have h2k_ge : (2 : ℝ) ^ kLo ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk_ge
        have h4k_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
        have h4kLo_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ kLo := by positivity
        have hratio : M / (4 * (2 : ℝ) ^ k) ≤ M / (4 * (2 : ℝ) ^ kLo) :=
          div_le_div_of_nonneg_left hMpos.le h4kLo_pos (by linarith)
        have hceil : M / (4 * (2 : ℝ) ^ kLo) ≤ (⌈M / (4 * (2 : ℝ) ^ kLo)⌉ : ℝ) := Int.le_ceil _
        have hm1 : (m : ℝ) ≤ M / (4 * (2 : ℝ) ^ k) := by
          rw [le_div_iff₀ h4k_pos]; linarith [hzP.1, hre.2]
        have hm2 : -M / (4 * (2 : ℝ) ^ k) ≤ (m : ℝ) + 1 := by
          rw [div_le_iff₀ h4k_pos]; linarith [hzP.2.1, hre.1]
        have hm_hi : (m : ℝ) ≤ (mBound : ℝ) := by
          dsimp [mBound]; push_cast; linarith
        have hm_lo : -(mBound : ℝ) ≤ (m : ℝ) := by
          dsimp [mBound]; push_cast; rw [neg_div] at hm2; linarith
        exact ⟨by exact_mod_cast hm_lo, by exact_mod_cast hm_hi⟩
      exact ⟨(k, m), ⟨⟨hk_ge, hk_le⟩, hm_bd⟩, rfl⟩
    exact ((Set.finite_Icc kLo kHi).prod (Set.finite_Icc (-mBound) mBound)).image _ |>.subset hsub

/-! ### Section 6: No tiling by `P` has a cocompact symmetry group -/

lemma volume_graph_zero (f : ℝ → ℝ) (hf : Continuous f) :
    volume {p : ℝ × ℝ | p.2 = f p.1} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    isClosed_eq continuous_snd (hf.comp continuous_fst) |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1}) = 0 := by
    intro x
    have hsec : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f x} := by ext y; simp
    rw [hsec, Real.volume_singleton]
  simp only [h0, lintegral_zero]

lemma volume_vert_zero (c : ℝ) :
    volume {p : ℝ × ℝ | p.1 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = c} :=
    isClosed_eq continuous_fst continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have h0 : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c}) = 0 := by
    intro y
    have hsec : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c} = {c} := by ext x; simp
    rw [hsec, Real.volume_singleton]
  simp only [h0, lintegral_zero]

lemma frontier_P_measure_zero : volume (frontier P) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hzero : volume (((↑) : Plane → ℂ) '' frontier P) = 0 := by
    have hsub : ((↑) : Plane → ℂ) '' frontier P ⊆
        Complex.equivRealProd ⁻¹'
          ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.1 = 4} ∪
           {p : ℝ × ℝ | p.2 = yBot p.1} ∪ {p : ℝ × ℝ | p.2 = yTop p.1}) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [frontier_P_eq, mem_iUnion] at hz
      obtain ⟨i, hi⟩ := hz
      fin_cases i
      all_goals
        simp only [side_0, side_1, side_2, side_3, side_4, side_5, side_6, side_7,
          side_8, side_9, side_10, side_11, side_12, side_13, mem_setOf_eq] at hi
        simp only [mem_preimage, mem_union, mem_setOf_eq, Complex.equivRealProd_apply,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        tauto
    refine measure_mono_null hsub ?_
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas : MeasurableSet
        ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.1 = 4} ∪
         {p : ℝ × ℝ | p.2 = yBot p.1} ∪ {p : ℝ × ℝ | p.2 = yTop p.1}) := by
      refine (((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_fst continuous_const)).union
        (isClosed_eq continuous_snd (yBot_continuous.comp continuous_fst))).union
        (isClosed_eq continuous_snd (yTop_continuous.comp continuous_fst)) |>.measurableSet
    change volume (Complex.measurableEquivRealProd ⁻¹' _) = 0
    rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact volume_vert_zero 0
    · exact volume_vert_zero 4
    · exact volume_graph_zero yBot yBot_continuous
    · exact volume_graph_zero yTop yTop_continuous
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

/-! ### Sector lower bound via rotation invariance of Lebesgue measure on `ℂ` -/

def HasSector (A : Set Plane) (x : Plane) (p q : ℕ) : Prop :=
  ∃ (ρ0 θ0 : ℝ), 0 < ρ0 ∧
    ∀ (ρ θ : ℝ), 0 < ρ → ρ < ρ0 → θ0 < θ → θ < θ0 + (p : ℝ) / (q : ℝ) * (2 * Real.pi) →
      ∃ hy : 0 < x.im + ρ * Real.sin θ,
        mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy ∈ A

lemma volume_rot_complex (α : ℝ) (s : Set ℂ) :
    volume ((fun w : ℂ => Complex.exp (α * Complex.I) * w) '' s) = volume s := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w => Complex.exp (α * Complex.I) * w
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun r x => by simp [Complex.real_smul]; ring }
  have hdet : LinearMap.det L = 1 := by
    let b := Complex.basisOneI
    rw [← LinearMap.det_toMatrix b]
    have hM : LinearMap.toMatrix b b L =
        !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, b, LinearMap.toMatrix_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
          Complex.exp_mul_I]
    rw [hM, Matrix.det_fin_two_of]
    simpa [mul_comm, sq] using Real.cos_sq_add_sin_sq α
  have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) L s
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma volume_wedge_eq (ρ1 θ0 : ℝ) (hρ : 0 < ρ1) (p q : ℕ) (hq : 3 ≤ q) (hp : p ≤ q) :
    let S : Set ℂ := {w | ∃ ρ θ, 0 < ρ ∧ ρ < ρ1 ∧ θ0 < θ ∧
      θ < θ0 + (p : ℝ) / (q : ℝ) * (2 * Real.pi) ∧
      w = ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩}
    ((p : ENNReal) / (q : ENNReal)) * volume (Metric.ball (0 : ℂ) ρ1) ≤ volume S := by
  intro S
  have hq_pos : (0 : ℝ) < q := by positivity
  set δ : ℝ := 2 * Real.pi / (q : ℝ)
  have hδ_pos : 0 < δ := div_pos (by positivity) hq_pos
  have hδ_lt_pi : δ < Real.pi := by
    dsimp [δ]; rw [div_lt_iff₀ hq_pos]
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [Real.pi_pos]
  let W0 : Set ℂ := {w : ℂ | ‖w‖ < ρ1 ∧ 0 < w.im ∧ 0 < w.re * Real.sin δ - w.im * Real.cos δ}
  have hW0_open : IsOpen W0 := by
    have h1 : IsOpen {w : ℂ | ‖w‖ < ρ1} := isOpen_lt continuous_norm continuous_const
    have h2 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have h3 : IsOpen {w : ℂ | 0 < w.re * Real.sin δ - w.im * Real.cos δ} :=
      isOpen_lt continuous_const ((Complex.continuous_re.mul continuous_const).sub
        (Complex.continuous_im.mul continuous_const))
    exact h1.inter (h2.inter h3)
  let rot : ℕ → ℂ → ℂ := fun k w => Complex.exp ((θ0 + (k : ℝ) * δ) * Complex.I) * w
  let W : ℕ → Set ℂ := fun k => rot k '' W0
  have hW_vol : ∀ k, volume (W k) = volume W0 := fun k => by
    have e : rot k = fun w => Complex.exp (((θ0 + (k : ℝ) * δ : ℝ) : ℂ) * Complex.I) * w := by
      funext w; simp [rot]
    change volume (rot k '' W0) = _
    rw [e]; exact volume_rot_complex _ W0
  have hW_mem : ∀ k w, w ∈ W k →
      ∃ ρ θ, 0 < ρ ∧ ρ < ρ1 ∧ θ0 + (k : ℝ) * δ < θ ∧ θ < θ0 + ((k : ℝ) + 1) * δ ∧
        w = ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ := by
    rintro k _ ⟨u, hu, rfl⟩
    have hu_ne : u ≠ 0 := fun h0 => by
      have h1 := hu.2.1
      simp [h0] at h1
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set α := Complex.arg u
    have hα_pos : 0 < α := by
      have hsin : 0 < Real.sin α := by
        rw [Complex.sin_arg]; exact div_pos hu.2.1 hnorm_pos
      have hge := Complex.neg_pi_lt_arg u
      have hle := Complex.arg_le_pi u
      by_contra h
      push_neg at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -α) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hα_lt_pi : α < Real.pi := by
      by_contra h
      push_neg at h
      have heq : α = Real.pi := le_antisymm (Complex.arg_le_pi u) h
      have hsin : Real.sin α = u.im / ‖u‖ := Complex.sin_arg u
      rw [heq, Real.sin_pi] at hsin
      have : u.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right hnorm_pos.ne'
      linarith [hu.2.1]
    have hα_lt_δ : α < δ := by
      have hsin_sub : 0 < Real.sin (δ - α) := by
        rw [Real.sin_sub, Complex.cos_arg hu_ne, Complex.sin_arg]
        have : Real.sin δ * (u.re / ‖u‖) - Real.cos δ * (u.im / ‖u‖) =
            (u.re * Real.sin δ - u.im * Real.cos δ) / ‖u‖ := by ring
        rw [this]
        exact div_pos hu.2.2 hnorm_pos
      by_contra h
      push_neg at h
      have h1 : 0 ≤ α - δ := by linarith
      have h2 : α - δ ≤ Real.pi := by linarith
      have := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hneg : Real.sin (δ - α) = -Real.sin (α - δ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    refine ⟨‖u‖, θ0 + (k : ℝ) * δ + α, hnorm_pos, hu.1, by linarith, by linarith, ?_⟩
    have hu_polar : u = (‖u‖ : ℂ) * Complex.exp (α * Complex.I) := (Complex.norm_mul_exp_arg_mul_I u).symm
    change Complex.exp ((θ0 + (k : ℝ) * δ) * Complex.I) * u = _
    conv_lhs => rw [hu_polar]
    have hexp : Complex.exp ((θ0 + (k : ℝ) * δ) * Complex.I) * ((‖u‖ : ℂ) * Complex.exp (α * Complex.I)) =
        (‖u‖ : ℂ) * Complex.exp (((θ0 + (k : ℝ) * δ + α) : ℝ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp]
    apply Complex.ext
    · change _ = ‖u‖ * Real.cos (θ0 + (k : ℝ) * δ + α)
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · change _ = ‖u‖ * Real.sin (θ0 + (k : ℝ) * δ + α)
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hW_disj : Pairwise (fun i j : Fin q => Disjoint (W i.val) (W j.val)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    obtain ⟨ρi, θi, hρi, _, hθi1, hθi2, hweqi⟩ := hW_mem i.val w hwi
    obtain ⟨ρj, θj, hρj, _, hθj1, hθj2, hweqj⟩ := hW_mem j.val w hwj
    have hcos_eq : ρi * Real.cos θi = ρj * Real.cos θj := congr_arg Complex.re (hweqi.symm.trans hweqj)
    have hsin_eq : ρi * Real.sin θi = ρj * Real.sin θj := congr_arg Complex.im (hweqi.symm.trans hweqj)
    have hρ_eq : ρi = ρj := by
      have h1 : ρi ^ 2 = ρj ^ 2 := by
        calc ρi ^ 2 = (ρi * Real.cos θi) ^ 2 + (ρi * Real.sin θi) ^ 2 := by
              nlinarith [Real.cos_sq_add_sin_sq θi]
          _ = (ρj * Real.cos θj) ^ 2 + (ρj * Real.sin θj) ^ 2 := by rw [hcos_eq, hsin_eq]
          _ = ρj ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq θj]
      nlinarith
    subst hρ_eq
    have hcos : Real.cos θi = Real.cos θj := mul_left_cancel₀ hρi.ne' hcos_eq
    have hsin : Real.sin θi = Real.sin θj := mul_left_cancel₀ hρi.ne' hsin_eq
    have hcos_diff : Real.cos (θi - θj) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq θj]
    have habs : |θi - θj| < 2 * Real.pi := by
      have hi_lt : (i.val : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
      have hj_lt : (j.val : ℝ) + 1 ≤ q := by exact_mod_cast j.isLt
      have hi_nn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hj_nn : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      have hqd : (q : ℝ) * δ = 2 * Real.pi := by dsimp [δ]; field_simp
      rw [abs_lt]; constructor <;> nlinarith
    have hθ_eq : θi = θj := by
      rcases lt_trichotomy θi θj with hlt | heq | hgt
      · exfalso
        have h1 : 0 < θj - θi := by linarith
        have h2 : θj - θi < 2 * Real.pi := by linarith [(abs_lt.mp habs).1]
        have hcos1 : Real.cos (θj - θi) = 1 := by rw [← Real.cos_neg]; convert hcos_diff using 2; ring
        have := (Real.cos_eq_one_iff _).mp hcos1
        obtain ⟨k, hk⟩ := this
        have hk0 : (k : ℝ) = 0 := by
          have h1' : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
          have h2' : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have : 0 < k := by exact_mod_cast h1'
          have : k < 1 := by exact_mod_cast h2'
          omega
        rw [hk0, zero_mul] at hk
        linarith
      · exact heq
      · exfalso
        have h1 : 0 < θi - θj := by linarith
        have h2 : θi - θj < 2 * Real.pi := by linarith [(abs_lt.mp habs).2]
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_diff
        have h1' : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
        have h2' : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : 0 < k := by exact_mod_cast h1'
        have : k < 1 := by exact_mod_cast h2'
        omega
    subst hθ_eq
    have : (i.val : ℝ) < (j.val : ℝ) + 1 := by nlinarith
    have : (j.val : ℝ) < (i.val : ℝ) + 1 := by nlinarith
    have h1 : i.val < j.val + 1 := by exact_mod_cast ‹(i.val : ℝ) < (j.val : ℝ) + 1›
    have h2 : j.val < i.val + 1 := by exact_mod_cast ‹(j.val : ℝ) < (i.val : ℝ) + 1›
    exact hij (Fin.ext (by omega))
  -- Cover ball 0 ρ1 by (⋃ k : Fin q, W k) ∪ (⋃ k : Fin q, line k)
  let line : Fin q → Submodule ℝ ℂ := fun k =>
    Submodule.span ℝ {Complex.exp ((θ0 + (k.val : ℝ) * δ) * Complex.I)}
  have hline_zero : ∀ k : Fin q, volume (line k : Set ℂ) = 0 := fun k => by
    apply Measure.addHaar_submodule
    intro htop
    have h1 : Module.finrank ℝ (line k) = 1 :=
      finrank_span_singleton (K := ℝ) (Complex.exp_ne_zero ((θ0 + (k.val : ℝ) * δ) * Complex.I))
    have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have h3 : Module.finrank ℝ (line k) = 2 := by rw [htop, finrank_top, h2]
    omega
  have hcover : Metric.ball (0 : ℂ) ρ1 ⊆ (⋃ k : Fin q, W k.val) ∪ (⋃ k : Fin q, (line k : Set ℂ)) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · right; refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩; rw [hw0]; exact Submodule.zero_mem _
    -- Rotate w by -θ0
    let u := Complex.exp (-θ0 * Complex.I) * w
    have hu_ne : u ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hw0
    have hu_norm : ‖u‖ = ‖w‖ := by
      have h : ‖Complex.exp (-θ0 * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
      change ‖Complex.exp (-θ0 * Complex.I) * w‖ = ‖w‖
      rw [norm_mul, h, one_mul]
    -- Choose α ∈ [0, 2π) such that u = ‖u‖ * exp(α * I)
    let α := if 0 ≤ Complex.arg u then Complex.arg u else Complex.arg u + 2 * Real.pi
    have hα0 : 0 ≤ α := by
      dsimp [α]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg u]
    have hα2pi : α < 2 * Real.pi := by
      dsimp [α]; split_ifs with h
      · linarith [Complex.arg_le_pi u, Real.pi_pos]
      · linarith [not_le.mp h]
    have hu_eq : u = (‖u‖ : ℂ) * Complex.exp (α * Complex.I) := by
      dsimp [α]; split_ifs
      · exact (Complex.norm_mul_exp_arg_mul_I u).symm
      · have h2 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          push_cast; exact Complex.exp_two_pi_mul_I
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2, mul_one]
        exact (Complex.norm_mul_exp_arg_mul_I u).symm
    let kNat : ℕ := Nat.floor (α / δ)
    have hk_lt : kNat < q := by
      have hdiv : α / δ < q := by
        rw [div_lt_iff₀ hδ_pos]; dsimp [δ]; field_simp; exact hα2pi
      exact (Nat.floor_lt (div_nonneg hα0 hδ_pos.le)).mpr hdiv
    let k : Fin q := ⟨kNat, hk_lt⟩
    have hk_le : (kNat : ℝ) * δ ≤ α := by
      have := Nat.floor_le (div_nonneg hα0 hδ_pos.le)
      rwa [le_div_iff₀ hδ_pos] at this
    have hk_hi : α < ((kNat : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one (α / δ)
      rwa [div_lt_iff₀ hδ_pos] at this
    have hkv : (k.val : ℝ) = (kNat : ℝ) := rfl
    have h1 : w = Complex.exp (θ0 * Complex.I) * u := by
      change w = Complex.exp (θ0 * Complex.I) * (Complex.exp (-θ0 * Complex.I) * w)
      rw [← mul_assoc, ← Complex.exp_add]; simp
    have h1' : w = (‖u‖ : ℂ) * (Complex.exp (θ0 * Complex.I) * Complex.exp (α * Complex.I)) := by
      calc w = Complex.exp (θ0 * Complex.I) * u := h1
        _ = Complex.exp (θ0 * Complex.I) * ((‖u‖ : ℂ) * Complex.exp (α * Complex.I)) :=
            congrArg (fun z => Complex.exp (θ0 * Complex.I) * z) hu_eq
        _ = _ := by ring
    rcases eq_or_lt_of_le hk_le with heq | hgt
    · right
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hw_eq : w = (‖u‖ : ℝ) • Complex.exp ((θ0 + (k.val : ℝ) * δ) * Complex.I) := by
        have h2 : Complex.exp (θ0 * Complex.I) * Complex.exp (α * Complex.I) =
            Complex.exp ((θ0 + (k.val : ℝ) * δ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          rw [hkv, ← heq]; push_cast; ring
        rw [Complex.real_smul, ← h2]
        exact h1'
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · left
      refine mem_iUnion.mpr ⟨k, ?_⟩
      let v0 : ℂ := (‖u‖ : ℂ) * Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I)
      have hv_re : v0.re = ‖u‖ * Real.cos (α - (kNat : ℝ) * δ) := by
        change ((‖u‖ : ℂ) * Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I)).re = _
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hv_im : v0.im = ‖u‖ * Real.sin (α - (kNat : ℝ) * δ) := by
        change ((‖u‖ : ℂ) * Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I)).im = _
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      refine ⟨v0, ⟨?_, ?_, ?_⟩, ?_⟩
      · change ‖(‖u‖ : ℂ) * Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I)‖ < ρ1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one, hu_norm]
        exact hw
      · rw [hv_im]
        exact mul_pos (norm_pos_iff.mpr hu_ne)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · rw [hv_re, hv_im]
        have hsub : ‖u‖ * Real.cos (α - (kNat : ℝ) * δ) * Real.sin δ -
            ‖u‖ * Real.sin (α - (kNat : ℝ) * δ) * Real.cos δ =
            ‖u‖ * Real.sin (δ - (α - (kNat : ℝ) * δ)) := by
          rw [Real.sin_sub δ (α - (kNat : ℝ) * δ)]; ring
        rw [hsub]
        exact mul_pos (norm_pos_iff.mpr hu_ne)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      · change Complex.exp ((θ0 + (k.val : ℝ) * δ) * Complex.I) *
          ((‖u‖ : ℂ) * Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I)) = w
        have h2 : Complex.exp ((θ0 + (k.val : ℝ) * δ) * Complex.I) *
            Complex.exp (((α - (kNat : ℝ) * δ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (θ0 * Complex.I) * Complex.exp (α * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [hkv]; push_cast; ring
        rw [mul_left_comm, h2]
        exact h1'.symm
  have hW_meas : ∀ k, MeasurableSet (W k) := fun k =>
    ((Homeomorph.mulLeft₀ (Complex.exp ((θ0 + (k : ℝ) * δ) * Complex.I))
      (Complex.exp_ne_zero _)).isOpenMap W0 hW0_open).measurableSet
  have hball_le : volume (Metric.ball (0 : ℂ) ρ1) ≤ (q : ENNReal) * volume W0 := by
    calc volume (Metric.ball (0 : ℂ) ρ1)
        ≤ volume ((⋃ k : Fin q, W k.val) ∪ (⋃ k : Fin q, (line k : Set ℂ))) := measure_mono hcover
      _ ≤ volume (⋃ k : Fin q, W k.val) + volume (⋃ k : Fin q, (line k : Set ℂ)) := measure_union_le _ _
      _ = volume (⋃ k : Fin q, W k.val) := by
          rw [measure_iUnion_null hline_zero, add_zero]
      _ = ∑ k : Fin q, volume (W k.val) :=
          (measure_iUnion hW_disj fun k => hW_meas k.val).trans (tsum_fintype _)
      _ = ∑ _k : Fin q, volume W0 := by simp [hW_vol]
      _ = (q : ENNReal) * volume W0 := by simp
  have hS_sub : (⋃ k : Fin p, W k.val) ⊆ S := by
    rintro w hw
    rw [mem_iUnion] at hw
    obtain ⟨k, hk⟩ := hw
    obtain ⟨ρ, θ, h1, h2, h3, h4, h5⟩ := hW_mem k.val w hk
    have hk_le : ((k.val : ℝ) + 1) * δ ≤ (p : ℝ) / (q : ℝ) * (2 * Real.pi) := by
      have : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast k.isLt
      have he : (p : ℝ) / (q : ℝ) * (2 * Real.pi) = p * δ := by dsimp [δ]; ring
      rw [he]; exact mul_le_mul_of_nonneg_right this hδ_pos.le
    exact ⟨ρ, θ, h1, h2, by linarith [show (0 : ℝ) ≤ (k.val : ℝ) * δ by positivity],
      lt_of_lt_of_le h4 (by linarith), h5⟩
  have hW_disj_p : Pairwise (fun i j : Fin p => Disjoint (W i.val) (W j.val)) := fun i j hij =>
    hW_disj (i := ⟨i.val, lt_of_lt_of_le i.isLt hp⟩) (j := ⟨j.val, lt_of_lt_of_le j.isLt hp⟩)
      (fun h => hij (Fin.ext (congr_arg (fun t : Fin q => t.val) h)))
  have hp_le : (p : ENNReal) * volume W0 ≤ volume S := by
    calc (p : ENNReal) * volume W0
        = ∑ _k : Fin p, volume W0 := by simp
      _ = ∑ k : Fin p, volume (W k.val) := by simp [hW_vol]
      _ = volume (⋃ k : Fin p, W k.val) :=
          ((measure_iUnion hW_disj_p fun k => hW_meas k.val).trans (tsum_fintype _)).symm
      _ ≤ volume S := measure_mono hS_sub
  have hq_ne : (q : ENNReal) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq_top : (q : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top q
  calc ((p : ENNReal) / (q : ENNReal)) * volume (Metric.ball (0 : ℂ) ρ1)
      ≤ ((p : ENNReal) / (q : ENNReal)) * ((q : ENNReal) * volume W0) :=
        mul_le_mul' le_rfl hball_le
    _ = (p : ENNReal) * volume W0 := by
        rw [← mul_assoc, ENNReal.div_mul_cancel hq_ne hq_top]
    _ ≤ volume S := hp_le

lemma sector_volume_lower_bound {A : Set Plane} {x : Plane} {p q : ℕ}
    (hA : MeasurableSet A) (hq : 3 ≤ q) (hp : p ≤ q) (hs : HasSector A x p q) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      (p : ℝ) / (q : ℝ) * Real.exp (-6 * r) * volume.real (Metric.ball x r) ≤
        volume.real (A ∩ Metric.ball x r) := by
  obtain ⟨ρ0, θ0, hρ0, hsec⟩ := hs
  refine ⟨min 1 (ρ0 / (2 * x.im)), lt_min one_pos (div_pos hρ0 (by linarith [x.im_pos])), fun r hr0 hrr0 => ?_⟩
  have hr1 : r < 1 := lt_of_lt_of_le hrr0 (min_le_left _ _)
  have hr2 : r < ρ0 / (2 * x.im) := lt_of_lt_of_le hrr0 (min_le_right _ _)
  set ρ1 := x.im * (1 - Real.exp (-r))
  set ρ2 := x.im * (Real.exp r - 1)
  have hρ1_pos : 0 < ρ1 := by
    have : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [x.im_pos]
  have hρ2_pos : 0 < ρ2 := by
    have : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr0
    nlinarith [x.im_pos]
  have hρ1_lt : ρ1 < ρ0 := by
    have h1 : 1 - Real.exp (-r) ≤ r := by linarith [Real.add_one_le_exp (-r)]
    have h2 : r * (2 * x.im) < ρ0 := (lt_div_iff₀ (by linarith [x.im_pos])).mp hr2
    nlinarith [x.im_pos]
  -- Lower bound on volume (A ∩ ball x r)
  let S0 : Set ℂ := {w | ∃ ρ θ, 0 < ρ ∧ ρ < ρ1 ∧ θ0 < θ ∧
    θ < θ0 + (p : ℝ) / (q : ℝ) * (2 * Real.pi) ∧ w = ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩}
  let Sx : Set ℂ := ((x : ℂ) + ·) '' S0
  have hSx_sub : Sx ⊆ ((↑) : Plane → ℂ) '' (A ∩ Metric.ball x r) := by
    rintro _ ⟨_, ⟨ρ, θ, hρ_pos, hρ_lt, hθ1, hθ2, rfl⟩, rfl⟩
    obtain ⟨hy, hzA⟩ := hsec ρ θ hρ_pos (hρ_lt.trans hρ1_lt) hθ1 hθ2
    refine ⟨mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy, ⟨hzA, ?_⟩, by apply Complex.ext <;> simp⟩
    rw [Metric.mem_ball, UpperHalfPlane.dist_lt_iff_dist_coe_center_lt]
    have h1 : dist (mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy : ℂ) (x : ℂ) < ρ1 := by
      rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hρ1_pos]
      have hsq : Complex.normSq ((mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy : ℂ) - (x : ℂ)) = ρ ^ 2 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, mkH_re, mkH_im, add_sub_cancel_left]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [hsq]; nlinarith
    have h2 : dist (x : ℂ) (x.center r : ℂ) = x.im * (Real.cosh r - 1) := UpperHalfPlane.dist_self_center x r
    have h3 : ρ1 + x.im * (Real.cosh r - 1) = x.im * Real.sinh r := by
      dsimp [ρ1]; rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [dist_triangle (mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy : ℂ) (x : ℂ) (x.center r : ℂ)]
  have hvol_lo : ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * volume S0 ≤ volume (A ∩ Metric.ball x r) := by
    rw [UpperHalfPlane.volume_eq_lintegral]
    have hconst : ∀ z ∈ ((↑) : Plane → ℂ) '' (A ∩ Metric.ball x r),
        ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ ≤ ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
      rintro _ ⟨z, ⟨_, hzb⟩, rfl⟩
      rw [Metric.mem_ball] at hzb
      have him_le : z.im ≤ x.im * Real.exp r :=
        (UpperHalfPlane.im_le_im_mul_exp_dist z x).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzb.le) x.im_pos.le)
      have hzz : (↑((1 / ‖(z : ℂ).im‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal (z.im ^ 2)⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (z.im ^ 2)⁻¹)]
        congr 1; ext
        simp [Real.nnnorm_of_nonneg z.im_pos.le, one_div, inv_pow]
      exact (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos z.im_pos 2)
        (pow_le_pow_left₀ z.im_pos.le him_le 2))).trans_eq hzz.symm
    calc ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * volume S0
        = ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * volume Sx := by
          have hS : volume Sx = volume S0 := by
            change volume ((fun b : ℂ => (x : ℂ) + b) '' S0) = _
            rw [Set.image_add_left, measure_preimage_add]
          rw [hS]
      _ ≤ ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * volume (((↑) : Plane → ℂ) '' (A ∩ Metric.ball x r)) :=
          mul_le_mul' le_rfl (measure_mono hSx_sub)
      _ = ∫⁻ _ in ((↑) : Plane → ℂ) '' (A ∩ Metric.ball x r), ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in ((↑) : Plane → ℂ) '' (A ∩ Metric.ball x r), ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) :=
          setLIntegral_mono_ae' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
            (hA.inter Metric.isOpen_ball.measurableSet)) (ae_of_all _ hconst)
  -- Upper bound on volume (ball x r)
  have hball_sub : ((↑) : Plane → ℂ) '' Metric.ball x r ⊆ Metric.ball (x : ℂ) ρ2 := by
    rintro _ ⟨z, hzb, rfl⟩
    rw [Metric.mem_ball] at hzb ⊢
    calc dist (z : ℂ) (x : ℂ) ≤ x.im * (Real.exp (dist z x) - 1) := UpperHalfPlane.dist_coe_le z x
      _ < x.im * (Real.exp r - 1) := by
          gcongr
  have hvol_hi : volume (Metric.ball x r) ≤
      ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * volume (Metric.ball (0 : ℂ) ρ2) := by
    rw [UpperHalfPlane.volume_eq_lintegral]
    have hconst : ∀ z ∈ ((↑) : Plane → ℂ) '' Metric.ball x r,
        (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) ≤ ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ := by
      rintro _ ⟨z, hzb, rfl⟩
      rw [Metric.mem_ball] at hzb
      have him_ge : x.im * Real.exp (-r) ≤ z.im := by
        have h1 := UpperHalfPlane.im_div_exp_dist_le x z
        rw [dist_comm] at h1
        have h2 : x.im / Real.exp r ≤ x.im / Real.exp (dist z x) :=
          div_le_div_of_nonneg_left x.im_pos.le (Real.exp_pos _) (Real.exp_le_exp.mpr hzb.le)
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact h2.trans h1
      have hzz : (↑((1 / ‖(z : ℂ).im‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal (z.im ^ 2)⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (z.im ^ 2)⁻¹)]
        congr 1; ext
        simp [Real.nnnorm_of_nonneg z.im_pos.le, one_div, inv_pow]
      exact hzz.trans_le (ENNReal.ofReal_le_ofReal (inv_anti₀
        (pow_pos (mul_pos x.im_pos (Real.exp_pos _)) 2)
        (pow_le_pow_left₀ (mul_pos x.im_pos (Real.exp_pos _)).le him_ge 2)))
    calc ∫⁻ z in ((↑) : Plane → ℂ) '' Metric.ball x r, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal)
        ≤ ∫⁻ _ in ((↑) : Plane → ℂ) '' Metric.ball x r, ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ :=
          setLIntegral_mono_ae' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
            Metric.isOpen_ball.measurableSet) (ae_of_all _ hconst)
      _ = ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * volume (((↑) : Plane → ℂ) '' Metric.ball x r) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * volume (Metric.ball (x : ℂ) ρ2) :=
          mul_le_mul' le_rfl (measure_mono hball_sub)
      _ = ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * volume (Metric.ball (0 : ℂ) ρ2) := by
          rw [Measure.addHaar_ball_center]
  -- Compare volume (ball 0 ρ1) and volume (ball 0 ρ2) using ρ2 = exp(r) * ρ1
  have hball_ratio : volume (Metric.ball (0 : ℂ) ρ2) =
      ENNReal.ofReal (Real.exp (2 * r)) * volume (Metric.ball (0 : ℂ) ρ1) := by
    rw [Measure.addHaar_ball (volume : Measure ℂ) (0 : ℂ) hρ2_pos.le,
      Measure.addHaar_ball (volume : Measure ℂ) (0 : ℂ) hρ1_pos.le]
    have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [hdim, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    dsimp [ρ1, ρ2]
    have hmul : Real.exp r * (1 - Real.exp (-r)) = Real.exp r - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]; simp
    have hsq : Real.exp (2 * r) = Real.exp r ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hsq, ← hmul]; ring
  -- Combine in ENNReal then pass to Real via toReal
  have hwedge := volume_wedge_eq ρ1 θ0 hρ1_pos p q hq hp
  have hcomb : ENNReal.ofReal ((p : ℝ) / (q : ℝ) * Real.exp (-6 * r)) * volume (Metric.ball x r) ≤
      volume (A ∩ Metric.ball x r) := by
    have hcoef : ENNReal.ofReal ((p : ℝ) / (q : ℝ) * Real.exp (-6 * r)) *
        (ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (2 * r))) =
        ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * ((p : ENNReal) / (q : ENNReal)) := by
      have hq_pos : (0 : ℝ) < q := by positivity
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_div_of_pos hq_pos,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : Real.exp (-6 * r) * (Real.exp (-r) ^ 2)⁻¹ * Real.exp (2 * r) = (Real.exp r ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hxne : x.im ≠ 0 := x.im_pos.ne'
      have he1 : Real.exp (-r) ≠ 0 := (Real.exp_pos _).ne'
      have he2 : Real.exp r ≠ 0 := (Real.exp_pos _).ne'
      rw [mul_pow, mul_pow, mul_inv, mul_inv]
      calc (p : ℝ) / (q : ℝ) * Real.exp (-6 * r) * ((x.im ^ 2)⁻¹ * (Real.exp (-r) ^ 2)⁻¹ * Real.exp (2 * r))
          = (x.im ^ 2)⁻¹ * (Real.exp (-6 * r) * (Real.exp (-r) ^ 2)⁻¹ * Real.exp (2 * r)) * ((p : ℝ) / (q : ℝ)) := by ring
        _ = (x.im ^ 2)⁻¹ * (Real.exp r ^ 2)⁻¹ * ((p : ℝ) / (q : ℝ)) := by rw [h1]
    calc ENNReal.ofReal ((p : ℝ) / (q : ℝ) * Real.exp (-6 * r)) * volume (Metric.ball x r)
        ≤ ENNReal.ofReal ((p : ℝ) / (q : ℝ) * Real.exp (-6 * r)) *
            (ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * volume (Metric.ball (0 : ℂ) ρ2)) :=
          mul_le_mul' le_rfl hvol_hi
      _ = ENNReal.ofReal ((p : ℝ) / (q : ℝ) * Real.exp (-6 * r)) *
            (ENNReal.ofReal ((x.im * Real.exp (-r)) ^ 2)⁻¹ * ENNReal.ofReal (Real.exp (2 * r))) *
            volume (Metric.ball (0 : ℂ) ρ1) := by rw [hball_ratio]; ring
      _ = ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ *
            (((p : ENNReal) / (q : ENNReal)) * volume (Metric.ball (0 : ℂ) ρ1)) := by rw [hcoef]; ring
      _ ≤ ENNReal.ofReal ((x.im * Real.exp r) ^ 2)⁻¹ * volume S0 := mul_le_mul' le_rfl hwedge
      _ ≤ volume (A ∩ Metric.ball x r) := hvol_lo
  have hfin : volume (A ∩ Metric.ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono inter_subset_right)
  have hreal := ENNReal.toReal_mono hfin hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-! ### Geometric sector witnesses for `P` and `Pᶜ` -/

lemma two_mul_sqrt (a : ℝ) : 2 * Real.sqrt a = Real.sqrt (4 * a) := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), h]

lemma hasSector_of_interior {A : Set Plane} {x : Plane} (hx : x ∈ interior A) (p q : ℕ) :
    HasSector A x p q := by
  have hopen := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap
  obtain ⟨V, hVA, hVo, hxV⟩ := mem_interior.mp hx
  have hmem : ((↑) : Plane → ℂ) '' V ∈ nhds (x : ℂ) :=
    mem_nhds_iff.mpr ⟨_, subset_rfl, hopen V hVo, mem_image_of_mem _ hxV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min ε (x.im / 2), 0, lt_min hε (by linarith [x.im_pos]), fun ρ θ hρ0 hρ1 _ _ => ?_⟩
  have hy : 0 < x.im + ρ * Real.sin θ := by
    have hle : ρ < x.im / 2 := lt_of_lt_of_le hρ1 (min_le_right _ _)
    have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    nlinarith [x.im_pos]
  refine ⟨hy, ?_⟩
  have hdist : dist (mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy : ℂ) (x : ℂ) < ε := by
    rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_lt' hε]
    have hsq : Complex.normSq ((mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy : ℂ) - (x : ℂ)) = ρ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, mkH_re, mkH_im, add_sub_cancel_left]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq]
    have hle : ρ < ε := lt_of_lt_of_le hρ1 (min_le_left _ _)
    nlinarith
  obtain ⟨w, hwV, hweq⟩ := hball hdist
  have : w = mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy := by
    apply plane_ext
    · exact congr_arg Complex.re hweq
    · exact congr_arg Complex.im hweq
  rw [← this]
  exact hVA hwV

lemma hasSector_mono {A : Set Plane} {x : Plane} {p1 q1 p2 q2 : ℕ}
    (h : HasSector A x p1 q1) (hle : (p2 : ℝ) / (q2 : ℝ) ≤ (p1 : ℝ) / (q1 : ℝ)) :
    HasSector A x p2 q2 := by
  obtain ⟨ρ0, θ0, hρ0, hsec⟩ := h
  refine ⟨ρ0, θ0, hρ0, fun ρ θ h1 h2 h3 h4 => hsec ρ θ h1 h2 h3 ?_⟩
  have : (p2 : ℝ) / (q2 : ℝ) * (2 * Real.pi) ≤ (p1 : ℝ) / (q1 : ℝ) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

lemma hasSector_of_angle_window {A : Set Plane} {x : Plane} {p q : ℕ}
    (θ1 θ2 : ℝ) (hwidth : (p : ℝ) / (q : ℝ) * (2 * Real.pi) ≤ θ2 - θ1)
    (ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hmem : ∀ ρ θ, 0 < ρ → ρ < ρ0 → θ1 < θ → θ < θ2 →
      ∃ hy : 0 < x.im + ρ * Real.sin θ,
        mkH (x.re + ρ * Real.cos θ) (x.im + ρ * Real.sin θ) hy ∈ A) :
    HasSector A x p q :=
  ⟨ρ0, θ1, hρ0, fun ρ θ h1 h2 h3 h4 => hmem ρ θ h1 h2 h3 (by linarith)⟩

lemma sq_div_aux {A y R : ℝ} (hR : 0 < R) (h : A ^ 2 + y ^ 2 = R ^ 2) :
    1 - (A / R) ^ 2 = (y / R) ^ 2 := by
  have h0 : (A / R) ^ 2 + (y / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, h, div_self (pow_ne_zero 2 hR.ne')]
  linarith

lemma mkH_mem_P {a b : ℝ} (hb : 0 < b) (h1 : 0 ≤ a) (h2 : a ≤ 4) (h3 : yBot a ≤ b)
    (h4 : b ≤ yTop a) : mkH a b hb ∈ P := ⟨h1, h2, h3, h4⟩

lemma above_circle_of_dot_pos {x : Plane} {c R ρ θ : ℝ}
    (hR : 0 < R) (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hρ : 0 < ρ) (hdot : 0 < (x.re - c) * Real.cos θ + x.im * Real.sin θ)
    (hy : 0 < x.im + ρ * Real.sin θ) :
    Real.sqrt (R ^ 2 - (x.re + ρ * Real.cos θ - c) ^ 2) < x.im + ρ * Real.sin θ := by
  rw [Real.sqrt_lt' hy]
  have hcs := Real.cos_sq_add_sin_sq θ
  have h : (x.im + ρ * Real.sin θ) ^ 2 - (R ^ 2 - (x.re + ρ * Real.cos θ - c) ^ 2) =
      2 * ρ * ((x.re - c) * Real.cos θ + x.im * Real.sin θ) + ρ ^ 2 := by
    linear_combination hx + ρ ^ 2 * hcs
  nlinarith [mul_pos hρ hdot, sq_nonneg ρ]

lemma below_circle_of_dot_neg {x : Plane} {c R ρ θ δ : ℝ}
    (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hρ0 : 0 < ρ) (hρ : ρ < 2 * δ) (hδ : 0 < δ)
    (hdot : (x.re - c) * Real.cos θ + x.im * Real.sin θ ≤ -δ)
    (hy : 0 < x.im + ρ * Real.sin θ) :
    x.im + ρ * Real.sin θ < Real.sqrt (R ^ 2 - (x.re + ρ * Real.cos θ - c) ^ 2) := by
  rw [Real.lt_sqrt hy.le]
  have hcs := Real.cos_sq_add_sin_sq θ
  have h : (x.im + ρ * Real.sin θ) ^ 2 - (R ^ 2 - (x.re + ρ * Real.cos θ - c) ^ 2) =
      2 * ρ * ((x.re - c) * Real.cos θ + x.im * Real.sin θ) + ρ ^ 2 := by
    linear_combination hx + ρ ^ 2 * hcs
  nlinarith [mul_le_mul_of_nonneg_left hdot hρ0.le, mul_pos hρ0 (sub_pos.mpr hρ)]

lemma P_hasSector_q1 : HasSector P q1 10 11 := by
  -- At q1, yBot near q1 is min of C1 (to the left) and C2 (to the right).
  -- Normal to C1 at q1: n1 = (q1.re - c1, q1.im) / R1 = (cos β1, sin β1), β1 = π/2 - arcsin((q1.re - c1)/R1)
  -- Normal to C2 at q1: n2 = (q1.re - c2, q1.im) / R2 = (cos β2, sin β2), β2 = π/2 - arcsin((q1.re - c2)/R2)
  -- We proved arcsin((q1.re - c2)/R2) - arcsin((q1.re - c1)/R1) = π - φ, so β1 - β2 = π - φ!
  -- A point near q1 is above C1 iff cos(θ - β1) > 0, i.e. θ ∈ (β1 - π/2, β1 + π/2).
  -- A point near q1 is above C2 iff cos(θ - β2) > 0, i.e. θ ∈ (β2 - π/2, β2 + π/2).
  -- The union (β2 - π/2, β1 + π/2) has width (β1 - β2) + π = 2π - φ = 11/12 * 2π > 10/11 * 2π!
  set θ1 := Real.arcsin ((q1.re - c1) / R1)
  set θ2 := Real.arcsin ((q1.re - c2) / R2)
  set β1 := Real.pi / 2 - θ1
  set β2 := Real.pi / 2 - θ2
  have hdiff : θ2 - θ1 = Real.pi - phi := by
    have hcos := cos_smallerAngle_semicircles R1_pos R2_pos u1_on_C1 q1_on_C1 q1_on_C2 u2_on_C2
      notch_re_order.2.1 notch_re_order.2.2.1
    rw [angle_q1] at hcos
    have hcos' : (q1.im ^ 2 + (q1.re - c2) * (q1.re - c1)) / (R2 * R1) = Real.cos (Real.pi - phi) := by
      rw [Real.cos_pi_sub, hcos]; ring
    exact arcsin_sub_of_semicircles R2_pos R1_pos q1_on_C2 q1_on_C1
      (by linarith [c2_lt_q1_re, q1_re_lt_c1]) (by unfold phi; linarith [Real.pi_pos])
      (by unfold phi; linarith [Real.pi_pos]) hcos'
  have hβ_diff : β1 - β2 = Real.pi - phi := by dsimp [β1, β2]; linarith
  have hcos_sin_1 : Real.cos β1 = (q1.re - c1) / R1 ∧ Real.sin β1 = q1.im / R1 := by
    have h1 : |q1.re - c1| < R1 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C1, pow_pos q1.im_pos 2]) R1_pos.le
    have hm : (q1.re - c1) / R1 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ R1_pos, div_le_iff₀ R1_pos]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [β1]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β1]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((q1.re - c1) / R1) ^ 2 = (q1.im / R1) ^ 2 := by
      exact sq_div_aux R1_pos q1_on_C1
    rw [hsq, Real.sqrt_sq (div_nonneg q1.im_pos.le R1_pos.le)]
  have hcos_sin_2 : Real.cos β2 = (q1.re - c2) / R2 ∧ Real.sin β2 = q1.im / R2 := by
    have h2 : |q1.re - c2| < R2 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C2, pow_pos q1.im_pos 2]) R2_pos.le
    have hm : (q1.re - c2) / R2 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ R2_pos, div_le_iff₀ R2_pos]
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    refine ⟨by dsimp [β2]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β2]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((q1.re - c2) / R2) ^ 2 = (q1.im / R2) ^ 2 := by
      exact sq_div_aux R2_pos q1_on_C2
    rw [hsq, Real.sqrt_sq (div_nonneg q1.im_pos.le R2_pos.le)]
  -- Pick ρ0 small enough so q1.re + ρ cos θ ∈ (u1.re, u2.re) and q1.im + ρ sin θ ∈ (0, 2)
  have hgap_x : 0 < min (q1.re - u1.re) (u2.re - q1.re) :=
    lt_min (by linarith [notch_re_order.2.1]) (by linarith [notch_re_order.2.2.1])
  have hgap_y : 0 < min (2 - q1.im) (q1.im / 2) :=
    lt_min (by linarith [q1_bounds.2.2.2]) (by linarith [q1.im_pos])
  set ρ0 := min (min (q1.re - u1.re) (u2.re - q1.re)) (min (2 - q1.im) (q1.im / 2))
  have hρ0 : 0 < ρ0 := lt_min hgap_x hgap_y
  refine hasSector_of_angle_window (β2 - Real.pi / 2) (β1 + Real.pi / 2) ?_ ρ0 hρ0 ?_
  · have hphi : phi = Real.pi / 6 := rfl
    rw [hphi] at hβ_diff
    push_cast
    linarith [Real.pi_pos]
  · intro ρ θ hρ_pos hρ_lt hθ_lo hθ_hi
    have hy : 0 < q1.im + ρ * Real.sin θ := by
      have h1 : ρ < q1.im / 2 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith [Real.neg_one_le_sin θ, q1.im_pos]
    refine ⟨hy, ?_⟩
    have hx_lo : u1.re < q1.re + ρ * Real.cos θ := by
      have h1 : ρ < q1.re - u1.re := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_left _ _))
      nlinarith [Real.neg_one_le_cos θ]
    have hx_hi : q1.re + ρ * Real.cos θ < u2.re := by
      have h1 : ρ < u2.re - q1.re := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_right _ _))
      nlinarith [Real.cos_le_one θ]
    have hy_top : q1.im + ρ * Real.sin θ ≤ yTop (q1.re + ρ * Real.cos θ) := by
      have h1 : ρ < 2 - q1.im := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 2 ≤ yTop (q1.re + ρ * Real.cos θ) := by
        unfold yTop; linarith [(yBot_bounds ((q1.re + ρ * Real.cos θ) / 2)).1]
      nlinarith [Real.sin_le_one θ]
    have ho := notch_re_order
    refine mkH_mem_P hy (by linarith) (by linarith) ?_ hy_top
    rw [yBot_eq_on_02 (by linarith) (by linarith)]
    unfold yBot02
    rw [if_neg (not_le.mpr hx_lo)]
    -- Note: on (u1.re, u2.re), if x ≤ q1.re then yBot02 x = √(R1^2 - (x-c1)^2), else √(R2^2 - (x-c2)^2).
    -- AND for x ∈ (u1.re, q1.re], √(R1^2 - (x-c1)^2) ≤ √(R2^2 - (x-c2)^2) (since C1 is below C2 on the left of q1)!
    -- Wait: check! (x - c1)^2 - (x - c2)^2 = (c2 - c1)(2x - c1 - c2).
    -- Actually even simpler: compare directly using (x - q1.re):
    -- (R1^2 - (x-c1)^2) - (R2^2 - (x-c2)^2) = 2(c1 - c2)(x - q1.re)!
    have hdiff_rad : ∀ x : ℝ, (R1 ^ 2 - (x - c1) ^ 2) - (R2 ^ 2 - (x - c2) ^ 2) =
        2 * (c1 - c2) * (x - q1.re) := fun x => by linarith [q1_on_C1, q1_on_C2]
    have hc12 : 0 < c1 - c2 := by linarith [c2_lt_q1_re, q1_re_lt_c1]
    -- One of cos(θ - β1) > 0 or cos(θ - β2) > 0 holds!
    have hor : 0 < (q1.re - c1) * Real.cos θ + q1.im * Real.sin θ ∨
        0 < (q1.re - c2) * Real.cos θ + q1.im * Real.sin θ := by
      by_cases hmid : θ < β2 + Real.pi / 2
      · right
        have hcos_pos : 0 < Real.cos (θ - β2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub, hcos_sin_2.1, hcos_sin_2.2] at hcos_pos
        have : Real.cos θ * ((q1.re - c2) / R2) + Real.sin θ * (q1.im / R2) =
            ((q1.re - c2) * Real.cos θ + q1.im * Real.sin θ) / R2 := by ring
        rw [this] at hcos_pos
        exact (div_pos_iff_of_pos_right R2_pos).mp hcos_pos
      · left
        have hcos_pos : 0 < Real.cos (θ - β1) :=
          Real.cos_pos_of_mem_Ioo ⟨by unfold phi at hβ_diff; linarith [Real.pi_pos], by linarith⟩
        rw [Real.cos_sub, hcos_sin_1.1, hcos_sin_1.2] at hcos_pos
        have : Real.cos θ * ((q1.re - c1) / R1) + Real.sin θ * (q1.im / R1) =
            ((q1.re - c1) * Real.cos θ + q1.im * Real.sin θ) / R1 := by ring
        rw [this] at hcos_pos
        exact (div_pos_iff_of_pos_right R1_pos).mp hcos_pos
    split_ifs with hle1 hle2
    · rcases hor with h1 | h2
      · exact (above_circle_of_dot_pos R1_pos q1_on_C1 hρ_pos h1 hy).le
      · have hlt2 := above_circle_of_dot_pos R2_pos q1_on_C2 hρ_pos h2 hy
        have hle_rad : R1 ^ 2 - (q1.re + ρ * Real.cos θ - c1) ^ 2 ≤
            R2 ^ 2 - (q1.re + ρ * Real.cos θ - c2) ^ 2 := by
          have := hdiff_rad (q1.re + ρ * Real.cos θ); nlinarith
        exact (Real.sqrt_le_sqrt hle_rad).trans hlt2.le
    · rcases hor with h1 | h2
      · have hlt1 := above_circle_of_dot_pos R1_pos q1_on_C1 hρ_pos h1 hy
        have hle_rad : R2 ^ 2 - (q1.re + ρ * Real.cos θ - c2) ^ 2 ≤
            R1 ^ 2 - (q1.re + ρ * Real.cos θ - c1) ^ 2 := by
          have := hdiff_rad (q1.re + ρ * Real.cos θ); nlinarith
        exact (Real.sqrt_le_sqrt hle_rad).trans hlt1.le
      · exact (above_circle_of_dot_pos R2_pos q1_on_C2 hρ_pos h2 hy).le
    · exact absurd hx_hi.le hle2

lemma P_hasSector_q2 : HasSector P (shiftIso 2 q1) 10 11 := by
  obtain ⟨ρ0, θ0, hρ0, hsec⟩ := P_hasSector_q1
  let ρ0' := min ρ0 (min (2 - q1.re) (2 - q1.im))
  have hρ0' : 0 < ρ0' := lt_min hρ0 (lt_min (by linarith [notch_re_order.2.2.1, notch_re_order.2.2.2])
    (by linarith [q1_bounds.2.2.2]))
  refine ⟨ρ0', θ0, hρ0', fun ρ θ h1 h2 h3 h4 => ?_⟩
  have hρ_lt1 : ρ < ρ0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hρ_lt2 : ρ < 2 - q1.re := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_lt3 : ρ < 2 - q1.im := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hy, hz⟩ := hsec ρ θ h1 hρ_lt1 h3 h4
  refine ⟨by simpa using hy, ?_⟩
  have hre_hi : (shiftIso 2 q1).re + ρ * Real.cos θ ≤ 4 := by
    simp only [shiftIso_re]; nlinarith [Real.cos_le_one θ]
  have hre_lo : 0 ≤ (shiftIso 2 q1).re + ρ * Real.cos θ := by
    have h0 : 0 ≤ q1.re + ρ * Real.cos θ := hz.1
    simp only [shiftIso_re]; linarith
  have hy_bot : yBot ((shiftIso 2 q1).re + ρ * Real.cos θ) ≤ (shiftIso 2 q1).im + ρ * Real.sin θ := by
    simp only [shiftIso_re, shiftIso_im]
    have heq : 2 + q1.re + ρ * Real.cos θ = (q1.re + ρ * Real.cos θ) + 2 := by ring
    rw [heq, yBot_periodic]
    exact hz.2.2.1
  have hy_top : (shiftIso 2 q1).im + ρ * Real.sin θ ≤ yTop ((shiftIso 2 q1).re + ρ * Real.cos θ) := by
    simp only [shiftIso_im, yTop]
    have hge : 1 ≤ yBot (((shiftIso 2 q1).re + ρ * Real.cos θ) / 2) := (yBot_bounds _).1
    nlinarith [Real.sin_le_one θ]
  exact ⟨hre_lo, hre_hi, hy_bot, hy_top⟩


lemma P_compl_hasSector_tip : HasSector Pᶜ (scaleIso 2 two_pos q1) 10 11 := by
  -- From P_hasSector_q1, we got points strictly above yBot near q1.
  -- Wait: P_hasSector_q1 gives yBot(q1.re + ρ cos θ) ≤ q1.im + ρ sin θ.
  -- To get STRICT inequality yTop(2 q1.re + ρ' cos θ) < 2 q1.im + ρ' sin θ,
  -- notice that in P_hasSector_q1 we actually proved `above_circle_of_dot_pos`, which is STRICT!
  -- Even simpler: shrink the angle window of P_hasSector_q1 slightly (still > 10/11 * 2π) or use
  -- the exact same proof for `yTop` with strict `<`!
  set θ1 := Real.arcsin ((q1.re - c1) / R1)
  set θ2 := Real.arcsin ((q1.re - c2) / R2)
  set β1 := Real.pi / 2 - θ1
  set β2 := Real.pi / 2 - θ2
  have hdiff : θ2 - θ1 = Real.pi - phi := by
    have hcos := cos_smallerAngle_semicircles R1_pos R2_pos u1_on_C1 q1_on_C1 q1_on_C2 u2_on_C2
      notch_re_order.2.1 notch_re_order.2.2.1
    rw [angle_q1] at hcos
    have hcos' : (q1.im ^ 2 + (q1.re - c2) * (q1.re - c1)) / (R2 * R1) = Real.cos (Real.pi - phi) := by
      rw [Real.cos_pi_sub, hcos]; ring
    exact arcsin_sub_of_semicircles R2_pos R1_pos q1_on_C2 q1_on_C1
      (by linarith [c2_lt_q1_re, q1_re_lt_c1]) (by unfold phi; linarith [Real.pi_pos])
      (by unfold phi; linarith [Real.pi_pos]) hcos'
  have hβ_diff : β1 - β2 = Real.pi - phi := by dsimp [β1, β2]; linarith
  have hcos_sin_1 : Real.cos β1 = (q1.re - c1) / R1 ∧ Real.sin β1 = q1.im / R1 := by
    have h1 : |q1.re - c1| < R1 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C1, pow_pos q1.im_pos 2]) R1_pos.le
    have hm : (q1.re - c1) / R1 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ R1_pos, div_le_iff₀ R1_pos]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [β1]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β1]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((q1.re - c1) / R1) ^ 2 = (q1.im / R1) ^ 2 := by
      exact sq_div_aux R1_pos q1_on_C1
    rw [hsq, Real.sqrt_sq (div_nonneg q1.im_pos.le R1_pos.le)]
  have hcos_sin_2 : Real.cos β2 = (q1.re - c2) / R2 ∧ Real.sin β2 = q1.im / R2 := by
    have h2 : |q1.re - c2| < R2 := abs_lt_of_sq_lt_sq (by nlinarith [q1_on_C2, pow_pos q1.im_pos 2]) R2_pos.le
    have hm : (q1.re - c2) / R2 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ R2_pos, div_le_iff₀ R2_pos]
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    refine ⟨by dsimp [β2]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β2]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((q1.re - c2) / R2) ^ 2 = (q1.im / R2) ^ 2 := by
      exact sq_div_aux R2_pos q1_on_C2
    rw [hsq, Real.sqrt_sq (div_nonneg q1.im_pos.le R2_pos.le)]
  set ρ0 := min (2 * min (q1.re - u1.re) (u2.re - q1.re)) q1.im
  have hρ0 : 0 < ρ0 := lt_min (mul_pos two_pos (lt_min (by linarith [notch_re_order.2.1])
    (by linarith [notch_re_order.2.2.1]))) q1.im_pos
  refine hasSector_of_angle_window (β2 - Real.pi / 2) (β1 + Real.pi / 2) ?_ ρ0 hρ0 ?_
  · have hphi : phi = Real.pi / 6 := rfl
    rw [hphi] at hβ_diff
    push_cast
    linarith [Real.pi_pos]
  · intro ρ θ hρ_pos hρ_lt hθ_lo hθ_hi
    have hy : 0 < (scaleIso 2 two_pos q1).im + ρ * Real.sin θ := by
      simp only [scaleIso_im]
      have h1 : ρ < q1.im := lt_of_lt_of_le hρ_lt (min_le_right _ _)
      nlinarith [Real.neg_one_le_sin θ, q1.im_pos]
    refine ⟨hy, ?_⟩
    -- Show z ∉ P by showing yTop z.re < z.im!
    intro hzP
    have hyt := hzP.2.2.2
    simp only [mkH_re, mkH_im, scaleIso_re, scaleIso_im, yTop] at hyt
    set ρ' := ρ / 2
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
    have hρ'_lo : u1.re < q1.re + ρ' * Real.cos θ := by
      have h1 : ρ < 2 * (q1.re - u1.re) :=
        lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
      dsimp [ρ']; nlinarith [Real.neg_one_le_cos θ]
    have hρ'_hi : q1.re + ρ' * Real.cos θ < u2.re := by
      have h1 : ρ < 2 * (u2.re - q1.re) :=
        lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
      dsimp [ρ']; nlinarith [Real.cos_le_one θ]
    have hy' : 0 < q1.im + ρ' * Real.sin θ := by
      simp only [scaleIso_im] at hy; dsimp [ρ']; linarith
    have hdiv_eq : (2 * q1.re + ρ * Real.cos θ) / 2 = q1.re + ρ' * Real.cos θ := by dsimp [ρ']; ring
    rw [hdiv_eq] at hyt
    have ho := notch_re_order
    rw [yBot_eq_on_02 (by linarith) (by linarith)] at hyt
    unfold yBot02 at hyt
    rw [if_neg (not_le.mpr hρ'_lo)] at hyt
    have hdiff_rad : ∀ x : ℝ, (R1 ^ 2 - (x - c1) ^ 2) - (R2 ^ 2 - (x - c2) ^ 2) =
        2 * (c1 - c2) * (x - q1.re) := fun x => by linarith [q1_on_C1, q1_on_C2]
    have hc12 : 0 < c1 - c2 := by linarith [c2_lt_q1_re, q1_re_lt_c1]
    have hor : 0 < (q1.re - c1) * Real.cos θ + q1.im * Real.sin θ ∨
        0 < (q1.re - c2) * Real.cos θ + q1.im * Real.sin θ := by
      by_cases hmid : θ < β2 + Real.pi / 2
      · right
        have hcos_pos : 0 < Real.cos (θ - β2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub, hcos_sin_2.1, hcos_sin_2.2] at hcos_pos
        have : Real.cos θ * ((q1.re - c2) / R2) + Real.sin θ * (q1.im / R2) =
            ((q1.re - c2) * Real.cos θ + q1.im * Real.sin θ) / R2 := by ring
        rw [this] at hcos_pos
        exact (div_pos_iff_of_pos_right R2_pos).mp hcos_pos
      · left
        have hcos_pos : 0 < Real.cos (θ - β1) :=
          Real.cos_pos_of_mem_Ioo ⟨by unfold phi at hβ_diff; linarith [Real.pi_pos], by linarith⟩
        rw [Real.cos_sub, hcos_sin_1.1, hcos_sin_1.2] at hcos_pos
        have : Real.cos θ * ((q1.re - c1) / R1) + Real.sin θ * (q1.im / R1) =
            ((q1.re - c1) * Real.cos θ + q1.im * Real.sin θ) / R1 := by ring
        rw [this] at hcos_pos
        exact (div_pos_iff_of_pos_right R1_pos).mp hcos_pos
    have hstrict : yBot02 (q1.re + ρ' * Real.cos θ) < q1.im + ρ' * Real.sin θ := by
      unfold yBot02; rw [if_neg (not_le.mpr hρ'_lo)]
      split_ifs with hle1 hle2
      · rcases hor with h1 | h2
        · exact above_circle_of_dot_pos R1_pos q1_on_C1 hρ'_pos h1 hy'
        · have hlt2 := above_circle_of_dot_pos R2_pos q1_on_C2 hρ'_pos h2 hy'
          have hle_rad : R1 ^ 2 - (q1.re + ρ' * Real.cos θ - c1) ^ 2 ≤
              R2 ^ 2 - (q1.re + ρ' * Real.cos θ - c2) ^ 2 := by
            have := hdiff_rad (q1.re + ρ' * Real.cos θ); nlinarith
          exact lt_of_le_of_lt (Real.sqrt_le_sqrt hle_rad) hlt2
      · rcases hor with h1 | h2
        · have hlt1 := above_circle_of_dot_pos R1_pos q1_on_C1 hρ'_pos h1 hy'
          have hle_rad : R2 ^ 2 - (q1.re + ρ' * Real.cos θ - c2) ^ 2 ≤
              R1 ^ 2 - (q1.re + ρ' * Real.cos θ - c1) ^ 2 := by
            have := hdiff_rad (q1.re + ρ' * Real.cos θ); nlinarith
          exact lt_of_le_of_lt (Real.sqrt_le_sqrt hle_rad) hlt1
        · exact above_circle_of_dot_pos R2_pos q1_on_C2 hρ'_pos h2 hy'
      · exact absurd hρ'_hi.le hle2
    unfold yBot02 at hstrict
    rw [if_neg (not_le.mpr hρ'_lo)] at hstrict
    dsimp [ρ'] at hstrict
    linarith

lemma yBot02_ge_C0 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Real.sqrt (2 - (t - 1) ^ 2) ≤ yBot02 t := by
  have ho := notch_re_order
  unfold yBot02
  split_ifs with h1 h2 h3
  · exact le_rfl
  · apply Real.sqrt_le_sqrt
    have hc1 : 1 < c1 := by linarith [q1_re_lt_c1, q1_bounds.1]
    have hdiff : (R1 ^ 2 - (t - c1) ^ 2) - (2 - (t - 1) ^ 2) = 2 * (c1 - 1) * (t - u1.re) := by
      linarith [u1_on_C0, u1_on_C1]
    nlinarith
  · apply Real.sqrt_le_sqrt
    have hc2 : c2 < 1 := by
      unfold c2
      have hpos : 0 < 2 * (u2.re - q1.re) := by linarith [ho.2.2.1]
      rw [div_lt_iff₀ hpos]
      have h1 := q1_bounds; have h2 := u2_re_bounds; have h3 := u2_im_bounds
      have hu2_sq : u2.re ^ 2 + u2.im ^ 2 = 2 * u2.re + 1 := by linarith [u2_on_C0]
      nlinarith
    have hdiff : (R2 ^ 2 - (t - c2) ^ 2) - (2 - (t - 1) ^ 2) = 2 * (c2 - 1) * (t - u2.re) := by
      linarith [u2_on_C0, u2_on_C2]
    nlinarith
  · exact le_rfl

lemma hasSector_above_arc {x : Plane} {c R a b : ℝ} (hR : 0 < R)
    (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hxa : a < x.re) (hxb : x.re < b) (ha0 : 0 ≤ a) (hb4 : b ≤ 4)
    (hyb : ∀ t, a < t → t < b → yBot t = Real.sqrt (R ^ 2 - (t - c) ^ 2))
    (hyt : x.im < yTop x.re) :
    HasSector P x 1 9 := by
  set β := Real.pi / 2 - Real.arcsin ((x.re - c) / R)
  have hcos_sin : Real.cos β = (x.re - c) / R ∧ Real.sin β = x.im / R := by
    have h1 : |x.re - c| < R := abs_lt_of_sq_lt_sq (by nlinarith [pow_pos x.im_pos 2]) hR.le
    have hm : (x.re - c) / R ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [β]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((x.re - c) / R) ^ 2 = (x.im / R) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg x.im_pos.le hR.le)]
  have hmem_top : {t : ℝ | x.im + (yTop x.re - x.im) / 2 < yTop t} ∈ nhds x.re :=
    yTop_continuous.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨εt, hεt, hball_t⟩ := Metric.mem_nhds_iff.mp hmem_top
  set ρ0 := min (min (x.re - a) (b - x.re)) (min (min εt ((yTop x.re - x.im) / 2)) (x.im / 2))
  have hρ0 : 0 < ρ0 := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min hεt (by linarith)) (by linarith [x.im_pos]))
  refine hasSector_of_angle_window (β - Real.pi / 4) (β + Real.pi / 4) (by linarith [Real.pi_pos]) ρ0 hρ0 ?_
  intro ρ θ hρ0' hρ1 hθ1 hθ2
  have hy : 0 < x.im + ρ * Real.sin θ := by
    have h1 : ρ < x.im / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [Real.neg_one_le_sin θ, x.im_pos]
  refine ⟨hy, ?_⟩
  have hta : a < x.re + ρ * Real.cos θ := by
    have h1 : ρ < x.re - a := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith [Real.neg_one_le_cos θ]
  have htb : x.re + ρ * Real.cos θ < b := by
    have h1 : ρ < b - x.re := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith [Real.cos_le_one θ]
  have hdot : 0 < (x.re - c) * Real.cos θ + x.im * Real.sin θ := by
    have hcp : 0 < Real.cos (θ - β) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.cos_sub, hcos_sin.1, hcos_sin.2] at hcp
    have : Real.cos θ * ((x.re - c) / R) + Real.sin θ * (x.im / R) =
        ((x.re - c) * Real.cos θ + x.im * Real.sin θ) / R := by ring
    rw [this] at hcp
    exact (div_pos_iff_of_pos_right hR).mp hcp
  have hyt' : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
    have h1 : ρ < εt := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ρ < (yTop x.re - x.im) / 2 :=
      lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hdist : dist (x.re + ρ * Real.cos θ) x.re < εt := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0']
      nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
    have h3 : x.im + (yTop x.re - x.im) / 2 < yTop (x.re + ρ * Real.cos θ) := hball_t hdist
    nlinarith [Real.sin_le_one θ]
  refine mkH_mem_P hy (by linarith) (by linarith) ?_ hyt'
  rw [hyb _ hta htb]
  exact (above_circle_of_dot_pos hR hx hρ0' hdot hy).le

lemma hasSector_below_arc {x : Plane} {c R a b : ℝ} (hR : 0 < R)
    (hx : (x.re - c) ^ 2 + x.im ^ 2 = R ^ 2)
    (hxa : a < x.re) (hxb : x.re < b) (ha0 : 0 ≤ a) (hb4 : b ≤ 4)
    (hyt : ∀ t, a < t → t < b → Real.sqrt (R ^ 2 - (t - c) ^ 2) ≤ yTop t)
    (hyb : yBot x.re < x.im) :
    HasSector P x 1 9 := by
  set β := Real.pi / 2 - Real.arcsin ((x.re - c) / R)
  have hcos_sin : Real.cos β = (x.re - c) / R ∧ Real.sin β = x.im / R := by
    have h1 : |x.re - c| < R := abs_lt_of_sq_lt_sq (by nlinarith [pow_pos x.im_pos 2]) hR.le
    have hm : (x.re - c) / R ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [β]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [β]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((x.re - c) / R) ^ 2 = (x.im / R) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg x.im_pos.le hR.le)]
  have hmem_bot : {t : ℝ | yBot t < x.im - (x.im - yBot x.re) / 2} ∈ nhds x.re :=
    yBot_continuous.continuousAt.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨εb, hεb, hball_b⟩ := Metric.mem_nhds_iff.mp hmem_bot
  set δ := R / 2
  have hδ : 0 < δ := by positivity
  set ρ0 := min (min (x.re - a) (b - x.re)) (min (min εb ((x.im - yBot x.re) / 2)) (min (x.im / 2) (2 * δ)))
  have hρ0 : 0 < ρ0 := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min hεb (by linarith)) (lt_min (by linarith [x.im_pos]) (by linarith)))
  refine hasSector_of_angle_window (β + 3 * Real.pi / 4) (β + 5 * Real.pi / 4) (by linarith [Real.pi_pos]) ρ0 hρ0 ?_
  intro ρ θ hρ0' hρ1 hθ1 hθ2
  have hy : 0 < x.im + ρ * Real.sin θ := by
    have h1 : ρ < x.im / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [Real.neg_one_le_sin θ, x.im_pos]
  refine ⟨hy, ?_⟩
  have hta : a < x.re + ρ * Real.cos θ := by
    have h1 : ρ < x.re - a := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith [Real.neg_one_le_cos θ]
  have htb : x.re + ρ * Real.cos θ < b := by
    have h1 : ρ < b - x.re := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith [Real.cos_le_one θ]
  have hdot : (x.re - c) * Real.cos θ + x.im * Real.sin θ ≤ -δ := by
    have hcn : Real.cos (θ - β) ≤ -(1 / 2) := by
      have heq : Real.cos (θ - β) = -Real.cos (θ - β - Real.pi) := by
        rw [← Real.cos_add_pi]; congr 1; ring
      rw [heq]
      have h1 : -Real.pi / 4 < θ - β - Real.pi := by linarith
      have h2 : θ - β - Real.pi < Real.pi / 4 := by linarith
      have hcos_ge : 1 / 2 ≤ Real.cos (θ - β - Real.pi) := by
        have h3 : Real.cos (Real.pi / 4) ≤ Real.cos (θ - β - Real.pi) := by
          rcases le_total 0 (θ - β - Real.pi) with hnn | hnp
          · exact Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h2.le
          · rw [← Real.cos_neg (θ - β - Real.pi)]
            exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
        rw [Real.cos_pi_div_four] at h3
        linarith [sqrt_two_bounds.1]
      linarith
    rw [Real.cos_sub, hcos_sin.1, hcos_sin.2] at hcn
    have : Real.cos θ * ((x.re - c) / R) + Real.sin θ * (x.im / R) =
        ((x.re - c) * Real.cos θ + x.im * Real.sin θ) / R := by ring
    rw [this, div_le_iff₀ hR] at hcn
    dsimp [δ]; linarith
  have hρ_lt2δ : ρ < 2 * δ :=
    lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hyb' : yBot (x.re + ρ * Real.cos θ) ≤ x.im + ρ * Real.sin θ := by
    have h1 : ρ < εb := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ρ < (x.im - yBot x.re) / 2 :=
      lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hdist : dist (x.re + ρ * Real.cos θ) x.re < εb := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0']
      nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
    have h3 : yBot (x.re + ρ * Real.cos θ) < x.im - (x.im - yBot x.re) / 2 := hball_b hdist
    nlinarith [Real.neg_one_le_sin θ]
  refine mkH_mem_P hy (by linarith) (by linarith) hyb' ?_
  exact (below_circle_of_dot_neg hx hρ0' hρ_lt2δ hδ hdot hy).le.trans (hyt _ hta htb)

set_option maxHeartbeats 2000000 in
lemma hasSector_above_two_arcs {x : Plane} {ca Ra cb Rb a b : ℝ} (hRa : 0 < Ra) (hRb : 0 < Rb)
    (hxa_c : (x.re - ca) ^ 2 + x.im ^ 2 = Ra ^ 2)
    (hxb_c : (x.re - cb) ^ 2 + x.im ^ 2 = Rb ^ 2)
    (hxa : a < x.re) (hxb : x.re < b) (ha0 : 0 ≤ a) (hb4 : b ≤ 4)
    (hyb : ∀ t, a < t → t < b →
      yBot t = Real.sqrt (Ra ^ 2 - (t - ca) ^ 2) ∨ yBot t = Real.sqrt (Rb ^ 2 - (t - cb) ^ 2))
    (hyt : x.im < yTop x.re)
    (hangle : |Real.arcsin ((x.re - ca) / Ra) - Real.arcsin ((x.re - cb) / Rb)| ≤ 2 * Real.pi / 3) :
    HasSector P x 1 9 := by
  set βa := Real.pi / 2 - Real.arcsin ((x.re - ca) / Ra)
  set βb := Real.pi / 2 - Real.arcsin ((x.re - cb) / Rb)
  have hcs_a : Real.cos βa = (x.re - ca) / Ra ∧ Real.sin βa = x.im / Ra := by
    have h1 : |x.re - ca| < Ra := abs_lt_of_sq_lt_sq (by nlinarith [pow_pos x.im_pos 2]) hRa.le
    have hm : (x.re - ca) / Ra ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hRa, div_le_iff₀ hRa]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [βa]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [βa]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((x.re - ca) / Ra) ^ 2 = (x.im / Ra) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg x.im_pos.le hRa.le)]
  have hcs_b : Real.cos βb = (x.re - cb) / Rb ∧ Real.sin βb = x.im / Rb := by
    have h1 : |x.re - cb| < Rb := abs_lt_of_sq_lt_sq (by nlinarith [pow_pos x.im_pos 2]) hRb.le
    have hm : (x.re - cb) / Rb ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hRb, div_le_iff₀ hRb]
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    refine ⟨by dsimp [βb]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin hm.1 hm.2], ?_⟩
    dsimp [βb]; rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have hsq : 1 - ((x.re - cb) / Rb) ^ 2 = (x.im / Rb) ^ 2 := by
      rw [div_pow, div_pow]; field_simp; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg x.im_pos.le hRb.le)]
  have hmem_top : {t : ℝ | x.im + (yTop x.re - x.im) / 2 < yTop t} ∈ nhds x.re :=
    yTop_continuous.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨εt, hεt, hball_t⟩ := Metric.mem_nhds_iff.mp hmem_top
  set ρ0 := min (min (x.re - a) (b - x.re)) (min (min εt ((yTop x.re - x.im) / 2)) (x.im / 2))
  have hρ0 : 0 < ρ0 := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min hεt (by linarith)) (by linarith [x.im_pos]))
  set θlo := max βa βb - Real.pi / 2
  set θhi := min βa βb + Real.pi / 2
  have hwidth : (1 : ℝ) / 9 * (2 * Real.pi) ≤ θhi - θlo := by
    have habs : max βa βb - min βa βb = |βa - βb| := by
      rcases le_total βa βb with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    have hba : |βa - βb| = |Real.arcsin ((x.re - ca) / Ra) - Real.arcsin ((x.re - cb) / Rb)| := by
      dsimp [βa, βb]; rw [← abs_neg]; congr 1; ring
    dsimp [θlo, θhi]; linarith [Real.pi_pos]
  have hlo_def : θlo = max βa βb - Real.pi / 2 := rfl
  have hhi_def : θhi = min βa βb + Real.pi / 2 := rfl
  refine hasSector_of_angle_window θlo θhi (by push_cast; linarith [hwidth]) ρ0 hρ0 ?_
  intro ρ θ hρ0' hρ1 hθ1 hθ2
  have hy : 0 < x.im + ρ * Real.sin θ := by
    have h1 : ρ < x.im / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [Real.neg_one_le_sin θ, x.im_pos]
  refine ⟨hy, ?_⟩
  have hta : a < x.re + ρ * Real.cos θ := by
    have h1 : ρ < x.re - a := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith [Real.neg_one_le_cos θ]
  have htb : x.re + ρ * Real.cos θ < b := by
    have h1 : ρ < b - x.re := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith [Real.cos_le_one θ]
  have hdota : 0 < (x.re - ca) * Real.cos θ + x.im * Real.sin θ := by
    have hcp : 0 < Real.cos (θ - βa) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [le_max_left βa βb], by linarith [min_le_left βa βb]⟩
    rw [Real.cos_sub, hcs_a.1, hcs_a.2] at hcp
    have : Real.cos θ * ((x.re - ca) / Ra) + Real.sin θ * (x.im / Ra) =
        ((x.re - ca) * Real.cos θ + x.im * Real.sin θ) / Ra := by ring
    rw [this] at hcp; exact (div_pos_iff_of_pos_right hRa).mp hcp
  have hdotb : 0 < (x.re - cb) * Real.cos θ + x.im * Real.sin θ := by
    have hcp : 0 < Real.cos (θ - βb) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [le_max_right βa βb], by linarith [min_le_right βa βb]⟩
    rw [Real.cos_sub, hcs_b.1, hcs_b.2] at hcp
    have : Real.cos θ * ((x.re - cb) / Rb) + Real.sin θ * (x.im / Rb) =
        ((x.re - cb) * Real.cos θ + x.im * Real.sin θ) / Rb := by ring
    rw [this] at hcp; exact (div_pos_iff_of_pos_right hRb).mp hcp
  have hyt' : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
    have h1 : ρ < εt := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ρ < (yTop x.re - x.im) / 2 :=
      lt_of_lt_of_le hρ1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hdist : dist (x.re + ρ * Real.cos θ) x.re < εt := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0']
      nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
    have h3 : x.im + (yTop x.re - x.im) / 2 < yTop (x.re + ρ * Real.cos θ) := hball_t hdist
    nlinarith [Real.sin_le_one θ]
  refine mkH_mem_P hy (by linarith) (by linarith) ?_ hyt'
  rcases hyb _ hta htb with ha | hb
  · rw [ha]; exact (above_circle_of_dot_pos hRa hxa_c hρ0' hdota hy).le
  · rw [hb]; exact (above_circle_of_dot_pos hRb hxb_c hρ0' hdotb hy).le

set_option maxHeartbeats 8000000 in
lemma P_hasSector_other {x : Plane} (hx : x ∈ P) (hne : x ≠ scaleIso 2 two_pos q1) :
    HasSector P x 1 9 := by
  by_cases hint : x ∈ interior P
  · exact hasSector_of_interior hint 1 9
  have ho := notch_re_order
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlt_yt : yBot x.re < yTop x.re := yBot_lt_yTop x.re
  -- Case 1: x.re = 0
  by_cases hre0 : x.re = 0
  · have hy1 : 1 ≤ x.im := by have := hx.2.2.1; rwa [hre0, yBot_zero] at this
    have hy2 : x.im ≤ 2 := by have := hx.2.2.2; rwa [hre0, yTop_zero] at this
    by_cases him1 : x.im = 1
    · -- v 0 = (0, 1): θ ∈ (π/4, π/2) has width π/4 > 2π/9!
      refine hasSector_of_angle_window (Real.pi / 4) (Real.pi / 2) (by linarith [Real.pi_pos])
        (min u1.re (1 / 2)) (lt_min ho.1 (by norm_num)) ?_
      intro ρ θ hρ0 hρ1 hθ1 hθ2
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hy : 0 < x.im + ρ * Real.sin θ := by nlinarith
      refine ⟨hy, ?_⟩
      have hre_lo : 0 ≤ x.re + ρ * Real.cos θ := by rw [hre0]; nlinarith
      have hre_u1 : x.re + ρ * Real.cos θ ≤ u1.re := by
        rw [hre0]; have : ρ < u1.re := lt_of_lt_of_le hρ1 (min_le_left _ _); nlinarith [Real.cos_le_one θ]
      have hdot : 0 < (x.re - 1) * Real.cos θ + x.im * Real.sin θ := by
        rw [hre0, him1]
        have hsin_sub : 0 < Real.sin (θ - Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at hsin_sub
        nlinarith [hs2]
      refine mkH_mem_P hy hre_lo (by linarith) ?_ ?_
      · rw [yBot_eq_on_02 hre_lo (by linarith)]
        unfold yBot02; rw [if_pos hre_u1]
        have hxc : (x.re - 1) ^ 2 + x.im ^ 2 = Real.sqrt 2 ^ 2 := by
          rw [hre0, him1, Real.sq_sqrt two_pos.le]; norm_num
        have h := above_circle_of_dot_pos hs2 hxc hρ0 hdot hy
        rw [Real.sq_sqrt two_pos.le] at h; exact h.le
      · have hρ2 : ρ < 1 / 2 := lt_of_lt_of_le hρ1 (min_le_right _ _)
        have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
          unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
        nlinarith [Real.sin_le_one θ]
    · by_cases him2 : x.im = 2
      · -- v 13 = (0, 2): θ ∈ (-π/2, -π/6) has width π/3 > 2π/9!
        refine hasSector_of_angle_window (-Real.pi / 2) (-Real.pi / 6) (by linarith [Real.pi_pos])
          (1 / 200) (by norm_num) ?_
        intro ρ θ hρ0 hρ1 hθ1 hθ2
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
        have hsin_neg : Real.sin θ ≤ -(1 / 2) := by
          have : Real.sin (-Real.pi / 6) = -(1 / 2) := by
            rw [neg_div, Real.sin_neg, Real.sin_pi_div_six]
          rw [← this]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ2.le
        have hy : 0 < x.im + ρ * Real.sin θ := by nlinarith [Real.neg_one_le_sin θ]
        refine ⟨hy, ?_⟩
        have hre_lo : 0 ≤ x.re + ρ * Real.cos θ := by rw [hre0]; nlinarith
        have hre_hi : x.re + ρ * Real.cos θ ≤ 4 := by
          rw [hre0]; nlinarith [Real.cos_le_one θ]
        have hyb_le : yBot (x.re + ρ * Real.cos θ) ≤ x.im + ρ * Real.sin θ := by
          have := (yBot_bounds (x.re + ρ * Real.cos θ)).2
          have := q1_bounds.2.2.2
          nlinarith [Real.neg_one_le_sin θ]
        have hyt_ge : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
          have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
            unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
          nlinarith
        exact ⟨hre_lo, hre_hi, hyb_le, hyt_ge⟩
      · -- Interior of left vertical edge: 1 < x.im < 2, θ ∈ (-π/4, π/4)
        have h1 : 1 < x.im := lt_of_le_of_ne hy1 (Ne.symm him1)
        have h2 : x.im < 2 := lt_of_le_of_ne hy2 him2
        have hmem_b : {t : ℝ | yBot t < (1 + x.im) / 2} ∈ nhds (0 : ℝ) :=
          yBot_continuous.continuousAt.eventually (Iio_mem_nhds (by rw [yBot_zero]; linarith))
        obtain ⟨εb, hεb, hball_b⟩ := Metric.mem_nhds_iff.mp hmem_b
        set ρ0 := min (min εb 1) (min ((x.im - 1) / 2) (2 - x.im))
        have hρ0 : 0 < ρ0 := lt_min (lt_min hεb one_pos) (lt_min (by linarith) (by linarith))
        refine hasSector_of_angle_window (-Real.pi / 4) (Real.pi / 4) (by linarith [Real.pi_pos]) ρ0 hρ0 ?_
        intro ρ θ hρ0' hρ1 hθ1 hθ2
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hy : 0 < x.im + ρ * Real.sin θ := by
          have : ρ < (x.im - 1) / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith [Real.neg_one_le_sin θ]
        refine ⟨hy, ?_⟩
        have hre_lo : 0 ≤ x.re + ρ * Real.cos θ := by rw [hre0]; nlinarith
        have hre_hi : x.re + ρ * Real.cos θ ≤ 4 := by
          rw [hre0]; have : ρ < 1 := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_right _ _)); nlinarith [Real.cos_le_one θ]
        have hyb' : yBot (x.re + ρ * Real.cos θ) ≤ x.im + ρ * Real.sin θ := by
          have hε : ρ < εb := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_left _ _))
          have hdist : dist (x.re + ρ * Real.cos θ) 0 < εb := by
            rw [hre0, zero_add, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hρ0']
            nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
          have h3 : yBot (x.re + ρ * Real.cos θ) < (1 + x.im) / 2 := hball_b hdist
          have h4 : ρ < (x.im - 1) / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith [Real.neg_one_le_sin θ]
        have hyt' : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
          have h4 : ρ < 2 - x.im := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_right _ _))
          have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
            unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
          nlinarith [Real.sin_le_one θ]
        exact ⟨hre_lo, hre_hi, hyb', hyt'⟩
  -- Case 2: x.re = 4
  by_cases hre4 : x.re = 4
  · have hy1 : 1 ≤ x.im := by have := hx.2.2.1; rwa [hre4, yBot_four] at this
    have hy2 : x.im ≤ 2 := by have := hx.2.2.2; rwa [hre4, yTop_four] at this
    by_cases him1 : x.im = 1
    · -- v 8 = (4, 1): θ ∈ (π/2, 3π/4) has width π/4 > 2π/9!
      refine hasSector_of_angle_window (Real.pi / 2) (3 * Real.pi / 4) (by linarith [Real.pi_pos])
        (min (2 - u2.re) (1 / 2)) (lt_min (by linarith) (by norm_num)) ?_
      intro ρ θ hρ0 hρ1 hθ1 hθ2
      have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [Real.pi_pos])
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hy : 0 < x.im + ρ * Real.sin θ := by nlinarith
      refine ⟨hy, ?_⟩
      have hre_hi : x.re + ρ * Real.cos θ ≤ 4 := by rw [hre4]; nlinarith
      have hre_u2 : u2.re + 2 < x.re + ρ * Real.cos θ := by
        rw [hre4]; have : ρ < 2 - u2.re := lt_of_lt_of_le hρ1 (min_le_left _ _); nlinarith [Real.neg_one_le_cos θ]
      have hdot : 0 < (x.re - 3) * Real.cos θ + x.im * Real.sin θ := by
        rw [hre4, him1]
        have hsin_sub : 0 < Real.sin (3 * Real.pi / 4 - θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
        have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
          have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
          rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
        rw [Real.sin_sub, hsin3, hcos3] at hsin_sub
        nlinarith [hs2]
      refine mkH_mem_P hy (by linarith) hre_hi ?_ ?_
      · rw [yBot_eq_on_24 (by linarith) hre_hi]
        unfold yBot02
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
        have hxc : (x.re - 3) ^ 2 + x.im ^ 2 = Real.sqrt 2 ^ 2 := by
          rw [hre4, him1, Real.sq_sqrt two_pos.le]; norm_num
        have h := above_circle_of_dot_pos hs2 hxc hρ0 hdot hy
        rw [Real.sq_sqrt two_pos.le] at h
        have heq : x.re + ρ * Real.cos θ - 2 - 1 = x.re + ρ * Real.cos θ - 3 := by ring
        rw [heq]; exact h.le
      · have hρ2 : ρ < 1 / 2 := lt_of_lt_of_le hρ1 (min_le_right _ _)
        have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
          unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
        nlinarith [Real.sin_le_one θ]
    · by_cases him2 : x.im = 2
      · -- v 9 = (4, 2): θ ∈ (7π/6, 3π/2) has width π/3 > 2π/9, with ρ < 1/200!
        refine hasSector_of_angle_window (7 * Real.pi / 6) (3 * Real.pi / 2) (by linarith [Real.pi_pos])
          (1 / 200) (by norm_num) ?_
        intro ρ θ hρ0 hρ1 hθ1 hθ2
        have hcos_neg : Real.cos θ < 0 := by
          have : Real.cos θ = -Real.cos (θ - Real.pi) := by
            rw [← Real.cos_add_pi]; congr 1; ring
          rw [this]
          linarith [Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        have hsin_neg : Real.sin θ < 0 := by
          have : Real.sin θ = -Real.sin (θ - Real.pi) := by
            rw [← Real.sin_add_pi]; congr 1; ring
          rw [this]
          linarith [Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)]
        have hy : 0 < x.im + ρ * Real.sin θ := by nlinarith [Real.neg_one_le_sin θ]
        refine ⟨hy, ?_⟩
        have hre_hi : x.re + ρ * Real.cos θ ≤ 4 := by rw [hre4]; nlinarith
        have hre_lo : 0 ≤ x.re + ρ * Real.cos θ := by rw [hre4]; nlinarith [Real.neg_one_le_cos θ]
        have hyb_le : yBot (x.re + ρ * Real.cos θ) ≤ x.im + ρ * Real.sin θ := by
          have := (yBot_bounds (x.re + ρ * Real.cos θ)).2
          have := q1_bounds.2.2.2
          nlinarith [Real.neg_one_le_sin θ]
        have hyt_ge : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
          have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
            unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
          nlinarith
        exact ⟨hre_lo, hre_hi, hyb_le, hyt_ge⟩
      · -- Interior of right vertical edge: 1 < x.im < 2, θ ∈ (3π/4, 5π/4)
        have h1 : 1 < x.im := lt_of_le_of_ne hy1 (Ne.symm him1)
        have h2 : x.im < 2 := lt_of_le_of_ne hy2 him2
        have hmem_b : {t : ℝ | yBot t < (1 + x.im) / 2} ∈ nhds (4 : ℝ) :=
          yBot_continuous.continuousAt.eventually (Iio_mem_nhds (by rw [yBot_four]; linarith))
        obtain ⟨εb, hεb, hball_b⟩ := Metric.mem_nhds_iff.mp hmem_b
        set ρ0 := min (min εb 1) (min ((x.im - 1) / 2) (2 - x.im))
        have hρ0 : 0 < ρ0 := lt_min (lt_min hεb one_pos) (lt_min (by linarith) (by linarith))
        refine hasSector_of_angle_window (3 * Real.pi / 4) (5 * Real.pi / 4) (by linarith [Real.pi_pos]) ρ0 hρ0 ?_
        intro ρ θ hρ0' hρ1 hθ1 hθ2
        have hcos_neg : Real.cos θ < 0 := by
          have : Real.cos θ = -Real.cos (θ - Real.pi) := by rw [← Real.cos_add_pi]; congr 1; ring
          rw [this]
          linarith [Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        have hy : 0 < x.im + ρ * Real.sin θ := by
          have : ρ < (x.im - 1) / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith [Real.neg_one_le_sin θ]
        refine ⟨hy, ?_⟩
        have hre_hi : x.re + ρ * Real.cos θ ≤ 4 := by rw [hre4]; nlinarith
        have hre_lo : 0 ≤ x.re + ρ * Real.cos θ := by
          rw [hre4]; have : ρ < 1 := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_right _ _)); nlinarith [Real.neg_one_le_cos θ]
        have hyb' : yBot (x.re + ρ * Real.cos θ) ≤ x.im + ρ * Real.sin θ := by
          have hε : ρ < εb := lt_of_lt_of_le hρ1 ((min_le_left _ _).trans (min_le_left _ _))
          have hdist : dist (x.re + ρ * Real.cos θ) 4 < εb := by
            rw [hre4, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0']
            nlinarith [abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
          have h3 : yBot (x.re + ρ * Real.cos θ) < (1 + x.im) / 2 := hball_b hdist
          have h4 : ρ < (x.im - 1) / 2 := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith [Real.neg_one_le_sin θ]
        have hyt' : x.im + ρ * Real.sin θ ≤ yTop (x.re + ρ * Real.cos θ) := by
          have h4 : ρ < 2 - x.im := lt_of_lt_of_le hρ1 ((min_le_right _ _).trans (min_le_right _ _))
          have hge : 2 ≤ yTop (x.re + ρ * Real.cos θ) := by
            unfold yTop; linarith [(yBot_bounds ((x.re + ρ * Real.cos θ) / 2)).1]
          nlinarith [Real.sin_le_one θ]
        exact ⟨hre_lo, hre_hi, hyb', hyt'⟩
  -- Now 0 < x.re < 4!
  have hx0 : 0 < x.re := lt_of_le_of_ne hx.1 (Ne.symm hre0)
  have hx4 : x.re < 4 := lt_of_le_of_ne hx.2.1 hre4
  -- Case 3: x.im = yBot x.re
  by_cases hyb_eq : x.im = yBot x.re
  · have hyt_gt : x.im < yTop x.re := by linarith
    -- Split by x.re in (0, 4) across the 8 bottom arcs and 7 interior bottom vertices!
    by_cases hx_lt_u1 : x.re < u1.re
    · exact hasSector_above_arc (c := 1) hs2 (by
        rw [hyb_eq, yBot_eq_on_02 hx0.le (by linarith)]; unfold yBot02; rw [if_pos hx_lt_u1.le]
        rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt two_pos.le]; ring)
        hx0 hx_lt_u1 le_rfl (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 ht1.le (by linarith)]; unfold yBot02
          rw [if_pos ht2.le, Real.sq_sqrt two_pos.le]) hyt_gt
    by_cases hx_eq_u1 : x.re = u1.re
    · have hxu1 : x = u1 := plane_ext hx_eq_u1 (by
        rw [hyb_eq, hx_eq_u1, yBot_eq_on_02 ho.1.le (by linarith), yBot02_at_u1])
      subst hxu1
      have hd_u1 : Real.arcsin ((u1.re - 1) / Real.sqrt 2) - Real.arcsin ((u1.re - c1) / R1) = psi := by
        have hcos := cos_smallerAngle_semicircles hs2 R1_pos
          (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num : ((mkH 0 1 one_pos).re - 1) ^ 2 + (mkH 0 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
          (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1 q1_on_C1 ho.1 ho.2.1
        rw [angle_u1, Real.cos_pi_sub] at hcos
        exact arcsin_sub_of_semicircles hs2 R1_pos
          (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1
          (by linarith [q1_re_lt_c1, q1_bounds.1]) (by unfold psi; linarith [Real.pi_pos])
          (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
      exact hasSector_above_two_arcs (ca := 1) (cb := c1) hs2 R1_pos
        (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1 ho.1 ho.2.1 le_rfl (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 ht1.le (by linarith)]; unfold yBot02
          split_ifs with h1 h2
          · left; rw [Real.sq_sqrt two_pos.le]
          · right; rfl
          all_goals exact absurd ht2.le h2) hyt_gt
        (by rw [hd_u1, abs_of_pos (by unfold psi; linarith [Real.pi_pos])]; unfold psi; linarith [Real.pi_pos])
    by_cases hx_lt_q1 : x.re < q1.re
    · have hgt : u1.re < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_u1) (Ne.symm hx_eq_u1)
      exact hasSector_above_arc (c := c1) R1_pos (by
        rw [hyb_eq, yBot_eq_on_02 (by linarith) (by linarith)]; unfold yBot02
        rw [if_neg (not_le.mpr hgt), if_pos hx_lt_q1.le, Real.sq_sqrt (by have := q1_re_lt_c1; nlinarith [u1_on_C1, q1_on_C1, u1.im_pos])]; ring)
        hgt hx_lt_q1 ho.1.le (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 (by linarith) (by linarith)]; unfold yBot02
          rw [if_neg (not_le.mpr ht1), if_pos ht2.le]) hyt_gt
    by_cases hx_eq_q1 : x.re = q1.re
    · have hxq1 : x = q1 := plane_ext hx_eq_q1 (by
        rw [hyb_eq, hx_eq_q1, yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1])
      subst hxq1
      exact hasSector_mono P_hasSector_q1 (by norm_num)
    by_cases hx_lt_u2 : x.re < u2.re
    · have hgt : q1.re < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_q1) (Ne.symm hx_eq_q1)
      exact hasSector_above_arc (c := c2) R2_pos (by
        rw [hyb_eq, yBot_eq_on_02 (by linarith) (by linarith)]; unfold yBot02
        rw [if_neg (by linarith), if_neg (not_le.mpr hgt), if_pos hx_lt_u2.le,
          Real.sq_sqrt (by have := c2_lt_q1_re; nlinarith [q1_on_C2, u2_on_C2, u2.im_pos])]; ring)
        hgt hx_lt_u2 (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 (by linarith) (by linarith)]; unfold yBot02
          rw [if_neg (by linarith), if_neg (not_le.mpr ht1), if_pos ht2.le]) hyt_gt
    by_cases hx_eq_u2 : x.re = u2.re
    · have hxu2 : x = u2 := plane_ext hx_eq_u2 (by
        rw [hyb_eq, hx_eq_u2, yBot_eq_on_02 (by linarith) ho.2.2.2.le, yBot02_at_u2])
      subst hxu2
      have hd_u2 : Real.arcsin ((u2.re - c2) / R2) - Real.arcsin ((u2.re - 1) / Real.sqrt 2) = psi := by
        have hcos := cos_smallerAngle_semicircles R2_pos hs2 q1_on_C2 u2_on_C2
          (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0)
          (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num : ((mkH 2 1 one_pos).re - 1) ^ 2 + (mkH 2 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
          ho.2.2.1 ho.2.2.2
        rw [angle_u2, Real.cos_pi_sub] at hcos
        have hc2_lt_1 : c2 < 1 := by
          unfold c2
          have hpos : 0 < 2 * (u2.re - q1.re) := by linarith [ho.2.2.1]
          rw [div_lt_iff₀ hpos]
          have h1 := q1_bounds; have h2 := u2_re_bounds; have h3 := u2_im_bounds
          have hu2_sq : u2.re ^ 2 + u2.im ^ 2 = 2 * u2.re + 1 := by linarith [u2_on_C0]
          nlinarith
        exact arcsin_sub_of_semicircles R2_pos hs2 u2_on_C2
          (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0) hc2_lt_1
          (by unfold psi; linarith [Real.pi_pos]) (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
      exact hasSector_above_two_arcs (ca := c2) (cb := 1) R2_pos hs2 u2_on_C2
        (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0) ho.2.2.1 ho.2.2.2 (by linarith) (by norm_num)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 (by linarith) ht2.le]; unfold yBot02
          rw [if_neg (by linarith), if_neg (by linarith)]
          split_ifs
          · left; rfl
          · right; rw [Real.sq_sqrt two_pos.le]) hyt_gt
        (by rw [hd_u2, abs_of_pos (by unfold psi; linarith [Real.pi_pos])]; unfold psi; linarith [Real.pi_pos])
    by_cases hx_lt_2 : x.re < 2
    · have hgt : u2.re < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_u2) (Ne.symm hx_eq_u2)
      exact hasSector_above_arc (c := 1) hs2 (by
        rw [hyb_eq, yBot_eq_on_02 (by linarith) hx_lt_2.le]; unfold yBot02
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt),
          Real.sq_sqrt (by nlinarith), Real.sq_sqrt two_pos.le]; ring)
        hgt hx_lt_2 (by linarith) (by norm_num)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_02 (by linarith) ht2.le]; unfold yBot02
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr ht1), Real.sq_sqrt two_pos.le]) hyt_gt
    by_cases hx_eq_2 : x.re = 2
    · have hx2 : x = mkH 2 1 one_pos := plane_ext hx_eq_2 (by
        rw [hyb_eq, hx_eq_2, yBot_eq_on_02 (by norm_num) le_rfl, yBot02_at_two]; rfl)
      subst hx2
      exact hasSector_above_two_arcs (ca := 1) (cb := 3) (a := u2.re) (b := u1.re + 2) hs2 hs2
        (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num)
        (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num)
        ho.2.2.2 (by linarith : (2 : ℝ) < u1.re + 2) (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          rcases le_total t 2 with hle | hge
          · left; rw [yBot_eq_on_02 (by linarith) hle]; unfold yBot02
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), Real.sq_sqrt two_pos.le]
          · right; rw [yBot_eq_on_24 hge (by linarith)]; unfold yBot02
            rw [if_pos (by linarith), Real.sq_sqrt two_pos.le]; congr 2; ring) hyt_gt
        (by
          have h1 : (2 - 1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le; field_simp; rw [hsq]; norm_num
          have h2 : (2 - 3 : ℝ) / Real.sqrt 2 = -(Real.sqrt 2 / 2) := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le; field_simp; rw [hsq]; norm_num
          have h5 : Real.arcsin (Real.sin (Real.pi / 4)) = Real.pi / 4 :=
            Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          rw [Real.sin_pi_div_four] at h5
          have h4 : (mkH 2 1 one_pos).re = 2 := rfl
          rw [h4, h1, h2, Real.arcsin_neg, h5]
          rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos])
    -- Now 2 < x.re < 4: shift x left by 2 to reuse the (0, 2) arcs!
    have hx_gt_2 : 2 < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_2) (Ne.symm hx_eq_2)
    by_cases hx_lt_u1' : x.re < u1.re + 2
    · exact hasSector_above_arc (c := 3) hs2 (by
        rw [hyb_eq, yBot_eq_on_24 hx_gt_2.le hx4.le]; unfold yBot02; rw [if_pos (by linarith)]
        rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt two_pos.le]; ring)
        hx_gt_2 hx_lt_u1' (by norm_num) (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 ht1.le (by linarith)]; unfold yBot02
          rw [if_pos (by linarith), Real.sq_sqrt two_pos.le]; congr 2; ring) hyt_gt
    by_cases hx_eq_u1' : x.re = u1.re + 2
    · have hxu1 : x = shiftIso 2 u1 := plane_ext (by simp; linarith) (by
        rw [hyb_eq, hx_eq_u1', yBot_periodic, yBot_eq_on_02 ho.1.le (by linarith), yBot02_at_u1]; simp)
      subst hxu1
      have hd_u1 : Real.arcsin ((u1.re - 1) / Real.sqrt 2) - Real.arcsin ((u1.re - c1) / R1) = psi := by
        have hcos := cos_smallerAngle_semicircles hs2 R1_pos
          (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num : ((mkH 0 1 one_pos).re - 1) ^ 2 + (mkH 0 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
          (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1 q1_on_C1 ho.1 ho.2.1
        rw [angle_u1, Real.cos_pi_sub] at hcos
        exact arcsin_sub_of_semicircles hs2 R1_pos
          (by rw [Real.sq_sqrt two_pos.le]; exact u1_on_C0) u1_on_C1
          (by linarith [q1_re_lt_c1, q1_bounds.1]) (by unfold psi; linarith [Real.pi_pos])
          (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
      exact hasSector_above_two_arcs (ca := 3) (cb := c1 + 2) (a := 2) (b := q1.re + 2) hs2 R1_pos
        (by simp [Real.sq_sqrt two_pos.le]; linarith [u1_on_C0])
        (by simp; linarith [u1_on_C1]) (by simp; linarith) (by simp; linarith) (by norm_num) (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 ht1.le (by linarith)]; unfold yBot02
          split_ifs with h1 h2
          · left; rw [Real.sq_sqrt two_pos.le]; congr 2; ring
          · right; congr 2; ring
          all_goals linarith) hyt_gt
        (by
          simp only [shiftIso_re]
          have h1 : 2 + u1.re - 3 = u1.re - 1 := by ring
          have h2 : 2 + u1.re - (c1 + 2) = u1.re - c1 := by ring
          rw [h1, h2, hd_u1, abs_of_pos (by unfold psi; linarith [Real.pi_pos])]; unfold psi; linarith [Real.pi_pos])
    by_cases hx_lt_q1' : x.re < q1.re + 2
    · have hgt : u1.re + 2 < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_u1') (Ne.symm hx_eq_u1')
      exact hasSector_above_arc (c := c1 + 2) R1_pos (by
        rw [hyb_eq, yBot_eq_on_24 hx_gt_2.le hx4.le]; unfold yBot02
        rw [if_neg (by linarith), if_pos (by linarith),
          Real.sq_sqrt (by have := q1_re_lt_c1; nlinarith [u1_on_C1, q1_on_C1, u1.im_pos])]; ring)
        hgt hx_lt_q1' (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 (by linarith) (by linarith)]; unfold yBot02
          rw [if_neg (by linarith), if_pos (by linarith)]; congr 2; ring) hyt_gt
    by_cases hx_eq_q1' : x.re = q1.re + 2
    · have hxq2 : x = shiftIso 2 q1 := plane_ext (by simp; linarith) (by
        rw [hyb_eq, hx_eq_q1', yBot_periodic, yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1]; simp)
      subst hxq2
      exact hasSector_mono P_hasSector_q2 (by norm_num)
    by_cases hx_lt_u2' : x.re < u2.re + 2
    · have hgt : q1.re + 2 < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_q1') (Ne.symm hx_eq_q1')
      exact hasSector_above_arc (c := c2 + 2) R2_pos (by
        rw [hyb_eq, yBot_eq_on_24 hx_gt_2.le hx4.le]; unfold yBot02
        rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith),
          Real.sq_sqrt (by have := c2_lt_q1_re; nlinarith [q1_on_C2, u2_on_C2, u2.im_pos])]; ring)
        hgt hx_lt_u2' (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 (by linarith) (by linarith)]; unfold yBot02
          rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; congr 2; ring) hyt_gt
    by_cases hx_eq_u2' : x.re = u2.re + 2
    · have hxu2 : x = shiftIso 2 u2 := plane_ext (by simp; linarith) (by
        rw [hyb_eq, hx_eq_u2', yBot_periodic, yBot_eq_on_02 (by linarith) ho.2.2.2.le, yBot02_at_u2]; simp)
      subst hxu2
      have hd_u2 : Real.arcsin ((u2.re - c2) / R2) - Real.arcsin ((u2.re - 1) / Real.sqrt 2) = psi := by
        have hcos := cos_smallerAngle_semicircles R2_pos hs2 q1_on_C2 u2_on_C2
          (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0)
          (by rw [Real.sq_sqrt two_pos.le]; simp only [mkH_re, mkH_im]; norm_num : ((mkH 2 1 one_pos).re - 1) ^ 2 + (mkH 2 1 one_pos).im ^ 2 = Real.sqrt 2 ^ 2)
          ho.2.2.1 ho.2.2.2
        rw [angle_u2, Real.cos_pi_sub] at hcos
        have hc2_lt_1 : c2 < 1 := by
          unfold c2
          have hpos : 0 < 2 * (u2.re - q1.re) := by linarith [ho.2.2.1]
          rw [div_lt_iff₀ hpos]
          have h1 := q1_bounds; have h2 := u2_re_bounds; have h3 := u2_im_bounds
          have hu2_sq : u2.re ^ 2 + u2.im ^ 2 = 2 * u2.re + 1 := by linarith [u2_on_C0]
          nlinarith
        exact arcsin_sub_of_semicircles R2_pos hs2 u2_on_C2
          (by rw [Real.sq_sqrt two_pos.le]; exact u2_on_C0) hc2_lt_1
          (by unfold psi; linarith [Real.pi_pos]) (by unfold psi; linarith [Real.pi_pos]) (by rw [neg_div] at hcos; linarith)
      exact hasSector_above_two_arcs (ca := c2 + 2) (cb := 3) (a := q1.re + 2) (b := 4) R2_pos hs2
        (by simp; linarith [u2_on_C2]) (by simp [Real.sq_sqrt two_pos.le]; linarith [u2_on_C0])
        (by simp; linarith) (by simp; linarith) (by linarith) (by norm_num)
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 (by linarith) ht2.le]; unfold yBot02
          rw [if_neg (by linarith), if_neg (by linarith)]
          split_ifs
          · left; congr 2; ring
          · right; rw [Real.sq_sqrt two_pos.le]; congr 2; ring) hyt_gt
        (by
          simp only [shiftIso_re]
          have h1 : 2 + u2.re - (c2 + 2) = u2.re - c2 := by ring
          have h2 : 2 + u2.re - 3 = u2.re - 1 := by ring
          rw [h1, h2, hd_u2, abs_of_pos (by unfold psi; linarith [Real.pi_pos])]; unfold psi; linarith [Real.pi_pos])
    · have hgt : u2.re + 2 < x.re := lt_of_le_of_ne (le_of_not_gt hx_lt_u2') (Ne.symm hx_eq_u2')
      exact hasSector_above_arc (c := 3) hs2 (by
        rw [hyb_eq, yBot_eq_on_24 hx_gt_2.le hx4.le]; unfold yBot02
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          Real.sq_sqrt (by nlinarith), Real.sq_sqrt two_pos.le]; ring)
        hgt hx4 (by linarith) le_rfl
        (fun t ht1 ht2 => by
          rw [yBot_eq_on_24 (by linarith) ht2.le]; unfold yBot02
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            Real.sq_sqrt two_pos.le]; congr 2; ring) hyt_gt
  -- Case 4: x.im = yTop x.re (and x ≠ 2 q1)
  · have hyt_eq : x.im = yTop x.re := by
      by_contra hne_top
      exact hint (by rw [interior_P]; exact ⟨hx0, hx4, lt_of_le_of_ne hx.2.2.1 (Ne.symm hyb_eq),
        lt_of_le_of_ne hx.2.2.2 hne_top⟩)
    have hyb_lt : yBot x.re < x.im := by linarith
    have h2C0 : ∀ t, 0 < t → t < 4 → Real.sqrt ((2 * Real.sqrt 2) ^ 2 - (t - 2) ^ 2) ≤ yTop t := by
      intro t ht0 ht4
      unfold yTop
      rw [yBot_eq_on_02 (by linarith) (by linarith)]
      have hge := yBot02_ge_C0 (t := t / 2) (by linarith) (by linarith)
      have hsq : Real.sqrt ((2 * Real.sqrt 2) ^ 2 - (t - 2) ^ 2) = 2 * Real.sqrt (2 - (t / 2 - 1) ^ 2) := by
        rw [two_mul_sqrt (2 - (t / 2 - 1) ^ 2)]
        congr 1; rw [mul_pow, Real.sq_sqrt two_pos.le]; ring
      rw [hsq]; linarith
    by_cases hx_le_2u1 : x.re ≤ 2 * u1.re
    · exact hasSector_below_arc (c := 2) (by positivity : 0 < 2 * Real.sqrt 2) (by
        rw [hyt_eq]; unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
        unfold yBot02; rw [if_pos (by linarith)]
        rw [mul_pow, Real.sq_sqrt (by nlinarith), mul_pow, Real.sq_sqrt two_pos.le]; ring)
        hx0 hx4 le_rfl le_rfl h2C0 hyb_lt
    by_cases hx_ge_2u2 : 2 * u2.re ≤ x.re
    · exact hasSector_below_arc (c := 2) (by positivity : 0 < 2 * Real.sqrt 2) (by
        rw [hyt_eq]; unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
        rcases eq_or_lt_of_le hx_ge_2u2 with heq | hgt
        · have : x.re / 2 = u2.re := by linarith
          have hx2 : x.re = 2 * u2.re := by linarith
          rw [this, yBot02_at_u2, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, hx2]
          linarith [u2_on_C0]
        · unfold yBot02; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
          rw [mul_pow, Real.sq_sqrt (by nlinarith), mul_pow, Real.sq_sqrt two_pos.le]; ring)
        hx0 hx4 le_rfl le_rfl h2C0 hyb_lt
    -- Now 2 * u1.re < x.re < 2 * u2.re and x.re ≠ 2 * q1.re!
    have hx_ne_2q1 : x.re ≠ 2 * q1.re := by
      intro heq
      apply hne
      apply plane_ext
      · simp [heq]
      · rw [hyt_eq, heq]; unfold yTop
        have : 2 * q1.re / 2 = q1.re := by ring
        rw [this, yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1]; simp
    rcases lt_or_gt_of_ne hx_ne_2q1 with hlt | hgt
    · exact hasSector_below_arc (c := 2 * c1) (mul_pos two_pos R1_pos) (by
        rw [hyt_eq]; unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
        unfold yBot02; rw [if_neg (by linarith), if_pos (by linarith)]
        rw [mul_pow, Real.sq_sqrt (by have := q1_re_lt_c1; nlinarith [u1_on_C1, q1_on_C1, u1.im_pos])]; ring)
        (not_le.mp hx_le_2u1) hlt (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
          unfold yBot02; rw [if_neg (by linarith), if_pos (by linarith)]
          have hsq : Real.sqrt ((2 * R1) ^ 2 - (t - 2 * c1) ^ 2) = 2 * Real.sqrt (R1 ^ 2 - (t / 2 - c1) ^ 2) := by
            rw [two_mul_sqrt]
            congr 1; ring
          rw [hsq]) hyb_lt
    · exact hasSector_below_arc (c := 2 * c2) (mul_pos two_pos R2_pos) (by
        rw [hyt_eq]; unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
        unfold yBot02; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        rw [mul_pow, Real.sq_sqrt (by have := c2_lt_q1_re; nlinarith [q1_on_C2, u2_on_C2, u2.im_pos])]; ring)
        hgt (not_le.mp hx_ge_2u2) (by linarith) (by linarith)
        (fun t ht1 ht2 => by
          unfold yTop; rw [yBot_eq_on_02 (by linarith) (by linarith)]
          unfold yBot02; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
          have hsq : Real.sqrt ((2 * R2) ^ 2 - (t - 2 * c2) ^ 2) = 2 * Real.sqrt (R2 ^ 2 - (t / 2 - c2) ^ 2) := by
            rw [two_mul_sqrt]
            congr 1; ring
          rw [hsq]) hyb_lt

/-! ### Finite-orbit pigeonhole proof of `¬ HasCocompactSymmetryGroup T` -/

lemma P_tip_dist_ne :
    dist (scaleIso 2 two_pos q1) q1 ≠ dist (scaleIso 2 two_pos q1) (shiftIso 2 q1) := by
  intro heq
  have hc := congr_arg Real.cosh heq
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hc
  simp only [scaleIso_re, scaleIso_im, shiftIso_re, shiftIso_im] at hc
  have hpos : 0 < 2 * (2 * q1.im) * q1.im := by have := q1.im_pos; positivity
  have hsq : (2 * q1.re - q1.re) ^ 2 = (2 * q1.re - (2 + q1.re)) ^ 2 := by
    field_simp at hc; linarith
  have : q1.re = 1 := by nlinarith
  linarith [q1_bounds.1]

lemma plane_open_pos {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) : 0 < volume U := by
  rw [UpperHalfPlane.volume_eq_lintegral, setLIntegral_pos_iff (by first | fun_prop | measurability)]
  have ho : IsOpen (((↑) : Plane → ℂ) '' U) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  refine lt_of_lt_of_le (ho.measure_pos volume (hne.image _)) (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨?_, z, hz, rfl⟩
  have h : z.im ≠ 0 := z.im_pos.ne'
  simp [Function.mem_support, h]

lemma volume_ball_pos (x : Plane) {r : ℝ} (hr : 0 < r) : 0 < volume.real (Metric.ball x r) := by
  have hne : volume (Metric.ball x r) ≠ 0 :=
    (plane_open_pos Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩).ne'
  have htop : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne htop

lemma tile_density_notch {A : Set Plane} {g : Plane ≃ᵢ Plane} (hA : A = g '' P)
    {x : Plane} (hx : x = g q1 ∨ x = g (shiftIso 2 q1)) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      (9 : ℝ) / 10 * volume.real (Metric.ball x r) ≤ volume.real (A ∩ Metric.ball x r) := by
  have hsec : HasSector P (g.symm x) 10 11 := by
    rcases hx with rfl | rfl
    · simpa using P_hasSector_q1
    · simpa using P_hasSector_q2
  obtain ⟨r0, hr0, hbd⟩ := sector_volume_lower_bound P_isClosed.measurableSet (by norm_num) (by norm_num) hsec
  refine ⟨min r0 (1 / 1000), lt_min hr0 (by norm_num), fun r hr0' hr1 => ?_⟩
  have h1 := hbd r hr0' (lt_of_lt_of_le hr1 (min_le_left _ _))
  have hr_small : r < 1 / 1000 := lt_of_lt_of_le hr1 (min_le_right _ _)
  have hexp : (99 : ℝ) / 100 ≤ Real.exp (-6 * r) := by
    have := Real.add_one_le_exp (-6 * r)
    linarith
  have hvol_eq : volume.real (P ∩ Metric.ball (g.symm x) r) = volume.real (A ∩ Metric.ball x r) := by
    rw [← isometryEquiv_volume_real_image g (P ∩ Metric.ball (g.symm x) r),
      Set.image_inter g.injective, ← hA, g.image_ball, g.apply_symm_apply]
  have hball_eq : volume.real (Metric.ball (g.symm x) r) = volume.real (Metric.ball x r) := by
    rw [← isometryEquiv_volume_real_image g, g.image_ball, g.apply_symm_apply]
  rw [hvol_eq, hball_eq] at h1
  have hbp : 0 ≤ volume.real (Metric.ball x r) := ENNReal.toReal_nonneg
  nlinarith

lemma tile_density_other {A : Set Plane} {g : Plane ≃ᵢ Plane} (hA : A = g '' P)
    {x : Plane} (hx : x ∈ A) (hne : x ≠ g (scaleIso 2 two_pos q1)) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      (11 : ℝ) / 100 * volume.real (Metric.ball x r) ≤ volume.real (A ∩ Metric.ball x r) := by
  have hxP : g.symm x ∈ P := by
    rw [hA] at hx; obtain ⟨w, hw, rfl⟩ := hx; simpa using hw
  have hne' : g.symm x ≠ scaleIso 2 two_pos q1 := fun h => hne (by rw [← h, g.apply_symm_apply])
  have hsec := P_hasSector_other hxP hne'
  obtain ⟨r0, hr0, hbd⟩ := sector_volume_lower_bound P_isClosed.measurableSet (by norm_num) (by norm_num) hsec
  refine ⟨min r0 (1 / 1000), lt_min hr0 (by norm_num), fun r hr0' hr1 => ?_⟩
  have h1 := hbd r hr0' (lt_of_lt_of_le hr1 (min_le_left _ _))
  have hr_small : r < 1 / 1000 := lt_of_lt_of_le hr1 (min_le_right _ _)
  have hexp : (99 : ℝ) / 100 ≤ Real.exp (-6 * r) := by
    have := Real.add_one_le_exp (-6 * r); linarith
  have hvol_eq : volume.real (P ∩ Metric.ball (g.symm x) r) = volume.real (A ∩ Metric.ball x r) := by
    rw [← isometryEquiv_volume_real_image g (P ∩ Metric.ball (g.symm x) r),
      Set.image_inter g.injective, ← hA, g.image_ball, g.apply_symm_apply]
  have hball_eq : volume.real (Metric.ball (g.symm x) r) = volume.real (Metric.ball x r) := by
    rw [← isometryEquiv_volume_real_image g, g.image_ball, g.apply_symm_apply]
  rw [hvol_eq, hball_eq] at h1
  have hbp : 0 ≤ volume.real (Metric.ball x r) := ENNReal.toReal_nonneg
  nlinarith

lemma tile_density_tip_upper {A : Set Plane} {g : Plane ≃ᵢ Plane} (hA : A = g '' P) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 →
      volume.real (A ∩ Metric.ball (g (scaleIso 2 two_pos q1)) r) ≤
        (1 : ℝ) / 10 * volume.real (Metric.ball (g (scaleIso 2 two_pos q1)) r) := by
  obtain ⟨r0, hr0, hbd⟩ := sector_volume_lower_bound P_isClosed.measurableSet.compl
    (by norm_num) (by norm_num) P_compl_hasSector_tip
  refine ⟨min r0 (1 / 1000), lt_min hr0 (by norm_num), fun r hr0' hr1 => ?_⟩
  have h1 := hbd r hr0' (lt_of_lt_of_le hr1 (min_le_left _ _))
  have hr_small : r < 1 / 1000 := lt_of_lt_of_le hr1 (min_le_right _ _)
  have hexp : (99 : ℝ) / 100 ≤ Real.exp (-6 * r) := by
    have := Real.add_one_le_exp (-6 * r); linarith
  set t0 := scaleIso 2 two_pos q1
  have hpart : volume.real (P ∩ Metric.ball t0 r) + volume.real (Pᶜ ∩ Metric.ball t0 r) =
      volume.real (Metric.ball t0 r) := by
    rw [← measureReal_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
      (P_isClosed.measurableSet.compl.inter Metric.isOpen_ball.measurableSet)
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))]
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hvol_eq : volume.real (P ∩ Metric.ball t0 r) = volume.real (A ∩ Metric.ball (g t0) r) := by
    rw [← isometryEquiv_volume_real_image g (P ∩ Metric.ball t0 r),
      Set.image_inter g.injective, ← hA, g.image_ball]
  have hball_eq : volume.real (Metric.ball t0 r) = volume.real (Metric.ball (g t0) r) := by
    rw [← isometryEquiv_volume_real_image g, g.image_ball]
  have hbp : 0 ≤ volume.real (Metric.ball t0 r) := ENNReal.toReal_nonneg
  rw [← hvol_eq, ← hball_eq]
  nlinarith

lemma tile_tip_unique {g1 g2 : Plane ≃ᵢ Plane} (heq : g1 '' P = g2 '' P) :
    g1 (scaleIso 2 two_pos q1) = g2 (scaleIso 2 two_pos q1) := by
  by_contra hne
  have hx : g1 (scaleIso 2 two_pos q1) ∈ g2 '' P := by
    rw [← heq]; exact mem_image_of_mem _ (by
      simp only [P, mem_setOf_eq, scaleIso_re, scaleIso_im, yTop]
      have ho := notch_re_order
      have h1 : 2 * q1.re / 2 = q1.re := by ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · have := (yBot_bounds (2 * q1.re)).2; linarith [q1_bounds.2.2.1, q1_bounds.2.2.2]
      · rw [h1, yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1])
  obtain ⟨r1, hr1, hlo⟩ := tile_density_other rfl hx hne
  obtain ⟨r2, hr2, hhi⟩ := tile_density_tip_upper (A := g1 '' P) rfl
  let r := min r1 r2 / 2
  have hr_pos : 0 < r := by positivity
  have hlo' := hlo r hr_pos (by dsimp [r]; linarith [min_le_left r1 r2])
  have hhi' := hhi r hr_pos (by dsimp [r]; linarith [min_le_right r1 r2])
  rw [heq] at hhi'
  have hbp := volume_ball_pos (g1 (scaleIso 2 two_pos q1)) hr_pos
  nlinarith

lemma tiling_ball_sum {T : Set (Set Plane)} (hT : IsTiling P T) (x : Plane) :
    ∃ (F : Finset (Set Plane)) (r0 : ℝ), 0 < r0 ∧
      (∀ A, A ∈ F ↔ A ∈ T ∧ x ∈ A) ∧
      ∀ r, 0 < r → r < r0 →
        ∑ A ∈ F, volume.real (A ∩ Metric.ball x r) = volume.real (Metric.ball x r) := by
  classical
  obtain ⟨hcong, hcov, hdisj, hloc⟩ := hT
  have hfin1 : {A ∈ T | (A ∩ Metric.closedBall x 1).Nonempty}.Finite :=
    hloc (Metric.closedBall x 1) (isCompact_closedBall x 1)
  let F1 : Finset (Set Plane) := hfin1.toFinset
  let F : Finset (Set Plane) := F1.filter (fun A => x ∈ A)
  have hF_iff : ∀ A, A ∈ F ↔ A ∈ T ∧ x ∈ A := fun A => by
    simp only [F, F1, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
    constructor
    · rintro ⟨⟨hAT, _⟩, hxA⟩; exact ⟨hAT, hxA⟩
    · rintro ⟨hAT, hxA⟩; exact ⟨⟨hAT, ⟨x, hxA, Metric.mem_closedBall_self zero_le_one⟩⟩, hxA⟩
  -- For every A ∈ F1 \ F, x ∉ A and A is compact, so there is a positive distance from x to A!
  let Fout : Finset (Set Plane) := F1.filter (fun A => x ∉ A)
  have hex_r : ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ 1 ∧ ∀ A ∈ Fout, Disjoint A (Metric.ball x r0) := by
    have hstep : ∀ A ∈ Fout, ∃ rA : ℝ, 0 < rA ∧ Disjoint A (Metric.ball x rA) := by
      intro A hA
      have hAT : A ∈ T := by
        simp only [Fout, F1, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq] at hA
        exact hA.1.1
      have hxA : x ∉ A := (Finset.mem_filter.mp hA).2
      obtain ⟨g, rfl⟩ := hcong A hAT
      have hAc : IsClosed (g '' P) := (P_isCompact.image g.continuous).isClosed
      obtain ⟨rA, hrA, hball⟩ := Metric.isOpen_iff.mp hAc.isOpen_compl x hxA
      exact ⟨rA, hrA, Set.disjoint_left.mpr fun z hzA hzb => hball hzb hzA⟩
    choose rA hrA_pos hrA_disj using hstep
    by_cases hne : Fout.Nonempty
    · let r0 := min 1 (Fout.inf' hne (fun A => if h : A ∈ Fout then rA A h else 1))
      have hr0_pos : 0 < r0 := by
        refine lt_min one_pos ?_
        rw [Finset.lt_inf'_iff]
        intro A hA; simp only [hA, ↓reduceDIte]; exact hrA_pos A hA
      refine ⟨r0, hr0_pos, min_le_left _ _, fun A hA => ?_⟩
      have hle : r0 ≤ rA A hA :=
        (min_le_right _ _).trans ((Finset.inf'_le (fun A => if h : A ∈ Fout then rA A h else 1) hA).trans
          (le_of_eq (dif_pos hA)))
      exact (hrA_disj A hA).mono_right (Metric.ball_subset_ball hle)
    · exact ⟨1, one_pos, le_rfl, fun A hA => absurd ⟨A, hA⟩ hne⟩
  obtain ⟨r0, hr0_pos, hr0_le1, hdisj_out⟩ := hex_r
  refine ⟨F, r0, hr0_pos, hF_iff, fun r hr_pos hr_lt => ?_⟩
  -- For 0 < r < r0, ball x r = ⋃ A ∈ F, (A ∩ ball x r)!
  have hball_cov : Metric.ball x r = ⋃ A ∈ F, (A ∩ Metric.ball x r) := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hz
      have hzu : z ∈ ⋃₀ T := by rw [hcov]; trivial
      obtain ⟨A, hAT, hzA⟩ := hzu
      have hAF1 : A ∈ F1 := by
        simp only [F1, Set.Finite.mem_toFinset, mem_setOf_eq]
        exact ⟨hAT, z, hzA, Metric.ball_subset_closedBall (Metric.ball_subset_ball (hr_lt.le.trans hr0_le1) hz)⟩
      have hxA : x ∈ A := by
        by_contra hnot
        have hAFout : A ∈ Fout := Finset.mem_filter.mpr ⟨hAF1, hnot⟩
        exact Set.disjoint_left.mp (hdisj_out A hAFout) hzA (Metric.ball_subset_ball hr_lt.le hz)
      exact ⟨A, (hF_iff A).mpr ⟨hAT, hxA⟩, hzA, hz⟩
    · rintro ⟨_, _, _, hz⟩; exact hz
  -- Now compare volume (A ∩ ball x r) with volume (interior A ∩ ball x r), which are pairwise disjoint!
  have hfront_zero : ∀ A ∈ F, volume (frontier A) = 0 := fun A hA => by
    obtain ⟨g, rfl⟩ := hcong A ((hF_iff A).mp hA).1
    have hf : frontier (g '' P) = g '' frontier P := (g.toHomeomorph.image_frontier P).symm
    rw [hf, isometryEquiv_volume_image, frontier_P_measure_zero]
  have hint_eq : ∀ A ∈ F, volume (A ∩ Metric.ball x r) = volume (interior A ∩ Metric.ball x r) := fun A hA => by
    obtain ⟨g, rfl⟩ := hcong A ((hF_iff A).mp hA).1
    have hcl : IsClosed (g '' P) := (P_isCompact.image g.continuous).isClosed
    have hdiff : (g '' P ∩ Metric.ball x r) \ (interior (g '' P) ∩ Metric.ball x r) ⊆ frontier (g '' P) := by
      intro z ⟨⟨hzA, _⟩, hnot⟩
      exact ⟨hcl.closure_eq.symm ▸ hzA, fun hint => hnot ⟨hint, ‹_›⟩⟩
    have hle1 : volume (interior (g '' P) ∩ Metric.ball x r) ≤ volume (g '' P ∩ Metric.ball x r) :=
      measure_mono (inter_subset_inter_left _ interior_subset)
    have hle2 : volume (g '' P ∩ Metric.ball x r) ≤
        volume (interior (g '' P) ∩ Metric.ball x r) + volume (frontier (g '' P)) := by
      calc volume (g '' P ∩ Metric.ball x r)
          ≤ volume ((interior (g '' P) ∩ Metric.ball x r) ∪ frontier (g '' P)) :=
            measure_mono fun z hz => by
              by_cases h : z ∈ interior (g '' P) ∩ Metric.ball x r
              · exact Or.inl h
              · exact Or.inr (hdiff ⟨hz, h⟩)
        _ ≤ _ := measure_union_le _ _
    rw [hfront_zero (g '' P) hA, add_zero] at hle2
    exact le_antisymm hle2 hle1
  have hsum_enn : ∑ A ∈ F, volume (A ∩ Metric.ball x r) = volume (Metric.ball x r) := by
    have hdisj_int : Set.Pairwise (F : Set (Set Plane))
        (fun A B => Disjoint (interior A ∩ Metric.ball x r) (interior B ∩ Metric.ball x r)) := by
      intro A hA B hB hne
      exact (hdisj A ((hF_iff A).mp hA).1 B ((hF_iff B).mp hB).1 hne).mono inter_subset_left inter_subset_left
    have hsum1 : ∑ A ∈ F, volume (A ∩ Metric.ball x r) = volume (⋃ A ∈ F, (interior A ∩ Metric.ball x r)) := by
      rw [Finset.sum_congr rfl fun A hA => hint_eq A hA]
      exact (measure_biUnion_finset hdisj_int fun A _ =>
        (isOpen_interior.inter Metric.isOpen_ball).measurableSet).symm
    rw [hsum1]
    apply le_antisymm
    · exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)
    · conv_lhs => rw [hball_cov]
      calc volume (⋃ A ∈ F, (A ∩ Metric.ball x r))
          ≤ volume ((⋃ A ∈ F, (interior A ∩ Metric.ball x r)) ∪ (⋃ A ∈ F, frontier A)) := by
            refine measure_mono fun z hz => ?_
            rw [mem_iUnion₂] at hz
            obtain ⟨A, hAF, hzA, hzb⟩ := hz
            by_cases hint : z ∈ interior A
            · exact Or.inl (mem_iUnion₂.mpr ⟨A, hAF, hint, hzb⟩)
            · refine Or.inr (mem_iUnion₂.mpr ⟨A, hAF, ?_, hint⟩)
              obtain ⟨g, rfl⟩ := hcong A ((hF_iff A).mp hAF).1
              rw [(P_isCompact.image g.continuous).isClosed.closure_eq]
              exact hzA
        _ ≤ volume (⋃ A ∈ F, (interior A ∩ Metric.ball x r)) + volume (⋃ A ∈ F, frontier A) :=
            measure_union_le _ _
        _ = volume (⋃ A ∈ F, (interior A ∩ Metric.ball x r)) := by
            have hfz : volume (⋃ A ∈ F, frontier A) = 0 := by
              exact (measure_biUnion_null_iff F.countable_toSet).2 hfront_zero
            rw [hfz, add_zero]
  rw [Measure.real, ← hsum_enn, ENNReal.toReal_sum]
  · rfl
  · intro A _
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)

lemma q1_mem_P : q1 ∈ P := by
  have ho := notch_re_order
  have h : yBot q1.re = q1.im := by
    rw [yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1]
  exact ⟨by linarith, by linarith, h.le, h.symm.le.trans (yBot_lt_yTop q1.re).le⟩

lemma q2_mem_P : shiftIso 2 q1 ∈ P := by
  have ho := notch_re_order
  have h : yBot q1.re = q1.im := by
    rw [yBot_eq_on_02 (by linarith) (by linarith), yBot02_at_q1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shiftIso_re]; linarith
  · rw [shiftIso_re]; linarith
  · rw [shiftIso_re, shiftIso_im, add_comm, yBot_periodic]; exact h.le
  · rw [shiftIso_re, shiftIso_im]
    have h1 := (yBot_bounds ((2 + q1.re) / 2)).1
    unfold yTop
    linarith [q1_bounds.2.2.2]

lemma refl_image (X : Set Plane) : (IsometryEquiv.refl Plane) '' X = X := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hz; exact ⟨z, hz, rfl⟩

lemma P_aperiodic : ∀ T, IsTiling P T → ¬ HasCocompactSymmetryGroup T := by
  classical
  intro T hT hco
  obtain ⟨hcong, hcov, hdisj, hloc⟩ := hT
  obtain ⟨K, hK_comp, hK_cov⟩ := hco
  -- Every tile A ∈ T has a unique tip tip(A) and two notch tips notches(A).
  -- Actually we can just pick g_A : Plane ≃ᵢ Plane with A = g_A '' P via Classical.choose!
  have hchoose : ∀ A ∈ T, ∃ g : Plane ≃ᵢ Plane, A = g '' P := hcong
  let tip : Set Plane → Plane := fun A =>
    if h : A ∈ T then (Classical.choose (hcong A h)) (scaleIso 2 two_pos q1) else UpperHalfPlane.I
  have htip_eq : ∀ {A : Set Plane} {g : Plane ≃ᵢ Plane}, A ∈ T → A = g '' P →
      tip A = g (scaleIso 2 two_pos q1) := fun {A g} hAT hAg => by
    dsimp [tip]
    rw [dif_pos hAT]
    exact tile_tip_unique ((Classical.choose_spec (hcong A hAT)).symm.trans hAg)
  have htip_equiv : ∀ (g : Plane ≃ᵢ Plane) (A : Set Plane), PreservesTiling T g → A ∈ T →
      tip (g '' A) = g (tip A) := fun g A hpres hAT => by
    obtain ⟨h, rfl⟩ := hcong A hAT
    have hgA : g '' (h '' P) ∈ T := (hpres (h '' P)).mp hAT
    have hcomp : g '' (h '' P) = (h.trans g) '' P := by
      ext z; simp [Set.image_image]
    exact (htip_eq hgA hcomp).trans (congrArg g (htip_eq (g := h) hAT rfl)).symm
  -- Relation R(A, B): A ∈ T, B ∈ T, and tip(A) is one of B's two notch tips!
  let IsNotch (B : Set Plane) (x : Plane) : Prop :=
    ∃ g : Plane ≃ᵢ Plane, B = g '' P ∧ (x = g q1 ∨ x = g (shiftIso 2 q1))
  have hNotch_equiv : ∀ (g : Plane ≃ᵢ Plane) (B : Set Plane) (x : Plane),
      IsNotch B x → IsNotch (g '' B) (g x) := by
    rintro g B x ⟨h, rfl, hx⟩
    refine ⟨h.trans g, by ext z; simp [Set.image_image], ?_⟩
    rcases hx with rfl | rfl
    · left; rfl
    · right; rfl
  -- Key Fact 1: Every point x is a notch tip of AT MOST ONE tile B ∈ T!
  have hNotch_unique : ∀ B1 ∈ T, ∀ B2 ∈ T, ∀ x, IsNotch B1 x → IsNotch B2 x → B1 = B2 := by
    intro B1 hB1 B2 hB2 x ⟨g1, h1, hx1⟩ ⟨g2, h2, hx2⟩
    by_contra hne
    obtain ⟨F, r0, hr0, hF_iff, hsum⟩ := tiling_ball_sum ⟨hcong, hcov, hdisj, hloc⟩ x
    obtain ⟨r1, hr1, hd1⟩ := tile_density_notch h1 hx1
    obtain ⟨r2, hr2, hd2⟩ := tile_density_notch h2 hx2
    have hxB1 : x ∈ B1 := by
      rw [h1]; rcases hx1 with rfl | rfl
      · exact mem_image_of_mem _ q1_mem_P
      · exact mem_image_of_mem _ q2_mem_P
    have hxB2 : x ∈ B2 := by
      rw [h2]; rcases hx2 with rfl | rfl
      · exact mem_image_of_mem _ q1_mem_P
      · exact mem_image_of_mem _ q2_mem_P
    have hB1F : B1 ∈ F := (hF_iff B1).mpr ⟨hB1, hxB1⟩
    have hB2F : B2 ∈ F := (hF_iff B2).mpr ⟨hB2, hxB2⟩
    let r := min r0 (min r1 r2) / 2
    have hr_pos : 0 < r := by positivity
    have hsum_r := hsum r hr_pos (by dsimp [r]; linarith [min_le_left r0 (min r1 r2)])
    have h1r := hd1 r hr_pos (by dsimp [r]; linarith [(min_le_right r0 (min r1 r2)).trans (min_le_left r1 r2)])
    have h2r := hd2 r hr_pos (by dsimp [r]; linarith [(min_le_right r0 (min r1 r2)).trans (min_le_right r1 r2)])
    have hsub_sum : volume.real (B1 ∩ Metric.ball x r) + volume.real (B2 ∩ Metric.ball x r) ≤
        ∑ A ∈ F, volume.real (A ∩ Metric.ball x r) := by
      have hpair : ({B1, B2} : Finset (Set Plane)) ⊆ F := by
        intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> assumption
      calc volume.real (B1 ∩ Metric.ball x r) + volume.real (B2 ∩ Metric.ball x r)
          = ∑ A ∈ ({B1, B2} : Finset (Set Plane)), volume.real (A ∩ Metric.ball x r) := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ A ∈ F, volume.real (A ∩ Metric.ball x r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => ENNReal.toReal_nonneg
    have hbp := volume_ball_pos x hr_pos
    nlinarith
  -- Key Fact 2: For every B ∈ T and every notch tip x of B, there exists C ∈ T with tip C = x!
  have hNotch_child : ∀ B ∈ T, ∀ x, IsNotch B x → ∃ C ∈ T, tip C = x := by
    intro B hBT x ⟨gB, hB_eq, hxB⟩
    obtain ⟨F, r0, hr0, hF_iff, hsum⟩ := tiling_ball_sum ⟨hcong, hcov, hdisj, hloc⟩ x
    obtain ⟨rB, hrB, hdB⟩ := tile_density_notch hB_eq hxB
    by_contra hno
    push_neg at hno
    -- Every C ∈ F \ {B} has tip C ≠ x, hence density ≥ 11/100!
    -- Wait: there MUST be at least one C ∈ F \ {B} because B does not cover ball x r!
    -- Specifically, B^c contains a sector of angle φ/2 > 0 at x — OR even simpler:
    -- since x ∈ frontier B, ball x r is NOT contained in B (because B is closed and x ∉ interior B)!
    -- Wait: even simpler! Every C ∈ F \ {B} has density ≥ 11/100, and B has density ≥ 9/10,
    -- so F \ {B} MUST be empty! If F \ {B} is empty, then F = {B}, so ball x r ⊆ B (Wait: volume(B ∩ ball x r) = volume(ball x r)),
    -- which contradicts `volume (Bᶜ ∩ ball x r) > 0` because x ∈ frontier B and B is closed and Bᶜ is open!
    -- WAIT: Bᶜ is OPEN and intersects ball x r (since x ∉ interior B), so Bᶜ ∩ ball x r is a NONEMPTY OPEN SET,
    -- hence has STRICTLY POSITIVE VOLUME!!
    have hF_other : ∃ C ∈ F, C ≠ B := by
      by_contra hnone
      push_neg at hnone
      have hx_not_int : x ∉ interior B := by
        have hi : interior (gB '' P) = gB '' interior P := (gB.toHomeomorph.image_interior P).symm
        rw [hB_eq, hi]
        rintro ⟨w, hw, hweq⟩
        rw [interior_P] at hw
        rcases hxB with rfl | rfl
        · have h1 := gB.injective hweq
          subst h1
          have := hw.2.2.1
          rw [yBot_eq_on_02 (by linarith [notch_re_order.1, notch_re_order.2.1])
            (by linarith [notch_re_order.2.2.1, notch_re_order.2.2.2]), yBot02_at_q1] at this
          linarith
        · have h1 := gB.injective hweq
          subst h1
          have := hw.2.2.1
          simp only [shiftIso_re, shiftIso_im] at this
          rw [add_comm 2 q1.re, yBot_periodic,
            yBot_eq_on_02 (by linarith [notch_re_order.1, notch_re_order.2.1])
            (by linarith [notch_re_order.2.2.1, notch_re_order.2.2.2]), yBot02_at_q1] at this
          linarith
      have hBc_open : IsOpen Bᶜ := by
        rw [hB_eq]; exact (P_isCompact.image gB.continuous).isClosed.isOpen_compl
      have hne_open : (Bᶜ ∩ Metric.ball x (r0 / 2)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Metric.ball x (r0 / 2) ⊆ B := fun z hz => by
          by_contra hzB
          have : z ∈ Bᶜ ∩ Metric.ball x (r0 / 2) := ⟨hzB, hz⟩
          rw [hemp] at this; exact this
        exact hx_not_int (mem_interior.mpr ⟨Metric.ball x (r0 / 2), hsub, Metric.isOpen_ball,
          Metric.mem_ball_self (by positivity)⟩)
      have hpos_compl : 0 < volume.real (Bᶜ ∩ Metric.ball x (r0 / 2)) := by
        have hne0 := (plane_open_pos (hBc_open.inter Metric.isOpen_ball) hne_open).ne'
        have htop : volume (Bᶜ ∩ Metric.ball x (r0 / 2)) ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
        exact ENNReal.toReal_pos hne0 htop
      have hF_sub : F ⊆ {B} := fun C hC => Finset.mem_singleton.mpr (hnone C hC)
      have hsum_r := hsum (r0 / 2) (by positivity) (by linarith)
      have hle_B : volume.real (Metric.ball x (r0 / 2)) ≤ volume.real (B ∩ Metric.ball x (r0 / 2)) := by
        rw [← hsum_r]
        calc ∑ A ∈ F, volume.real (A ∩ Metric.ball x (r0 / 2))
            ≤ ∑ A ∈ ({B} : Finset (Set Plane)), volume.real (A ∩ Metric.ball x (r0 / 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => ENNReal.toReal_nonneg
          _ = volume.real (B ∩ Metric.ball x (r0 / 2)) := Finset.sum_singleton _ _
      have hpart : volume.real (B ∩ Metric.ball x (r0 / 2)) + volume.real (Bᶜ ∩ Metric.ball x (r0 / 2)) =
          volume.real (Metric.ball x (r0 / 2)) := by
        rw [← measureReal_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)
          (hBc_open.measurableSet.inter Metric.isOpen_ball.measurableSet)
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))]
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
      linarith
    obtain ⟨C, hCF, hCB⟩ := hF_other
    obtain ⟨hCT, hxC⟩ := (hF_iff C).mp hCF
    obtain ⟨gC, hC_eq⟩ := hcong C hCT
    have htipC_ne : x ≠ gC (scaleIso 2 two_pos q1) := by
      intro heq; exact hno C hCT (by rw [htip_eq hCT hC_eq, heq])
    obtain ⟨rC, hrC, hdC⟩ := tile_density_other hC_eq hxC htipC_ne
    have hBF : B ∈ F := (hF_iff B).mpr ⟨hBT, by
      rw [hB_eq]; rcases hxB with rfl | rfl
      · exact mem_image_of_mem _ q1_mem_P
      · exact mem_image_of_mem _ q2_mem_P⟩
    let r := min r0 (min rB rC) / 2
    have hr_pos : 0 < r := by positivity
    have hsum_r := hsum r hr_pos (by dsimp [r]; linarith [min_le_left r0 (min rB rC)])
    have hBr := hdB r hr_pos (by dsimp [r]; linarith [(min_le_right r0 (min rB rC)).trans (min_le_left rB rC)])
    have hCr := hdC r hr_pos (by dsimp [r]; linarith [(min_le_right r0 (min rB rC)).trans (min_le_right rB rC)])
    have hsub_sum : volume.real (B ∩ Metric.ball x r) + volume.real (C ∩ Metric.ball x r) ≤
        ∑ A ∈ F, volume.real (A ∩ Metric.ball x r) := by
      have hpair : ({B, C} : Finset (Set Plane)) ⊆ F := by
        intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> assumption
      calc volume.real (B ∩ Metric.ball x r) + volume.real (C ∩ Metric.ball x r)
          = ∑ A ∈ ({B, C} : Finset (Set Plane)), volume.real (A ∩ Metric.ball x r) := by
            rw [Finset.sum_pair hCB.symm]
        _ ≤ ∑ A ∈ F, volume.real (A ∩ Metric.ball x r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => ENNReal.toReal_nonneg
    have hbp := volume_ball_pos x hr_pos
    nlinarith
  -- Now set up the finite orbit set O = T / Γ!
  let equiv : T → T → Prop := fun A B => ∃ g : Plane ≃ᵢ Plane, PreservesTiling T g ∧ g '' A.1 = B.1
  have hequiv : Equivalence equiv :=
    ⟨fun A => ⟨IsometryEquiv.refl _, fun _ => by rw [refl_image], refl_image _⟩,
     fun ⟨g, hg, hAB⟩ => ⟨g.symm, fun X => by
        have := hg (g.symm '' X)
        have h1 : g '' (g.symm '' X) = X := by ext z; simp
        rw [h1] at this; exact this.symm,
      by rw [← hAB]; ext z; simp⟩,
     fun ⟨g1, h1, hAB⟩ ⟨g2, h2, hBC⟩ => ⟨g1.trans g2, fun X => by
        have hc : (g1.trans g2) '' X = g2 '' (g1 '' X) := by ext z; simp [Set.image_image]
        rw [hc, ← h2, ← h1],
      by rw [← hBC, ← hAB]; ext z; simp [Set.image_image]⟩⟩
  let setoidT : Setoid T := ⟨equiv, hequiv⟩
  let O := Quotient setoidT
  -- O is finite because every tile has a Γ-translate meeting the compact set K!
  have hTK_fin : {A ∈ T | (A ∩ K).Nonempty}.Finite := hloc K hK_comp
  let fK : {A ∈ T | (A ∩ K).Nonempty} → O := fun A => Quotient.mk setoidT ⟨A.1, A.2.1⟩
  have hfK_surj : Function.Surjective fK := by
    intro o
    obtain ⟨⟨A, hAT⟩, rfl⟩ := Quotient.exists_rep o
    obtain ⟨gA, hA_eq⟩ := hcong A hAT
    obtain ⟨z0, hz0⟩ := P_interior_nonempty
    have hxA : gA z0 ∈ A := by rw [hA_eq]; exact mem_image_of_mem _ (interior_subset hz0)
    obtain ⟨g, hpres, hgx⟩ := hK_cov (gA z0)
    have hginv_pres : PreservesTiling T g.symm := fun X => by
      have := hpres (g.symm '' X)
      have h1 : g '' (g.symm '' X) = X := by ext z; simp
      rw [h1] at this; exact this.symm
    have hB_T : g.symm '' A ∈ T := (hginv_pres A).mp hAT
    have hB_K : (g.symm '' A ∩ K).Nonempty := by
      obtain ⟨y, hyK, hy_eq⟩ := hgx
      exact ⟨y, ⟨gA z0, hxA, by rw [← hy_eq, g.symm_apply_apply]⟩, hyK⟩
    refine ⟨⟨g.symm '' A, hB_T, hB_K⟩, Quotient.sound ⟨g, hpres, ?_⟩⟩
    ext z; simp
  haveI : Finite O := by
    haveI : Finite {A ∈ T | (A ∩ K).Nonempty} := hTK_fin.to_subtype
    exact Finite.of_surjective fK hfK_surj
  have hO_ne : Nonempty O := by
    have hu : UpperHalfPlane.I ∈ ⋃₀ T := by rw [hcov]; trivial
    obtain ⟨A, hAT, _⟩ := hu
    exact ⟨Quotient.mk setoidT ⟨A, hAT⟩⟩
  -- Define the edge relation E ⊆ O × O: (x, y) ∈ E iff some rep A of x and B of y satisfy IsNotch B (tip A)!
  let Erel : O → O → Prop := fun x y =>
    ∃ (A B : T), Quotient.mk setoidT A = x ∧ Quotient.mk setoidT B = y ∧ IsNotch B.1 (tip A.1)
  -- Property 1: For every x : O, there is AT MOST ONE y : O with Erel x y!
  have hE_func : ∀ x y1 y2, Erel x y1 → Erel x y2 → y1 = y2 := by
    rintro x y1 y2 ⟨A1, B1, hA1, rfl, hN1⟩ ⟨A2, B2, hA2, rfl, hN2⟩
    have hAeq : equiv A1 A2 := Quotient.exact (hA1.trans hA2.symm)
    obtain ⟨g, hpres, hgA⟩ := hAeq
    have htip_eq' : tip A2.1 = g (tip A1.1) := by
      rw [← hgA]; exact htip_equiv g A1.1 hpres A1.2
    have hN1' : IsNotch (g '' B1.1) (tip A2.1) := by
      rw [htip_eq']; exact hNotch_equiv g B1.1 (tip A1.1) hN1
    have hB_eq : g '' B1.1 = B2.1 :=
      hNotch_unique (g '' B1.1) ((hpres B1.1).mp B1.2) B2.1 B2.2 (tip A2.1) hN1' hN2
    exact Quotient.sound ⟨g, hpres, hB_eq⟩
  -- Property 2: For every y : O, there exist TWO DISTINCT x1 ≠ x2 : O with Erel x1 y ∧ Erel x2 y!
  have hE_two : ∀ y : O, ∃ x1 x2 : O, x1 ≠ x2 ∧ Erel x1 y ∧ Erel x2 y := by
    intro y
    obtain ⟨⟨B, hBT⟩, rfl⟩ := Quotient.exists_rep y
    obtain ⟨gB, hB_eq⟩ := hcong B hBT
    obtain ⟨C1, hC1T, hC1_tip⟩ := hNotch_child B hBT (gB q1) ⟨gB, hB_eq, Or.inl rfl⟩
    obtain ⟨C2, hC2T, hC2_tip⟩ := hNotch_child B hBT (gB (shiftIso 2 q1)) ⟨gB, hB_eq, Or.inr rfl⟩
    refine ⟨Quotient.mk setoidT ⟨C1, hC1T⟩, Quotient.mk setoidT ⟨C2, hC2T⟩, ?_,
      ⟨⟨C1, hC1T⟩, ⟨B, hBT⟩, rfl, rfl, ⟨gB, hB_eq, Or.inl hC1_tip⟩⟩,
      ⟨⟨C2, hC2T⟩, ⟨B, hBT⟩, rfl, rfl, ⟨gB, hB_eq, Or.inr hC2_tip⟩⟩⟩
    intro heq
    obtain ⟨g, hpres, hgC⟩ := Quotient.exact heq
    have hg_tip : g (gB q1) = gB (shiftIso 2 q1) := by
      have hgC' : g '' C1 = C2 := hgC
      rw [← hC1_tip, ← hC2_tip, ← hgC']
      exact (htip_equiv g C1 hpres hC1T).symm
    have hN_gB : IsNotch (g '' B) (gB (shiftIso 2 q1)) := by
      rw [← hg_tip]
      exact hNotch_equiv g B (gB q1) ⟨gB, hB_eq, Or.inl rfl⟩
    have hgB_eq : g '' B = B :=
      hNotch_unique (g '' B) ((hpres B).mp hBT) B hBT (gB (shiftIso 2 q1)) hN_gB
        ⟨gB, hB_eq, Or.inr rfl⟩
    -- Now g fixes tip B, so dist (tip B) (g (gB q1)) = dist (tip B) (gB q1)!
    have htipB_fix : g (gB (scaleIso 2 two_pos q1)) = gB (scaleIso 2 two_pos q1) := by
      rw [← htip_eq hBT hB_eq, ← htip_equiv g B hpres hBT, hgB_eq]
    have hdist_eq : dist (scaleIso 2 two_pos q1) q1 = dist (scaleIso 2 two_pos q1) (shiftIso 2 q1) := by
      calc dist (scaleIso 2 two_pos q1) q1
          = dist (gB (scaleIso 2 two_pos q1)) (gB q1) := (gB.dist_eq _ _).symm
        _ = dist (g (gB (scaleIso 2 two_pos q1))) (g (gB q1)) := (g.dist_eq _ _).symm
        _ = dist (gB (scaleIso 2 two_pos q1)) (gB (shiftIso 2 q1)) := by rw [htipB_fix, hg_tip]
        _ = dist (scaleIso 2 two_pos q1) (shiftIso 2 q1) := gB.dist_eq _ _
    exact P_tip_dist_ne hdist_eq
  -- Pigeonhole on finite nonempty O: 2 * |O| ≤ |E| ≤ |O|, contradiction!
  classical
  letI : Fintype O := Fintype.ofFinite O
  let Eset : Finset (O × O) := Finset.univ.filter (fun p => Erel p.1 p.2)
  have hle : Eset.card ≤ Fintype.card O := by
    have hinj : Set.InjOn Prod.fst (Eset : Set (O × O)) := by
      intro p1 hp1 p2 hp2 hfst
      simp only [Finset.mem_coe, Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Prod.ext hfst (hE_func p1.1 p1.2 p2.2 hp1 (hfst ▸ hp2))
    calc Eset.card = (Eset.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card O := rfl
  have hge : 2 * Fintype.card O ≤ Eset.card := by
    have hfib : ∀ y : O, 2 ≤ (Eset.filter (fun p => p.2 = y)).card := by
      intro y
      obtain ⟨x1, x2, hne, h1, h2⟩ := hE_two y
      have hsub : ({(x1, y), (x2, y)} : Finset (O × O)) ⊆ Eset.filter (fun p => p.2 = y) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;>
          simp [Eset, h1, h2]
      have hne_pair : (x1, y) ≠ (x2, y) := fun h => hne (congr_arg Prod.fst h)
      calc 2 = ({(x1, y), (x2, y)} : Finset (O × O)).card := (Finset.card_pair hne_pair).symm
        _ ≤ (Eset.filter (fun p => p.2 = y)).card := Finset.card_le_card hsub
    have hsum_eq : ∑ y : O, (Eset.filter (fun p => p.2 = y)).card = Eset.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro y1 _ y2 _ hne
        refine Finset.disjoint_left.mpr ?_
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    calc 2 * Fintype.card O
        = ∑ _y : O, 2 := by simp [mul_comm]
      _ ≤ ∑ y : O, (Eset.filter (fun p => p.2 = y)).card := Finset.sum_le_sum fun y _ => hfib y
      _ = Eset.card := hsum_eq
  have hpos : 0 < Fintype.card O := Fintype.card_pos
  omega

lemma P_isAperiodicMonotile : IsAperiodicMonotile P :=
  ⟨P_tiles, P_aperiodic⟩

end OMA.P_mo_335492

theorem OMA.solution : type_of% @OMA.S_mo_335492.main :=
  ⟨⟨14, OMA.P_mo_335492.v, OMA.P_mo_335492.P, OMA.P_mo_335492.P_isPolygon,
    OMA.P_mo_335492.P_isAperiodicMonotile, OMA.P_mo_335492.P_volume_rational⟩,
   ⟨14, OMA.P_mo_335492.v, OMA.P_mo_335492.P, OMA.P_mo_335492.P_isPolygon,
    OMA.P_mo_335492.P_isAperiodicMonotile, OMA.P_mo_335492.all_angles_rational⟩⟩
