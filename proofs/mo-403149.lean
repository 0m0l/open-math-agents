import OMAStatements.S_mo_403149
import Mathlib

open OMA.S_mo_403149

private noncomputable def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] private lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma det2_sub_right (a b c : Plane) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring

private noncomputable def stretch (δ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := mkPlane (p 0) ((1 + δ) * p 1)
  map_add' p q := plane_ext (by simp) (by simp; ring)
  map_smul' r p := plane_ext (by simp) (by simp; ring)

private noncomputable def stretchEquiv {δ : ℝ} (hδ : 0 < δ) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap (stretch δ)
    { toFun := fun p => mkPlane (p 0) ((1 + δ)⁻¹ * p 1)
      map_add' := fun p q => plane_ext (by simp) (by simp; ring)
      map_smul' := fun r p => plane_ext (by simp) (by simp; ring) }
    (LinearMap.ext fun p => plane_ext (by simp [stretch])
      (by simp [stretch]; field_simp [show (1 + δ) ≠ 0 by linarith]))
    (LinearMap.ext fun p => plane_ext (by simp [stretch])
      (by simp [stretch]; field_simp [show (1 + δ) ≠ 0 by linarith]))

private lemma stretchEquiv_apply {δ : ℝ} (hδ : 0 < δ) (p : Plane) :
    stretchEquiv hδ p = mkPlane (p 0) ((1 + δ) * p 1) := rfl

private lemma stretchEquiv_det {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.det (stretchEquiv hδ : Plane →ₗ[ℝ] Plane) = 1 + δ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have h00 : LinearMap.toMatrix b b (stretchEquiv hδ : Plane →ₗ[ℝ] Plane) 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, b, stretchEquiv_apply]
  have h01 : LinearMap.toMatrix b b (stretchEquiv hδ : Plane →ₗ[ℝ] Plane) 0 1 = 0 := by
    simp [LinearMap.toMatrix_apply, b, stretchEquiv_apply]
  have h10 : LinearMap.toMatrix b b (stretchEquiv hδ : Plane →ₗ[ℝ] Plane) 1 0 = 0 := by
    simp [LinearMap.toMatrix_apply, b, stretchEquiv_apply]
  have h11 : LinearMap.toMatrix b b (stretchEquiv hδ : Plane →ₗ[ℝ] Plane) 1 1 = 1 + δ := by
    simp [LinearMap.toMatrix_apply, b, stretchEquiv_apply]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  ring

private lemma dist_stretch_self {δ : ℝ} (hδ : 0 < δ) (p : Plane) :
    dist (stretchEquiv hδ p) p = δ * |p 1| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, stretchEquiv_apply, mkPlane_zero, mkPlane_one,
    Real.dist_eq, sub_self, abs_zero, zero_pow two_ne_zero, zero_add]
  have hsub : (1 + δ) * p 1 - p 1 = δ * p 1 := by ring
  rw [hsub, Real.sqrt_sq_eq_abs, abs_abs, abs_mul, abs_of_pos hδ]

private lemma hausdorffDist_stretch_lt {T : Set Plane} {δ ε R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (hbound : ∀ p ∈ T, |p 1| ≤ R) (hsmall : δ * R < ε) :
    Metric.hausdorffDist (stretchEquiv hδ '' T) T < ε := by
  have hle : Metric.hausdorffDist (stretchEquiv hδ '' T) T ≤ δ * R := by
    apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hδ.le hR)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, by
        rw [dist_stretch_self hδ p]
        exact mul_le_mul_of_nonneg_left (hbound p hp) hδ.le⟩
    · intro p hp
      exact ⟨stretchEquiv hδ p, ⟨p, hp, rfl⟩, by
        rw [dist_comm, dist_stretch_self hδ p]
        exact mul_le_mul_of_nonneg_left (hbound p hp) hδ.le⟩
  exact lt_of_le_of_lt hle hsmall

private lemma affineEquiv_image_extremePoints (f : Plane ≃ᵃ[ℝ] Plane) (s : Set Plane) :
    f '' Set.extremePoints ℝ s = Set.extremePoints ℝ (f '' s) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, heq⟩
    have hpre : a • u + b • v = x := by
      apply f.injective
      have haff : ∀ p q : Plane, f (a • p + b • q) = a • f p + b • f q := fun p q => by
        have h := AffineMap.apply_lineMap (f.toAffineMap) p q b
        have h1 : AffineMap.lineMap p q b = a • p + b • q := by
          simp [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
        have h2 : AffineMap.lineMap (f p) (f q) b = a • f p + b • f q := by
          simp [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
        simpa [h1, h2] using h
      rw [haff, heq]
    exact congrArg f (hmin hu hv ⟨a, b, ha, hb, hab, hpre⟩)
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    refine ⟨x, ⟨hx, fun u hu v hv ⟨a, b, ha, hb, hab, heq⟩ => ?_⟩, rfl⟩
    have haff : a • f u + b • f v = f x := by
      have h := AffineMap.apply_lineMap (f.toAffineMap) u v b
      have h1 : AffineMap.lineMap u v b = a • u + b • v := by
        simp [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
      have h2 : AffineMap.lineMap (f u) (f v) b = a • f u + b • f v := by
        simp [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
      exact h2.symm.trans ((show AffineMap.lineMap (f u) (f v) b = f (AffineMap.lineMap u v b) from h.symm).trans (by rw [h1, heq]))
    exact f.injective (hmin ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, haff⟩)

private lemma isometryEquiv_volume_image (g : Plane ≃ᵢ Plane) (T : Set Plane) :
    MeasureTheory.volume (g '' T) = MeasureTheory.volume T := by
  let L : Plane ≃ₗᵢ[ℝ] Plane := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hg : ∀ x, g x = L x + g 0 := fun x => by
    have h := g.toRealAffineIsometryEquiv.map_vadd (0 : Plane) x
    change g (x + 0) = L x + g 0 at h
    simpa using h
  have him : g '' T = (fun y => y + g 0) '' (L.toLinearMap '' T) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (hg x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hg x⟩
  rw [him]
  have htrans : (fun y => y + g 0) '' (L.toLinearMap '' T) = (fun z => z - g 0) ⁻¹' (L.toLinearMap '' T) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, add_sub_cancel_right],
           fun hz => ⟨z - g 0, hz, sub_add_cancel z (g 0)⟩⟩
  rw [htrans]
  have hm : MeasureTheory.volume ((fun z => z - g 0) ⁻¹' (L.toLinearMap '' T)) =
      MeasureTheory.volume (L.toLinearMap '' T) := by
    simp only [sub_eq_add_neg]
    exact MeasureTheory.measure_preimage_add_right
      (MeasureTheory.volume : MeasureTheory.Measure Plane) (-g 0) (L.toLinearMap '' T)
  rw [hm, MeasureTheory.Measure.addHaar_image_linearMap]
  have hdet : |LinearMap.det L.toLinearMap| = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    let e0 : Plane := mkPlane 1 0
    let e1 : Plane := mkPlane 0 1
    have hb0 : b 0 = e0 := by apply plane_ext <;> simp [b, e0]
    have hb1 : b 1 = e1 := by apply plane_ext <;> simp [b, e1]
    have h00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = (L e0) 0 := by
      simp [LinearMap.toMatrix_apply, hb0, b]
    have h10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = (L e0) 1 := by
      simp [LinearMap.toMatrix_apply, hb0, b]
    have h01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = (L e1) 0 := by
      simp [LinearMap.toMatrix_apply, hb1, b]
    have h11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = (L e1) 1 := by
      simp [LinearMap.toMatrix_apply, hb1, b]
    have hn0 : ((L e0) 0) ^ 2 + ((L e0) 1) ^ 2 = 1 := by
      have h : ‖L e0‖ ^ 2 = 1 := by
        rw [L.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Fin.sum_univ_two, e0]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hn1 : ((L e1) 0) ^ 2 + ((L e1) 1) ^ 2 = 1 := by
      have h : ‖L e1‖ ^ 2 = 1 := by
        rw [L.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Fin.sum_univ_two, e1]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hnd : ((L e0) 0 - (L e1) 0) ^ 2 + ((L e0) 1 - (L e1) 1) ^ 2 = 2 := by
      have h : ‖L e0 - L e1‖ ^ 2 = 2 := by
        rw [← map_sub, L.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Fin.sum_univ_two, e0, e1]; norm_num
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    have hsq : ((L e0) 0 * (L e1) 1 - (L e1) 0 * (L e0) 1) ^ 2 = 1 := by nlinarith
    rw [h00, h01, h10, h11]
    nlinarith [abs_nonneg ((L e0) 0 * (L e1) 1 - (L e1) 0 * (L e0) 1),
      sq_abs ((L e0) 0 * (L e1) 1 - (L e1) 0 * (L e0) 1)]
  simp [hdet]

private lemma exists_good_stretch {V : Finset Plane} {T : Set Plane} {ε : ℝ}
    (hε : 0 < ε) (hTbdd : Bornology.IsBounded T)
    (hTint : (interior T).Nonempty)
    (hVext : Set.extremePoints ℝ T = (V : Set Plane))
    (hVncol : ∃ x ∈ V, ∃ y ∈ V, x 1 ≠ y 1) :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      Metric.hausdorffDist (stretchEquiv hδ '' T) T < ε ∧
      ¬ IsSimilar T (stretchEquiv hδ '' T) := by
  let A : ℝ := ∑ x ∈ V, ∑ y ∈ V, (x 0 - y 0) ^ 2
  let B : ℝ := ∑ x ∈ V, ∑ y ∈ V, (x 1 - y 1) ^ 2
  have hBpos : 0 < B := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hVncol
    have hnn : ∀ a ∈ V, ∀ b ∈ V, 0 ≤ (a 1 - b 1) ^ 2 := fun _ _ _ _ => sq_nonneg _
    have h1 : (x 1 - y 1) ^ 2 ≤ ∑ b ∈ V, (x 1 - b 1) ^ 2 :=
      Finset.single_le_sum (fun b hb => hnn x hx b hb) hy
    have h2 : ∑ b ∈ V, (x 1 - b 1) ^ 2 ≤ B :=
      Finset.single_le_sum (fun a ha => Finset.sum_nonneg (fun b hb => hnn a ha b hb)) hx
    have hpos : 0 < (x 1 - y 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    linarith
  obtain ⟨R, hR⟩ := hTbdd.subset_closedBall 0
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hbound : ∀ p ∈ T, |p 1| ≤ R' := fun p hp => by
    have hd : dist p 0 ≤ R := hR hp
    have hcoord : |p 1| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p 1
    calc |p 1| ≤ ‖p‖ := hcoord
      _ = dist p 0 := (dist_zero_right p).symm
      _ ≤ R := hd
      _ ≤ R' := le_max_left R 0
  let δ₀ : ℝ := ε / (2 * (R' + 1))
  have hδ₀ : 0 < δ₀ := div_pos hε (by linarith)
  have hpick : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ (1 + δ) * B ≠ A := by
    by_cases h : A = (1 + δ₀) * B
    · refine ⟨δ₀ / 2, by linarith, by linarith, ?_⟩
      intro heq
      nlinarith
    · exact ⟨δ₀, hδ₀, le_rfl, Ne.symm h⟩
  obtain ⟨δ, hδ, hδle, hAB⟩ := hpick
  refine ⟨δ, hδ, ?_, ?_⟩
  · apply hausdorffDist_stretch_lt hδ hR' hbound
    calc δ * R' ≤ δ₀ * R' := mul_le_mul_of_nonneg_right hδle hR'
      _ < δ₀ * (R' + 1) := mul_lt_mul_of_pos_left (by linarith) hδ₀
      _ = ε / 2 := by dsimp [δ₀]; field_simp [show R' + 1 ≠ 0 by linarith]
      _ < ε := by linarith
  · rintro ⟨c, g, hc, hsim⟩
    have hvol_pos : 0 < MeasureTheory.volume T :=
      lt_of_lt_of_le (isOpen_interior.measure_pos _ hTint)
        (MeasureTheory.measure_mono interior_subset)
    have hvol_fin : MeasureTheory.volume T ≠ ⊤ := hTbdd.measure_lt_top.ne
    have hvol1 : MeasureTheory.volume (stretchEquiv hδ '' T) =
        ENNReal.ofReal (1 + δ) * MeasureTheory.volume T := by
      change MeasureTheory.volume ((stretchEquiv hδ).toLinearMap '' T) = _
      rw [MeasureTheory.Measure.addHaar_image_linearMap]
      simp [stretchEquiv_det hδ, abs_of_pos (show 0 < 1 + δ by linarith)]
    have hvol2 : MeasureTheory.volume ((fun x => c • g x) '' T) =
        ENNReal.ofReal (c ^ 2) * MeasureTheory.volume T := by
      have him : (fun x => c • g x) '' T = (fun y => c • y) '' (g '' T) := by
        ext y; simp [Set.mem_image]
      rw [him]
      let S : Plane →ₗ[ℝ] Plane := c • LinearMap.id
      have hS : (fun y => c • y) '' (g '' T) = S '' (g '' T) := rfl
      rw [hS, MeasureTheory.Measure.addHaar_image_linearMap, isometryEquiv_volume_image]
      have hdetS : LinearMap.det S = c ^ 2 := by
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
        simp
      rw [hdetS, abs_of_pos (sq_pos_of_pos hc)]
    have hcsq : c ^ 2 = 1 + δ := by
      have hmul : ENNReal.ofReal (1 + δ) * MeasureTheory.volume T =
          ENNReal.ofReal (c ^ 2) * MeasureTheory.volume T := by
        rw [← hvol1, hsim, hvol2]
      have hof : ENNReal.ofReal (1 + δ) = ENNReal.ofReal (c ^ 2) :=
        (ENNReal.mul_left_inj hvol_pos.ne' hvol_fin).mp hmul
      exact ((ENNReal.ofReal_eq_ofReal_iff (by linarith) (sq_nonneg c)).mp hof).symm
    let ψ₁ : Plane ≃ᵃ[ℝ] Plane := (stretchEquiv hδ).toAffineEquiv
    let ψ₂ : Plane ≃ᵃ[ℝ] Plane :=
      g.toRealAffineIsometryEquiv.toAffineEquiv.trans
        (AffineEquiv.homothetyUnitsMulHom (0 : Plane) (Units.mk0 c hc.ne'))
    have hψ₂_apply : ∀ x, ψ₂ x = c • g x := fun x => by
      change AffineEquiv.homothetyUnitsMulHom (0 : Plane) (Units.mk0 c hc.ne') (g x) = c • g x
      rw [AffineEquiv.coe_homothetyUnitsMulHom_apply]
      simp [AffineMap.homothety_apply]
    have hExt1 : Set.extremePoints ℝ (stretchEquiv hδ '' T) = ψ₁ '' (V : Set Plane) := by
      rw [← hVext]
      exact (affineEquiv_image_extremePoints ψ₁ T).symm
    have hExt2 : Set.extremePoints ℝ ((fun x => c • g x) '' T) = ψ₂ '' (V : Set Plane) := by
      rw [← hVext]
      have hfeq : (fun x => c • g x) '' T = ψ₂ '' T := by ext y; simp [hψ₂_apply]
      rw [hfeq]
      exact (affineEquiv_image_extremePoints ψ₂ T).symm
    have hExtEq : ψ₁ '' (V : Set Plane) = ψ₂ '' (V : Set Plane) := by
      rw [← hExt1, hsim, hExt2]
    have himEq : V.image ψ₁ = V.image ψ₂ := by
      ext z
      simpa using Set.ext_iff.mp hExtEq z
    have hsum1 : ∑ x ∈ V, ∑ y ∈ V, ‖ψ₁ x - ψ₁ y‖ ^ 2 =
        ∑ p ∈ V.image ψ₁, ∑ q ∈ V.image ψ₁, ‖p - q‖ ^ 2 := by
      symm
      rw [Finset.sum_image (fun _ _ _ _ h => ψ₁.injective h)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_image (fun _ _ _ _ h => ψ₁.injective h)
    have hsum2 : ∑ x ∈ V, ∑ y ∈ V, ‖ψ₂ x - ψ₂ y‖ ^ 2 =
        ∑ p ∈ V.image ψ₂, ∑ q ∈ V.image ψ₂, ‖p - q‖ ^ 2 := by
      symm
      rw [Finset.sum_image (fun _ _ _ _ h => ψ₂.injective h)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_image (fun _ _ _ _ h => ψ₂.injective h)
    have hsumEq : ∑ x ∈ V, ∑ y ∈ V, ‖ψ₁ x - ψ₁ y‖ ^ 2 =
        ∑ x ∈ V, ∑ y ∈ V, ‖ψ₂ x - ψ₂ y‖ ^ 2 := by
      rw [hsum1, hsum2, himEq]
    have hlhs : ∑ x ∈ V, ∑ y ∈ V, ‖ψ₁ x - ψ₁ y‖ ^ 2 = A + (1 + δ) ^ 2 * B := by
      have hterm : ∀ x y : Plane,
          ‖ψ₁ x - ψ₁ y‖ ^ 2 = (x 0 - y 0) ^ 2 + (1 + δ) ^ 2 * (x 1 - y 1) ^ 2 := by
        intro x y
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, ψ₁, LinearEquiv.coe_toAffineEquiv, stretchEquiv_apply, mkPlane_zero, mkPlane_one, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hrhs : ∑ x ∈ V, ∑ y ∈ V, ‖ψ₂ x - ψ₂ y‖ ^ 2 = (1 + δ) * (A + B) := by
      have hterm : ∀ x y : Plane,
          ‖ψ₂ x - ψ₂ y‖ ^ 2 = (1 + δ) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        intro x y
        rw [hψ₂_apply x, hψ₂_apply y, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le,
          mul_pow, hcsq, ← dist_eq_norm, g.dist_eq, dist_eq_norm]
        congr 1
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      rfl
    have heqAB : A + (1 + δ) ^ 2 * B = (1 + δ) * (A + B) := hlhs.symm.trans (hsumEq.trans hrhs)
    have hfac : δ * ((1 + δ) * B - A) = 0 := by linear_combination heqAB
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hδ.ne' h0
    · exact hAB (sub_eq_zero.mp h0)

private lemma stretch_preserves_halfTurn_tiling {T : Set Plane} {v : ℤ × ℤ × Bool → Plane}
    {δ : ℝ} (hδ : 0 < δ)
    (hcov : (⋃ i, (fun x => (if i.2.2 then -x else x) + v i) '' T) = Set.univ)
    (hdisj : Pairwise fun i j =>
      Disjoint (interior ((fun x => (if i.2.2 then -x else x) + v i) '' T))
               (interior ((fun x => (if j.2.2 then -x else x) + v j) '' T)))
    (hloc : LocallyFinite fun i => (fun x => (if i.2.2 then -x else x) + v i) '' T) :
    let φ : Plane ≃ₜ Plane := (stretchEquiv hδ).toAffineEquiv.toHomeomorphOfFiniteDimensional
    let tiles i := (fun x => (if i.2.2 then -x else x) + v i) '' T
    let tiles' i := (fun x => (if i.2.2 then -x else x) + stretchEquiv hδ (v i)) '' (stretchEquiv hδ '' T)
    IsMonohedralTiling T tiles ∧
    IsMonohedralTiling (stretchEquiv hδ '' T) tiles' ∧
    (∀ i, φ '' tiles i = tiles' i) := by
  let φ : Plane ≃ₜ Plane := (stretchEquiv hδ).toAffineEquiv.toHomeomorphOfFiniteDimensional
  have hφ : ∀ x, φ x = stretchEquiv hδ x := fun _ => rfl
  have heq : ∀ i, φ '' ((fun x => (if i.2.2 then -x else x) + v i) '' T) =
      (fun x => (if i.2.2 then -x else x) + stretchEquiv hδ (v i)) '' (stretchEquiv hδ '' T) := by
    intro i
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨stretchEquiv hδ x, ⟨x, hx, rfl⟩, ?_⟩
      rw [hφ]
      cases i.2.2 <;> simp
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨(if i.2.2 then -x else x) + v i, ⟨x, hx, rfl⟩, ?_⟩
      rw [hφ]
      cases i.2.2 <;> simp
  have hiso : ∀ (S : Set Plane) (w : ℤ × ℤ × Bool → Plane) i,
      ∃ g : Plane ≃ᵢ Plane, (fun x => (if i.2.2 then -x else x) + w i) '' S = g '' S := by
    intro S w i
    cases hi : i.2.2 with
    | false =>
      refine ⟨IsometryEquiv.addRight (w i), ?_⟩
      simp [hi]
    | true =>
      refine ⟨(IsometryEquiv.neg Plane).trans (IsometryEquiv.addRight (w i)), ?_⟩
      ext y; simp [hi]
  refine ⟨⟨hiso T v, hcov, hdisj, hloc⟩, ⟨hiso _ _, ?_, ?_, ?_⟩, heq⟩
  · calc (⋃ i, (fun x => (if i.2.2 then -x else x) + stretchEquiv hδ (v i)) '' (stretchEquiv hδ '' T))
        = ⋃ i, φ '' ((fun x => (if i.2.2 then -x else x) + v i) '' T) := by simp_rw [← heq]
      _ = φ '' (⋃ i, (fun x => (if i.2.2 then -x else x) + v i) '' T) := (Set.image_iUnion).symm
      _ = φ '' Set.univ := by rw [hcov]
      _ = Set.univ := by rw [Set.image_univ, φ.surjective.range_eq]
  · intro i j hij
    change Disjoint (interior ((fun x => (if i.2.2 then -x else x) + stretchEquiv hδ (v i)) '' (stretchEquiv hδ '' T)))
                    (interior ((fun x => (if j.2.2 then -x else x) + stretchEquiv hδ (v j)) '' (stretchEquiv hδ '' T)))
    rw [← heq i, ← heq j, ← φ.image_interior, ← φ.image_interior]
    exact Set.disjoint_image_of_injective φ.injective (hdisj hij)
  · intro y
    obtain ⟨U, hU, hfin⟩ := hloc (φ.symm y)
    refine ⟨φ '' U, ?_, ?_⟩
    · have ho : IsOpen (φ '' interior U) := φ.isOpenMap _ isOpen_interior
      exact Filter.mem_of_superset
        (ho.mem_nhds ⟨φ.symm y, mem_interior_iff_mem_nhds.mpr hU, φ.apply_symm_apply y⟩)
        (Set.image_mono interior_subset)
    · refine hfin.subset ?_
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi ⊢
      obtain ⟨z, hz1, hz2⟩ := hi
      rw [← heq i] at hz1
      obtain ⟨w, hw, rfl⟩ := hz1
      obtain ⟨u, hu, he⟩ := hz2
      exact ⟨w, hw, by rwa [← φ.injective he]⟩

private lemma notRigid_of_halfTurn_tiling {T : Set Plane} {V : Finset Plane}
    (hTbdd : Bornology.IsBounded T)
    (hTint : (interior T).Nonempty)
    (hVext : Set.extremePoints ℝ T = (V : Set Plane))
    (hVncol : ∃ x ∈ V, ∃ y ∈ V, x 1 ≠ y 1)
    {v : ℤ × ℤ × Bool → Plane}
    (hcov : (⋃ i, (fun x => (if i.2.2 then -x else x) + v i) '' T) = Set.univ)
    (hdisj : Pairwise fun i j =>
      Disjoint (interior ((fun x => (if i.2.2 then -x else x) + v i) '' T))
               (interior ((fun x => (if j.2.2 then -x else x) + v j) '' T)))
    (hloc : LocallyFinite fun i => (fun x => (if i.2.2 then -x else x) + v i) '' T) :
    NotRigidTiler T := by
  refine ⟨fun i => (fun x => (if i.2.2 then -x else x) + v i) '' T,
    (stretch_preserves_halfTurn_tiling (T := T) (v := v) one_pos hcov hdisj hloc).1, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hhd, hnsim⟩ := exists_good_stretch hε hTbdd hTint hVext hVncol
  have htr := stretch_preserves_halfTurn_tiling (T := T) (v := v) hδ hcov hdisj hloc
  refine ⟨stretchEquiv hδ '' T, _, (stretchEquiv hδ).toAffineEquiv.toHomeomorphOfFiniteDimensional,
    ⟨(stretchEquiv hδ).toAffineEquiv, rfl⟩, hnsim, hhd, htr.2.1, htr.2.2⟩

private lemma affineEquiv_apply_eq (B : Plane ≃ᵃ[ℝ] Plane) (x : Plane) :
    B x = B.linear x + B 0 := by
  have h := B.map_vadd (0 : Plane) x
  simpa [vadd_eq_add, add_comm] using h

private lemma pullback_halfTurn_tiling {U T : Set Plane} (B : Plane ≃ᵃ[ℝ] Plane)
    {v : ℤ × ℤ × Bool → Plane}
    (hUT : B '' U = T)
    (hcov : (⋃ i, (fun x => (if i.2.2 then -x else x) + v i) '' U) = Set.univ)
    (hdisj : Pairwise fun i j =>
      Disjoint (interior ((fun x => (if i.2.2 then -x else x) + v i) '' U))
               (interior ((fun x => (if j.2.2 then -x else x) + v j) '' U)))
    (hloc : LocallyFinite fun i => (fun x => (if i.2.2 then -x else x) + v i) '' U) :
    let vT : ℤ × ℤ × Bool → Plane := fun i =>
      if i.2.2 then B (v i) + B 0 else B (v i) - B 0
    (⋃ i, (fun x => (if i.2.2 then -x else x) + vT i) '' T) = Set.univ ∧
    (Pairwise fun i j =>
      Disjoint (interior ((fun x => (if i.2.2 then -x else x) + vT i) '' T))
               (interior ((fun x => (if j.2.2 then -x else x) + vT j) '' T))) ∧
    LocallyFinite fun i => (fun x => (if i.2.2 then -x else x) + vT i) '' T := by
  let vT : ℤ × ℤ × Bool → Plane := fun i =>
    if i.2.2 then B (v i) + B 0 else B (v i) - B 0
  let φ : Plane ≃ₜ Plane := B.toHomeomorphOfFiniteDimensional
  have heq : ∀ i, φ '' ((fun x => (if i.2.2 then -x else x) + v i) '' U) =
      (fun x => (if i.2.2 then -x else x) + vT i) '' T := by
    intro i
    rw [← hUT]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨B z, ⟨z, hz, rfl⟩, ?_⟩
      change (if i.2.2 then -B z else B z) + vT i = B ((if i.2.2 then -z else z) + v i)
      cases hi : i.2.2
      · simp only [vT, hi, Bool.false_eq_true, ↓reduceIte]
        rw [affineEquiv_apply_eq B z, affineEquiv_apply_eq B (v i), affineEquiv_apply_eq B (z + v i), map_add]; abel
      · simp only [vT, hi, ↓reduceIte]
        rw [affineEquiv_apply_eq B z, affineEquiv_apply_eq B (v i), affineEquiv_apply_eq B (-z + v i), map_add, map_neg]; abel
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(if i.2.2 then -z else z) + v i, ⟨z, hz, rfl⟩, ?_⟩
      change B ((if i.2.2 then -z else z) + v i) = (if i.2.2 then -B z else B z) + vT i
      cases hi : i.2.2
      · simp only [vT, hi, Bool.false_eq_true, ↓reduceIte]
        rw [affineEquiv_apply_eq B z, affineEquiv_apply_eq B (v i), affineEquiv_apply_eq B (z + v i), map_add]; abel
      · simp only [vT, hi, ↓reduceIte]
        rw [affineEquiv_apply_eq B z, affineEquiv_apply_eq B (v i), affineEquiv_apply_eq B (-z + v i), map_add, map_neg]; abel
  refine ⟨?_, ?_, ?_⟩
  · calc (⋃ i, (fun x => (if i.2.2 then -x else x) + vT i) '' T)
        = ⋃ i, φ '' ((fun x => (if i.2.2 then -x else x) + v i) '' U) := by simp_rw [← heq]
      _ = φ '' (⋃ i, (fun x => (if i.2.2 then -x else x) + v i) '' U) := (Set.image_iUnion).symm
      _ = φ '' Set.univ := by rw [hcov]
      _ = Set.univ := by rw [Set.image_univ, φ.surjective.range_eq]
  · intro i j hij
    rw [← heq i, ← heq j, ← φ.image_interior, ← φ.image_interior]
    exact Set.disjoint_image_of_injective φ.injective (hdisj hij)
  · intro y
    obtain ⟨W, hW, hfin⟩ := hloc (φ.symm y)
    refine ⟨φ '' W, ?_, ?_⟩
    · have ho : IsOpen (φ '' interior W) := φ.isOpenMap _ isOpen_interior
      exact Filter.mem_of_superset
        (ho.mem_nhds ⟨φ.symm y, mem_interior_iff_mem_nhds.mpr hW, φ.apply_symm_apply y⟩)
        (Set.image_mono interior_subset)
    · refine hfin.subset ?_
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi ⊢
      obtain ⟨z, hz1, hz2⟩ := hi
      rw [← heq i] at hz1
      obtain ⟨w, hw, rfl⟩ := hz1
      obtain ⟨u, hu, he⟩ := hz2
      exact ⟨w, hw, by rwa [← φ.injective he]⟩

private lemma exists_vert_diff_of_affineEquiv {V : Finset Plane} (B : Plane ≃ᵃ[ℝ] Plane)
    (hnoncol : ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, det2 (y - x) (z - x) ≠ 0) :
    ∃ x ∈ V.image B, ∃ y ∈ V.image B, x 1 ≠ y 1 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, z, hz, hdet⟩ := hnoncol
  have hyx : (B y - B x) 1 = 0 := by
    rw [PiLp.sub_apply, h (B y) (Finset.mem_image_of_mem B hy) (B x) (Finset.mem_image_of_mem B hx), sub_self]
  have hzx : (B z - B x) 1 = 0 := by
    rw [PiLp.sub_apply, h (B z) (Finset.mem_image_of_mem B hz) (B x) (Finset.mem_image_of_mem B hx), sub_self]
  have hsub_eq : ∀ u w : Plane, B u - B w = B.linear (u - w) := fun u w => by
    rw [affineEquiv_apply_eq B u, affineEquiv_apply_eq B w, map_sub]; abel
  have hlin1 : (B.linear (y - x)) 1 = 0 := by rwa [← hsub_eq]
  have hlin2 : (B.linear (z - x)) 1 = 0 := by rwa [← hsub_eq]
  let a := (B.linear (z - x)) 0
  let b := (B.linear (y - x)) 0
  have hdep : B.linear (a • (y - x) - b • (z - x)) = 0 := by
    rw [map_sub, map_smul, map_smul]
    apply plane_ext
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, a, b]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hlin1, hlin2, mul_zero, sub_self]
  have hdep' : a • (y - x) - b • (z - x) = 0 := B.linear.injective (by simpa using hdep)
  have hab : a = 0 ∧ b = 0 := by
    have h0 := congrArg (fun p : Plane => p 0) hdep'
    have h1 := congrArg (fun p : Plane => p 1) hdep'
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    by_cases ha : a = 0
    · refine ⟨ha, ?_⟩
      by_contra hb
      have hz0 : (z - x) 0 = 0 := (mul_eq_zero.mp (by rw [ha, zero_mul, zero_sub, neg_eq_zero] at h0; exact h0)).resolve_left hb
      have hz1 : (z - x) 1 = 0 := (mul_eq_zero.mp (by rw [ha, zero_mul, zero_sub, neg_eq_zero] at h1; exact h1)).resolve_left hb
      exact hdet (by simp [det2, hz0, hz1])
    · exfalso
      have hdet0 : a * det2 (y - x) (z - x) = 0 := by
        calc a * det2 (y - x) (z - x)
            = (a * (y - x) 0 - b * (z - x) 0) * (z - x) 1 -
              (a * (y - x) 1 - b * (z - x) 1) * (z - x) 0 := by simp only [det2]; ring
          _ = 0 * (z - x) 1 - 0 * (z - x) 0 := by simp only [PiLp.sub_apply]; rw [h0, h1]
          _ = 0 := by ring
      exact hdet ((mul_eq_zero.mp hdet0).resolve_left ha)
  have hz1 : B.linear (y - x) = 0 := plane_ext (by exact hab.2) hlin1
  have : y - x = 0 := B.linear.injective (by simpa using hz1)
  exact hdet (by simp [det2, this])

private lemma mkPlane_ball_mem {q : Plane} {r dx dy : ℝ}
    (h1 : |dx| < r / 2) (h2 : |dy| < r / 2) (hr : 0 < r) :
    q + mkPlane dx dy ∈ Metric.ball q r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, mkPlane_zero, mkPlane_one, Real.norm_eq_abs]
  rw [Real.sqrt_lt' hr]
  nlinarith [abs_nonneg dx, abs_nonneg dy]

private lemma mem_extremePoints_of_unique_min {S : Set Plane} {x : Plane} {f : Plane →ₗ[ℝ] ℝ}
    (hx : x ∈ S) (hmin : ∀ y ∈ S, f x ≤ f y) (huniq : ∀ y ∈ S, f y = f x → y = x) :
    x ∈ Set.extremePoints ℝ S := by
  refine ⟨hx, fun y hy z hz hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hfx : f x = a * f y + b * f z := by
    rw [← heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hy_ge := hmin y hy
  have hz_ge := hmin z hz
  have hfy : f y = f x := by
    have h1 : 0 ≤ a * (f y - f x) := mul_nonneg ha.le (sub_nonneg.mpr hy_ge)
    have h2 : 0 ≤ b * (f z - f x) := mul_nonneg hb.le (sub_nonneg.mpr hz_ge)
    have hsum : a * (f y - f x) + b * (f z - f x) = 0 := by linear_combination hfx.symm - f x * hab
    have hz1 : a * (f y - f x) = 0 := by linarith
    have : f y - f x = 0 := (mul_eq_zero.mp hz1).resolve_left ha.ne'
    linarith
  exact huniq y hy hfy

private lemma not_mem_extremePoints_of_combo {S : Set Plane} {x y z : Plane}
    (hy : y ∈ S) (hz : z ∈ S) (hyx : y ≠ x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (heq : a • y + b • z = x) :
    x ∉ Set.extremePoints ℝ S := by
  intro hx
  have := hx.2 hy hz ⟨a, b, ha, hb, hab, heq⟩
  exact hyx this

private def coordF (i : Fin 2) (s : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun p := s * p i
  map_add' p q := by simp; ring
  map_smul' r p := by simp; ring

/-- The canonical unit triangle in `Plane`. -/
private def unitTri : Set Plane :=
  convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1}

private lemma mem_unitTri_iff (p : Plane) :
    p ∈ unitTri ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by
  constructor
  · intro hp
    refine convexHull_min (t := {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}) ?_ ?_ hp
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1, hsum⟩
    rw [unitTri]
    have hconv : Convex ℝ (convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1}) :=
      convex_convexHull ℝ _
    have hm0 : mkPlane 0 0 ∈ convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1} :=
      subset_convexHull ℝ _ (by simp)
    have hm1 : mkPlane 1 0 ∈ convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1} :=
      subset_convexHull ℝ _ (by simp)
    have hm2 : mkPlane 0 1 ∈ convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1} :=
      subset_convexHull ℝ _ (by simp)
    by_cases hs : p 0 + p 1 = 0
    · have hp0 : p 0 = 0 := by linarith
      have hp1 : p 1 = 0 := by linarith
      have heq : p = mkPlane 0 0 := plane_ext hp0 hp1
      exact heq ▸ hm0
    · have hspos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have hmid : (p 0 / (p 0 + p 1)) • mkPlane 1 0 + (p 1 / (p 0 + p 1)) • mkPlane 0 1 ∈
          convexHull ℝ {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1} :=
        hconv hm1 hm2 (div_nonneg h0 hspos.le) (div_nonneg h1 hspos.le) (by field_simp [hs])
      have htot := hconv hm0 hmid (show 0 ≤ 1 - p 0 - p 1 by linarith) hspos.le (by ring)
      convert htot using 1
      apply plane_ext <;> (simp; field_simp [hs])

private lemma extremePoints_unitTri :
    Set.extremePoints ℝ unitTri = (({mkPlane 0 0, mkPlane 1 0, mkPlane 0 1} : Finset Plane) : Set Plane) := by
  ext p
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    have ⟨h0, h1, hs⟩ := (mem_unitTri_iff p).mp hp.1
    by_contra hne
    push Not at hne
    rcases hne with ⟨h00, h10, h01⟩
    by_cases ha : p 0 = 0
    · have hb0 : 0 < p 1 := lt_of_le_of_ne h1 (fun h => h00 (plane_ext ha h.symm))
      have hb1 : p 1 < 1 := lt_of_le_of_ne (by linarith) (fun h => h01 (plane_ext ha h))
      exact not_mem_extremePoints_of_combo
        ((mem_unitTri_iff (mkPlane 0 0)).mpr (by norm_num))
        ((mem_unitTri_iff (mkPlane 0 1)).mpr (by norm_num))
        (Ne.symm h00) (show 0 < 1 - p 1 by linarith) hb0 (by ring)
        (plane_ext (by simp [ha]) (by simp)) hp
    · by_cases hb : p 1 = 0
      · have ha0 : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm ha)
        have ha1 : p 0 < 1 := lt_of_le_of_ne (by linarith) (fun h => h10 (plane_ext h hb))
        exact not_mem_extremePoints_of_combo
          ((mem_unitTri_iff (mkPlane 0 0)).mpr (by norm_num))
          ((mem_unitTri_iff (mkPlane 1 0)).mpr (by norm_num))
          (Ne.symm h00) (show 0 < 1 - p 0 by linarith) ha0 (by ring)
          (plane_ext (by simp) (by simp [hb])) hp
      · have ha0 : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm ha)
        have hb0 : 0 < p 1 := lt_of_le_of_ne h1 (Ne.symm hb)
        have hs' : p 0 + p 1 ≤ 1 := hs
        exact not_mem_extremePoints_of_combo
          ((mem_unitTri_iff (mkPlane 1 0)).mpr (by norm_num))
          ((mem_unitTri_iff (mkPlane 0 (p 1 / (1 - p 0)))).mpr (by
            have hpos : 0 < 1 - p 0 := by linarith
            simp only [mkPlane_zero, mkPlane_one]
            exact ⟨le_rfl, div_nonneg hb0.le hpos.le, by rw [zero_add, div_le_one hpos]; linarith⟩))
          (Ne.symm h10) ha0 (show 0 < 1 - p 0 by linarith) (by ring)
          (plane_ext (by simp) (by simp; field_simp [show 1 - p 0 ≠ 0 by linarith])) hp
  · rintro (rfl | rfl | rfl)
    · refine mem_extremePoints_of_unique_min (f := coordF 0 1 + coordF 1 1)
        ((mem_unitTri_iff _).mpr (by norm_num)) ?_ ?_
      · intro y hy; have h := (mem_unitTri_iff y).mp hy
        simp only [LinearMap.add_apply, coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_zero, mkPlane_one]; linarith [h.1, h.2.1]
      · intro y hy heq; have h := (mem_unitTri_iff y).mp hy
        simp only [LinearMap.add_apply, coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_zero, mkPlane_one] at heq
        exact plane_ext (show y 0 = 0 by linarith [h.1, h.2.1]) (show y 1 = 0 by linarith [h.1, h.2.1])
    · refine mem_extremePoints_of_unique_min (f := coordF 0 (-1))
        ((mem_unitTri_iff _).mpr (by norm_num)) ?_ ?_
      · intro y hy; have h := (mem_unitTri_iff y).mp hy
        simp only [coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_zero]; linarith [h.2.1, h.2.2]
      · intro y hy heq; have h := (mem_unitTri_iff y).mp hy
        simp only [coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_zero] at heq
        exact plane_ext (show y 0 = 1 by linarith [h.2.1, h.2.2]) (show y 1 = 0 by linarith [h.2.1, h.2.2])
    · refine mem_extremePoints_of_unique_min (f := coordF 1 (-1))
        ((mem_unitTri_iff _).mpr (by norm_num)) ?_ ?_
      · intro y hy; have h := (mem_unitTri_iff y).mp hy
        simp only [coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_one]; linarith [h.1, h.2.2]
      · intro y hy heq; have h := (mem_unitTri_iff y).mp hy
        simp only [coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_one] at heq
        exact plane_ext (show y 0 = 0 by linarith [h.1, h.2.2]) (show y 1 = 1 by linarith [h.1, h.2.2])

private lemma plane_notRigid_triangle (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p) :
    NotRigidTiler (convexHull ℝ (Set.range p)) := by
  let u := p 1 - p 0
  let w := p 2 - p 0
  have hli : LinearIndependent ℝ ![u, w] := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 3)).mp hp
    let e : Fin 2 → {x : Fin 3 // x ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
    have he : Function.Injective e := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢
    have hcomp := h.comp e he
    have hfeq : (fun x : {x : Fin 3 // x ≠ 0} => p x -ᵥ p 0) ∘ e = ![u, w] := by
      funext i; fin_cases i <;> simp [e, u, w, vsub_eq_sub]
    rwa [hfeq] at hcomp
  let b : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let L : Plane ≃ₗ[ℝ] Plane := b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl (Fin 2))
  let A : Plane ≃ᵃ[ℝ] Plane :=
    (AffineEquiv.constVAdd ℝ Plane (-p 0)).trans L.toAffineEquiv
  have hA0 : A (p 0) = mkPlane 0 0 := by
    change L (-p 0 + p 0) = mkPlane 0 0
    simp only [neg_add_cancel, map_zero]
    apply plane_ext <;> simp
  have hA1 : A (p 1) = mkPlane 1 0 := by
    have hb0 : -p 0 + p 1 = b 0 := by simp [b, u, sub_eq_add_neg, add_comm]
    change L (-p 0 + p 1) = mkPlane 1 0
    rw [hb0]; dsimp [L]; rw [Module.Basis.equiv_apply]
    apply plane_ext <;> simp
  have hA2 : A (p 2) = mkPlane 0 1 := by
    have hb1 : -p 0 + p 2 = b 1 := by simp [b, w, sub_eq_add_neg, add_comm]
    change L (-p 0 + p 2) = mkPlane 0 1
    rw [hb1]; dsimp [L]; rw [Module.Basis.equiv_apply]
    apply plane_ext <;> simp
  have himgT : A '' convexHull ℝ (Set.range p) = unitTri := by
    rw [show A '' convexHull ℝ (Set.range p) = convexHull ℝ (A '' Set.range p) from A.toAffineMap.image_convexHull _]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero,
      or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · left; exact hA0
      · right; left; exact hA1
      · right; right; exact hA2
    · rintro (rfl | rfl | rfl)
      · exact ⟨p 0, Or.inl rfl, hA0⟩
      · exact ⟨p 1, Or.inr (Or.inl rfl), hA1⟩
      · exact ⟨p 2, Or.inr (Or.inr rfl), hA2⟩
  let v : ℤ × ℤ × Bool → Plane := fun i =>
    if i.2.2 then mkPlane (i.1 + 1 : ℝ) (i.2.1 + 1 : ℝ) else mkPlane (i.1 : ℝ) (i.2.1 : ℝ)
  let tileU i : Set Plane := (fun x => (if i.2.2 then -x else x) + v i) '' unitTri
  have hmem_tileU : ∀ i q, q ∈ tileU i ↔
      if i.2.2 then q 0 ≤ i.1 + 1 ∧ q 1 ≤ i.2.1 + 1 ∧ (i.1 + i.2.1 + 1 : ℝ) ≤ q 0 + q 1
      else (i.1 : ℝ) ≤ q 0 ∧ (i.2.1 : ℝ) ≤ q 1 ∧ q 0 + q 1 ≤ i.1 + i.2.1 + 1 := by
    intro ⟨m, n, bflag⟩ q
    cases bflag with
    | false =>
      simp only [tileU, v, Bool.false_eq_true, ↓reduceIte, Set.mem_image, mem_unitTri_iff]
      constructor
      · rintro ⟨x, ⟨hx0, hx1, hxs⟩, rfl⟩
        simp only [PiLp.add_apply, mkPlane_zero, mkPlane_one]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, hs⟩
        refine ⟨q - mkPlane m n, ?_, sub_add_cancel _ _⟩
        simp only [PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        exact ⟨by linarith, by linarith, by linarith⟩
    | true =>
      simp only [tileU, v, ↓reduceIte, Set.mem_image, mem_unitTri_iff]
      constructor
      · rintro ⟨x, ⟨hx0, hx1, hxs⟩, rfl⟩
        simp only [PiLp.add_apply, PiLp.neg_apply, mkPlane_zero, mkPlane_one]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, hs⟩
        refine ⟨mkPlane (m + 1) (n + 1) - q, ?_, by apply plane_ext <;> simp⟩
        simp only [PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        exact ⟨by linarith, by linarith, by linarith⟩
  have hcovU : (⋃ i, tileU i) = Set.univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m : ℤ := ⌊q 0⌋
    let n : ℤ := ⌊q 1⌋
    have hm0 : (m : ℝ) ≤ q 0 := Int.floor_le _
    have hm1 : q 0 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hn0 : (n : ℝ) ≤ q 1 := Int.floor_le _
    have hn1 : q 1 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    by_cases hs : q 0 + q 1 ≤ (m : ℝ) + (n : ℝ) + 1
    · exact ⟨(m, n, false), (hmem_tileU (m, n, false) q).mpr ⟨hm0, hn0, hs⟩⟩
    · exact ⟨(m, n, true), (hmem_tileU (m, n, true) q).mpr ⟨hm1.le, hn1.le, by linarith⟩⟩
  have hint_sub : ∀ i q, q ∈ interior (tileU i) →
      if i.2.2 then q 0 < i.1 + 1 ∧ q 1 < i.2.1 + 1 ∧ (i.1 + i.2.1 + 1 : ℝ) < q 0 + q 1
      else (i.1 : ℝ) < q 0 ∧ (i.2.1 : ℝ) < q 1 ∧ q 0 + q 1 < i.1 + i.2.1 + 1 := by
    intro ⟨m, n, bflag⟩ q hq
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
    have hd : |r / 4| < r / 2 := by rw [abs_of_pos (by linarith)]; linarith
    have hdn : |-(r / 4)| < r / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have h0b : |(0 : ℝ)| < r / 2 := by simp; linarith
    cases bflag with
    | false =>
      have h1 := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem hdn h0b hr))
      have h2 := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem h0b hdn hr))
      have h3 := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem hd hd hr))
      simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, mkPlane_zero, mkPlane_one] at h1 h2 h3 ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    | true =>
      have h1 := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem hd h0b hr))
      have h2 := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem h0b hd hr))
      have h3 := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem hdn hdn hr))
      simp only [↓reduceIte, PiLp.add_apply, mkPlane_zero, mkPlane_one] at h1 h2 h3 ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
  have hdisjU : Pairwise fun i j => Disjoint (interior (tileU i)) (interior (tileU j)) := by
    intro ⟨m₁, n₁, b₁⟩ ⟨m₂, n₂, b₂⟩ hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    have hi := hint_sub (m₁, n₁, b₁) q hqi
    have hj := hint_sub (m₂, n₂, b₂) q hqj
    have hm1 : (m₁ : ℝ) < q 0 ∧ q 0 < (m₁ : ℝ) + 1 := by
      cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi <;> exact ⟨by linarith [hi.1, hi.2.1, hi.2.2], by linarith [hi.1, hi.2.1, hi.2.2]⟩
    have hn1 : (n₁ : ℝ) < q 1 ∧ q 1 < (n₁ : ℝ) + 1 := by
      cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi <;> exact ⟨by linarith [hi.1, hi.2.1, hi.2.2], by linarith [hi.1, hi.2.1, hi.2.2]⟩
    have hm2 : (m₂ : ℝ) < q 0 ∧ q 0 < (m₂ : ℝ) + 1 := by
      cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj <;> exact ⟨by linarith [hj.1, hj.2.1, hj.2.2], by linarith [hj.1, hj.2.1, hj.2.2]⟩
    have hn2 : (n₂ : ℝ) < q 1 ∧ q 1 < (n₂ : ℝ) + 1 := by
      cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj <;> exact ⟨by linarith [hj.1, hj.2.1, hj.2.2], by linarith [hj.1, hj.2.1, hj.2.2]⟩
    have hm : m₁ = m₂ := by
      have h1 : m₁ < m₂ + 1 := by exact_mod_cast (by linarith : (m₁ : ℝ) < (m₂ : ℝ) + 1)
      have h2 : m₂ < m₁ + 1 := by exact_mod_cast (by linarith : (m₂ : ℝ) < (m₁ : ℝ) + 1)
      omega
    have hn : n₁ = n₂ := by
      have h1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
      have h2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
      omega
    subst hm hn
    cases b₁ <;> cases b₂
    · exact hij rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi hj; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi hj; linarith
    · exact hij rfl
  have hlocU : LocallyFinite tileU := by
    intro q
    refine ⟨Metric.ball q 1, Metric.ball_mem_nhds q one_pos, ?_⟩
    let M : ℤ := ⌈|q 0| + 3⌉
    let N : ℤ := ⌈|q 1| + 3⌉
    refine (Set.Finite.prod (Set.finite_Icc (-M) M)
      (Set.Finite.prod (Set.finite_Icc (-N) N) Set.finite_univ)).subset ?_
    rintro ⟨m, n, bflag⟩ ⟨y, hyU, hyB⟩
    have hc0 : |y 0 - q 0| < 1 := by
      calc |y 0 - q 0| = ‖(y - q) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - q‖ := PiLp.norm_apply_le _ 0
        _ = dist y q := (dist_eq_norm y q).symm
        _ < 1 := hyB
    have hc1 : |y 1 - q 1| < 1 := by
      calc |y 1 - q 1| = ‖(y - q) 1‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - q‖ := PiLp.norm_apply_le _ 1
        _ = dist y q := (dist_eq_norm y q).symm
        _ < 1 := hyB
    have hy := (hmem_tileU (m, n, bflag) y).mp hyU
    rw [abs_lt] at hc0 hc1
    have hmb : |(m : ℝ)| ≤ |q 0| + 3 := by
      cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;>
        rw [abs_le] <;> constructor <;>
        linarith [hy.1, hy.2.1, hy.2.2, le_abs_self (q 0), neg_abs_le (q 0)]
    have hnb : |(n : ℝ)| ≤ |q 1| + 3 := by
      cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;>
        rw [abs_le] <;> constructor <;>
        linarith [hy.1, hy.2.1, hy.2.2, le_abs_self (q 1), neg_abs_le (q 1)]
    rw [abs_le] at hmb hnb
    have hM1 : -M ≤ m := by exact_mod_cast (neg_le_neg (Int.le_ceil _)).trans hmb.1
    have hM2 : m ≤ M := by exact_mod_cast hmb.2.trans (Int.le_ceil _)
    have hN1 : -N ≤ n := by exact_mod_cast (neg_le_neg (Int.le_ceil _)).trans hnb.1
    have hN2 : n ≤ N := by exact_mod_cast hnb.2.trans (Int.le_ceil _)
    exact ⟨⟨hM1, hM2⟩, ⟨hN1, hN2⟩, trivial⟩
  let T := convexHull ℝ (Set.range p)
  have hBT : A.symm '' unitTri = T := by
    rw [← himgT]; ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [A.symm_apply_apply]
    · intro hx; exact ⟨A x, ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩
  have hpull := pullback_halfTurn_tiling A.symm hBT hcovU hdisjU hlocU
  have hTint : (interior T).Nonempty := by
    have hUint : (interior unitTri).Nonempty := by
      refine ⟨mkPlane (1 / 4) (1 / 4), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
      refine ⟨1 / 8, by norm_num, fun q hq => (mem_unitTri_iff q).mpr ?_⟩
      have h0 : |q 0 - 1 / 4| < 1 / 8 := by
        calc |q 0 - 1 / 4| = ‖(q - mkPlane (1 / 4) (1 / 4)) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖q - mkPlane (1 / 4) (1 / 4)‖ := PiLp.norm_apply_le _ 0
          _ = dist q (mkPlane (1 / 4) (1 / 4)) := (dist_eq_norm _ _).symm
          _ < 1 / 8 := hq
      have h1 : |q 1 - 1 / 4| < 1 / 8 := by
        calc |q 1 - 1 / 4| = ‖(q - mkPlane (1 / 4) (1 / 4)) 1‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖q - mkPlane (1 / 4) (1 / 4)‖ := PiLp.norm_apply_le _ 1
          _ = dist q (mkPlane (1 / 4) (1 / 4)) := (dist_eq_norm _ _).symm
          _ < 1 / 8 := hq
      rw [abs_lt] at h0 h1
      exact ⟨by linarith, by linarith, by linarith⟩
    have him : A.symm '' interior unitTri = interior T := by
      rw [← hBT]
      exact A.symm.toHomeomorphOfFiniteDimensional.image_interior unitTri
    rw [← him]
    exact hUint.image _
  have hTbdd : Bornology.IsBounded T := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)]
    let R := max ‖p 0‖ (max ‖p 1‖ ‖p 2‖)
    refine ⟨R, convexHull_min ?_ (convex_closedBall (0 : Plane) R)⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let VU : Finset Plane := {mkPlane 0 0, mkPlane 1 0, mkPlane 0 1}
  have hVext : Set.extremePoints ℝ T = ((VU.image A.symm) : Set Plane) := by
    rw [← hBT, ← affineEquiv_image_extremePoints A.symm unitTri, extremePoints_unitTri]
    ext z; simp only [VU, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton]
  have hVncol : ∃ x ∈ VU.image A.symm, ∃ y ∈ VU.image A.symm, x 1 ≠ y 1 :=
    exists_vert_diff_of_affineEquiv A.symm
      ⟨mkPlane 0 0, by simp [VU], mkPlane 1 0, by simp [VU], mkPlane 0 1, by simp [VU],
        by norm_num [det2]⟩
  exact notRigid_of_halfTurn_tiling hTbdd hTint hVext hVncol hpull.1 hpull.2.1 hpull.2.2

/-- Piecewise-linear width factor for the canonical simple quadrilateral with parameter `β ∈ (0, 1)`. -/
private noncomputable def qFac (β t : ℝ) : ℝ :=
  if 0 ≤ t then 1 - t / (1 - β) else 1 + t / β

private def unitQuad (α β : ℝ) : Set Plane :=
  { p | -β ≤ p 1 ∧ p 1 ≤ 1 - β ∧ -α * qFac β (p 1) ≤ p 0 ∧ p 0 ≤ (1 - α) * qFac β (p 1) }

private lemma qFac_pos {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht0 : -β < t) (ht1 : t < 1 - β) :
    0 < qFac β t := by
  unfold qFac
  split_ifs with h
  · have hpos : 0 < 1 - β := by linarith
    have : t / (1 - β) < 1 := (div_lt_one hpos).mpr ht1
    linarith
  · have : -1 < t / β := by rw [lt_div_iff₀ hβ0]; linarith
    linarith

private lemma qFac_nonneg {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht0 : -β ≤ t) (ht1 : t ≤ 1 - β) :
    0 ≤ qFac β t := by
  unfold qFac
  split_ifs with h
  · have hpos : 0 < 1 - β := by linarith
    have : t / (1 - β) ≤ 1 := (div_le_one hpos).mpr ht1
    linarith
  · have : -1 ≤ t / β := by rw [le_div_iff₀ hβ0]; linarith
    linarith

private lemma qFac_le_one {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : qFac β t ≤ 1 := by
  unfold qFac
  split_ifs with h
  · have : 0 ≤ t / (1 - β) := div_nonneg h (by linarith)
    linarith
  · have : t / β < 0 := div_neg_of_neg_of_pos (lt_of_not_ge h) hβ0
    linarith

private lemma qFac_complement_nonneg {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 - β) :
    qFac β (1 - β - t) = 1 - qFac β t := by
  unfold qFac
  have h1 : 0 ≤ 1 - β - t := by linarith
  simp only [ht0, h1, ↓reduceIte]
  field_simp [show 1 - β ≠ 0 by linarith]

private lemma qFac_complement_neg {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht0 : -β ≤ t) (ht1 : t < 0) :
    qFac β (-β - t) = 1 - qFac β t := by
  unfold qFac
  have h1 : ¬ (0 ≤ t) := not_le.mpr ht1
  by_cases h2 : 0 ≤ -β - t
  · have ht_eq : t = -β := by linarith
    rw [ht_eq]
    have hneg : ¬ (0 ≤ -β) := not_le.mpr (by linarith)
    have hzero : 0 ≤ -β - -β := by linarith
    rw [if_pos hzero, if_neg hneg]
    simp only [sub_self, zero_div, sub_zero, neg_div, div_self hβ0.ne', add_neg_cancel]
  · simp only [h1, h2, ↓reduceIte]
    field_simp [hβ0.ne']
    ring

private lemma mem_unitQuad_iff_tri (α : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (p : Plane) :
    p ∈ unitQuad α β ↔
      p ∈ convexHull ℝ {mkPlane (-α) 0, mkPlane 0 (-β), mkPlane (1 - α) 0} ∨
      p ∈ convexHull ℝ {mkPlane (-α) 0, mkPlane (1 - α) 0, mkPlane 0 (1 - β)} := by
  have htop : ∀ q : Plane,
      q ∈ convexHull ℝ {mkPlane (-α) 0, mkPlane (1 - α) 0, mkPlane 0 (1 - β)} ↔
      0 ≤ q 1 ∧ q 1 ≤ 1 - β ∧ -α * (1 - q 1 / (1 - β)) ≤ q 0 ∧ q 0 ≤ (1 - α) * (1 - q 1 / (1 - β)) := by
    intro q
    constructor
    · intro hq
      refine convexHull_min (t := {q : Plane | 0 ≤ q 1 ∧ q 1 ≤ 1 - β ∧ -α * (1 - q 1 / (1 - β)) ≤ q 0 ∧ q 0 ≤ (1 - α) * (1 - q 1 / (1 - β))}) ?_ ?_ hq
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        have hp1 : 0 < 1 - β := by linarith
        rcases hx with rfl | rfl | rfl
        · simp [hp1.le]
        · simp [hp1.le]
        · simp [hp1.le, div_self hp1.ne']
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        have hlin : 1 - (a * x 1 + b * y 1) / (1 - β) =
            a * (1 - x 1 / (1 - β)) + b * (1 - y 1 / (1 - β)) := by
          have : a + b = 1 := hab
          have hne : 1 - β ≠ 0 := by linarith
          field_simp [hne]
          linear_combination (β - 1) * this
        rw [hlin]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hq0, hq1, hl, hr⟩
      have hconv := convex_convexHull ℝ {mkPlane (-α) 0, mkPlane (1 - α) 0, mkPlane 0 (1 - β)}
      let S3 : Set Plane := {mkPlane (-α) 0, mkPlane (1 - α) 0, mkPlane 0 (1 - β)}
      have hm0 : mkPlane (-α) 0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      have hm2 : mkPlane (1 - α) 0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      have hm3 : mkPlane 0 (1 - β) ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      have hp1 : 0 < 1 - β := by linarith
      let w : ℝ := q 1 / (1 - β)
      let u : ℝ := 1 - w
      have hw0 : 0 ≤ w := div_nonneg hq0 hp1.le
      have hu0 : 0 ≤ u := by dsimp [u, w]; have := (div_le_one hp1).mpr hq1; linarith
      by_cases hu : u = 0
      · have hw1 : w = 1 := by linarith
        have hq1e : q 1 = 1 - β := by dsimp [w] at hw1; field_simp [hp1.ne'] at hw1; linarith
        have hq0e : q 0 = 0 := by change -α * u ≤ q 0 at hl; change q 0 ≤ (1 - α) * u at hr; rw [hu, mul_zero] at hl hr; linarith
        have hqe : q = mkPlane 0 (1 - β) := plane_ext hq0e hq1e
        rw [hqe]; exact hm3
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        let t : ℝ := q 0 / u + α
        have ht0 : 0 ≤ t := by
          dsimp [t]; have := (le_div_iff₀ hup).mpr (by linarith : -α * u ≤ q 0); linarith
        have ht1 : t ≤ 1 := by
          dsimp [t]; have := (div_le_iff₀ hup).mpr (by linarith : q 0 ≤ (1 - α) * u); linarith
        have hmid := hconv hm0 hm2 (show 0 ≤ 1 - t by linarith) ht0 (by ring)
        have htot := hconv hmid hm3 hup.le hw0 (by dsimp [u]; ring)
        convert htot using 1
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mul_zero, add_zero]
          dsimp [t]; field_simp [hu]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one, mul_zero, add_zero, zero_add]
          dsimp [w]; field_simp [hp1.ne']
  have hbot : ∀ q : Plane,
      q ∈ convexHull ℝ {mkPlane (-α) 0, mkPlane 0 (-β), mkPlane (1 - α) 0} ↔
      -β ≤ q 1 ∧ q 1 ≤ 0 ∧ -α * (1 + q 1 / β) ≤ q 0 ∧ q 0 ≤ (1 - α) * (1 + q 1 / β) := by
    intro q
    constructor
    · intro hq
      refine convexHull_min (t := {q : Plane | -β ≤ q 1 ∧ q 1 ≤ 0 ∧ -α * (1 + q 1 / β) ≤ q 0 ∧ q 0 ≤ (1 - α) * (1 + q 1 / β)}) ?_ ?_ hq
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp [hβ0.le]
        · simp only [Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, neg_div, div_self hβ0.ne', add_neg_cancel, mul_zero]; exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
        · simp [hβ0.le]
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        have hlin : 1 + (a * x 1 + b * y 1) / β =
            a * (1 + x 1 / β) + b * (1 + y 1 / β) := by
          have : a + b = 1 := hab
          field_simp [hβ0.ne']
          linear_combination -β * this
        rw [hlin]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hq0, hq1, hl, hr⟩
      have hconv := convex_convexHull ℝ {mkPlane (-α) 0, mkPlane 0 (-β), mkPlane (1 - α) 0}
      let S3 : Set Plane := {mkPlane (-α) 0, mkPlane 0 (-β), mkPlane (1 - α) 0}
      have hm0 : mkPlane (-α) 0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      have hm1 : mkPlane 0 (-β) ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      have hm2 : mkPlane (1 - α) 0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
      let w : ℝ := -q 1 / β
      let u : ℝ := 1 - w
      have hw0 : 0 ≤ w := div_nonneg (by linarith) hβ0.le
      have hu0 : 0 ≤ u := by dsimp [u, w]; have := (div_le_one hβ0).mpr (by linarith : -q 1 ≤ β); linarith
      have hu_eq : 1 + q 1 / β = u := by dsimp [u, w]; ring
      rw [hu_eq] at hl hr
      by_cases hu : u = 0
      · have hw1 : w = 1 := by linarith
        have hq1e : q 1 = -β := by dsimp [w] at hw1; field_simp [hβ0.ne'] at hw1; linarith
        have hq0e : q 0 = 0 := by rw [hu, mul_zero] at hl hr; linarith
        have hqe : q = mkPlane 0 (-β) := plane_ext hq0e hq1e
        rw [hqe]; exact hm1
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        let t : ℝ := q 0 / u + α
        have ht0 : 0 ≤ t := by
          dsimp [t]; have := (le_div_iff₀ hup).mpr (by linarith : -α * u ≤ q 0); linarith
        have ht1 : t ≤ 1 := by
          dsimp [t]; have := (div_le_iff₀ hup).mpr (by linarith : q 0 ≤ (1 - α) * u); linarith
        have hmid := hconv hm0 hm2 (show 0 ≤ 1 - t by linarith) ht0 (by ring)
        have htot := hconv hmid hm1 hup.le hw0 (by dsimp [u]; ring)
        convert htot using 1
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mul_zero, add_zero]
          dsimp [t]; field_simp [hu]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one, mul_zero, add_zero, zero_add]
          dsimp [w]; field_simp [hβ0.ne']
  rw [hbot p, htop p]
  simp only [unitQuad, Set.mem_ofPred_eq, qFac]
  by_cases hp1 : 0 ≤ p 1
  · rw [if_pos hp1]
    constructor
    · rintro ⟨_, h1, hl, hr⟩; exact Or.inr ⟨hp1, h1, hl, hr⟩
    · rintro (⟨h0, h1, hl, hr⟩ | ⟨h0, h1, hl, hr⟩)
      · have he : p 1 = 0 := le_antisymm h1 hp1
        rw [he] at hl hr ⊢
        simp only [zero_div, add_zero, sub_zero, mul_one] at hl hr ⊢
        exact ⟨by linarith, by linarith, hl, hr⟩
      · exact ⟨by linarith, h1, hl, hr⟩
  · rw [if_neg hp1]
    constructor
    · rintro ⟨h0, _, hl, hr⟩; exact Or.inl ⟨h0, (lt_of_not_ge hp1).le, hl, hr⟩
    · rintro (⟨h0, h1, hl, hr⟩ | ⟨h0, _, _, _⟩)
      · exact ⟨h0, by linarith, hl, hr⟩
      · exact absurd h0 hp1

private lemma extremePoints_unitQuad (α : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let V : Finset Plane :=
      {mkPlane 0 (-β), mkPlane 0 (1 - β)} ∪
      (if 0 < α then {mkPlane (-α) 0} else ∅) ∪
      (if α < 1 then {mkPlane (1 - α) 0} else ∅)
    Set.extremePoints ℝ (unitQuad α β) = (V : Set Plane) := by
  let V : Finset Plane :=
    {mkPlane 0 (-β), mkPlane 0 (1 - β)} ∪
    (if 0 < α then {mkPlane (-α) 0} else ∅) ∪
    (if α < 1 then {mkPlane (1 - α) 0} else ∅)
  have hmem_q0 : mkPlane (-α) 0 ∈ unitQuad α β := by
    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, qFac, if_pos (le_refl (0 : ℝ)),
      zero_div, sub_zero, mul_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmem_q2 : mkPlane (1 - α) 0 ∈ unitQuad α β := by
    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, qFac, if_pos (le_refl (0 : ℝ)),
      zero_div, sub_zero, mul_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmem_q1 : mkPlane 0 (-β) ∈ unitQuad α β := by
    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, qFac,
      not_le.mpr (show -β < 0 by linarith), ↓reduceIte, neg_div, div_self hβ0.ne',
      add_neg_cancel, mul_zero]
    exact ⟨le_rfl, by linarith, le_rfl, le_rfl⟩
  have hmem_q3 : mkPlane 0 (1 - β) ∈ unitQuad α β := by
    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, qFac,
      show 0 ≤ 1 - β by linarith, ↓reduceIte, div_self (show 1 - β ≠ 0 by linarith),
      sub_self, mul_zero]
    exact ⟨by linarith, le_rfl, le_rfl, le_rfl⟩
  ext p
  constructor
  · intro hp
    obtain ⟨h0, h1, hl, hr⟩ := hp.1
    by_cases hy1 : p 1 = -β
    · have hu0 : qFac β (p 1) = 0 := by
        rw [hy1]; simp only [qFac, not_le.mpr (show -β < 0 by linarith), ↓reduceIte, neg_div, div_self hβ0.ne', add_neg_cancel]
      have hx0 : p 0 = 0 := by rw [hu0, mul_zero] at hl hr; linarith
      have : p = mkPlane 0 (-β) := plane_ext hx0 hy1
      subst this; simp [V]
    · by_cases hy3 : p 1 = 1 - β
      · have hu0 : qFac β (p 1) = 0 := by
          rw [hy3]; simp only [qFac, show 0 ≤ 1 - β by linarith, ↓reduceIte, div_self (show 1 - β ≠ 0 by linarith), sub_self]
        have hx0 : p 0 = 0 := by rw [hu0, mul_zero] at hl hr; linarith
        have : p = mkPlane 0 (1 - β) := plane_ext hx0 hy3
        subst this; simp [V]
      · have hy1' : -β < p 1 := lt_of_le_of_ne h0 (Ne.symm hy1)
        have hy3' : p 1 < 1 - β := lt_of_le_of_ne h1 hy3
        have hup : 0 < qFac β (p 1) := qFac_pos hβ0 hβ1 hy1' hy3'
        by_cases hy0 : p 1 = 0
        · rw [hy0] at hl hr
          have hu1 : qFac β 0 = 1 := by simp [qFac]
          rw [hu1, mul_one] at hl hr
          by_cases hx0 : p 0 = -α
          · have hpeq : p = mkPlane (-α) 0 := plane_ext hx0 hy0
            subst hpeq
            by_cases hα : 0 < α
            · simp [V, hα]
            · exfalso
              have hαle : α ≤ 0 := le_of_not_gt hα
              have h1α : 0 < 1 - α := by linarith
              by_cases hα0 : α = 0
              · subst hα0
                exact not_mem_extremePoints_of_combo hmem_q1 hmem_q3
                  (fun h => by have := congrArg (fun q : Plane => q 1) h; simp at this; linarith)
                  (show 0 < 1 - β by linarith) hβ0 (by ring)
                  (plane_ext (by simp) (by simp; ring)) hp
              · have hαlt : α < 0 := lt_of_le_of_ne hαle hα0
                have hy1m : mkPlane (-α) ((1 - β) / (1 - α)) ∈ unitQuad α β := by
                  have hpos1 : 0 ≤ (1 - β) / (1 - α) := div_nonneg (by linarith) h1α.le
                  have hle1 : (1 - β) / (1 - α) ≤ 1 - β := div_le_self (by linarith) (by linarith)
                  have hqf : qFac β ((1 - β) / (1 - α)) = -α / (1 - α) := by
                    unfold qFac; rw [if_pos hpos1]; field_simp [show 1 - β ≠ 0 by linarith, h1α.ne']; ring
                  simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, hqf]
                  refine ⟨by linarith, hle1, ?_, ?_⟩
                  · have hu_lt : -α / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
                    nlinarith
                  · field_simp [h1α.ne']; linarith
                have hy2m : mkPlane (-α) (-β / (1 - α)) ∈ unitQuad α β := by
                  have hneg2 : ¬ (0 ≤ -β / (1 - α)) := not_le.mpr (div_neg_of_neg_of_pos (by linarith) h1α)
                  have hge2 : -β ≤ -β / (1 - α) := by
                    rw [le_div_iff₀ h1α]; nlinarith
                  have hqf : qFac β (-β / (1 - α)) = -α / (1 - α) := by
                    unfold qFac; rw [if_neg hneg2]; field_simp [hβ0.ne', h1α.ne']; ring
                  simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, hqf]
                  refine ⟨hge2, by linarith [div_neg_of_neg_of_pos (show -β < 0 by linarith) h1α], ?_, ?_⟩
                  · have hu_lt : -α / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
                    nlinarith
                  · field_simp [h1α.ne']; linarith
                exact not_mem_extremePoints_of_combo hy2m hy1m
                  (fun h => by
                    have hq1 := congrArg (fun q : Plane => q 1) h; simp only [mkPlane_one] at hq1
                    have hneg : -β / (1 - α) < 0 := div_neg_of_neg_of_pos (by linarith) h1α
                    linarith [hq1, hneg])
                  (show 0 < 1 - β by linarith) hβ0 (by ring)
                  (plane_ext (by simp; ring) (by simp; field_simp [h1α.ne']; ring)) hp
          · by_cases hx2 : p 0 = 1 - α
            · have hpeq : p = mkPlane (1 - α) 0 := plane_ext hx2 hy0
              subst hpeq
              by_cases hα : α < 1
              · simp [V, hα]
              · exfalso
                have hαge : 1 ≤ α := le_of_not_gt hα
                by_cases hα1 : α = 1
                · subst hα1
                  exact not_mem_extremePoints_of_combo hmem_q1 hmem_q3
                    (fun h => by have := congrArg (fun q : Plane => q 1) h; simp at this; linarith)
                    (show 0 < 1 - β by linarith) hβ0 (by ring)
                    (plane_ext (by simp) (by simp; ring)) hp
                · have hαgt : 1 < α := lt_of_le_of_ne hαge (Ne.symm hα1)
                  have hαp : 0 < α := by linarith
                  have hy1m : mkPlane (1 - α) ((1 - β) / α) ∈ unitQuad α β := by
                    have hpos1 : 0 ≤ (1 - β) / α := div_nonneg (by linarith) hαp.le
                    have hle1 : (1 - β) / α ≤ 1 - β := div_le_self (by linarith) hαgt.le
                    have hqf : qFac β ((1 - β) / α) = (α - 1) / α := by
                      unfold qFac; rw [if_pos hpos1]; field_simp [show 1 - β ≠ 0 by linarith, hαp.ne']
                    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, hqf]
                    refine ⟨by linarith, hle1, ?_, ?_⟩
                    · field_simp [hαp.ne']; linarith
                    · have hu_lt : (α - 1) / α ≤ 1 := (div_le_one hαp).mpr (by linarith)
                      nlinarith
                  have hy2m : mkPlane (1 - α) (-β / α) ∈ unitQuad α β := by
                    have hneg2 : ¬ (0 ≤ -β / α) := not_le.mpr (div_neg_of_neg_of_pos (by linarith) hαp)
                    have hge2 : -β ≤ -β / α := by
                      rw [le_div_iff₀ hαp]; nlinarith
                    have hqf : qFac β (-β / α) = (α - 1) / α := by
                      unfold qFac; rw [if_neg hneg2]; field_simp [hβ0.ne', hαp.ne']; ring
                    simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, hqf]
                    refine ⟨hge2, by linarith [div_neg_of_neg_of_pos (show -β < 0 by linarith) hαp], ?_, ?_⟩
                    · field_simp [hαp.ne']; linarith
                    · have hu_lt : (α - 1) / α ≤ 1 := (div_le_one hαp).mpr (by linarith)
                      nlinarith
                  exact not_mem_extremePoints_of_combo hy2m hy1m
                    (fun h => by
                      have hq1 := congrArg (fun q : Plane => q 1) h; simp only [mkPlane_one] at hq1
                      have hneg : -β / α < 0 := div_neg_of_neg_of_pos (by linarith) hαp
                      linarith [hq1, hneg])
                    (show 0 < 1 - β by linarith) hβ0 (by ring)
                    (plane_ext (by simp; ring) (by simp; field_simp [hαp.ne']; ring)) hp
            · exfalso
              have hlt0 : -α < p 0 := lt_of_le_of_ne hl (Ne.symm hx0)
              have hlt2 : p 0 < 1 - α := lt_of_le_of_ne hr hx2
              exact not_mem_extremePoints_of_combo hmem_q0 hmem_q2
                (fun h => by have := congrArg (fun q : Plane => q 0) h; simp at this; linarith)
                (show 0 < 1 - α - p 0 by linarith) (show 0 < p 0 + α by linarith) (by ring)
                (plane_ext (by simp; ring) (by simp [hy0])) hp
        · exfalso
          let u := qFac β (p 1)
          have hult : u < 1 := by
            unfold u qFac
            split_ifs with h
            · have : 0 < p 1 / (1 - β) := div_pos (lt_of_le_of_ne h (Ne.symm hy0)) (by linarith)
              linarith
            · have : p 1 / β < 0 := div_neg_of_neg_of_pos (lt_of_not_ge h) hβ0
              linarith
          let s := p 0 / u
          have hs_mem : mkPlane s 0 ∈ unitQuad α β := by
            simp only [unitQuad, Set.mem_ofPred_eq, mkPlane_zero, mkPlane_one, qFac, le_rfl,
              ↓reduceIte, zero_div, sub_zero, mul_one]
            exact ⟨by linarith, by linarith,
              (le_div_iff₀ hup).mpr (by linarith), (div_le_iff₀ hup).mpr (by linarith)⟩
          by_cases hpos : 0 ≤ p 1
          · have hneq' : mkPlane s 0 ≠ p := fun h => hy0 (by have := congrArg (fun q : Plane => q 1) h; simp at this; exact this.symm)
            exact not_mem_extremePoints_of_combo hs_mem hmem_q3 hneq'
              hup (show 0 < 1 - u by linarith) (by ring)
              (plane_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mul_zero, add_zero, s]; exact mul_div_cancel₀ _ hup.ne')
                (by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one, mul_zero, zero_add]
                  dsimp [u, qFac]; rw [if_pos hpos]
                  field_simp [show 1 - β ≠ 0 by linarith]; ring)) hp
          · have hneq' : mkPlane s 0 ≠ p := fun h => hy0 (by have := congrArg (fun q : Plane => q 1) h; simp at this; exact this.symm)
            exact not_mem_extremePoints_of_combo hs_mem hmem_q1 hneq'
              hup (show 0 < 1 - u by linarith) (by ring)
              (plane_ext (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mul_zero, add_zero, s]; exact mul_div_cancel₀ _ hup.ne')
                (by
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one, mul_zero, zero_add]
                  dsimp [u, qFac]; rw [if_neg hpos]
                  field_simp [hβ0.ne']; ring)) hp
  · intro hp
    simp only [V, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with ((rfl | rfl) | h0) | h2
    · refine mem_extremePoints_of_unique_min (f := coordF 1 1) hmem_q1 ?_ ?_
      · intro y hy; simp [coordF]; exact hy.1
      · intro y hy heq
        simp [coordF] at heq
        have hu0 : qFac β (y 1) = 0 := by
          rw [heq]; simp only [qFac, not_le.mpr (show -β < 0 by linarith), ↓reduceIte, neg_div, div_self hβ0.ne', add_neg_cancel]
        have hx0 : y 0 = 0 := by have hlr := hy.2.2; rw [hu0, mul_zero, mul_zero] at hlr; linarith [hlr.1, hlr.2]
        exact plane_ext hx0 heq
    · refine mem_extremePoints_of_unique_min (f := coordF 1 (-1)) hmem_q3 ?_ ?_
      · intro y hy; simp only [coordF, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_one]; linarith [hy.2.1]
      · intro y hy heq
        simp [coordF] at heq
        have hy1 : y 1 = 1 - β := by linarith
        have hu0 : qFac β (y 1) = 0 := by
          rw [hy1]; simp only [qFac, show 0 ≤ 1 - β by linarith, ↓reduceIte, div_self (show 1 - β ≠ 0 by linarith), sub_self]
        have hx0 : y 0 = 0 := by have hlr := hy.2.2; rw [hu0, mul_zero, mul_zero] at hlr; linarith [hlr.1, hlr.2]
        exact plane_ext hx0 hy1
    · split_ifs at h0 with hα
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0
        subst h0
        refine mem_extremePoints_of_unique_min (f := coordF 0 1) hmem_q0 ?_ ?_
        · intro y hy
          have hu1 : qFac β (y 1) ≤ 1 := qFac_le_one hβ0 hβ1
          simp [coordF]; nlinarith [hy.2.2.1]
        · intro y hy heq
          simp [coordF] at heq
          have hu1 : qFac β (y 1) ≤ 1 := qFac_le_one hβ0 hβ1
          have huf : qFac β (y 1) = 1 := by nlinarith [hy.2.2.1]
          have hy1 : y 1 = 0 := by
            unfold qFac at huf
            split_ifs at huf with hs
            · have : y 1 / (1 - β) = 0 := by linarith
              exact (div_eq_zero_iff.mp this).resolve_right (by linarith)
            · have : y 1 / β = 0 := by linarith
              exact (div_eq_zero_iff.mp this).resolve_right hβ0.ne'
          exact plane_ext heq hy1
      · simp at h0
    · split_ifs at h2 with hα
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h2
        subst h2
        refine mem_extremePoints_of_unique_min (f := coordF 0 (-1)) hmem_q2 ?_ ?_
        · intro y hy
          have hu1 : qFac β (y 1) ≤ 1 := qFac_le_one hβ0 hβ1
          simp [coordF]; nlinarith [hy.2.2.2]
        · intro y hy heq
          simp [coordF] at heq
          have hx0 : y 0 = 1 - α := by linarith
          have hu1 : qFac β (y 1) ≤ 1 := qFac_le_one hβ0 hβ1
          have huf : qFac β (y 1) = 1 := by nlinarith [hy.2.2.2]
          have hy1 : y 1 = 0 := by
            unfold qFac at huf
            split_ifs at huf with hs
            · have : y 1 / (1 - β) = 0 := by linarith
              exact (div_eq_zero_iff.mp this).resolve_right (by linarith)
            · have : y 1 / β = 0 := by linarith
              exact (div_eq_zero_iff.mp this).resolve_right hβ0.ne'
          exact plane_ext hx0 hy1
      · simp at h2

set_option maxHeartbeats 800000 in
private lemma plane_notRigid_quad (p₀ p₁ p₂ p₃ : Plane) (h : StrictlyOppositeSides p₀ p₂ p₁ p₃) :
    NotRigidTiler (convexHull ℝ {p₀, p₁, p₂} ∪ convexHull ℝ {p₀, p₂, p₃}) := by
  let w₂ := p₂ - p₀
  let w₃ := p₃ - p₁
  let d₁ := det2 w₂ (p₁ - p₀)
  let d₃ := det2 w₂ (p₃ - p₀)
  have hd : d₁ * d₃ < 0 := h
  have hd_sub : d₃ - d₁ ≠ 0 := by
    intro heq
    have : d₁ = d₃ := by linarith
    rw [this] at hd
    nlinarith [sq_nonneg d₃]
  have hd₁_ne : d₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact lt_irrefl 0 hd
  let β : ℝ := -d₁ / (d₃ - d₁)
  have hβ0 : 0 < β := by
    dsimp [β]
    rcases mul_neg_iff.mp hd with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hβ1 : β < 1 := by
    dsimp [β]
    rcases mul_neg_iff.mp hd with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  let O : Plane := p₁ + β • w₃
  have hdetO : det2 w₂ (O - p₀) = 0 := by
    have hOeq : O - p₀ = (p₁ - p₀) + β • (p₃ - p₀ - (p₁ - p₀)) := by
      dsimp [O, w₃]; apply plane_ext <;> simp <;> ring
    rw [hOeq]
    have hlin : det2 w₂ ((p₁ - p₀) + β • (p₃ - p₀ - (p₁ - p₀))) = d₁ + β * (d₃ - d₁) := by
      simp [det2, d₁, d₃]; ring
    rw [hlin]
    dsimp [β]
    field_simp [hd_sub]
    ring
  have hexα : ∃ α : ℝ, O - p₀ = α • w₂ := by
    by_cases hw0 : w₂ 0 ≠ 0
    · refine ⟨(O - p₀) 0 / w₂ 0, plane_ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ hw0]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [det2] at hdetO
        field_simp [hw0]
        linarith
    · push Not at hw0
      have hw1 : w₂ 1 ≠ 0 := by
        intro h1; exact hd₁_ne (by simp [d₁, det2, hw0, h1])
      refine ⟨(O - p₀) 1 / w₂ 1, plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [det2] at hdetO
        rw [hw0, mul_zero]; simp only [hw0, zero_mul, zero_sub, neg_eq_zero] at hdetO
        exact (mul_eq_zero.mp hdetO).resolve_left hw1
      · simp [div_mul_cancel₀ _ hw1]
  obtain ⟨α, hα⟩ := hexα
  have hdetw : det2 w₂ w₃ ≠ 0 := by
    have : det2 w₂ w₃ = d₃ - d₁ := by dsimp [w₃, d₃, d₁]; rw [show p₃ - p₁ = (p₃ - p₀) - (p₁ - p₀) by abel, det2_sub_right]
    rw [this]; exact hd_sub
  have hli : LinearIndependent ℝ ![w₂, w₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have h0 : g 0 * w₂ 0 + g 1 * w₃ 0 = 0 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun q : Plane => q 0) hg
    have h1 : g 0 * w₂ 1 + g 1 * w₃ 1 = 0 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun q : Plane => q 1) hg
    have hg0 : g 0 * det2 w₂ w₃ = 0 := by simp only [det2]; linear_combination h0 * w₃ 1 - h1 * w₃ 0
    have hg1 : g 1 * det2 w₂ w₃ = 0 := by simp only [det2]; linear_combination h1 * w₂ 0 - h0 * w₂ 1
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hg0).resolve_right hdetw
    · exact (mul_eq_zero.mp hg1).resolve_right hdetw
  let b : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let L : Plane ≃ₗ[ℝ] Plane := b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl (Fin 2))
  let A : Plane ≃ᵃ[ℝ] Plane :=
    (AffineEquiv.constVAdd ℝ Plane (-O)).trans L.toAffineEquiv
  have hLb0 : L w₂ = mkPlane 1 0 := by
    have : w₂ = b 0 := by simp [b]
    rw [this]; dsimp [L]; rw [Module.Basis.equiv_apply]
    apply plane_ext <;> simp
  have hLb1 : L w₃ = mkPlane 0 1 := by
    have : w₃ = b 1 := by simp [b]
    rw [this]; dsimp [L]; rw [Module.Basis.equiv_apply]
    apply plane_ext <;> simp
  have hAp0 : A p₀ = mkPlane (-α) 0 := by
    have hsub : -O + p₀ = (-α) • w₂ := by
      have : p₀ - O = (-α) • w₂ := by rw [← neg_sub O p₀, hα, neg_smul]
      simpa [sub_eq_add_neg, add_comm] using this
    change L (-O + p₀) = mkPlane (-α) 0
    rw [hsub, map_smul, hLb0]; apply plane_ext <;> simp
  have hAp2 : A p₂ = mkPlane (1 - α) 0 := by
    have hsub : -O + p₂ = (1 - α) • w₂ := by
      have : p₂ - O = (1 - α) • w₂ := by
        have := congrArg (fun t => w₂ - t) hα
        dsimp [w₂] at this ⊢
        calc p₂ - O = (p₂ - p₀) - (O - p₀) := by abel
          _ = w₂ - α • w₂ := by rw [hα]
          _ = (1 - α) • w₂ := by rw [sub_smul, one_smul]
      simpa [sub_eq_add_neg, add_comm] using this
    change L (-O + p₂) = mkPlane (1 - α) 0
    rw [hsub, map_smul, hLb0]; apply plane_ext <;> simp
  have hAp1 : A p₁ = mkPlane 0 (-β) := by
    have hsub : -O + p₁ = (-β) • w₃ := by dsimp [O]; apply plane_ext <;> simp <;> ring
    change L (-O + p₁) = mkPlane 0 (-β)
    rw [hsub, map_smul, hLb1]; apply plane_ext <;> simp
  have hAp3 : A p₃ = mkPlane 0 (1 - β) := by
    have hsub : -O + p₃ = (1 - β) • w₃ := by
      dsimp [O, w₃]; apply plane_ext <;> simp <;> ring
    change L (-O + p₃) = mkPlane 0 (1 - β)
    rw [hsub, map_smul, hLb1]; apply plane_ext <;> simp
  let T := convexHull ℝ {p₀, p₁, p₂} ∪ convexHull ℝ {p₀, p₂, p₃}
  have himgQ : A '' T = unitQuad α β := by
    dsimp [T]
    have hAconv : ∀ s : Set Plane, A '' convexHull ℝ s = convexHull ℝ (A '' s) := fun s =>
      A.toAffineMap.image_convexHull s
    rw [Set.image_union, hAconv, hAconv]
    have h1 : A '' {p₀, p₁, p₂} = {mkPlane (-α) 0, mkPlane 0 (-β), mkPlane (1 - α) 0} := by
      simp [Set.image_insert_eq, hAp0, hAp1, hAp2]
    have h2 : A '' {p₀, p₂, p₃} = {mkPlane (-α) 0, mkPlane (1 - α) 0, mkPlane 0 (1 - β)} := by
      simp [Set.image_insert_eq, hAp0, hAp2, hAp3]
    rw [h1, h2]
    ext q; exact (mem_unitQuad_iff_tri α hβ0 hβ1 q).symm
  let v : ℤ × ℤ × Bool → Plane := fun i =>
    if i.2.2 then mkPlane (i.1 + 1 - α : ℝ) (i.2.1 + 1 - β : ℝ) else mkPlane (i.1 : ℝ) (i.2.1 : ℝ)
  let tileU i : Set Plane := (fun x => (if i.2.2 then -x else x) + v i) '' unitQuad α β
  have hmem_tileU : ∀ i q, q ∈ tileU i ↔
      if i.2.2 then
        (-β) ≤ (i.2.1 + 1 - β : ℝ) - q 1 ∧
        (i.2.1 + 1 - β : ℝ) - q 1 ≤ 1 - β ∧
        (-α) * qFac β ((i.2.1 + 1 - β : ℝ) - q 1) ≤ (i.1 + 1 - α : ℝ) - q 0 ∧
        (i.1 + 1 - α : ℝ) - q 0 ≤ (1 - α) * qFac β ((i.2.1 + 1 - β : ℝ) - q 1)
      else
        (-β) ≤ q 1 - i.2.1 ∧
        q 1 - i.2.1 ≤ 1 - β ∧
        (-α) * qFac β (q 1 - i.2.1) ≤ q 0 - i.1 ∧
        q 0 - i.1 ≤ (1 - α) * qFac β (q 1 - i.2.1) := by
    intro ⟨m, n, bflag⟩ q
    cases bflag with
    | false =>
      simp only [tileU, v, Bool.false_eq_true, ↓reduceIte, Set.mem_image, unitQuad, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [PiLp.add_apply, mkPlane_zero, mkPlane_one] using hx
      · intro hq
        refine ⟨q - mkPlane m n, by simpa [PiLp.sub_apply, mkPlane_zero, mkPlane_one] using hq,
          sub_add_cancel _ _⟩
    | true =>
      simp only [tileU, v, ↓reduceIte, Set.mem_image, unitQuad, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨by simp [PiLp.add_apply, PiLp.neg_apply]; linarith [hx.1],
                by simp [PiLp.add_apply, PiLp.neg_apply]; linarith [hx.2.1],
                ?_, ?_⟩
        · have he1 : (n + 1 - β : ℝ) - (-x 1 + (n + 1 - β)) = x 1 := by ring
          have he0 : (m + 1 - α : ℝ) - (-x 0 + (m + 1 - α)) = x 0 := by ring
          simpa [PiLp.add_apply, PiLp.neg_apply, he1, he0] using hx.2.2.1
        · have he1 : (n + 1 - β : ℝ) - (-x 1 + (n + 1 - β)) = x 1 := by ring
          have he0 : (m + 1 - α : ℝ) - (-x 0 + (m + 1 - α)) = x 0 := by ring
          simpa [PiLp.add_apply, PiLp.neg_apply, he1, he0] using hx.2.2.2
      · intro hq
        refine ⟨mkPlane (m + 1 - α) (n + 1 - β) - q,
          by simpa [PiLp.sub_apply, mkPlane_zero, mkPlane_one] using hq,
          by apply plane_ext <;> simp⟩
  have hcovU : (⋃ i, tileU i) = Set.univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let n : ℤ := ⌊q 1 + β⌋
    let t : ℝ := q 1 - n
    have ht0 : -β ≤ t := by have := Int.floor_le (q 1 + β); dsimp [t, n]; linarith
    have ht1 : t < 1 - β := by have := Int.lt_floor_add_one (q 1 + β); dsimp [t, n]; linarith
    let u : ℝ := qFac β t
    let m : ℤ := ⌊q 0 + α * u⌋
    have hm0 : (m : ℝ) ≤ q 0 + α * u := Int.floor_le _
    have hm1 : q 0 + α * u < (m : ℝ) + 1 := Int.lt_floor_add_one _
    by_cases hs : q 0 - m ≤ (1 - α) * u
    · exact ⟨(m, n, false), (hmem_tileU (m, n, false) q).mpr ⟨ht0, ht1.le, by linarith, hs⟩⟩
    · have hs' : (1 - α) * u < q 0 - m := lt_of_not_ge hs
      by_cases ht_nn : 0 ≤ t
      · refine ⟨(m, n, true), (hmem_tileU (m, n, true) q).mpr ?_⟩
        dsimp only [↓reduceIte]
        have hcomp : qFac β ((n + 1 - β : ℝ) - q 1) = 1 - u := by
          have : (n + 1 - β : ℝ) - q 1 = 1 - β - t := by dsimp [t]; ring
          rw [this, qFac_complement_nonneg hβ0 hβ1 ht_nn ht1.le]
        rw [hcomp]
        exact ⟨by dsimp [t] at ht1; linarith, by dsimp [t] at ht_nn; linarith,
          by linarith, by linarith⟩
      · refine ⟨(m, n - 1, true), (hmem_tileU (m, n - 1, true) q).mpr ?_⟩
        dsimp only [↓reduceIte]
        have hcomp : qFac β (((n - 1 : ℤ) : ℝ) + 1 - β - q 1) = 1 - u := by
          have : (((n - 1 : ℤ) : ℝ) + 1 - β - q 1) = -β - t := by push_cast; dsimp [t]; ring
          rw [this, qFac_complement_neg hβ0 hβ1 ht0 (lt_of_not_ge ht_nn)]
        rw [hcomp]
        exact ⟨by push_cast; dsimp [t] at ht_nn; linarith,
          by push_cast; dsimp [t] at ht0; linarith, by linarith, by linarith⟩
  have hint_sub : ∀ i q, q ∈ interior (tileU i) →
      if i.2.2 then
        (-β) < (i.2.1 + 1 - β : ℝ) - q 1 ∧
        (i.2.1 + 1 - β : ℝ) - q 1 < 1 - β ∧
        (-α) * qFac β ((i.2.1 + 1 - β : ℝ) - q 1) < (i.1 + 1 - α : ℝ) - q 0 ∧
        (i.1 + 1 - α : ℝ) - q 0 < (1 - α) * qFac β ((i.2.1 + 1 - β : ℝ) - q 1)
      else
        (-β) < q 1 - i.2.1 ∧
        q 1 - i.2.1 < 1 - β ∧
        (-α) * qFac β (q 1 - i.2.1) < q 0 - i.1 ∧
        q 0 - i.1 < (1 - α) * qFac β (q 1 - i.2.1) := by
    intro ⟨m, n, bflag⟩ q hq
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
    have hd : |r / 4| < r / 2 := by rw [abs_of_pos (by linarith)]; linarith
    have hdn : |-(r / 4)| < r / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have h0b : |(0 : ℝ)| < r / 2 := by simp; linarith
    cases bflag with
    | false =>
      have hL := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem hdn h0b hr))
      have hR := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem hd h0b hr))
      have hD := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem h0b hdn hr))
      have hU := (hmem_tileU (m, n, false) _).mp (hball (mkPlane_ball_mem h0b hd hr))
      simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, mkPlane_zero, mkPlane_one, add_zero] at hL hR hD hU ⊢
      exact ⟨by linarith [hD.1], by linarith [hU.2.1], by linarith [hL.2.2.1], by linarith [hR.2.2.2]⟩
    | true =>
      have hL := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem hdn h0b hr))
      have hR := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem hd h0b hr))
      have hD := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem h0b hdn hr))
      have hU := (hmem_tileU (m, n, true) _).mp (hball (mkPlane_ball_mem h0b hd hr))
      simp only [↓reduceIte, PiLp.add_apply, mkPlane_zero, mkPlane_one, add_zero] at hL hR hD hU ⊢
      exact ⟨by linarith [hU.1], by linarith [hD.2.1], by linarith [hR.2.2.1], by linarith [hL.2.2.2]⟩
  have hdisjU : Pairwise fun i j => Disjoint (interior (tileU i)) (interior (tileU j)) := by
    intro ⟨m₁, n₁, b₁⟩ ⟨m₂, n₂, b₂⟩ hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    have hi := hint_sub (m₁, n₁, b₁) q hqi
    have hj := hint_sub (m₂, n₂, b₂) q hqj
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi hj
      have hn : n₁ = n₂ := by
        have h1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
        have h2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
        omega
      subst hn
      have hu : qFac β (q 1 - n₁) ≤ 1 := qFac_le_one hβ0 hβ1
      have hup : 0 < qFac β (q 1 - n₁) := qFac_pos hβ0 hβ1 hi.1 hi.2.1
      have hm : m₁ = m₂ := by
        have h1 : m₁ < m₂ + 1 := by exact_mod_cast (by nlinarith [hi.2.2.1, hj.2.2.2] : (m₁ : ℝ) < (m₂ : ℝ) + 1)
        have h2 : m₂ < m₁ + 1 := by exact_mod_cast (by nlinarith [hj.2.2.1, hi.2.2.2] : (m₂ : ℝ) < (m₁ : ℝ) + 1)
        omega
      subst hm; exact hij rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi hj
      let t := q 1 - n₁
      have ht0 : -β < t := hi.1
      have ht1 : t < 1 - β := hi.2.1
      have ht_ne : t ≠ 0 := by
        intro hz
        have hq1 : q 1 = n₁ := by dsimp [t] at hz; linarith
        rw [hq1] at hj
        have h1 : (n₂ : ℝ) < (n₁ : ℝ) := by linarith [hj.2.1]
        have h2 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by linarith [hj.1]
        have h1' : n₂ < n₁ := by exact_mod_cast h1
        have h2' : n₁ < n₂ + 1 := by exact_mod_cast h2
        omega
      by_cases ht_pos : 0 < t
      · have hn : n₂ = n₁ := by
          have h1 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by dsimp [t] at ht1; linarith [hj.2.1]
          have h2 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by dsimp [t] at ht_pos; linarith [hj.1]
          have h1' : n₂ < n₁ + 1 := by exact_mod_cast h1
          have h2' : n₁ < n₂ + 1 := by exact_mod_cast h2
          omega
        subst hn
        have hcomp : qFac β ((n₂ + 1 - β : ℝ) - q 1) = 1 - qFac β t := by
          have : (n₂ + 1 - β : ℝ) - q 1 = 1 - β - t := by dsimp [t]; ring
          rw [this, qFac_complement_nonneg hβ0 hβ1 ht_pos.le ht1.le]
        rw [hcomp] at hj
        have hm1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by linarith [hi.2.2.1, hj.2.2.1]
        have hm2 : (m₂ : ℝ) < (m₁ : ℝ) := by linarith [hi.2.2.2, hj.2.2.2]
        have h1' : m₁ < m₂ + 1 := by exact_mod_cast hm1
        have h2' : m₂ < m₁ := by exact_mod_cast hm2
        omega
      · have ht_neg : t < 0 := lt_of_le_of_ne (le_of_not_gt ht_pos) ht_ne
        have hn : n₂ = n₁ - 1 := by
          have h1 : (n₂ : ℝ) < (n₁ : ℝ) := by dsimp [t] at ht_neg; linarith [hj.2.1]
          have h2 : (n₁ : ℝ) - 1 < (n₂ : ℝ) + 1 := by dsimp [t] at ht0; linarith [hj.1]
          have h1' : n₂ < n₁ := by exact_mod_cast h1
          have h2' : n₁ - 1 < n₂ + 1 := by exact_mod_cast h2
          omega
        subst hn
        have hcomp : qFac β (((n₁ - 1 : ℤ) : ℝ) + 1 - β - q 1) = 1 - qFac β t := by
          have : (((n₁ - 1 : ℤ) : ℝ) + 1 - β - q 1) = -β - t := by push_cast; dsimp [t]; ring
          rw [this, qFac_complement_neg hβ0 hβ1 ht0.le ht_neg]
        rw [hcomp] at hj
        have hm1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by linarith [hi.2.2.1, hj.2.2.1]
        have hm2 : (m₂ : ℝ) < (m₁ : ℝ) := by linarith [hi.2.2.2, hj.2.2.2]
        have h1' : m₁ < m₂ + 1 := by exact_mod_cast hm1
        have h2' : m₂ < m₁ := by exact_mod_cast hm2
        omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi hj
      let t := q 1 - n₂
      have ht0 : -β < t := hj.1
      have ht1 : t < 1 - β := hj.2.1
      have ht_ne : t ≠ 0 := by
        intro hz
        have hq1 : q 1 = n₂ := by dsimp [t] at hz; linarith
        rw [hq1] at hi
        have h1 : (n₁ : ℝ) < (n₂ : ℝ) := by linarith [hi.2.1]
        have h2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by linarith [hi.1]
        have h1' : n₁ < n₂ := by exact_mod_cast h1
        have h2' : n₂ < n₁ + 1 := by exact_mod_cast h2
        omega
      by_cases ht_pos : 0 < t
      · have hn : n₁ = n₂ := by
          have h1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by dsimp [t] at ht1; linarith [hi.2.1]
          have h2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by dsimp [t] at ht_pos; linarith [hi.1]
          have h1' : n₁ < n₂ + 1 := by exact_mod_cast h1
          have h2' : n₂ < n₁ + 1 := by exact_mod_cast h2
          omega
        subst hn
        have hcomp : qFac β ((n₁ + 1 - β : ℝ) - q 1) = 1 - qFac β t := by
          have : (n₁ + 1 - β : ℝ) - q 1 = 1 - β - t := by dsimp [t]; ring
          rw [this, qFac_complement_nonneg hβ0 hβ1 ht_pos.le ht1.le]
        rw [hcomp] at hi
        have hm1 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by linarith [hj.2.2.1, hi.2.2.1]
        have hm2 : (m₁ : ℝ) < (m₂ : ℝ) := by linarith [hj.2.2.2, hi.2.2.2]
        have h1' : m₂ < m₁ + 1 := by exact_mod_cast hm1
        have h2' : m₁ < m₂ := by exact_mod_cast hm2
        omega
      · have ht_neg : t < 0 := lt_of_le_of_ne (le_of_not_gt ht_pos) ht_ne
        have hn : n₁ = n₂ - 1 := by
          have h1 : (n₁ : ℝ) < (n₂ : ℝ) := by dsimp [t] at ht_neg; linarith [hi.2.1]
          have h2 : (n₂ : ℝ) - 1 < (n₁ : ℝ) + 1 := by dsimp [t] at ht0; linarith [hi.1]
          have h1' : n₁ < n₂ := by exact_mod_cast h1
          have h2' : n₂ - 1 < n₁ + 1 := by exact_mod_cast h2
          omega
        subst hn
        have hcomp : qFac β (((n₂ - 1 : ℤ) : ℝ) + 1 - β - q 1) = 1 - qFac β t := by
          have : (((n₂ - 1 : ℤ) : ℝ) + 1 - β - q 1) = -β - t := by push_cast; dsimp [t]; ring
          rw [this, qFac_complement_neg hβ0 hβ1 ht0.le ht_neg]
        rw [hcomp] at hi
        have hm1 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by linarith [hj.2.2.1, hi.2.2.1]
        have hm2 : (m₁ : ℝ) < (m₂ : ℝ) := by linarith [hj.2.2.2, hi.2.2.2]
        have h1' : m₂ < m₁ + 1 := by exact_mod_cast hm1
        have h2' : m₁ < m₂ := by exact_mod_cast hm2
        omega
    · simp only [↓reduceIte] at hi hj
      have hn : n₁ = n₂ := by
        have h1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
        have h2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
        omega
      subst hn
      have hu : qFac β ((n₁ + 1 - β : ℝ) - q 1) ≤ 1 := qFac_le_one hβ0 hβ1
      have hup : 0 < qFac β ((n₁ + 1 - β : ℝ) - q 1) := qFac_pos hβ0 hβ1 hi.1 hi.2.1
      have hm : m₁ = m₂ := by
        have h1 : m₁ < m₂ + 1 := by exact_mod_cast (by nlinarith [hi.2.2.2, hj.2.2.1] : (m₁ : ℝ) < (m₂ : ℝ) + 1)
        have h2 : m₂ < m₁ + 1 := by exact_mod_cast (by nlinarith [hj.2.2.2, hi.2.2.1] : (m₂ : ℝ) < (m₁ : ℝ) + 1)
        omega
      subst hm; exact hij rfl
  have hlocU : LocallyFinite tileU := by
    intro q
    refine ⟨Metric.ball q 1, Metric.ball_mem_nhds q one_pos, ?_⟩
    let M : ℤ := ⌈|q 0| + 2 * |α| + 4⌉
    let N : ℤ := ⌈|q 1| + 4⌉
    refine (Set.Finite.prod (Set.finite_Icc (-M) M)
      (Set.Finite.prod (Set.finite_Icc (-N) N) Set.finite_univ)).subset ?_
    rintro ⟨m, n, bflag⟩ ⟨y, hyU, hyB⟩
    have hc0 : |y 0 - q 0| < 1 := by
      calc |y 0 - q 0| = ‖(y - q) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - q‖ := PiLp.norm_apply_le _ 0
        _ = dist y q := (dist_eq_norm y q).symm
        _ < 1 := hyB
    have hc1 : |y 1 - q 1| < 1 := by
      calc |y 1 - q 1| = ‖(y - q) 1‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - q‖ := PiLp.norm_apply_le _ 1
        _ = dist y q := (dist_eq_norm y q).symm
        _ < 1 := hyB
    have hy := (hmem_tileU (m, n, bflag) y).mp hyU
    rw [abs_lt] at hc0 hc1
    have hmb : |(m : ℝ)| ≤ |q 0| + 2 * |α| + 4 := by
      cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
      · have hu0 := qFac_nonneg hβ0 hβ1 hy.1 hy.2.1
        have hu1 := qFac_le_one hβ0 hβ1 (t := y 1 - n)
        have ha1 : |α * qFac β (y 1 - n)| ≤ |α| := by
          rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right (abs_nonneg α) hu1
        rw [abs_le] at ha1 ⊢
        constructor <;> linarith [hy.2.2.1, hy.2.2.2, ha1.1, ha1.2, hc0.1, hc0.2, hu0, hu1, le_abs_self (q 0), neg_abs_le (q 0), le_abs_self α, neg_abs_le α]
      · have hu0 := qFac_nonneg hβ0 hβ1 hy.1 hy.2.1
        have hu1 := qFac_le_one hβ0 hβ1 (t := (n + 1 - β : ℝ) - y 1)
        have ha1 : |α * qFac β ((n + 1 - β : ℝ) - y 1)| ≤ |α| := by
          rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right (abs_nonneg α) hu1
        rw [abs_le] at ha1 ⊢
        constructor <;> linarith [hy.2.2.1, hy.2.2.2, ha1.1, ha1.2, hc0.1, hc0.2, hu0, hu1, le_abs_self (q 0), neg_abs_le (q 0), le_abs_self α, neg_abs_le α]
    have hnb : |(n : ℝ)| ≤ |q 1| + 4 := by
      cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;>
        rw [abs_le] <;> constructor <;>
        linarith [hy.1, hy.2.1, le_abs_self (q 1), neg_abs_le (q 1)]
    rw [abs_le] at hmb hnb
    exact ⟨⟨by exact_mod_cast (neg_le_neg (Int.le_ceil _)).trans hmb.1,
            by exact_mod_cast hmb.2.trans (Int.le_ceil _)⟩,
           ⟨by exact_mod_cast (neg_le_neg (Int.le_ceil _)).trans hnb.1,
            by exact_mod_cast hnb.2.trans (Int.le_ceil _)⟩, trivial⟩
  have hBT : A.symm '' unitQuad α β = T := by
    rw [← himgQ]; ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [A.symm_apply_apply]
    · intro hx; exact ⟨A x, ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩
  have hpull := pullback_halfTurn_tiling A.symm hBT hcovU hdisjU hlocU
  have hTint : (interior T).Nonempty := by
    have hUint : (interior (unitQuad α β)).Nonempty := by
      refine ⟨mkPlane ((1 - 2 * α) / 4) ((1 - β) / 2),
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
      let r := min ((1 - β) / (8 * (|α| + 1))) (1 / 8)
      have hr : 0 < r := lt_min (div_pos (by linarith) (by positivity)) (by norm_num)
      refine ⟨r, hr, fun q hq => ?_⟩
      have h0 : |q 0 - (1 - 2 * α) / 4| < r := by
        calc |q 0 - (1 - 2 * α) / 4| = ‖(q - mkPlane ((1 - 2 * α) / 4) ((1 - β) / 2)) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖q - mkPlane ((1 - 2 * α) / 4) ((1 - β) / 2)‖ := PiLp.norm_apply_le _ 0
          _ = dist q _ := (dist_eq_norm _ _).symm
          _ < r := hq
      have h1 : |q 1 - (1 - β) / 2| < r := by
        calc |q 1 - (1 - β) / 2| = ‖(q - mkPlane ((1 - 2 * α) / 4) ((1 - β) / 2)) 1‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖q - mkPlane ((1 - 2 * α) / 4) ((1 - β) / 2)‖ := PiLp.norm_apply_le _ 1
          _ = dist q _ := (dist_eq_norm _ _).symm
          _ < r := hq
      have hr1 : r * (|α| + 1) ≤ (1 - β) / 8 := by
        have hmin : r ≤ (1 - β) / (8 * (|α| + 1)) := min_le_left _ _
        have hmul := (le_div_iff₀ (show 0 < 8 * (|α| + 1) by positivity)).mp hmin
        linarith
      have hr2 : r ≤ 1 / 8 := min_le_right _ _
      have hr_y : r ≤ (1 - β) / 8 := by
        have : r ≤ r * (|α| + 1) := le_mul_of_one_le_right hr.le (by linarith [abs_nonneg α])
        linarith [this, hr1]
      rw [abs_lt] at h0 h1
      have hq1p : 0 < q 1 := by linarith [h1.1, hr_y]
      have hq1l : q 1 < 1 - β := by linarith [h1.2, hr_y]
      have hd_u : |qFac β (q 1) - 1 / 2| * (|α| + 1) ≤ 1 / 8 := by
        unfold qFac
        rw [if_pos hq1p.le]
        have heq : 1 - q 1 / (1 - β) - 1 / 2 = -(q 1 - (1 - β) / 2) / (1 - β) := by
          field_simp [show 1 - β ≠ 0 by linarith]; ring
        rw [heq, abs_div, abs_neg, abs_of_pos (show 0 < 1 - β by linarith)]
        have hlt : |q 1 - (1 - β) / 2| < r := by rw [abs_lt]; exact h1
        rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 1 - β by linarith)]
        have h1' : |q 1 - (1 - β) / 2| * (|α| + 1) ≤ r * (|α| + 1) :=
          mul_le_mul_of_nonneg_right hlt.le (by positivity)
        linarith [h1', hr1]
      have hα_du : |α * (qFac β (q 1) - 1 / 2)| ≤ 1 / 8 := by
        rw [abs_mul]
        have hmul : |α| * |qFac β (q 1) - 1 / 2| ≤ (|α| + 1) * |qFac β (q 1) - 1 / 2| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith [hmul, hd_u]
      have h1α_du : |(1 - α) * (qFac β (q 1) - 1 / 2)| ≤ 1 / 8 := by
        rw [abs_mul]
        have habs : |1 - α| ≤ |α| + 1 := by
          calc |1 - α| ≤ |1| + |α| := abs_sub _ _
            _ = |α| + 1 := by simp [add_comm]
        have hmul : |1 - α| * |qFac β (q 1) - 1 / 2| ≤ (|α| + 1) * |qFac β (q 1) - 1 / 2| :=
          mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        linarith [hmul, hd_u]
      have hq0_err : |q 0 - (1 - 2 * α) / 4| ≤ 1 / 8 := by
        have := (abs_lt.mpr h0).le
        exact le_trans this hr2
      rw [abs_le] at hα_du h1α_du hq0_err
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have him : A.symm '' interior (unitQuad α β) = interior T := by
      rw [← hBT]
      exact A.symm.toHomeomorphOfFiniteDimensional.image_interior (unitQuad α β)
    rw [← him]
    exact hUint.image _
  have hTbdd : Bornology.IsBounded T := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)]
    let R := max (max ‖p₀‖ ‖p₁‖) (max ‖p₂‖ ‖p₃‖)
    refine ⟨R, Set.union_subset (convexHull_min ?_ (convex_closedBall 0 R)) (convexHull_min ?_ (convex_closedBall 0 R))⟩
    · rintro x (rfl | rfl | rfl) <;> rw [Metric.mem_closedBall, dist_zero_right]
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
    · rintro x (rfl | rfl | rfl) <;> rw [Metric.mem_closedBall, dist_zero_right]
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
  let VU : Finset Plane :=
    {mkPlane 0 (-β), mkPlane 0 (1 - β)} ∪
    (if 0 < α then {mkPlane (-α) 0} else ∅) ∪
    (if α < 1 then {mkPlane (1 - α) 0} else ∅)
  have hVext : Set.extremePoints ℝ T = ((VU.image A.symm) : Set Plane) := by
    rw [← hBT, ← affineEquiv_image_extremePoints A.symm (unitQuad α β), extremePoints_unitQuad α hβ0 hβ1]
    exact (Finset.coe_image (f := A.symm) (s := VU)).symm
  have hVncol : ∃ x ∈ VU.image A.symm, ∃ y ∈ VU.image A.symm, x 1 ≠ y 1 := by
    have hq1_mem : mkPlane 0 (-β) ∈ VU := by simp [VU]
    have hq3_mem : mkPlane 0 (1 - β) ∈ VU := by simp [VU]
    by_cases hα : 0 < α
    · refine exists_vert_diff_of_affineEquiv A.symm
        ⟨mkPlane 0 (-β), hq1_mem, mkPlane 0 (1 - β), hq3_mem,
          mkPlane (-α) 0, by simp [VU, hα], ?_⟩
      simp only [det2, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
      nlinarith
    · have hα1 : α < 1 := by linarith
      refine exists_vert_diff_of_affineEquiv A.symm
        ⟨mkPlane 0 (-β), hq1_mem, mkPlane 0 (1 - β), hq3_mem,
          mkPlane (1 - α) 0, by simp [VU, hα1], ?_⟩
      simp only [det2, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
      nlinarith
  exact notRigid_of_halfTurn_tiling hTbdd hTint hVext hVncol hpull.1 hpull.2.1 hpull.2.2

theorem OMA.solution : type_of% @OMA.S_mo_403149.main :=
  ⟨plane_notRigid_triangle, plane_notRigid_quad⟩
