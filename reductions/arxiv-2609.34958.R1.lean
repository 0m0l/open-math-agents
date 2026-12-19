import OMAStatements.S_arxiv_2609_34958

-- Reduction arxiv-2609.34958.R1 of Theorem 1.3 (improved Sobolev quotient on S^n under the barycenter constraint)
-- Credit: @dynamicwebpaige
--
-- We establish reusable measure-theoretic and analytic infrastructure on the unit sphere S^n:
--   * `surface n` is a finite, nonzero, open-positive measure invariant under O(n+1) and antipode;
--   * exact second moments of coordinates on S^n (`∫ x_i^2 = |S^n| / (n + 1)`);
--   * Hölder/Jensen nonnegativity of the Sobolev `defect u` for all `u ∈ L^{2^*}(S^n)` (`n ≥ 3`),
--     with strict positivity whenever `|u|` is not a.e. constant (in particular for nonconstant continuous `|u|`);
--   * scale invariance of `SobolevGraph`, `defect`, and the zero-barycenter constraint.
--
-- Using scale normalization to unit `L^{2^*}`-average (`∫ |u|^{2^*} = |S^n|`), we reduce
-- `main` cleanly to two logically necessary, non-vacuous hypotheses:
--   * `H1`: nonemptiness of `quotients n` for all `n ≥ 5` (so `sInf (quotients n)` is a genuine infimum);
--   * `H2`: uniform normalized spectral gap on `W^{1,2}(S^n)` under the unit-average and zero-barycenter constraints.

open MeasureTheory
open scoped ContDiff ENNReal Pointwise

namespace OMA.R_arxiv_2609_34958_R1

open OMA.S_arxiv_2609_34958

lemma surface_isFiniteMeasure (n : ℕ) : IsFiniteMeasure (surface n) := by
  unfold surface
  infer_instance

lemma surface_isOpenPosMeasure (n : ℕ) : (surface n).IsOpenPosMeasure := by
  unfold surface
  infer_instance

lemma surface_ne_zero (n : ℕ) : surface n ≠ 0 := by
  unfold surface
  exact Measure.toSphere_ne_zero (volume : Measure (Space n))

lemma surface_univ_ne_top (n : ℕ) : (surface n) Set.univ ≠ ⊤ :=
  @measure_ne_top _ _ (surface n) (surface_isFiniteMeasure n) Set.univ

lemma surface_univ_pos (n : ℕ) : 0 < ((surface n) Set.univ).toReal := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hne : (surface n) Set.univ ≠ 0 := by
    intro h
    exact surface_ne_zero n (Measure.measure_univ_eq_zero.mp h)
  exact ENNReal.toReal_pos hne (surface_univ_ne_top n)

lemma sphere_mem_map_linearIsometryEquiv {n : ℕ} (L : Space n ≃ₗᵢ[ℝ] Space n) (x : Sphere n) :
    L x.val ∈ Metric.sphere (0 : Space n) 1 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  rw [mem_sphere_zero_iff_norm, L.norm_map, hx]

lemma sphere_mem_neg {n : ℕ} (x : Sphere n) :
    -x.val ∈ Metric.sphere (0 : Space n) 1 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  rw [mem_sphere_zero_iff_norm, norm_neg, hx]

/-- Every orthogonal transformation `L ∈ O(n+1)` preserves the spherical surface measure `surface n`. -/
lemma measurePreserving_linearIsometryEquiv {n : ℕ} (L : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving
      (fun x : Sphere n => (⟨L x.val, sphere_mem_map_linearIsometryEquiv L x⟩ : Sphere n))
      (surface n) (surface n) := by
  let e : Sphere n ≃ₜ Sphere n :=
    { toFun := fun x => ⟨L x.val, sphere_mem_map_linearIsometryEquiv L x⟩
      invFun := fun x => ⟨L.symm x.val, sphere_mem_map_linearIsometryEquiv L.symm x⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp
      continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  change Measure.map e (surface n) s = surface n s
  rw [Measure.map_apply e.continuous.measurable hs]
  have hs' : MeasurableSet (e ⁻¹' s) := e.continuous.measurable hs
  unfold surface
  rw [Measure.toSphere_apply' _ hs', Measure.toSphere_apply' _ hs]
  congr 1
  have hpre :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' (e ⁻¹' s)) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' s)) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r, hr, L x.val, ⟨e x, hx, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hy⟩
      refine ⟨r, hr, (e.symm z).val, ⟨e.symm z, ?_, rfl⟩, ?_⟩
      · simpa using hz
      · apply L.injective
        simpa [e, map_smul] using hy
  rw [hpre]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' s)) := by
    have h1 : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' s) =
        (Subtype.val : ({(0 : Space n)}ᶜ : Set (Space n)) → Space n) ''
          (homeomorphUnitSphereProd (Space n) ⁻¹' (s ×ˢ Set.Iio ⟨1, Set.mem_Ioi.2 one_pos⟩)) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_Iio, Set.mem_smul]
      constructor
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
        have hr0 : (0 : ℝ) < r := hr.1
        have hx1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
        have hnorm : ‖r • x.val‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hx1, mul_one]
        have hne : r • x.val ≠ 0 := by
          intro h0
          have hn : ‖r • x.val‖ = 0 := by simp [h0]
          linarith
        refine ⟨⟨r • x.val, hne⟩, ⟨?_, ?_⟩, rfl⟩
        · have hfst : (homeomorphUnitSphereProd (Space n) ⟨r • x.val, hne⟩).1 = x := by
            ext1
            simp [homeomorphUnitSphereProd, hnorm, smul_smul, inv_mul_cancel₀ hr0.ne']
          rwa [hfst]
        · show (homeomorphUnitSphereProd (Space n) ⟨r • x.val, hne⟩).2.val < 1
          simpa [homeomorphUnitSphereProd, hnorm] using hr.2
      · rintro ⟨⟨y, hy⟩, ⟨hy1, hy2⟩, rfl⟩
        have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        refine ⟨‖y‖, ⟨hpos, ?_⟩, (homeomorphUnitSphereProd (Space n) ⟨y, hy⟩).1.val,
          ⟨(homeomorphUnitSphereProd (Space n) ⟨y, hy⟩).1, hy1, rfl⟩, ?_⟩
        · have hy2' : ((homeomorphUnitSphereProd (Space n) ⟨y, hy⟩).2 : ℝ) < 1 := hy2
          rwa [homeomorphUnitSphereProd_apply_snd_coe] at hy2'
        · simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ hpos.ne']
    rw [h1]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd (Space n)).measurable (hs.prod measurableSet_Iio))
  exact hL.measure_preimage hmeas.nullMeasurableSet

/-- The antipodal map `x ↦ -x` on `S^n` preserves `surface n`. -/
lemma measurePreserving_antipode (n : ℕ) :
    MeasurePreserving
      (fun x : Sphere n => (⟨-x.val, sphere_mem_neg x⟩ : Sphere n))
      (surface n) (surface n) := by
  simpa using measurePreserving_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := Space n))

/-- Any antipodally odd function on `S^n` has vanishing integral with respect to `surface n`. -/
lemma integral_odd_eq_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Sphere n → E}
    (hodd : ∀ x : Sphere n, φ ⟨-x.val, sphere_mem_neg x⟩ = -φ x) :
    ∫ x : Sphere n, φ x ∂(surface n) = 0 := by
  let a : Sphere n ≃ᵐ Sphere n :=
    { toFun := fun x => ⟨-x.val, sphere_mem_neg x⟩
      invFun := fun x => ⟨-x.val, sphere_mem_neg x⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp
      measurable_toFun := (continuous_subtype_val.neg.subtype_mk _).measurable
      measurable_invFun := (continuous_subtype_val.neg.subtype_mk _).measurable }
  have hmp : MeasurePreserving a (surface n) (surface n) := measurePreserving_antipode n
  have h1 : ∫ x : Sphere n, φ (a x) ∂(surface n) = ∫ x : Sphere n, φ x ∂(surface n) :=
    hmp.integral_comp' φ
  have h2 : ∫ x : Sphere n, φ (a x) ∂(surface n) = -∫ x : Sphere n, φ x ∂(surface n) := by
    rw [show (fun x : Sphere n => φ (a x)) = (fun x : Sphere n => -φ x) from funext hodd,
      integral_neg]
  have h3 : (2 : ℝ) • ∫ x : Sphere n, φ x ∂(surface n) = 0 := by
    rw [two_smul]
    calc
      (∫ x : Sphere n, φ x ∂(surface n)) + ∫ x : Sphere n, φ x ∂(surface n)
          = (∫ x : Sphere n, φ x ∂(surface n)) + -∫ x : Sphere n, φ x ∂(surface n) := by
            conv_rhs => rw [← h2, h1]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Every coordinate function has identical second moment `|S^n| / (n + 1)` on `S^n`. -/
lemma integral_coord_sq (n : ℕ) (i : Fin (n + 1)) :
    ∫ x : Sphere n, (x.val i) ^ 2 ∂(surface n) = ((surface n) Set.univ).toReal / ((n : ℝ) + 1) := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hEq : ∀ j : Fin (n + 1),
      ∫ x : Sphere n, (x.val j) ^ 2 ∂(surface n) =
        ∫ x : Sphere n, (x.val i) ^ 2 ∂(surface n) := by
    intro j
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i j
    let L : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    let e : Sphere n ≃ᵐ Sphere n :=
      { toFun := fun x => ⟨L x.val, sphere_mem_map_linearIsometryEquiv L x⟩
        invFun := fun x => ⟨L.symm x.val, sphere_mem_map_linearIsometryEquiv L.symm x⟩
        left_inv := fun x => by ext; simp
        right_inv := fun x => by ext; simp
        measurable_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
        measurable_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable }
    have hmp : MeasurePreserving e (surface n) (surface n) :=
      measurePreserving_linearIsometryEquiv L
    have hcomp := hmp.integral_comp' (fun x : Sphere n => (x.val j) ^ 2)
    have hpt : ∀ x : Sphere n, ((e x).val j) ^ 2 = (x.val i) ^ 2 := by
      intro x
      have : (L x.val) j = x.val (σ.symm j) := by
        simp [L, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [show (e x).val j = (L x.val) j from rfl, this]
      simp [σ]
    simpa only [hpt] using hcomp.symm
  have hint : ∀ j : Fin (n + 1), Integrable (fun x : Sphere n => (x.val j) ^ 2) (surface n) := by
    intro j
    exact (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) j).comp
      continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum :
      (∑ j : Fin (n + 1), ∫ x : Sphere n, (x.val j) ^ 2 ∂(surface n)) =
        ((surface n) Set.univ).toReal := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
    have hone : ∀ x : Sphere n, (∑ j : Fin (n + 1), (x.val j) ^ 2) = 1 := by
      intro x
      have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
      have hsq : ‖x.val‖ ^ 2 = ∑ j : Fin (n + 1), (x.val j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      linarith [show ‖x.val‖ ^ 2 = 1 by rw [hx]; ring]
    simp_rw [hone]
    simp [Measure.real]
  have hconst :
      (∑ j : Fin (n + 1), ∫ x : Sphere n, (x.val j) ^ 2 ∂(surface n)) =
        ((n : ℝ) + 1) * ∫ x : Sphere n, (x.val i) ^ 2 ∂(surface n) := by
    simp_rw [hEq]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [eq_div_iff hn1.ne']
  linarith

lemma two_lt_exponent {n : ℕ} (hn : 3 ≤ n) : 2 < exponent n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold exponent
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma exponent_pos {n : ℕ} (hn : 3 ≤ n) : 0 < exponent n := by
  linarith [two_lt_exponent hn]

lemma two_div_add_two_div_exponent {n : ℕ} (hn : 3 ≤ n) :
    2 / (n : ℝ) + 2 / exponent n = 1 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold exponent
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
  ring

lemma denom_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 := by
  have hn' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma threshold_add_sobolev {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 2) / (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) +
      (n : ℝ) * ((n : ℝ) - 2) / 4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 / (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) := by
  have hd : (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 ≠ 0 := (denom_pos hn).ne'
  have h4d : 4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) ≠ 0 := mul_ne_zero (by norm_num) hd
  apply mul_right_cancel₀ h4d
  rw [add_mul, div_mul_cancel₀ _ h4d, div_mul_cancel₀ _ h4d]
  have h2 : (n : ℝ) * ((n : ℝ) - 2) / 4 * (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) =
      (n : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) := by ring
  rw [h2]
  ring

lemma integrable_sq_of_memLp_exponent {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n)) :
    Integrable (fun x : Sphere n => (u x) ^ 2) (surface n) := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (exponent n) := by
    have h2 : (2 : ℝ) ≤ exponent n := (two_lt_exponent hn).le
    simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2
  exact (hu.mono_exponent hle).integrable_sq

lemma integrable_rpow_exponent_of_memLp {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n)) :
    Integrable (fun x : Sphere n => |u x| ^ exponent n) (surface n) := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hp : 0 < exponent n := exponent_pos hn
  have h1 := hu.integrable_norm_rpow'
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using h1

lemma rpow_half_exponent_sq (n : ℕ) (t : ℝ) :
    (t ^ 2) ^ (exponent n / 2) = |t| ^ exponent n := by
  calc
    (t ^ 2) ^ (exponent n / 2) = (|t| ^ (2 : ℝ)) ^ (exponent n / 2) := by
      rw [← sq_abs, Real.rpow_two]
    _ = |t| ^ ((2 : ℝ) * (exponent n / 2)) := by
      rw [← Real.rpow_mul (abs_nonneg t)]
    _ = |t| ^ exponent n := by
      congr 1
      ring

/-- Hölder / Jensen nonnegativity of the Sobolev defect for every `u ∈ L^{2^*}(S^n)` (`n ≥ 3`). -/
lemma defect_nonneg {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n)) :
    0 ≤ defect u := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have : NeZero (surface n) := ⟨surface_ne_zero n⟩
  have hp2 : 2 < exponent n := two_lt_exponent hn
  have hq : 1 < exponent n / 2 := by linarith
  have hp : 0 < exponent n := by linarith
  have hV : 0 < ((surface n) Set.univ).toReal := surface_univ_pos n
  have hsq : Integrable (fun x : Sphere n => (u x) ^ 2) (surface n) :=
    integrable_sq_of_memLp_exponent hn hu
  have hrp : Integrable (fun x : Sphere n => |u x| ^ exponent n) (surface n) :=
    integrable_rpow_exponent_of_memLp hn hu
  have hrp' : Integrable ((fun t : ℝ => t ^ (exponent n / 2)) ∘ (fun x : Sphere n => (u x) ^ 2))
      (surface n) := by
    refine hrp.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (rpow_half_exponent_sq n (u x)).symm
  have hjensen := (convexOn_rpow hq.le).map_average_le
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
    isClosed_Ici
    (Filter.Eventually.of_forall fun x : Sphere n => sq_nonneg (u x))
    hsq hrp'
  have havg_eq :
      (⨍ x : Sphere n, ((u x) ^ 2) ^ (exponent n / 2) ∂(surface n)) =
        ((surface n) Set.univ).toReal⁻¹ * ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) := by
    rw [average_eq, smul_eq_mul, Measure.real_def]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => rpow_half_exponent_sq n (u x))
  have havg_sq :
      (⨍ x : Sphere n, (u x) ^ 2 ∂(surface n)) =
        ((surface n) Set.univ).toReal⁻¹ * ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) := by
    rw [average_eq, smul_eq_mul, Measure.real_def]
  rw [havg_sq, havg_eq] at hjensen
  have hA : 0 ≤ ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) :=
    integral_nonneg fun x => sq_nonneg (u x)
  have hB : 0 ≤ ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hV.le) hA) _)
    hjensen (by positivity : (0 : ℝ) ≤ 2 / exponent n)
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hV.le) hA),
    show (exponent n / 2) * (2 / exponent n) = 1 by field_simp [hp.ne'],
    Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hV.le) hB] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hV.le
  rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hmul
  have hVpow :
      ((surface n) Set.univ).toReal * (((surface n) Set.univ).toReal⁻¹) ^ (2 / exponent n) =
        ((surface n) Set.univ).toReal ^ (2 / (n : ℝ)) := by
    rw [Real.inv_rpow hV.le, ← Real.rpow_neg hV.le,
      ← Real.rpow_one_add' hV.le (by
        have hsum := two_div_add_two_div_exponent hn
        have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity])]
    congr 1
    linarith [two_div_add_two_div_exponent hn]
  rw [← mul_assoc, hVpow] at hmul
  unfold defect
  linarith

/-- Strict Jensen dichotomy for the Sobolev defect: for every `u ∈ L^{2^*}(S^n)` (`n ≥ 3`),
either `u^2` is a.e. constant or `0 < defect u`. -/
lemma ae_eq_const_or_defect_pos {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n)) :
    (fun x : Sphere n => (u x) ^ 2) =ᵐ[surface n]
        Function.const (Sphere n) (⨍ x : Sphere n, (u x) ^ 2 ∂(surface n)) ∨
      0 < defect u := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hp2 : 2 < exponent n := two_lt_exponent hn
  have hq : 1 < exponent n / 2 := by linarith
  have hp : 0 < exponent n := by linarith
  have hV : 0 < ((surface n) Set.univ).toReal := surface_univ_pos n
  have hsq : Integrable (fun x : Sphere n => (u x) ^ 2) (surface n) :=
    integrable_sq_of_memLp_exponent hn hu
  have hrp : Integrable (fun x : Sphere n => |u x| ^ exponent n) (surface n) :=
    integrable_rpow_exponent_of_memLp hn hu
  have hrp' : Integrable ((fun t : ℝ => t ^ (exponent n / 2)) ∘ (fun x : Sphere n => (u x) ^ 2))
      (surface n) := by
    refine hrp.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (rpow_half_exponent_sq n (u x)).symm
  refine ((strictConvexOn_rpow hq).ae_eq_const_or_map_average_lt
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
    isClosed_Ici
    (Filter.Eventually.of_forall fun x : Sphere n => sq_nonneg (u x))
    hsq hrp').imp_right fun hlt => ?_
  have havg_eq :
      (⨍ x : Sphere n, ((u x) ^ 2) ^ (exponent n / 2) ∂(surface n)) =
        ((surface n) Set.univ).toReal⁻¹ * ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) := by
    rw [average_eq, smul_eq_mul, Measure.real_def]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => rpow_half_exponent_sq n (u x))
  have havg_sq :
      (⨍ x : Sphere n, (u x) ^ 2 ∂(surface n)) =
        ((surface n) Set.univ).toReal⁻¹ * ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) := by
    rw [average_eq, smul_eq_mul, Measure.real_def]
  rw [havg_sq, havg_eq] at hlt
  have hA : 0 ≤ ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) :=
    integral_nonneg fun x => sq_nonneg (u x)
  have hB : 0 ≤ ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
  have hpow := Real.rpow_lt_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hV.le) hA) _)
    hlt (by positivity : (0 : ℝ) < 2 / exponent n)
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hV.le) hA),
    show (exponent n / 2) * (2 / exponent n) = 1 by field_simp [hp.ne'],
    Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hV.le) hB] at hpow
  have hmul := mul_lt_mul_of_pos_left hpow hV
  rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at hmul
  have hVpow :
      ((surface n) Set.univ).toReal * (((surface n) Set.univ).toReal⁻¹) ^ (2 / exponent n) =
        ((surface n) Set.univ).toReal ^ (2 / (n : ℝ)) := by
    rw [Real.inv_rpow hV.le, ← Real.rpow_neg hV.le,
      ← Real.rpow_one_add' hV.le (by
        have hsum := two_div_add_two_div_exponent hn
        have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity])]
    congr 1
    linarith [two_div_add_two_div_exponent hn]
  rw [← mul_assoc, hVpow] at hmul
  unfold defect
  linarith

/-- Any continuous function on `S^n` (`n ≥ 3`) whose modulus is nonconstant has strictly positive
Sobolev defect. -/
lemma defect_pos_of_continuous_nonconst_abs {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hcont : Continuous u) (hnc : ∃ x y : Sphere n, |u x| ≠ |u y|) :
    0 < defect u := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have : (surface n).IsOpenPosMeasure := surface_isOpenPosMeasure n
  have hu : MemLp u (ENNReal.ofReal (exponent n)) (surface n) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  rcases ae_eq_const_or_defect_pos hn hu with hae | hpos
  · exfalso
    have hcont_sq : Continuous (fun x : Sphere n => (u x) ^ 2) := hcont.pow 2
    have hconst_eq : ∀ x : Sphere n, (u x) ^ 2 = ⨍ z : Sphere n, (u z) ^ 2 ∂(surface n) := by
      have heq := (hcont_sq.ae_eq_iff_eq (surface n) continuous_const).mp hae
      intro x
      exact congr_fun heq x
    rcases hnc with ⟨x, y, hxy⟩
    have hsq_eq : (u x) ^ 2 = (u y) ^ 2 := by
      rw [hconst_eq x, hconst_eq y]
    rw [← sq_abs (u x), ← sq_abs (u y)] at hsq_eq
    have habs : |u x| = |u y| := by
      nlinarith [abs_nonneg (u x), abs_nonneg (u y)]
    exact hxy habs
  · exact hpos

lemma integral_rpow_exponent_pos_of_defect_pos {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hdef : 0 < defect u) :
    0 < ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) := by
  have hnonneg : 0 ≤ ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
  rcases hnonneg.lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have h2p : 0 < 2 / exponent n := by
      have := exponent_pos hn
      positivity
    have hsq : 0 ≤ ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) :=
      integral_nonneg fun x => sq_nonneg (u x)
    unfold defect at hdef
    rw [← hzero, Real.zero_rpow h2p.ne', mul_zero, zero_sub] at hdef
    linarith

lemma defect_smul {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) (u : Sphere n → ℝ) :
    defect (fun x : Sphere n => c * u x) = c ^ 2 * defect u := by
  have hp : 0 < exponent n := exponent_pos hn
  unfold defect
  have h1 : (∫ x : Sphere n, |c * u x| ^ exponent n ∂(surface n)) =
      c ^ exponent n * ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) := by
    have hpt : ∀ x : Sphere n, |c * u x| ^ exponent n = c ^ exponent n * |u x| ^ exponent n := by
      intro x
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg (u x))]
    simp_rw [hpt]
    exact integral_const_mul _ _
  have h2 : (∫ x : Sphere n, (c * u x) ^ 2 ∂(surface n)) =
      c ^ 2 * ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) := by
    have hpt : ∀ x : Sphere n, (c * u x) ^ 2 = c ^ 2 * (u x) ^ 2 := fun x => by ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  have hI : 0 ≤ ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _
  rw [h1, h2, Real.mul_rpow (Real.rpow_nonneg hc.le _) hI,
    ← Real.rpow_mul hc.le, show exponent n * (2 / exponent n) = (2 : ℝ) by field_simp [hp.ne'],
    Real.rpow_two]
  ring

lemma defect_eq_sub_of_unit_avg {n : ℕ} (hn : 3 ≤ n) {u : Sphere n → ℝ}
    (hnorm : (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) = ((surface n) Set.univ).toReal) :
    defect u = ((surface n) Set.univ).toReal - ∫ x : Sphere n, (u x) ^ 2 ∂(surface n) := by
  have hV : 0 < ((surface n) Set.univ).toReal := surface_univ_pos n
  unfold defect
  rw [hnorm, ← Real.rpow_add hV, two_div_add_two_div_exponent hn, Real.rpow_one]

lemma tangentialGradient_const_mul {n : ℕ} (c : ℝ) {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Sphere n) :
    tangentialGradient (fun y => c * f y) x = c • tangentialGradient f x := by
  have hdiff : DifferentiableAt ℝ f x.val :=
    (hf.differentiable (by simp)).differentiableAt
  have hgrad : gradient (fun y => c * f y) x.val = c • gradient f x.val := by
    have hg : HasGradientAt f (gradient f x.val) x.val := hdiff.hasGradientAt
    have hfd : HasFDerivAt (fun y => c • f y)
        (c • InnerProductSpace.toDual ℝ (Space n) (gradient f x.val)) x.val :=
      hg.hasFDerivAt.const_smul c
    have hfd' : HasFDerivAt (fun y => c * f y)
        (InnerProductSpace.toDual ℝ (Space n) (c • gradient f x.val)) x.val := by
      simpa [smul_eq_mul, map_smul] using hfd
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd').gradient
  unfold tangentialGradient
  dsimp only
  rw [hgrad, inner_smul_left, smul_sub, smul_smul]
  simp

lemma sobolevGraph_smul {n : ℕ} {c : ℝ} (hc : 0 < c) {u : Sphere n → ℝ}
    {g : Sphere n → Space n} (h : SobolevGraph u g) :
    SobolevGraph (fun x => c * u x) (fun x => c • g x) := by
  rcases h with ⟨hu, hg, happrox⟩
  refine ⟨hu.const_mul c, hg.const_smul c, ?_⟩
  intro ε hε
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rcases happrox (ε / c ^ 2) (div_pos hε hc2) with ⟨f, hf, hlt⟩
  refine ⟨fun y => c * f y, contDiff_const.mul hf, ?_⟩
  have h1 : (∫ x : Sphere n, (c * f x.val - c * u x) ^ 2 ∂(surface n)) =
      c ^ 2 * ∫ x : Sphere n, (f x.val - u x) ^ 2 ∂(surface n) := by
    have hpt : ∀ x : Sphere n, (c * f x.val - c * u x) ^ 2 = c ^ 2 * (f x.val - u x) ^ 2 :=
      fun x => by ring
    simp_rw [hpt]
    exact integral_const_mul _ _
  have h2 : (∫ x : Sphere n, ‖tangentialGradient (fun y => c * f y) x - c • g x‖ ^ 2 ∂(surface n)) =
      c ^ 2 * ∫ x : Sphere n, ‖tangentialGradient f x - g x‖ ^ 2 ∂(surface n) := by
    have hpt : ∀ x : Sphere n,
        ‖tangentialGradient (fun y => c * f y) x - c • g x‖ ^ 2 =
          c ^ 2 * ‖tangentialGradient f x - g x‖ ^ 2 := by
      intro x
      rw [tangentialGradient_const_mul c hf x, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc, mul_pow]
    simp_rw [hpt]
    exact integral_const_mul _ _
  rw [h1, h2, ← mul_add]
  have := mul_lt_mul_of_pos_left hlt hc2
  rwa [mul_div_cancel₀ _ hc2.ne'] at this

/-- Nonemptiness of the barycenter-constrained quotient set `quotients n` for all `n ≥ 5`,
ensuring that `sInf (quotients n)` is a genuine infimum rather than the default value `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (quotients n).Nonempty

/-- Uniform normalized improved Sobolev inequality on `S^n` (`n ≥ 5`) under the barycenter
constraint: after rescaling to unit `L^{2^*}`-average (`∫ |u|^{2^*} = |S^n|`), there exists a
strict gap `δ > 0` such that every admissible `u ∈ W^{1,2}(S^n)` with zero `L^{2^*}`-barycenter
and `∫ u^2 < |S^n|` satisfies
`((n(n-1)(n-2)^2) / (4(n^2 - 3n + 1)) + δ) * (|S^n| - ∫ u^2) ≤ ∫ ‖g‖^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : Sphere n → ℝ) (g : Sphere n → Space n),
        SobolevGraph u g →
        MemLp u (ENNReal.ofReal (exponent n)) (surface n) →
        (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) = ((surface n) Set.univ).toReal →
        (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 →
        (∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) < ((surface n) Set.univ).toReal →
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 /
            (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) + δ) *
          (((surface n) Set.univ).toReal - ∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) ≤
          ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_34958.main := by
  intro h1 h2 n hn
  have hn3 : 3 ≤ n := by omega
  have hp : 0 < exponent n := exponent_pos hn3
  have hV : 0 < ((surface n) Set.univ).toReal := surface_univ_pos n
  have hne : (quotients n).Nonempty := h1 n hn
  rcases h2 n hn with ⟨δ, hδ, hbound⟩
  let c : ℝ := (n : ℝ) * ((n : ℝ) - 2) / (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1))
  have hle : c + δ ≤ sInf (quotients n) := by
    refine le_csInf hne ?_
    rintro a ⟨u, g, hsob, hmem, hbar, hdef, rfl⟩
    set I : ℝ := ∫ x : Sphere n, |u x| ^ exponent n ∂(surface n) with hI_def
    have hI : 0 < I := integral_rpow_exponent_pos_of_defect_pos hn3 hdef
    let lam : ℝ := (((surface n) Set.univ).toReal / I) ^ (1 / exponent n)
    have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hV hI) _
    have hlam_p : lam ^ exponent n = ((surface n) Set.univ).toReal / I := by
      dsimp [lam]
      rw [← Real.rpow_mul (div_pos hV hI).le,
        show (1 / exponent n) * exponent n = 1 by field_simp [hp.ne'],
        Real.rpow_one]
    let v : Sphere n → ℝ := fun x => lam * u x
    let h : Sphere n → Space n := fun x => lam • g x
    have hv_sob : SobolevGraph v h := sobolevGraph_smul hlam hsob
    have hv_mem : MemLp v (ENNReal.ofReal (exponent n)) (surface n) := hmem.const_mul lam
    have hv_norm : (∫ x : Sphere n, |v x| ^ exponent n ∂(surface n)) =
        ((surface n) Set.univ).toReal := by
      have hpt : ∀ x : Sphere n, |v x| ^ exponent n = lam ^ exponent n * |u x| ^ exponent n := by
        intro x
        dsimp [v]
        rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg (u x))]
      simp_rw [hpt]
      rw [integral_const_mul, ← hI_def, hlam_p, div_mul_cancel₀ _ hI.ne']
    have hv_bar : (∫ x : Sphere n, (|v x| ^ exponent n) • x.val ∂(surface n)) = 0 := by
      have hpt : ∀ x : Sphere n,
          (|v x| ^ exponent n) • x.val = (lam ^ exponent n) • ((|u x| ^ exponent n) • x.val) := by
        intro x
        dsimp [v]
        rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg (u x)), smul_smul]
      simp_rw [hpt]
      rw [integral_smul, hbar, smul_zero]
    have hv_def : ((surface n) Set.univ).toReal - ∫ x : Sphere n, (v x) ^ 2 ∂(surface n) =
        lam ^ 2 * defect u := by
      rw [← defect_eq_sub_of_unit_avg hn3 hv_norm]
      exact defect_smul hn3 hlam u
    have hv_lt : (∫ x : Sphere n, (v x) ^ 2 ∂(surface n)) < ((surface n) Set.univ).toReal := by
      have hpos : 0 < lam ^ 2 * defect u := mul_pos (sq_pos_of_pos hlam) hdef
      linarith
    have hineq := hbound v h hv_sob hv_mem hv_norm hv_bar hv_lt
    have hh_int : (∫ x : Sphere n, ‖h x‖ ^ 2 ∂(surface n)) =
        lam ^ 2 * ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n) := by
      have hpt : ∀ x : Sphere n, ‖h x‖ ^ 2 = lam ^ 2 * ‖g x‖ ^ 2 := by
        intro x
        dsimp [h]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
      simp_rw [hpt]
      exact integral_const_mul _ _
    rw [hv_def, hh_int] at hineq
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hineq' :
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 /
            (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) + δ) * defect u ≤
          ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n) := by
      have : lam ^ 2 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 /
            (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) + δ) * defect u) ≤
          lam ^ 2 * ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n) := by
        linarith
      exact le_of_mul_le_mul_left this hlam2
    rw [← threshold_add_sobolev hn] at hineq'
    rw [le_div_iff₀ hdef]
    dsimp [c]
    linarith
  linarith

end OMA.R_arxiv_2609_34958_R1
