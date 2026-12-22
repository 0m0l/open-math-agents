import OMAReductions.R_mo_267347_R1

/-!
# Spherical lune measure formula via planar rotation invariance

Given unit vectors `x, y : Sphere n` with `⟪x, y⟫ = cos α` and `0 < α < π`, we form
an orthonormal pair `(e₁, e₂)` spanning `span {x, y}` with `e₁ = x` and
`y = cos α • e₁ + sin α • e₂`.

1. Explicit planar rotations `rotEquiv θ` in `span {e₁, e₂}` (acting as the identity on
   its orthogonal complement) are linear isometries of `Space n`, hence preserve the unit
   ball and therefore preserve Haar measure `volume` and the spherical measure
   `volume.toSphere`.
2. Hyperplane equators `{z : Sphere n | ⟪z, w⟫ = 0}` have `volume.toSphere`-measure zero
   via `Measure.addHaar_submodule`.
3. For `0 < θ ≤ π`, the open lune `lune θ = {z | 0 < ⟪z, e₁⟫ ∧ ⟪z, cos θ • e₁ + sin θ • e₂⟫ < 0}`
   satisfies monotonicity and exact additivity `Φ (α + β) = Φ α + Φ β` (up to null equators)
   under planar rotation by `-α`. A rational sandwich gives `Φ α = (α / π) * Φ π`, which
   equals `ENNReal.ofReal (α / π) * volume.toSphere (cap x (π / 2))`.
-/

-- Step mo-267347.R1.H1: hypothesis H1 of reduction mo-267347.R1
-- Credit: @ordinarybob

open OMA.S_mo_267347 (Space Sphere cap)
open Set MeasureTheory Metric Real
open scoped Pointwise RealInnerProductSpace

noncomputable section

private lemma inner_ortho_rot {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) (z : Space n) :
    let w := z + ((cos θ - 1) * inner ℝ z e₁ - sin θ * inner ℝ z e₂) • e₁ +
      (sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂) • e₂
    inner ℝ w e₁ = cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂ ∧
    inner ℝ w e₂ = sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂ ∧
    inner ℝ w w = inner ℝ z z := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  set u := inner ℝ z e₁
  set v := inner ℝ z e₂
  set a := (cos θ - 1) * u - sin θ * v
  set b := sin θ * u + (cos θ - 1) * v
  have hw1 : inner ℝ (z + a • e₁ + b • e₂) e₁ = cos θ * u - sin θ * v := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h1, h21]
    dsimp only [u, a, b]
    ring
  have hw2 : inner ℝ (z + a • e₁ + b • e₂) e₂ = sin θ * u + cos θ * v := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h2, h12]
    dsimp only [v, a, b]
    ring
  have hww : inner ℝ (z + a • e₁ + b • e₂) (z + a • e₁ + b • e₂) = inner ℝ z z := by
    have hze1 : inner ℝ e₁ z = u := by rw [real_inner_comm]
    have hze2 : inner ℝ e₂ z = v := by rw [real_inner_comm]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h1, h2, h12, h21, hze1, hze2]
    change inner ℝ z z + a * u + b * v + a * (u + a * 1 + b * 0) + b * (v + a * 0 + b * 1) =
      inner ℝ z z
    have htrig : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
    have hgoal :
        (inner ℝ z z + a * u + b * v + a * (u + a * 1 + b * 0) + b * (v + a * 0 + b * 1)) -
          inner ℝ z z =
        (sin θ ^ 2 + cos θ ^ 2 - 1) * (u ^ 2 + v ^ 2) := by
      dsimp only [a, b]
      ring
    rw [htrig, sub_self, zero_mul] at hgoal
    linarith only [hgoal]
  exact ⟨hw1, hw2, hww⟩

private def rotLinear {n : ℕ} (e₁ e₂ : Space n) (θ : ℝ) : Space n →ₗ[ℝ] Space n where
  toFun z := z + ((cos θ - 1) * inner ℝ z e₁ - sin θ * inner ℝ z e₂) • e₁ +
    (sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂) • e₂
  map_add' x y := by
    simp only [inner_add_left]
    have h1 : (cos θ - 1) * (inner ℝ x e₁ + inner ℝ y e₁) -
        sin θ * (inner ℝ x e₂ + inner ℝ y e₂) =
        ((cos θ - 1) * inner ℝ x e₁ - sin θ * inner ℝ x e₂) +
        ((cos θ - 1) * inner ℝ y e₁ - sin θ * inner ℝ y e₂) := by ring
    have h2 : sin θ * (inner ℝ x e₁ + inner ℝ y e₁) +
        (cos θ - 1) * (inner ℝ x e₂ + inner ℝ y e₂) =
        (sin θ * inner ℝ x e₁ + (cos θ - 1) * inner ℝ x e₂) +
        (sin θ * inner ℝ y e₁ + (cos θ - 1) * inner ℝ y e₂) := by ring
    rw [h1, h2, add_smul, add_smul]
    abel
  map_smul' c x := by
    simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_add, smul_smul]
    congr 1
    · congr 1
      congr 1
      ring
    · congr 1
      ring

private def rotEquiv {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) : Space n ≃ₗ[ℝ] Space n :=
  LinearEquiv.ofLinearMap (rotLinear e₁ e₂ θ) (rotLinear e₁ e₂ (-θ))
    (by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      obtain ⟨hw1, hw2, _⟩ := inner_ortho_rot e₁ e₂ h1 h2 h12 (-θ) z
      have h1' : ((cos θ - 1) * (cos (-θ) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂) -
          sin θ * (sin (-θ) * inner ℝ z e₁ + cos (-θ) * inner ℝ z e₂)) +
          ((cos (-θ) - 1) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂) = 0 := by
        rw [cos_neg, sin_neg]
        have hf : ((cos θ - 1) * (cos θ * inner ℝ z e₁ - -sin θ * inner ℝ z e₂) -
            sin θ * (-sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
            ((cos θ - 1) * inner ℝ z e₁ - -sin θ * inner ℝ z e₂) =
            (sin θ ^ 2 + cos θ ^ 2 - 1) * inner ℝ z e₁ := by ring
        rw [hf, sin_sq_add_cos_sq θ, sub_self, zero_mul]
      have h2' : (sin θ * (cos (-θ) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂) +
          (cos θ - 1) * (sin (-θ) * inner ℝ z e₁ + cos (-θ) * inner ℝ z e₂)) +
          (sin (-θ) * inner ℝ z e₁ + (cos (-θ) - 1) * inner ℝ z e₂) = 0 := by
        rw [cos_neg, sin_neg]
        have hf : (sin θ * (cos θ * inner ℝ z e₁ - -sin θ * inner ℝ z e₂) +
            (cos θ - 1) * (-sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
            (-sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂) =
            (sin θ ^ 2 + cos θ ^ 2 - 1) * inner ℝ z e₂ := by ring
        rw [hf, sin_sq_add_cos_sq θ, sub_self, zero_mul]
      dsimp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw1, hw2]
      calc
        z + _ • e₁ + _ • e₂ + _ • e₁ + _ • e₂
            = z + (((cos θ - 1) * (cos (-θ) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂) -
                sin θ * (sin (-θ) * inner ℝ z e₁ + cos (-θ) * inner ℝ z e₂)) +
                ((cos (-θ) - 1) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂)) • e₁ +
              ((sin θ * (cos (-θ) * inner ℝ z e₁ - sin (-θ) * inner ℝ z e₂) +
                (cos θ - 1) * (sin (-θ) * inner ℝ z e₁ + cos (-θ) * inner ℝ z e₂)) +
                (sin (-θ) * inner ℝ z e₁ + (cos (-θ) - 1) * inner ℝ z e₂)) • e₂ := by
              module
        _ = z := by rw [h1', h2', zero_smul, zero_smul, add_zero, add_zero])
    (by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      obtain ⟨hw1, hw2, _⟩ := inner_ortho_rot e₁ e₂ h1 h2 h12 θ z
      have h1' : ((cos (-θ) - 1) * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) -
          sin (-θ) * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
          ((cos θ - 1) * inner ℝ z e₁ - sin θ * inner ℝ z e₂) = 0 := by
        rw [cos_neg, sin_neg]
        have hf : ((cos θ - 1) * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) -
            -sin θ * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
            ((cos θ - 1) * inner ℝ z e₁ - sin θ * inner ℝ z e₂) =
            (sin θ ^ 2 + cos θ ^ 2 - 1) * inner ℝ z e₁ := by ring
        rw [hf, sin_sq_add_cos_sq θ, sub_self, zero_mul]
      have h2' : (sin (-θ) * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) +
          (cos (-θ) - 1) * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
          (sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂) = 0 := by
        rw [cos_neg, sin_neg]
        have hf : (-sin θ * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) +
            (cos θ - 1) * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
            (sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂) =
            (sin θ ^ 2 + cos θ ^ 2 - 1) * inner ℝ z e₂ := by ring
        rw [hf, sin_sq_add_cos_sq θ, sub_self, zero_mul]
      dsimp only [rotLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw1, hw2]
      calc
        z + _ • e₁ + _ • e₂ + _ • e₁ + _ • e₂
            = z + (((cos (-θ) - 1) * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) -
                sin (-θ) * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
                ((cos θ - 1) * inner ℝ z e₁ - sin θ * inner ℝ z e₂)) • e₁ +
              ((sin (-θ) * (cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂) +
                (cos (-θ) - 1) * (sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂)) +
                (sin θ * inner ℝ z e₁ + (cos θ - 1) * inner ℝ z e₂)) • e₂ := by
              module
        _ = z := by rw [h1', h2', zero_smul, zero_smul, add_zero, add_zero])

private lemma rotEquiv_inner {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) (z : Space n) :
    inner ℝ (rotEquiv e₁ e₂ h1 h2 h12 θ z) e₁ = cos θ * inner ℝ z e₁ - sin θ * inner ℝ z e₂ ∧
    inner ℝ (rotEquiv e₁ e₂ h1 h2 h12 θ z) e₂ = sin θ * inner ℝ z e₁ + cos θ * inner ℝ z e₂ :=
  let h := inner_ortho_rot e₁ e₂ h1 h2 h12 θ z
  ⟨h.1, h.2.1⟩

private lemma norm_rotEquiv {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) (z : Space n) :
    ‖rotEquiv e₁ e₂ h1 h2 h12 θ z‖ = ‖z‖ := by
  have hsq : ‖rotEquiv e₁ e₂ h1 h2 h12 θ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact (inner_ortho_rot e₁ e₂ h1 h2 h12 θ z).2.2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma volume_preimage_rot {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) (s : Set (Space n)) :
    (volume : Measure (Space n)) (rotEquiv e₁ e₂ h1 h2 h12 θ ⁻¹' s) = volume s := by
  let R := rotEquiv e₁ e₂ h1 h2 h12 θ
  have hball : R ⁻¹' ball (0 : Space n) 1 = ball 0 1 := by
    ext z
    simp only [mem_preimage, mem_ball, dist_zero_right]
    rw [norm_rotEquiv e₁ e₂ h1 h2 h12 θ z]
  have hmeas_ball := Measure.addHaar_preimage_linearEquiv (volume : Measure (Space n)) R (ball 0 1)
  rw [hball] at hmeas_ball
  have hb_ne0 : (volume : Measure (Space n)) (ball 0 1) ≠ 0 :=
    isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
  have hb_netop : (volume : Measure (Space n)) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdet : ENNReal.ofReal |LinearMap.det (R.symm : Space n →ₗ[ℝ] Space n)| = 1 := by
    have hmul :
        ENNReal.ofReal |LinearMap.det (R.symm : Space n →ₗ[ℝ] Space n)| *
          volume (ball (0 : Space n) 1) =
        1 * volume (ball (0 : Space n) 1) := by
      rw [one_mul]
      exact hmeas_ball.symm
    exact (ENNReal.mul_left_inj hb_ne0 hb_netop).mp hmul
  rw [Measure.addHaar_preimage_linearEquiv (volume : Measure (Space n)) R s, hdet, one_mul]

private lemma toSphere_equator_zero {n : ℕ} (w : Space n) (hw : w ≠ 0) :
    (volume : Measure (Space n)).toSphere {z : Sphere n | inner ℝ (z : Space n) w = 0} = 0 := by
  let S : Set (Sphere n) := {z : Sphere n | inner ℝ (z : Space n) w = 0}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [(volume : Measure (Space n)).toSphere_apply' hS_meas]
  let H : Submodule ℝ (Space n) :=
    { carrier := {z : Space n | inner ℝ z w = 0}
      add_mem' := fun hx hy => by
        change inner ℝ (_ + _) w = 0
        rw [inner_add_left, hx, hy, add_zero]
      zero_mem' := by
        change inner ℝ 0 w = 0
        exact inner_zero_left w
      smul_mem' := fun c x hx => by
        change inner ℝ (c • x) w = 0
        rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero] }
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hwH : w ∈ H := htop.symm ▸ Submodule.mem_top
    exact hw (inner_self_eq_zero.mp hwH)
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' S) ⊆ (H : Set (Space n)) := by
    rintro _ ⟨r, _, _, ⟨z, hz, rfl⟩, rfl⟩
    change inner ℝ (r • (z : Space n)) w = 0
    rw [inner_smul_left, RCLike.conj_to_real, hz, mul_zero]
  have hvol0 : (volume : Measure (Space n)) (Ioo (0 : ℝ) 1 • ((↑) '' S)) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule (volume : Measure (Space n)) H hH_ne)
  rw [hvol0, mul_zero]

private lemma toSphere_preimage_rot {n : ℕ} (e₁ e₂ : Space n)
    (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (θ : ℝ) {s : Set (Sphere n)} (hs : MeasurableSet s) :
    let rotS : Sphere n → Sphere n := fun z =>
      ⟨rotEquiv e₁ e₂ h1 h2 h12 θ z.1, by
        rw [mem_sphere_zero_iff_norm, norm_rotEquiv e₁ e₂ h1 h2 h12 θ z.1]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
    (volume : Measure (Space n)).toSphere (rotS ⁻¹' s) =
      (volume : Measure (Space n)).toSphere s := by
  intro rotS
  let R := rotEquiv e₁ e₂ h1 h2 h12 θ
  have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R.toLinearMap
  have hrotS_cont : Continuous rotS := (hR_cont.comp continuous_subtype_val).subtype_mk _
  rw [(volume : Measure (Space n)).toSphere_apply' (hs.preimage hrotS_cont.measurable),
    (volume : Measure (Space n)).toSphere_apply' hs]
  have hcone :
      Ioo (0 : ℝ) 1 • ((↑) '' (rotS ⁻¹' s)) = R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, (rotS z).1, ⟨rotS z, hz, rfl⟩, (map_smul R r z.1).symm⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, hRx⟩
      let z : Sphere n := ⟨R.symm u.1, by
        rw [mem_sphere_zero_iff_norm]
        have hnorm : ‖R (R.symm u.1)‖ = ‖R.symm u.1‖ := norm_rotEquiv e₁ e₂ h1 h2 h12 θ (R.symm u.1)
        rw [R.apply_symm_apply] at hnorm
        rw [← hnorm]
        exact mem_sphere_zero_iff_norm.mp u.2⟩
      have hrotS_z : rotS z = u := Subtype.ext (R.apply_symm_apply u.1)
      refine ⟨r, hr, z.1, ⟨z, by simpa [hrotS_z] using hu, rfl⟩, ?_⟩
      apply R.injective
      rw [map_smul, show R z.1 = u.1 from R.apply_symm_apply u.1]
      exact hRx
  rw [hcone, volume_preimage_rot e₁ e₂ h1 h2 h12 θ]

private lemma cauchy_monotone_linear {Φ : ℝ → ℝ}
    (hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ π → Φ a ≤ Φ b)
    (hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → a + b ≤ π → Φ (a + b) = Φ a + Φ b)
    (hnonneg : ∀ {a : ℝ}, 0 < a → a ≤ π → 0 ≤ Φ a)
    {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) :
    Φ α = (α / π) * Φ π := by
  have hπ_pos : 0 < π := Real.pi_pos
  have hmul_nat : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      Φ ((k : ℝ) * (π / (m : ℝ))) = (k : ℝ) * Φ (π / (m : ℝ)) := by
    intro m hm k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have ha : 0 < (k : ℝ) * (π / (m : ℝ)) :=
          mul_pos (by exact_mod_cast hk1) (div_pos hπ_pos hm_pos)
        have hb : 0 < π / (m : ℝ) := div_pos hπ_pos hm_pos
        have hab : (k : ℝ) * (π / (m : ℝ)) + π / (m : ℝ) ≤ π := by
          have h1 : (k : ℝ) * (π / (m : ℝ)) + π / (m : ℝ) = ((k + 1 : ℕ) : ℝ) / (m : ℝ) * π := by
            push_cast; ring
          rw [h1]
          have hle1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
            (div_le_one hm_pos).mpr (by exact_mod_cast hkm)
          have := mul_le_mul_of_nonneg_right hle1 hπ_pos.le
          linarith only [this]
        have hstep : ((k + 1 : ℕ) : ℝ) * (π / (m : ℝ)) =
            (k : ℝ) * (π / (m : ℝ)) + π / (m : ℝ) := by
          push_cast; ring
        rw [hstep, hadd ha hb hab, ih hk1 (by omega)]
        push_cast
        ring
  have hrat : ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      Φ ((k : ℝ) / (m : ℝ) * π) = ((k : ℝ) / (m : ℝ)) * Φ π := by
    intro m hm k hk hkm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hfull := hmul_nat m hm m hm le_rfl
    have hpi_eq : (m : ℝ) * (π / (m : ℝ)) = π := mul_div_cancel₀ π hm_pos.ne'
    rw [hpi_eq] at hfull
    have hunit : Φ (π / (m : ℝ)) = Φ π / (m : ℝ) := by
      rw [eq_div_iff hm_pos.ne', mul_comm]
      exact hfull.symm
    have harg : (k : ℝ) / (m : ℝ) * π = (k : ℝ) * (π / (m : ℝ)) := by ring
    rw [harg, hmul_nat m hm k hk hkm, hunit]
    ring
  have hΦπ_nonneg : 0 ≤ Φ π := hnonneg hπ_pos le_rfl
  by_contra hne
  have hgap : 0 < |Φ α - (α / π) * Φ π| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε : ℝ := |Φ α - (α / π) * Φ π|
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((Φ π + 1) / ε)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (π / α)
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt (π / (π - α))
  let m : ℕ := max (max m₁ m₂) (max m₃ 2)
  have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_gt1 : (Φ π + 1) / ε < (m : ℝ) := lt_of_lt_of_le hm₁ (by
    exact_mod_cast (le_trans (le_max_left m₁ m₂) (le_max_left _ _)))
  have hm_gt2 : π / α < (m : ℝ) := lt_of_lt_of_le hm₂ (by
    exact_mod_cast (le_trans (le_max_right m₁ m₂) (le_max_left _ _)))
  have hm_gt3 : π / (π - α) < (m : ℝ) := lt_of_lt_of_le hm₃ (by
    exact_mod_cast (le_trans (le_max_left m₃ 2) (le_max_right _ _)))
  let k : ℕ := ⌊(m : ℝ) * (α / π)⌋₊
  have hq_nonneg : 0 ≤ (m : ℝ) * (α / π) := by positivity
  have hk_le : (k : ℝ) ≤ (m : ℝ) * (α / π) := Nat.floor_le hq_nonneg
  have hlt_k1 : (m : ℝ) * (α / π) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_ge1 : 1 ≤ (m : ℝ) * (α / π) := by
    have h1 : π < (m : ℝ) * α := by
      have := (div_lt_iff₀ hα0).mp hm_gt2
      linarith only [this]
    have h2 : (m : ℝ) * (α / π) = (m : ℝ) * α / π := by ring
    rw [h2, one_le_div hπ_pos]
    exact h1.le
  have hk_ge1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hlt_k1
    norm_num at hlt_k1
    linarith only [hq_ge1, hlt_k1]
  have hq_lt_m1 : (m : ℝ) * (α / π) < (m : ℝ) - 1 := by
    have h1 : π < (m : ℝ) * (π - α) := by
      have := (div_lt_iff₀ (by linarith only [hαπ])).mp hm_gt3
      linarith only [this]
    have h2 : (m : ℝ) * (α / π) = ((m : ℝ) * α) / π := by ring
    rw [h2, div_lt_iff₀ hπ_pos]
    linarith only [h1]
  have hk1_le_m : k + 1 ≤ m := by
    have hk_lt_m1 : (k : ℝ) < (m : ℝ) - 1 := lt_of_le_of_lt hk_le hq_lt_m1
    have hknat : k < m - 1 := by
      have : (k : ℝ) + 1 < (m : ℝ) := by linarith only [hk_lt_m1]
      have : k + 1 < m := by exact_mod_cast this
      omega
    omega
  have hlow_arg : (k : ℝ) / (m : ℝ) * π ≤ α := by
    have h1 : (k : ℝ) / (m : ℝ) ≤ α / π := (div_le_iff₀ hm_pos).mpr (by linarith only [hk_le])
    have h2 := mul_le_mul_of_nonneg_right h1 hπ_pos.le
    rwa [div_mul_cancel₀ α hπ_pos.ne'] at h2
  have hhigh_arg : α ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) * π := by
    have h1 : α / π ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      push_cast
      linarith only [hlt_k1]
    have h2 := mul_le_mul_of_nonneg_right h1 hπ_pos.le
    rwa [div_mul_cancel₀ α hπ_pos.ne'] at h2
  have hlow_pos : 0 < (k : ℝ) / (m : ℝ) * π :=
    mul_pos (div_pos (by exact_mod_cast hk_ge1) hm_pos) hπ_pos
  have hhigh_le_π : ((k + 1 : ℕ) : ℝ) / (m : ℝ) * π ≤ π := by
    have h1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (by exact_mod_cast hk1_le_m)
    have := mul_le_mul_of_nonneg_right h1 hπ_pos.le
    linarith only [this]
  have hΦ_lo : ((k : ℝ) / (m : ℝ)) * Φ π ≤ Φ α := by
    rw [← hrat m hm_ge1 k hk_ge1 (by omega)]
    exact hmono hlow_pos hlow_arg hαπ.le
  have hΦ_hi : Φ α ≤ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * Φ π := by
    rw [← hrat m hm_ge1 (k + 1) (by omega) hk1_le_m]
    exact hmono hα0 hhigh_arg hhigh_le_π
  have hlin_lo : ((k : ℝ) / (m : ℝ)) * Φ π ≤ (α / π) * Φ π :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr (by linarith only [hk_le])) hΦπ_nonneg
  have hlin_hi : (α / π) * Φ π ≤ (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * Φ π :=
    mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hm_pos]; push_cast; linarith only [hlt_k1])
      hΦπ_nonneg
  have hdiff_le : |Φ α - (α / π) * Φ π| ≤ Φ π / (m : ℝ) := by
    have hstep : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * Φ π - ((k : ℝ) / (m : ℝ)) * Φ π =
        Φ π / (m : ℝ) := by
      push_cast; ring
    rw [abs_le]
    constructor <;> linarith only [hΦ_lo, hΦ_hi, hlin_lo, hlin_hi, hstep]
  have hsmall : Φ π / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : Φ π + 1 < (m : ℝ) * ε := by
      have := (div_lt_iff₀ hgap).mp hm_gt1
      linarith only [this]
    linarith only [h1]
  linarith only [hdiff_le, hsmall]

theorem OMA.solution : OMA.R_mo_267347_R1.H1 := by
  intro n x y α hα0 hαπ hxy
  have hx_norm : ‖(x : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy_norm : ‖(y : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hx_inner : inner ℝ (x : Space n) (x : Space n) = 1 := by
    rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
  have hy_inner : inner ℝ (y : Space n) (y : Space n) = 1 := by
    rw [real_inner_self_eq_norm_sq, hy_norm, one_pow]
  have hsin_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 hαπ
  let e₁ : Space n := x.1
  let e₂ : Space n := (sin α)⁻¹ • (y.1 - cos α • x.1)
  have he1 : inner ℝ e₁ e₁ = 1 := hx_inner
  have he12 : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₁, e₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hxy, hx_inner]
    ring
  have he2 : inner ℝ e₂ e₂ = 1 := by
    dsimp only [e₂]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsub : inner ℝ (y.1 - cos α • x.1) (y.1 - cos α • x.1) = sin α ^ 2 := by
      have hyx : inner ℝ (y : Space n) (x : Space n) = cos α := by
        rw [real_inner_comm]
        exact hxy
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hxy, hyx, hx_inner, hy_inner]
      have htrig := sin_sq_add_cos_sq α
      nlinarith only [htrig]
    rw [hsub]
    field_simp [hsin_pos.ne']
  have hy_eq : (y : Space n) = cos α • e₁ + sin α • e₂ := by
    dsimp only [e₁, e₂]
    rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
    abel
  let uDir : ℝ → Space n := fun θ => cos θ • e₁ + sin θ • e₂
  have huDir_ne : ∀ θ : ℝ, uDir θ ≠ 0 := by
    intro θ h0
    have hsq : inner ℝ (uDir θ) (uDir θ) = 1 := by
      have he21 : inner ℝ e₂ e₁ = 0 := by
        rw [real_inner_comm]
        exact he12
      dsimp only [uDir]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he1, he2, he12, he21]
      have htrig := sin_sq_add_cos_sq θ
      nlinarith only [htrig]
    rw [h0, inner_zero_left] at hsq
    norm_num at hsq
  have huDir_rot : ∀ (θ γ : ℝ) (z : Space n),
      inner ℝ (rotEquiv e₁ e₂ he1 he2 he12 θ z) (uDir γ) = inner ℝ z (uDir (γ - θ)) := by
    intro θ γ z
    obtain ⟨hw1, hw2⟩ := rotEquiv_inner e₁ e₂ he1 he2 he12 θ z
    dsimp only [uDir]
    simp only [inner_add_right, inner_smul_right]
    rw [hw1, hw2, cos_sub, sin_sub]
    ring
  have htrig1 : ∀ (a b : ℝ) (z : Space n),
      sin a * inner ℝ z (uDir (a + b)) =
        sin (a + b) * inner ℝ z (uDir a) - sin b * inner ℝ z e₁ := by
    intro a b z
    dsimp only [uDir]
    simp only [inner_add_right, inner_smul_right, cos_add, sin_add]
    have htrig := sin_sq_add_cos_sq a
    have hdiff :
        sin a * ((cos a * cos b - sin a * sin b) * inner ℝ z e₁ +
          (sin a * cos b + cos a * sin b) * inner ℝ z e₂) -
        ((sin a * cos b + cos a * sin b) * (cos a * inner ℝ z e₁ + sin a * inner ℝ z e₂) -
          sin b * inner ℝ z e₁) =
        -(sin a ^ 2 + cos a ^ 2 - 1) * sin b * inner ℝ z e₁ := by ring
    rw [htrig, sub_self, neg_zero, zero_mul, zero_mul] at hdiff
    linarith only [hdiff]
  have htrig2 : ∀ (a b : ℝ) (z : Space n),
      sin b * inner ℝ z e₁ =
        sin (a + b) * inner ℝ z (uDir a) - sin a * inner ℝ z (uDir (a + b)) := by
    intro a b z
    linarith only [htrig1 a b z]
  let lune : ℝ → Set (Sphere n) := fun θ =>
    {z : Sphere n | 0 < inner ℝ (z : Space n) e₁ ∧ inner ℝ (z : Space n) (uDir θ) < 0}
  have hlune_meas : ∀ θ : ℝ, MeasurableSet (lune θ) := by
    intro θ
    have h1 : IsOpen {z : Sphere n | (0 : ℝ) < inner ℝ (z : Space n) e₁} :=
      isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
    have h2 : IsOpen {z : Sphere n | inner ℝ (z : Space n) (uDir θ) < (0 : ℝ)} :=
      isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
    exact (h1.inter h2).measurableSet
  let μ : Measure (Sphere n) := (volume : Measure (Space n)).toSphere
  let Φ : ℝ → ℝ := fun θ => (μ (lune θ)).toReal
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ π → Φ a ≤ Φ b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · apply ENNReal.toReal_mono (measure_ne_top μ _)
      apply measure_mono
      intro z ⟨hz1, hza⟩
      refine ⟨hz1, ?_⟩
      have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (lt_of_lt_of_le hlt hb)
      have hsb : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith only [hlt]) (by linarith only [ha, hb])
      have hsab : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith only [ha, hlt]) hb
      have htr := htrig1 a (b - a) z.1
      rw [add_sub_cancel] at htr
      have hneg : sin a * inner ℝ z.1 (uDir b) < 0 := by nlinarith only [htr, hsa, hsb, hsab, hz1, hza]
      nlinarith only [hsa, hneg]
  have hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → a + b ≤ π → Φ (a + b) = Φ a + Φ b := by
    intro a b ha hb hab
    have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith only [hb, hab])
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith only [ha, hab])
    have hsab : 0 ≤ sin (a + b) := sin_nonneg_of_nonneg_of_le_pi (by linarith only [ha, hb]) hab
    let rotS : Sphere n → Sphere n := fun z =>
      ⟨rotEquiv e₁ e₂ he1 he2 he12 (-a) z.1, by
        rw [mem_sphere_zero_iff_norm, norm_rotEquiv e₁ e₂ he1 he2 he12 (-a) z.1]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
    let A : Set (Sphere n) := lune a
    let B : Set (Sphere n) := rotS ⁻¹' lune b
    let E : Set (Sphere n) := {z : Sphere n | inner ℝ (z : Space n) (uDir a) = 0}
    have hB_eq : B = {z : Sphere n | 0 < inner ℝ (z : Space n) (uDir a) ∧
        inner ℝ (z : Space n) (uDir (a + b)) < 0} := by
      ext z
      simp only [B, mem_preimage, lune, mem_ofPred_eq, rotS]
      have h1 : inner ℝ (rotEquiv e₁ e₂ he1 he2 he12 (-a) z.1) e₁ =
          inner ℝ z.1 (uDir a) := by
        have h := huDir_rot (-a) 0 z.1
        simp only [uDir, cos_zero, sin_zero, one_smul, zero_smul, add_zero, zero_sub, neg_neg] at h
        exact h
      have h2 : inner ℝ (rotEquiv e₁ e₂ he1 he2 he12 (-a) z.1) (uDir b) =
          inner ℝ z.1 (uDir (a + b)) := by
        rw [huDir_rot (-a) b z.1]
        congr 1
        ring
      rw [h1, h2]
    have hA_sub : A ⊆ lune (a + b) := by
      intro z ⟨hz1, hza⟩
      refine ⟨hz1, ?_⟩
      have htr := htrig1 a b z.1
      have hneg : sin a * inner ℝ z.1 (uDir (a + b)) < 0 := by
        nlinarith only [htr, hsa, hsb, hsab, hz1, hza]
      nlinarith only [hsa, hneg]
    have hB_sub : B ⊆ lune (a + b) := by
      intro z hz
      rw [hB_eq] at hz
      refine ⟨?_, hz.2⟩
      have htr := htrig2 a b z.1
      have hpos : 0 < sin b * inner ℝ z.1 e₁ := by
        nlinarith only [htr, hsa, hsb, hsab, hz.1, hz.2]
      nlinarith only [hsb, hpos]
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro z hzA hzB
      rw [hB_eq] at hzB
      linarith only [hzA.2, hzB.1]
    have hdiff_sub : lune (a + b) \ (A ∪ B) ⊆ E := by
      intro z ⟨hz, hnot⟩
      change inner ℝ z.1 (uDir a) = 0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hz.1, hlt⟩)
      · exact hnot (Or.inr (by rw [hB_eq]; exact ⟨hgt, hz.2⟩))
    have hE0 : μ E = 0 := toSphere_equator_zero (uDir a) (huDir_ne a)
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      have h1 : IsOpen {z : Sphere n | (0 : ℝ) < inner ℝ (z : Space n) (uDir a)} :=
        isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
      have h2 : IsOpen {z : Sphere n | inner ℝ (z : Space n) (uDir (a + b)) < (0 : ℝ)} :=
        isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
      exact (h1.inter h2).measurableSet
    have hunion_eq : μ (lune (a + b)) = μ (A ∪ B) := by
      have hsub : A ∪ B ⊆ lune (a + b) := union_subset hA_sub hB_sub
      have hcov : lune (a + b) = (A ∪ B) ∪ (lune (a + b) \ (A ∪ B)) := (union_sdiff_cancel hsub).symm
      rw [hcov]
      have hnull : μ (lune (a + b) \ (A ∪ B)) = 0 := measure_mono_null hdiff_sub hE0
      exact le_antisymm
        (le_trans (measure_union_le _ _) (by rw [hnull, add_zero]))
        (measure_mono subset_union_left)
    have hμB : μ B = μ (lune b) := toSphere_preimage_rot e₁ e₂ he1 he2 he12 (-a) (hlune_meas b)
    have hμ_add : μ (lune (a + b)) = μ (lune a) + μ (lune b) := by
      rw [hunion_eq, measure_union hdisj hB_meas, hμB]
    dsimp only [Φ]
    rw [hμ_add, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have hlin : Φ α = (α / π) * Φ π :=
    cauchy_monotone_linear hmono hadd (fun _ _ => ENNReal.toReal_nonneg) hα0 hαπ
  have heq_e1 : μ {z : Sphere n | inner ℝ (z : Space n) e₁ = 0} = 0 :=
    toSphere_equator_zero e₁ (by
      intro h0
      rw [h0, inner_zero_left] at he1
      norm_num at he1)
  have hcap_eq : μ (cap x (π / 2)) = μ (lune π) := by
    have hlune_pi : lune π = {z : Sphere n | 0 < inner ℝ (z : Space n) e₁} := by
      ext z
      have huπ : uDir π = -e₁ := by simp [uDir, cos_pi, sin_pi]
      simp only [lune, mem_ofPred_eq, huπ, inner_neg_right, neg_lt_zero, and_self]
    have hcap_def : cap x (π / 2) = {z : Sphere n | 0 ≤ inner ℝ (z : Space n) e₁} := by
      ext z
      simp [cap, cos_pi_div_two, e₁]
    have hsub : lune π ⊆ cap x (π / 2) := by
      rw [hlune_pi, hcap_def]
      intro z hz
      simp only [mem_ofPred_eq] at hz ⊢
      exact le_of_lt hz
    have hdiff : cap x (π / 2) \ lune π ⊆ {z : Sphere n | inner ℝ (z : Space n) e₁ = 0} := by
      rw [hlune_pi, hcap_def]
      intro z ⟨hle, hnot⟩
      simp only [mem_ofPred_eq] at hle hnot ⊢
      have hge : inner ℝ (z : Space n) e₁ ≤ 0 := not_lt.mp hnot
      linarith only [hle, hge]
    rw [← union_sdiff_cancel hsub]
    have hnull : μ (cap x (π / 2) \ lune π) = 0 := measure_mono_null hdiff heq_e1
    exact le_antisymm
      (le_trans (measure_union_le _ _) (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  have hlhs_eq :
      μ (cap x (π / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0}) =
        μ (lune α) := by
    have hcap_def : cap x (π / 2) = {z : Sphere n | 0 ≤ inner ℝ (z : Space n) e₁} := by
      ext z
      simp [cap, cos_pi_div_two, e₁]
    have hlune_α : lune α = {z : Sphere n | 0 < inner ℝ (z : Space n) e₁ ∧
        inner ℝ (z : Space n) (y : Space n) < 0} := by
      ext z
      simp only [lune, mem_ofPred_eq, uDir, ← hy_eq]
    have hsub : lune α ⊆ cap x (π / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0} := by
      rw [hlune_α, hcap_def]
      intro z hz
      simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
      exact ⟨le_of_lt hz.1, hz.2⟩
    have hdiff :
        (cap x (π / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0}) \ lune α ⊆
          {z : Sphere n | inner ℝ (z : Space n) e₁ = 0} := by
      rw [hlune_α, hcap_def]
      intro z ⟨⟨hle, hzy⟩, hnot⟩
      simp only [mem_ofPred_eq] at hle hzy hnot ⊢
      have hle0 : inner ℝ (z : Space n) e₁ ≤ 0 := by
        by_contra hgt
        exact hnot ⟨not_le.mp hgt, hzy⟩
      linarith only [hle, hle0]
    rw [← union_sdiff_cancel hsub]
    have hnull : μ ((cap x (π / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0}) \ lune α) = 0 :=
      measure_mono_null hdiff heq_e1
    exact le_antisymm
      (le_trans (measure_union_le _ _) (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  change μ (cap x (π / 2) ∩ {z : Sphere n | inner ℝ (z : Space n) (y : Space n) < 0}) =
    ENNReal.ofReal (α / π) * μ (cap x (π / 2))
  rw [hlhs_eq, hcap_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ (lune α)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (lune π)),
    ← ENNReal.ofReal_mul (div_nonneg hα0.le pi_pos.le)]
  exact congrArg ENNReal.ofReal hlin
