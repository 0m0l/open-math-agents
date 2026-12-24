import OMAStatements.S_mo_511000

-- Problem: Forming a convex solid whose max area and max perimeter sections have their normals at a specified angle
-- Upstream: formal-conjectures statements/mo-511000.lean:0 (declaration OMA.S_mo_511000.main)
-- Credit: @seionwon (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_mo_511000

open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

open OMA.S_mo_511000

/-! ### Section 1: 2D and 3D Euclidean plane geometry and Hausdorff measure bridge -/

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

noncomputable def mk2 (x y : ℝ) : Plane2 := WithLp.toLp 2 ![x, y]

noncomputable def mk3 (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

@[simp] lemma mk2_apply_0 (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] lemma mk2_apply_1 (x y : ℝ) : mk2 x y 1 = y := rfl

@[simp] lemma mk3_apply_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] lemma mk3_apply_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] lemma mk3_apply_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

lemma mk2_eta (p : Plane2) : mk2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

lemma mk3_eta (p : Space) : mk3 (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

lemma continuous_mk2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => mk2 (f a) (g a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

lemma norm_sq_plane2 (p : Plane2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_space (p : Space) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_plane2 (p q : Plane2) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma inner_space (p q : Space) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

lemma norm_mk2 (x y : ℝ) : ‖mk2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mk2 x y)), norm_sq_plane2]
  simp

lemma norm_mk3 (x y z : ℝ) : ‖mk3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mk3 x y z)), norm_sq_space]
  simp

lemma dist_mk2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mk2 x₁ y₁) (mk2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_plane2]
  simp

lemma abs_coord_le_norm_plane2 (z : Plane2) : |z 0| ≤ ‖z‖ ∧ |z 1| ≤ ‖z‖ := by
  have hsq := norm_sq_plane2 z
  constructor
  · exact abs_le.mpr ⟨by nlinarith [norm_nonneg z, sq_nonneg (z 1)],
                      by nlinarith [norm_nonneg z, sq_nonneg (z 1)]⟩
  · exact abs_le.mpr ⟨by nlinarith [norm_nonneg z, sq_nonneg (z 0)],
                      by nlinarith [norm_nonneg z, sq_nonneg (z 0)]⟩

lemma orthonormal_decomp3 {u₁ u₂ u₃ : Space}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (h13 : inner ℝ u₁ u₃ = 0) (h23 : inner ℝ u₂ u₃ = 0)
    (x : Space) :
    x = inner ℝ u₁ x • u₁ + inner ℝ u₂ x • u₂ + inner ℝ u₃ x • u₃ := by
  let v : Fin 3 → Space := ![u₁, u₂, u₃]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, h1, h2, h3, h12, h13, h23, real_inner_comm]
  have hli : LinearIndependent ℝ v := horth.linearIndependent
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))
  have hx : x ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  have hc' : c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = x := by
    simpa [Fin.sum_univ_three, v] using hc
  have h0 : inner ℝ u₁ x = c 0 := by
    rw [← hc', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, h1, h12, h13]; ring
  have h1' : inner ℝ u₂ x = c 1 := by
    rw [← hc', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, h2, real_inner_comm u₁ u₂, h12, h23]; ring
  have h2' : inner ℝ u₃ x = c 2 := by
    rw [← hc', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, h3, real_inner_comm u₁ u₃, h13,
      real_inner_comm u₂ u₃, h23]; ring
  rw [h0, h1', h2', hc']

noncomputable def planeOfNormal (n : Space) (hn : ‖n‖ = 1) (d : ℝ) : Plane :=
  let P : AffineSubspace ℝ Space := {
    carrier := {x | inner ℝ n x = d}
    smul_vsub_vadd_mem' := fun c x y z hx hy hz => by
      change inner ℝ n x = d at hx
      change inner ℝ n y = d at hy
      change inner ℝ n z = d at hz
      change inner ℝ n (c • (x - y) + z) = d
      rw [inner_add_right, inner_smul_right, inner_sub_right, hx, hy, hz]
      ring
  }
  have hne : (P : Set Space).Nonempty := ⟨d • n, by
    change inner ℝ n (d • n) = d
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring⟩
  have hdir : P.direction = (Submodule.span ℝ ({n} : Set Space))ᗮ := by
    ext w
    rw [AffineSubspace.mem_direction_iff_eq_vsub hne,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      change inner ℝ n x = d at hx
      change inner ℝ n y = d at hy
      rw [vsub_eq_sub, inner_sub_right, hx, hy, sub_self]
    · intro hw
      refine ⟨w + d • n, ?_, d • n, ?_, by simp⟩
      · change inner ℝ n (w + d • n) = d
        rw [inner_add_right, inner_smul_right, hw, real_inner_self_eq_norm_sq, hn]; ring
      · change inner ℝ n (d • n) = d
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  have hfr : Module.finrank ℝ P.direction = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n} : Set Space))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({n} : Set Space)) = 1 :=
      finrank_span_singleton (by intro h; simp [h] at hn)
    have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    rw [hdir]
    omega
  ⟨P, hne, hfr⟩

lemma mem_planeOfNormal (n : Space) (hn : ‖n‖ = 1) (d : ℝ) (x : Space) :
    x ∈ (planeOfNormal n hn d).val ↔ inner ℝ n x = d := Iff.rfl

lemma planeOfNormal_direction (n : Space) (hn : ‖n‖ = 1) (d : ℝ) (w : Space) :
    w ∈ (planeOfNormal n hn d).val.direction ↔ inner ℝ n w = 0 := by
  have hne := (planeOfNormal n hn d).2.1
  rw [AffineSubspace.mem_direction_iff_eq_vsub hne]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    change inner ℝ n x = d at hx
    change inner ℝ n y = d at hy
    rw [vsub_eq_sub, inner_sub_right, hx, hy, sub_self]
  · intro hw
    refine ⟨w + d • n, ?_, d • n, ?_, by simp⟩
    · change inner ℝ n (w + d • n) = d
      rw [inner_add_right, inner_smul_right, hw, real_inner_self_eq_norm_sq, hn]; ring
    · change inner ℝ n (d • n) = d
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring

lemma exists_unit_normal (P : Plane) :
    ∃ (n : Space) (d : ℝ), ‖n‖ = 1 ∧ (P.val : Set Space) = {x | inner ℝ n x = d} := by
  have h1 := Submodule.finrank_add_finrank_orthogonal P.val.direction
  have h2 : Module.finrank ℝ P.val.direction = 2 := P.2.2
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have horth : Module.finrank ℝ P.val.directionᗮ = 1 := by omega
  obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp horth
  have hv_norm : ‖(v : Space)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hv_ne)
  let n : Space := ‖(v : Space)‖⁻¹ • (v : Space)
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, inv_mul_cancel₀ hv_norm]
  have hn_mem : n ∈ P.val.directionᗮ := P.val.directionᗮ.smul_mem _ v.2
  obtain ⟨p₀, hp₀⟩ := P.2.1
  refine ⟨n, inner ℝ n p₀, hn, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hsub : x -ᵥ p₀ ∈ P.val.direction := AffineSubspace.vsub_mem_direction hx hp₀
    have h0 : inner ℝ n (x -ᵥ p₀) = 0 := by
      rw [real_inner_comm]
      exact hn_mem (x -ᵥ p₀) hsub
    rw [vsub_eq_sub, inner_sub_right] at h0
    linarith
  · intro hix
    have hsub_orth : x -ᵥ p₀ ∈ P.val.directionᗮᗮ := by
      intro w hw
      obtain ⟨c, hc⟩ := hv_span ⟨w, hw⟩
      have hw_eq : w = c • (v : Space) := congrArg Subtype.val hc.symm
      rw [hw_eq, inner_smul_left]
      have hnv : inner ℝ (v : Space) (x -ᵥ p₀) = 0 := by
        have hv_eq : (v : Space) = ‖(v : Space)‖ • n := by
          simp [n, smul_smul, mul_inv_cancel₀ hv_norm]
        rw [hv_eq, inner_smul_left, vsub_eq_sub, inner_sub_right, hix, sub_self, mul_zero]
      rw [hnv, mul_zero]
    rw [Submodule.orthogonal_orthogonal] at hsub_orth
    have := AffineSubspace.vadd_mem_of_mem_direction hsub_orth hp₀
    simpa using this

noncomputable def planeIso (p₀ u₁ u₂ : Space)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) :
    Plane2 →ᵃⁱ[ℝ] Space where
  toFun z := p₀ + z 0 • u₁ + z 1 • u₂
  linear := {
    toFun := fun z => z 0 • u₁ + z 1 • u₂
    map_add' := fun x y => by simp [add_smul]; abel
    map_smul' := fun c x => by simp [mul_smul, smul_add]
  }
  map_vadd' := fun p v => by simp [vadd_eq_add, add_smul]; abel
  norm_map := fun z => by
    change ‖z 0 • u₁ + z 1 • u₂‖ = ‖z‖
    have hsq : ‖z 0 • u₁ + z 1 • u₂‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu₁, hu₂, inner_smul_left, inner_smul_right,
        h12, norm_sq_plane2]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (z 0 • u₁ + z 1 • u₂), norm_nonneg z]

lemma range_planeIso {n p₀ u₁ u₂ : Space} {d : ℝ}
    (hn : ‖n‖ = 1) (hp₀ : inner ℝ n p₀ = d)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (hn1 : inner ℝ n u₁ = 0) (hn2 : inner ℝ n u₂ = 0) :
    Set.range (planeIso p₀ u₁ u₂ hu₁ hu₂ h12) = {x | inner ℝ n x = d} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    change inner ℝ n (p₀ + z 0 • u₁ + z 1 • u₂) = d
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hp₀, hn1, hn2]
    ring
  · intro hx
    refine ⟨mk2 (inner ℝ u₁ (x - p₀)) (inner ℝ u₂ (x - p₀)), ?_⟩
    change p₀ + inner ℝ u₁ (x - p₀) • u₁ + inner ℝ u₂ (x - p₀) • u₂ = x
    have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
      (by rw [real_inner_comm]; exact hn2) (x - p₀)
    have h3 : inner ℝ n (x - p₀) = 0 := by rw [inner_sub_right, hx, hp₀, sub_self]
    rw [h3, zero_smul, add_zero] at hdec
    calc p₀ + inner ℝ u₁ (x - p₀) • u₁ + inner ℝ u₂ (x - p₀) • u₂
        = p₀ + (inner ℝ u₁ (x - p₀) • u₁ + inner ℝ u₂ (x - p₀) • u₂) := by abel
      _ = p₀ + (x - p₀) := by rw [← hdec]
      _ = x := by abel

/-! #### Hausdorff 2-measure on Plane2 vs Lebesgue measure on R x R -/

private def toProd2 (z : Plane2) : ℝ × ℝ := (z 0, z 1)
private noncomputable def ofProd2 (p : ℝ × ℝ) : Plane2 := mk2 p.1 p.2

private lemma toProd2_ofProd2 (p : ℝ × ℝ) : toProd2 (ofProd2 p) = p := by
  cases p; rfl

private lemma ofProd2_toProd2 (z : Plane2) : ofProd2 (toProd2 z) = z := mk2_eta z

private lemma lipschitz_toProd2 : LipschitzWith 1 toProd2 := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, toProd2, dist_eq_norm]
  exact max_le (abs_coord_le_norm_plane2 (x - y)).1 (abs_coord_le_norm_plane2 (x - y)).2

private noncomputable def sqrt2NN : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩

private lemma lipschitz_ofProd2 : LipschitzWith sqrt2NN ofProd2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [sqrt2NN, Prod.dist_eq, ofProd2, dist_mk2, Real.dist_eq]
  have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hm : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := le_trans (abs_nonneg _) h1
  have hsq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ (Real.sqrt 2 * max |p.1 - q.1| |p.2 - q.2|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h1' : (p.1 - q.1) ^ 2 ≤ (max |p.1 - q.1| |p.2 - q.2|) ^ 2 := by
      nlinarith [sq_abs (p.1 - q.1), abs_nonneg (p.1 - q.1)]
    have h2' : (p.2 - q.2) ^ 2 ≤ (max |p.1 - q.1| |p.2 - q.2|) ^ 2 := by
      nlinarith [sq_abs (p.2 - q.2), abs_nonneg (p.2 - q.2)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hm, hsq⟩

lemma hausdorff2_eq_smul_volume_prod :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ S : Set Plane2, MeasurableSet S →
        Measure.hausdorffMeasure 2 S = (c : ℝ≥0∞) * volume (toProd2 '' S) := by
  let ν : Measure (ℝ × ℝ) := Measure.map toProd2 (Measure.hausdorffMeasure 2 : Measure Plane2)
  have hν_apply : ∀ T : Set (ℝ × ℝ), MeasurableSet T →
      ν T = Measure.hausdorffMeasure 2 (ofProd2 '' T) := by
    intro T hT
    rw [Measure.map_apply lipschitz_toProd2.continuous.measurable hT]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hz; exact ⟨toProd2 z, hz, ofProd2_toProd2 z⟩
    · rintro ⟨p, hp, rfl⟩; rwa [toProd2_ofProd2]
  have hν_le : ∀ T : Set (ℝ × ℝ), MeasurableSet T → ν T ≤ 2 * volume T := by
    intro T hT
    rw [hν_apply T hT]
    have h1 := lipschitz_ofProd2.hausdorffMeasure_image_le (d := 2) (by norm_num) T
    rw [MeasureTheory.hausdorffMeasure_prod_real] at h1
    have h2 : (sqrt2NN : ℝ≥0∞) ^ (2 : ℝ) = 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.coe_pow]
      have hsq : sqrt2NN ^ 2 = (2 : ℝ≥0) := by
        apply Subtype.ext
        change (Real.sqrt 2) ^ 2 = 2
        exact Real.sq_sqrt (by norm_num)
      rw [hsq]; rfl
    simpa [h2] using h1
  have hfin : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    calc ν K ≤ 2 * volume K := hν_le K hK.measurableSet
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) hK.measure_lt_top
  have hinv : ν.IsAddLeftInvariant := by
    constructor
    intro a
    ext T hT
    rw [Measure.map_apply (measurable_const_add a) hT,
      hν_apply _ ((measurable_const_add a) hT), hν_apply T hT]
    have htr : ofProd2 '' ((a + ·) ⁻¹' T) = (fun z => -ofProd2 a + z) '' (ofProd2 '' T) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨ofProd2 (a + p), ⟨a + p, hp, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [ofProd2, mk2]
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨q - a, ?_, ?_⟩
        · have : a + (q - a) = q := add_sub_cancel a q
          rwa [this]
        · ext i; fin_cases i <;> simp [ofProd2, mk2] <;> ring
    rw [htr]
    exact (isometry_add_left (-ofProd2 a)).hausdorffMeasure_image (Or.inl (by norm_num)) _
  have hsmul := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (ℝ × ℝ))
  let c : ℝ≥0 := ν.addHaarScalarFactor volume
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq : c = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hc0)
    have hν0 : ν = 0 := by rw [hsmul]; simp [c, hc_eq]
    let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hvol1 : volume Q = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num
    have hle : volume Q ≤ ν Q := by
      rw [hν_apply Q hQ_meas]
      have h1 := lipschitz_toProd2.hausdorffMeasure_image_le (d := 2) (by norm_num) (ofProd2 '' Q)
      have himg : toProd2 '' (ofProd2 '' Q) = Q := by
        ext p; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [toProd2_ofProd2],
               fun hp => ⟨ofProd2 p, ⟨p, hp, rfl⟩, toProd2_ofProd2 p⟩⟩
      rw [himg, MeasureTheory.hausdorffMeasure_prod_real] at h1
      simpa using h1
    rw [hν0, hvol1] at hle
    simp at hle
  refine ⟨c, hc_pos, fun S hS => ?_⟩
  have hTS : MeasurableSet (toProd2 '' S) := by
    have : toProd2 '' S = ofProd2 ⁻¹' S := by
      ext p; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hp⟩ => by rw [← hp, ofProd2_toProd2]; exact hz,
             fun hp => ⟨ofProd2 p, hp, toProd2_ofProd2 p⟩⟩
    rw [this]
    exact lipschitz_ofProd2.continuous.measurable hS
  have hEq : ν (toProd2 '' S) = (c : ℝ≥0∞) * volume (toProd2 '' S) := by
    rw [hsmul]; rfl
  rw [hν_apply _ hTS] at hEq
  have himg : ofProd2 '' (toProd2 '' S) = S := by
    ext z; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [ofProd2_toProd2],
           fun hz => ⟨toProd2 z, ⟨z, hz, rfl⟩, ofProd2_toProd2 z⟩⟩
  rw [himg] at hEq
  exact hEq

lemma sectionArea_lt_of_volume_lt {K : Set Space} {P Q : Plane}
    (φP φQ : Plane2 →ᵃⁱ[ℝ] Space)
    (hP : Set.range φP = (P.val : Set Space))
    (hQ : Set.range φQ = (Q.val : Set Space))
    (hSP : MeasurableSet (φP ⁻¹' K))
    (hSQ : MeasurableSet (φQ ⁻¹' K))
    (hvol : volume (toProd2 '' (φQ ⁻¹' K)) < volume (toProd2 '' (φP ⁻¹' K))) :
    sectionArea K Q < sectionArea K P := by
  obtain ⟨c, hc_pos, hc_eq⟩ := hausdorff2_eq_smul_volume_prod
  have hslice (R : Plane) (φ : Plane2 →ᵃⁱ[ℝ] Space) (hR : Set.range φ = (R.val : Set Space)) :
      slice K R = φ '' (φ ⁻¹' K) := by
    rw [slice, ← hR, Set.image_preimage_eq_inter_range, Set.inter_comm]
  rw [sectionArea, sectionArea, hslice Q φQ hQ, hslice P φP hP,
    φQ.isometry.hausdorffMeasure_image (Or.inl (by norm_num)),
    φP.isometry.hausdorffMeasure_image (Or.inl (by norm_num)),
    hc_eq _ hSQ, hc_eq _ hSP]
  exact ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.mpr hc_pos.ne') ENNReal.coe_ne_top hvol

/-! #### Perimeter bridge via affine isometries -/

lemma intrinsicFrontier_eq_frontier_of_span_top {S : Set Plane2}
    (hspan : affineSpan ℝ S = ⊤) :
    intrinsicFrontier ℝ S = frontier S := by
  let e : (affineSpan ℝ S : Set Plane2) ≃ₜ Plane2 :=
    (Homeomorph.setCongr (by rw [hspan]; rfl)).trans (Homeomorph.Set.univ Plane2)
  have he_coe : ∀ y : affineSpan ℝ S, (y : Plane2) = e y := fun _ => rfl
  ext x
  rw [mem_intrinsicFrontier]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hpre : ((↑) : affineSpan ℝ S → Plane2) ⁻¹' S = e ⁻¹' S := rfl
    rw [hpre, ← e.preimage_frontier] at hy
    exact hy
  · intro hx
    refine ⟨⟨x, by rw [hspan]; trivial⟩, ?_, rfl⟩
    have hpre : ((↑) : affineSpan ℝ S → Plane2) ⁻¹' S = e ⁻¹' S := rfl
    rw [hpre, ← e.preimage_frontier]
    exact hx

lemma sectionPerimeter_eq_frontier {K : Set Space} {P : Plane}
    (φ : Plane2 →ᵃⁱ[ℝ] Space) (hP : Set.range φ = (P.val : Set Space))
    (hint : (interior (φ ⁻¹' K)).Nonempty) :
    sectionPerimeter K P = Measure.hausdorffMeasure 1 (frontier (φ ⁻¹' K)) := by
  have hslice : slice K P = φ '' (φ ⁻¹' K) := by
    rw [slice, ← hP, Set.image_preimage_eq_inter_range, Set.inter_comm]
  have hspan : affineSpan ℝ (φ ⁻¹' K) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hint.mono (interior_mono (subset_convexHull ℝ _)))
  have hfr2 : Module.finrank ℝ (affineSpan ℝ (slice K P)).direction = 2 := by
    have hmap : affineSpan ℝ (φ '' (φ ⁻¹' K)) = (affineSpan ℝ (φ ⁻¹' K)).map φ.toAffineMap :=
      (AffineSubspace.map_span φ.toAffineMap (φ ⁻¹' K)).symm
    rw [hslice, hmap, hspan, AffineSubspace.map_direction, AffineSubspace.direction_top]
    have htop : (⊤ : Submodule ℝ Plane2).map φ.toAffineMap.linear =
        LinearMap.range φ.linearIsometry.toLinearMap := by
      rw [Submodule.map_top]; rfl
    rw [htop, LinearMap.finrank_range_of_inj φ.linearIsometry.injective,
      finrank_euclideanSpace_fin]
  change (if Module.finrank ℝ (affineSpan ℝ (slice K P)).direction = 2
    then Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (slice K P))
    else 2 * Metric.ediam (slice K P)) = _
  rw [if_pos hfr2, hslice, φ.intrinsicFrontier_image,
    intrinsicFrontier_eq_frontier_of_span_top hspan,
    φ.isometry.hausdorffMeasure_image (Or.inl (by norm_num))]

lemma sectionPerimeter_lt_of_bounds {K : Set Space} {Q : Plane} {M : ℝ≥0∞}
    (φ : Plane2 →ᵃⁱ[ℝ] Space) (hQ : Set.range φ = (Q.val : Set Space))
    (hdiam : 2 * Metric.ediam (slice K Q) < M)
    (hfront : affineSpan ℝ (φ ⁻¹' K) = ⊤ →
      Measure.hausdorffMeasure 1 (frontier (φ ⁻¹' K)) < M) :
    sectionPerimeter K Q < M := by
  change (if Module.finrank ℝ (affineSpan ℝ (slice K Q)).direction = 2
    then Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (slice K Q))
    else 2 * Metric.ediam (slice K Q)) < M
  split_ifs with hfr
  · have hslice : slice K Q = φ '' (φ ⁻¹' K) := by
      rw [slice, ← hQ, Set.image_preimage_eq_inter_range, Set.inter_comm]
    have hspan : affineSpan ℝ (φ ⁻¹' K) = ⊤ := by
      have hne : (φ ⁻¹' K).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hslice, hempty, Set.image_empty, AffineSubspace.span_empty,
          AffineSubspace.direction_bot, finrank_bot] at hfr
        norm_num at hfr
      have hdir_fr : Module.finrank ℝ (affineSpan ℝ (φ ⁻¹' K)).direction = 2 := by
        have hmap : affineSpan ℝ (φ '' (φ ⁻¹' K)) = (affineSpan ℝ (φ ⁻¹' K)).map φ.toAffineMap :=
          (AffineSubspace.map_span φ.toAffineMap (φ ⁻¹' K)).symm
        rw [hslice, hmap, AffineSubspace.map_direction] at hfr
        have heq := (Submodule.equivMapOfInjective φ.toAffineMap.linear φ.linearIsometry.injective
          (affineSpan ℝ (φ ⁻¹' K)).direction).finrank_eq
        linarith
      have hdir_top : (affineSpan ℝ (φ ⁻¹' K)).direction = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdir_fr, finrank_euclideanSpace_fin])
      obtain ⟨p, hp⟩ := hne
      rw [eq_top_iff]
      intro x _
      have hmem : x -ᵥ p ∈ (affineSpan ℝ (φ ⁻¹' K)).direction := by rw [hdir_top]; trivial
      simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ _ hp)
    rw [hslice, φ.intrinsicFrontier_image,
      intrinsicFrontier_eq_frontier_of_span_top hspan,
      φ.isometry.hausdorffMeasure_image (Or.inl (by norm_num))]
    exact hfront hspan
  · exact hdiam

/-! ### Section 2: Case theta = 0 via the oblate ellipsoid x^2 + y^2 + 4 z^2 <= 1 -/

private def oblateEllipsoid : Set Space :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 + 4 * (x 2) ^ 2 ≤ 1}

private def unitDisk2 : Set Plane2 := {z | ‖z‖ ≤ 1}

private def unitCircle2 : Set Plane2 := {z | ‖z‖ = 1}

private lemma frontier_unitDisk2 : frontier unitDisk2 = unitCircle2 := by
  ext z
  have hdisk : unitDisk2 = Metric.closedBall 0 1 := by ext w; simp [unitDisk2, Metric.mem_closedBall]
  rw [frontier, hdisk, Metric.isClosed_closedBall.closure_eq, interior_closedBall 0 one_ne_zero]
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    unitCircle2, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

private lemma lipschitz_projY : LipschitzWith 1 (fun z : Plane2 => z 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (abs_coord_le_norm_plane2 (x - y)).2

private lemma hausdorff1_unitCircle2_pos : 0 < Measure.hausdorffMeasure 1 unitCircle2 := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ (fun z : Plane2 => z 1) '' unitCircle2 := by
    intro y hy
    refine ⟨mk2 (Real.sqrt (1 - y ^ 2)) y, ?_, rfl⟩
    change ‖mk2 (Real.sqrt (1 - y ^ 2)) y‖ = 1
    rw [norm_mk2, Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
    ring_nf; exact Real.sqrt_one
  have hle : volume (Icc (-1 : ℝ) 1) ≤ Measure.hausdorffMeasure 1 unitCircle2 := by
    calc volume (Icc (-1 : ℝ) 1)
        = Measure.hausdorffMeasure 1 (Icc (-1 : ℝ) 1) := by rw [MeasureTheory.hausdorffMeasure_real]
      _ ≤ Measure.hausdorffMeasure 1 ((fun z : Plane2 => z 1) '' unitCircle2) := measure_mono hsub
      _ ≤ Measure.hausdorffMeasure 1 unitCircle2 := by
          simpa using lipschitz_projY.hausdorffMeasure_image_le (d := 1) (by norm_num) unitCircle2
  have hpos : (0 : ℝ≥0∞) < volume (Icc (-1 : ℝ) 1) := by
    rw [Real.volume_Icc]; norm_num
  exact lt_of_lt_of_le hpos hle

private lemma hausdorff1_unitCircle2_le_two_pi :
    Measure.hausdorffMeasure 1 unitCircle2 ≤ ENNReal.ofReal (2 * Real.pi) := by
  let γ : ℝ → Plane2 := fun t => mk2 (Real.cos t) (Real.sin t)
  have hlip : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simp only [NNReal.coe_one, one_mul, γ, dist_mk2, Real.dist_eq]
    have htrig : (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 =
        4 * Real.sin ((s - t) / 2) ^ 2 := by
      rw [Real.cos_sub_cos, Real.sin_sub_sin]
      have h1 := Real.sin_sq_add_cos_sq ((s + t) / 2)
      linear_combination 4 * Real.sin ((s - t) / 2) ^ 2 * h1
    rw [htrig]
    have hsin : |Real.sin ((s - t) / 2)| ≤ |(s - t) / 2| := Real.abs_sin_le_abs
    have hsq : 4 * Real.sin ((s - t) / 2) ^ 2 ≤ |s - t| ^ 2 := by
      have h2 : |Real.sin ((s - t) / 2)| ^ 2 ≤ |(s - t) / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rw [sq_abs, sq_abs, div_pow] at h2
      linarith [sq_abs (s - t)]
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, hsq⟩
  have hsub : unitCircle2 ⊆ γ '' Icc 0 (2 * Real.pi) := by
    intro z hz
    have hsq : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by
      have := norm_sq_plane2 z; rw [show ‖z‖ = 1 from hz, one_pow] at this; exact this.symm
    let c : ℂ := ⟨z 0, z 1⟩
    have hc_norm : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simpa [c, sq] using congrArg Real.sqrt hsq
    let a := Complex.arg c
    have ha_cos : Real.cos a = z 0 := by
      have := Complex.cos_arg (show c ≠ 0 by intro h; simp [h] at hc_norm)
      simpa [a, c, hc_norm] using this
    have ha_sin : Real.sin a = z 1 := by
      have := Complex.sin_arg c
      simpa [a, c, hc_norm] using this
    by_cases ha0 : 0 ≤ a
    · refine ⟨a, ⟨ha0, by linarith [Complex.arg_le_pi c, Real.pi_pos]⟩, ?_⟩
      ext i; fin_cases i <;> simp [γ, ha_cos, ha_sin]
    · refine ⟨a + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c], by linarith⟩, ?_⟩
      ext i; fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi, ha_cos, ha_sin]
  calc Measure.hausdorffMeasure 1 unitCircle2
      ≤ Measure.hausdorffMeasure 1 (γ '' Icc 0 (2 * Real.pi)) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (Icc 0 (2 * Real.pi)) :=
        hlip.hausdorffMeasure_image_le (d := 1) (by norm_num) _
    _ = ENNReal.ofReal (2 * Real.pi) := by
        rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real,
          Real.volume_Icc, sub_zero]

private lemma hausdorff1_unitCircle2_lt_top : Measure.hausdorffMeasure 1 unitCircle2 < ⊤ :=
  lt_of_le_of_lt hausdorff1_unitCircle2_le_two_pi ENNReal.ofReal_lt_top

private lemma ellipse_lip_on_arc {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (h1_le : r₁ ≤ 1) (h2_lt : r₂ < 1) :
    LipschitzOnWith ⟨Real.sqrt (1 - (3 / 4) * (1 - r₂ ^ 2)), Real.sqrt_nonneg _⟩
      (fun z : Plane2 => mk2 (r₁ * z 0) (r₂ * z 1))
      {z ∈ unitCircle2 | 0 ≤ z 0 ∧ |z 1| ≤ 1 / 2} := by
  have hL_pos : 0 < 1 - (3 / 4) * (1 - r₂ ^ 2) := by nlinarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  change dist (mk2 (r₁ * x 0) (r₂ * x 1)) (mk2 (r₁ * y 0) (r₂ * y 1)) ≤
    Real.sqrt (1 - (3 / 4) * (1 - r₂ ^ 2)) * dist x y
  rw [dist_mk2, dist_eq_norm]
  have hx_sq : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
    have := norm_sq_plane2 x; rw [show ‖x‖ = 1 from hx.1, one_pow] at this; exact this.symm
  have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by
    have := norm_sq_plane2 y; rw [show ‖y‖ = 1 from hy.1, one_pow] at this; exact this.symm
  have hx0 : Real.sqrt (3 / 4) ≤ x 0 := by
    have h1y : (x 1) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (x 1)) hx.2.2 2
      rw [sq_abs] at this; linarith
    exact Real.sqrt_le_iff.mpr ⟨hx.2.1, by linarith⟩
  have hy0 : Real.sqrt (3 / 4) ≤ y 0 := by
    have h1y : (y 1) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (y 1)) hy.2.2 2
      rw [sq_abs] at this; linarith
    exact Real.sqrt_le_iff.mpr ⟨hy.2.1, by linarith⟩
  have hsum_x : 2 * Real.sqrt (3 / 4) ≤ x 0 + y 0 := by linarith
  have hsum_y : |x 1 + y 1| ≤ 1 := by
    calc |x 1 + y 1| ≤ |x 1| + |y 1| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hx.2.2 hy.2.2
      _ = 1 := by norm_num
  have hdiff : (x 0 - y 0) * (x 0 + y 0) = -(x 1 - y 1) * (x 1 + y 1) := by linarith
  have hdx_le : 3 * (x 0 - y 0) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
    have hmul : (x 0 - y 0) ^ 2 * (x 0 + y 0) ^ 2 = (x 1 - y 1) ^ 2 * (x 1 + y 1) ^ 2 := by
      linear_combination ((x 0 - y 0) * (x 0 + y 0) - (x 1 - y 1) * (x 1 + y 1)) * hdiff
    have hxsum2 : 3 ≤ (x 0 + y 0) ^ 2 := by
      have hsq3 : (2 * Real.sqrt (3 / 4)) ^ 2 = 3 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (3 / 4)]
    have hysum2 : (x 1 + y 1) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg (x 1 + y 1)) hsum_y 2
      rwa [sq_abs, one_pow] at this
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hnorm_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    simpa using norm_sq_plane2 (x - y)
  have hdy_ge : (3 / 4) * ‖x - y‖ ^ 2 ≤ (x 1 - y 1) ^ 2 := by linarith
  have hmain : (r₁ * x 0 - r₁ * y 0) ^ 2 + (r₂ * x 1 - r₂ * y 1) ^ 2 ≤
      (Real.sqrt (1 - (3 / 4) * (1 - r₂ ^ 2)) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL_pos.le]
    have hr1 : r₁ ^ 2 ≤ 1 := by nlinarith
    have h1r2 : 0 ≤ 1 - r₂ ^ 2 := by nlinarith
    have hstep : (r₁ * x 0 - r₁ * y 0) ^ 2 + (r₂ * x 1 - r₂ * y 1) ^ 2 ≤
        (x 0 - y 0) ^ 2 + r₂ ^ 2 * (x 1 - y 1) ^ 2 := by
      have : (r₁ * x 0 - r₁ * y 0) ^ 2 = r₁ ^ 2 * (x 0 - y 0) ^ 2 := by ring
      have : (r₂ * x 1 - r₂ * y 1) ^ 2 = r₂ ^ 2 * (x 1 - y 1) ^ 2 := by ring
      nlinarith [sq_nonneg (x 0 - y 0)]
    nlinarith [hnorm_sq, hdy_ge]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hmain⟩

private lemma hausdorff1_ellipse_lt_circle {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (h1_le : r₁ ≤ 1) (h2_lt : r₂ < 1) :
    Measure.hausdorffMeasure 1 (frontier {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1}) <
      Measure.hausdorffMeasure 1 unitCircle2 := by
  let f : Plane2 → Plane2 := fun z => mk2 (r₁ * z 0) (r₂ * z 1)
  have hf_img : frontier {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1} = f '' unitCircle2 := by
    let e : Plane2 ≃ₜ Plane2 := {
      toFun := f
      invFun := fun w => mk2 (w 0 / r₁) (w 1 / r₂)
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [f, mul_div_cancel_left₀ _ h1.ne', mul_div_cancel_left₀ _ h2.ne']
      right_inv := fun w => by
        ext i; fin_cases i <;> simp [f, mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h2.ne']
      continuous_toFun := continuous_mk2
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous)
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
      continuous_invFun := continuous_mk2
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.div_const r₁)
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.div_const r₂)
    }
    have hset : {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1} = e '' unitDisk2 := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        change ‖mk2 (w 0 / r₁) (w 1 / r₂)‖ ≤ 1
        rw [norm_mk2]
        exact Real.sqrt_le_one.mpr hw
      · rintro ⟨z, hz, rfl⟩
        have hsq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 := by
          have := norm_sq_plane2 z; nlinarith [norm_nonneg z, show ‖z‖ ≤ 1 from hz]
        change (r₁ * z 0 / r₁) ^ 2 + (r₂ * z 1 / r₂) ^ 2 ≤ 1
        rwa [mul_div_cancel_left₀ _ h1.ne', mul_div_cancel_left₀ _ h2.ne']
    rw [hset, ← e.image_frontier, frontier_unitDisk2]; rfl
  rw [hf_img]
  let A : Set Plane2 := {z ∈ unitCircle2 | 0 ≤ z 0 ∧ |z 1| ≤ 1 / 2}
  let B : Set Plane2 := unitCircle2 \ A
  have hA_sub : A ⊆ unitCircle2 := fun _ h => h.1
  have hA_meas : MeasurableSet A :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
          continuous_const).measurableSet)
  have hB_meas : MeasurableSet B :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.diff hA_meas
  have hA_pos : 0 < Measure.hausdorffMeasure 1 A := by
    have hsub : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ (fun z : Plane2 => z 1) '' A := by
      intro y hy
      refine ⟨mk2 (Real.sqrt (1 - y ^ 2)) y,
        ⟨?_, Real.sqrt_nonneg _, abs_le.mpr ⟨by simp [mk2]; linarith [hy.1], hy.2⟩⟩, rfl⟩
      change ‖mk2 (Real.sqrt (1 - y ^ 2)) y‖ = 1
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
      rw [norm_mk2, Real.sq_sqrt (by linarith [hy2])]
      ring_nf; exact Real.sqrt_one
    have hpos : (0 : ℝ≥0∞) < volume (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      rw [Real.volume_Icc]; norm_num
    refine lt_of_lt_of_le hpos ?_
    calc volume (Icc (-1 / 2 : ℝ) (1 / 2))
        = Measure.hausdorffMeasure 1 (Icc (-1 / 2 : ℝ) (1 / 2)) := by
            rw [MeasureTheory.hausdorffMeasure_real]
      _ ≤ Measure.hausdorffMeasure 1 ((fun z : Plane2 => z 1) '' A) := measure_mono hsub
      _ ≤ Measure.hausdorffMeasure 1 A := by
          simpa using lipschitz_projY.hausdorffMeasure_image_le (d := 1) (by norm_num) A
  have hA_lt_top : Measure.hausdorffMeasure 1 A < ⊤ :=
    lt_of_le_of_lt (measure_mono hA_sub) hausdorff1_unitCircle2_lt_top
  have hf_lip1 : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (mk2 (r₁ * x 0) (r₂ * x 1)) (mk2 (r₁ * y 0) (r₂ * y 1)) ≤ 1 * dist x y
    rw [one_mul, dist_mk2, dist_eq_norm]
    have hsq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      simpa using norm_sq_plane2 (x - y)
    have hle : (r₁ * x 0 - r₁ * y 0) ^ 2 + (r₂ * x 1 - r₂ * y 1) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hsq]
      have hr1 : r₁ ^ 2 ≤ 1 := by nlinarith
      have hr2 : r₂ ^ 2 ≤ 1 := by nlinarith
      have hx : (r₁ * x 0 - r₁ * y 0) ^ 2 = r₁ ^ 2 * (x 0 - y 0) ^ 2 := by ring
      have hy : (r₂ * x 1 - r₂ * y 1) ^ 2 = r₂ ^ 2 * (x 1 - y 1) ^ 2 := by ring
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hle⟩
  let Lnn : ℝ≥0 := ⟨Real.sqrt (1 - (3 / 4) * (1 - r₂ ^ 2)), Real.sqrt_nonneg _⟩
  have hL_lt_one : (Lnn : ℝ) < 1 := by
    change Real.sqrt (1 - (3 / 4) * (1 - r₂ ^ 2)) < 1
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have hfA_le : Measure.hausdorffMeasure 1 (f '' A) ≤
      (Lnn : ℝ≥0∞) * Measure.hausdorffMeasure 1 A := by
    have hlip_sub : LipschitzWith Lnn (A.domRestrict f) :=
      lipschitzOnWith_iff_restrict.mp (ellipse_lip_on_arc h1 h2 h1_le h2_lt)
    have h1' := hlip_sub.hausdorffMeasure_image_le (d := 1) (by norm_num) (Set.univ : Set A)
    have himg : (A.domRestrict f) '' Set.univ = f '' A := by ext w; simp [Set.domRestrict]
    have hsub_meas : (Measure.hausdorffMeasure 1 : Measure A) Set.univ =
        Measure.hausdorffMeasure 1 A := by
      have hi : Isometry ((↑) : A → Plane2) := isometry_subtype_coe
      have := hi.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) (Set.univ : Set A)
      simpa using this.symm
    rw [himg, hsub_meas] at h1'
    simpa using h1'
  have hfB_le : Measure.hausdorffMeasure 1 (f '' B) ≤ Measure.hausdorffMeasure 1 B := by
    simpa using hf_lip1.hausdorffMeasure_image_le (d := 1) (by norm_num) B
  have hfA_lt : Measure.hausdorffMeasure 1 (f '' A) < Measure.hausdorffMeasure 1 A := by
    refine lt_of_le_of_lt hfA_le ?_
    have hL1 : (Lnn : ℝ≥0∞) < 1 := by exact_mod_cast hL_lt_one
    have := ENNReal.mul_lt_mul_left hA_pos.ne' hA_lt_top.ne hL1
    simpa using this
  have hB_lt_top : Measure.hausdorffMeasure 1 B < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hausdorff1_unitCircle2_lt_top
  have hunion : unitCircle2 = A ∪ B := (Set.union_sdiff_cancel hA_sub).symm
  calc Measure.hausdorffMeasure 1 (f '' unitCircle2)
      = Measure.hausdorffMeasure 1 (f '' A ∪ f '' B) := by rw [hunion, Set.image_union]
    _ ≤ Measure.hausdorffMeasure 1 (f '' A) + Measure.hausdorffMeasure 1 (f '' B) :=
        measure_union_le _ _
    _ ≤ Measure.hausdorffMeasure 1 (f '' A) + Measure.hausdorffMeasure 1 B :=
        add_le_add le_rfl hfB_le
    _ < Measure.hausdorffMeasure 1 A + Measure.hausdorffMeasure 1 B :=
        ENNReal.add_lt_add_right hB_lt_top.ne hfA_lt
    _ = Measure.hausdorffMeasure 1 unitCircle2 := by
        rw [← measure_union disjoint_sdiff_self_right hB_meas, ← hunion]

private lemma volume_unitDisk2_pos : (0 : ℝ≥0∞) < volume (toProd2 '' unitDisk2) := by
  have hsub : Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) ⊆ toProd2 '' unitDisk2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨mk2 x y, ?_, rfl⟩
    change ‖mk2 x y‖ ≤ 1
    rw [norm_mk2]
    exact Real.sqrt_le_one.mpr (by nlinarith [hx.1, hx.2, hy.1, hy.2])
  have hpos : (0 : ℝ≥0∞) < volume (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  exact lt_of_lt_of_le hpos (measure_mono hsub)

private lemma volume_unitDisk2_lt_top : volume (toProd2 '' unitDisk2) < ⊤ := by
  have hsub : toProd2 '' unitDisk2 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_coord_le_norm_plane2 z).1.trans hz
    have h2 := (abs_coord_le_norm_plane2 z).2.trans hz
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma volume_ellipse_lt_disk {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (hprod : r₁ * r₂ < 1) :
    volume (toProd2 '' {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1}) <
      volume (toProd2 '' unitDisk2) := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prodMap (LinearMap.lsmul ℝ ℝ r₁) (LinearMap.lsmul ℝ ℝ r₂)
  have himg : toProd2 '' {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1} =
      L '' (toProd2 '' unitDisk2) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hx : z 0 = x := congrArg Prod.fst hzx
      have hy : z 1 = y := congrArg Prod.snd hzx
      refine ⟨(x / r₁, y / r₂), ⟨mk2 (x / r₁) (y / r₂), ?_, rfl⟩, ?_⟩
      · change ‖mk2 (x / r₁) (y / r₂)‖ ≤ 1
        rw [norm_mk2]; exact Real.sqrt_le_one.mpr (by simpa [hx, hy] using hz)
      · ext <;> simp [L, mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h2.ne']
    · rintro ⟨⟨u, v⟩, ⟨z, hz, huv⟩, hxy⟩
      have hu : z 0 = u := congrArg Prod.fst huv
      have hv : z 1 = v := congrArg Prod.snd huv
      have hsq : u ^ 2 + v ^ 2 ≤ 1 := by
        have := norm_sq_plane2 z; rw [hu, hv] at this; nlinarith [norm_nonneg z, show ‖z‖ ≤ 1 from hz]
      refine ⟨mk2 x y, ?_, rfl⟩
      have hx : r₁ * u = x := congrArg Prod.fst hxy
      have hy : r₂ * v = y := congrArg Prod.snd hxy
      change (x / r₁) ^ 2 + (y / r₂) ^ 2 ≤ 1
      rw [← hx, ← hy, mul_div_cancel_left₀ _ h1.ne', mul_div_cancel_left₀ _ h2.ne']
      exact hsq
  rw [himg, Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det L = r₁ * r₂ := by
    simp [L, LinearMap.det_prodMap]
  rw [hdet, abs_of_pos (mul_pos h1 h2)]
  have hlt : ENNReal.ofReal (r₁ * r₂) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hprod
  have := ENNReal.mul_lt_mul_left volume_unitDisk2_pos.ne' volume_unitDisk2_lt_top.ne hlt
  simpa using this

private lemma oblate_nonhoriz_frame {n : Space} {d : ℝ}
    (hn : ‖n‖ = 1) (hxy : (n 0) ^ 2 + (n 1) ^ 2 ≠ 0) :
    let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
    let D := ρ ^ 2 + (n 2) ^ 2 / 4
    ∃ (φQ : Plane2 →ᵃⁱ[ℝ] Space),
      Set.range φQ = {x | inner ℝ n x = d} ∧
      0 < ρ ∧ 0 < D ∧
      ∀ z : Plane2, (φQ z 0) ^ 2 + (φQ z 1) ^ 2 + 4 * (φQ z 2) ^ 2 =
        d ^ 2 / D + (z 0) ^ 2 + (1 + 3 * ρ ^ 2) * (z 1) ^ 2 := by
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
  have hρ_sq : ρ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ2_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
  let D := ρ ^ 2 + (n 2) ^ 2 / 4
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let u₁ : Space := mk3 (-n 1 / ρ) (n 0 / ρ) 0
  let u₂ : Space := mk3 (n 2 * n 0 / ρ) (n 2 * n 1 / ρ) (-ρ)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_mk3]
    have h1 : (-n 1 / ρ) ^ 2 + (n 0 / ρ) ^ 2 + 0 ^ 2 = 1 := by
      rw [neg_div, neg_sq, div_pow, div_pow, zero_pow two_ne_zero, add_zero, ← add_div, add_comm,
        ← hρ_sq, div_self hρ2_ne]
    rw [h1, Real.sqrt_one]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_mk3]
    have h1 : (n 2 * n 0 / ρ) ^ 2 + (n 2 * n 1 / ρ) ^ 2 + (-ρ) ^ 2 = 1 := by
      have hnum : (n 2 * n 0) ^ 2 + (n 2 * n 1) ^ 2 = (n 2) ^ 2 * ρ ^ 2 := by
        rw [hρ_sq]; ring
      rw [div_pow, div_pow, ← add_div, hnum, mul_div_cancel_right₀ _ hρ2_ne, neg_sq]
      linarith [hρ_sq, hn_sq]
    rw [h1, Real.sqrt_one]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    rw [inner_space]; simp only [u₁, u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn1 : inner ℝ n u₁ = 0 := by
    rw [inner_space]; simp only [u₁, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn2 : inner ℝ n u₂ = 0 := by
    rw [inner_space]; simp only [u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have : n 0 * (n 2 * n 0 / ρ) + n 1 * (n 2 * n 1 / ρ) + n 2 * -ρ =
        n 2 * (((n 0) ^ 2 + (n 1) ^ 2) - ρ ^ 2) / ρ := by field_simp [hρ_ne]; ring
    rw [this, ← hρ_sq, sub_self, mul_zero, zero_div]
  let p₀ : Space := mk3 (d * n 0 / D) (d * n 1 / D) (d * n 2 / (4 * D))
  have hp₀ : inner ℝ n p₀ = d := by
    rw [inner_space]; simp only [p₀, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have hnum : n 0 * (d * n 0 / D) + n 1 * (d * n 1 / D) + n 2 * (d * n 2 / (4 * D)) =
        d * ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 / 4) / D := by field_simp [hD_ne]
    rw [hnum, ← hρ_sq]
    exact mul_div_cancel_right₀ d hD_ne
  refine ⟨planeIso p₀ u₁ u₂ hu₁ hu₂ h12, range_planeIso hn hp₀ hu₁ hu₂ h12 hn1 hn2,
    hρ_pos, hD_pos, fun z => ?_⟩
  change (p₀ 0 + z 0 * u₁ 0 + z 1 * u₂ 0) ^ 2 +
    (p₀ 1 + z 0 * u₁ 1 + z 1 * u₂ 1) ^ 2 +
    4 * (p₀ 2 + z 0 * u₁ 2 + z 1 * u₂ 2) ^ 2 =
      d ^ 2 / D + (z 0) ^ 2 + (1 + 3 * ρ ^ 2) * (z 1) ^ 2
  simp only [p₀, u₁, u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
  have h1 : (n 0) ^ 2 + (n 1) ^ 2 = ρ ^ 2 := hρ_sq.symm
  have h2 : (n 2) ^ 2 = 1 - ρ ^ 2 := by linarith
  have hD_def : D = ρ ^ 2 + (n 2) ^ 2 / 4 := rfl
  have hexp :
      (d * n 0 / D + z 0 * (-n 1 / ρ) + z 1 * (n 2 * n 0 / ρ)) ^ 2 +
      (d * n 1 / D + z 0 * (n 0 / ρ) + z 1 * (n 2 * n 1 / ρ)) ^ 2 +
      4 * (d * n 2 / (4 * D) + z 0 * 0 + z 1 * -ρ) ^ 2 =
      ((n 0) ^ 2 + (n 1) ^ 2) * (z 0 / ρ) ^ 2 +
      (((n 0) ^ 2 + (n 1) ^ 2) * (d / D + z 1 * n 2 / ρ) ^ 2 +
      4 * (d * n 2 / (4 * D) - z 1 * ρ) ^ 2) := by ring
  have hA : ρ ^ 2 * (z 0 / ρ) ^ 2 = (z 0) ^ 2 := by
    rw [div_pow, mul_div_cancel₀ _ hρ2_ne]
  have hB : ρ ^ 2 * (d / D + z 1 * n 2 / ρ) ^ 2 + 4 * (d * n 2 / (4 * D) - z 1 * ρ) ^ 2 =
      d ^ 2 * (ρ ^ 2 + (n 2) ^ 2 / 4) / D ^ 2 + (z 1) ^ 2 * ((n 2) ^ 2 + 4 * ρ ^ 2) := by
    field_simp [hρ_ne, hD_ne]; ring
  rw [hexp, h1, hA, hB, ← hD_def, h2]
  field_simp [hD_ne]
  ring

private noncomputable def e3Vec : Space := mk3 0 0 1

private lemma norm_e3Vec : ‖e3Vec‖ = 1 := by rw [e3Vec, norm_mk3]; norm_num

private noncomputable def planeZ0 : Plane := planeOfNormal e3Vec norm_e3Vec 0

private lemma oblate_unique_area : UniqueMax (sectionArea oblateEllipsoid) planeZ0 := by
  let φP := planeIso 0 (mk3 1 0 0) (mk3 0 1 0)
    (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
  have hφP_range : Set.range φP = (planeZ0.val : Set Space) :=
    range_planeIso norm_e3Vec (by simp) _ _ _ (by rw [inner_space]; simp [e3Vec])
      (by rw [inner_space]; simp [e3Vec])
  have hφP_pre : φP ⁻¹' oblateEllipsoid = unitDisk2 := by
    ext z
    simp only [Set.mem_preimage, oblateEllipsoid, unitDisk2, Set.mem_ofPred_eq, φP, planeIso]
    change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
      4 * (0 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 ↔ ‖z‖ ≤ 1
    rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_plane2]
    simp only [zero_add, mul_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact ⟨fun h => Real.sqrt_le_one.mpr h, fun h => by
      have := Real.sq_sqrt (by positivity : 0 ≤ (z 0) ^ 2 + (z 1) ^ 2)
      nlinarith [Real.sqrt_nonneg ((z 0) ^ 2 + (z 1) ^ 2)]⟩
  have hclosedK : IsClosed oblateEllipsoid := isClosed_le (by fun_prop) continuous_const
  intro Q hQP
  obtain ⟨n, d, hn, hQ_eq⟩ := exists_unit_normal Q
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  by_cases hxy : (n 0) ^ 2 + (n 1) ^ 2 = 0
  · have hn0 : n 0 = 0 := by nlinarith
    have hn1 : n 1 = 0 := by nlinarith
    have hn2_sq : (n 2) ^ 2 = 1 := by linarith
    have hn2_ne : n 2 ≠ 0 := by intro h; simp [h] at hn2_sq
    have hd_ne : d ≠ 0 := by
      intro hd0; apply hQP; apply Subtype.ext; apply AffineSubspace.ext
      intro x; change x ∈ (Q.val : Set Space) ↔ x ∈ (planeZ0.val : Set Space)
      rw [hQ_eq, hd0]
      change inner ℝ n x = 0 ↔ inner ℝ e3Vec x = 0
      rw [inner_space, inner_space]; simp only [hn0, hn1, e3Vec, mk3_apply_0, mk3_apply_1,
        mk3_apply_2, zero_mul, zero_add, one_mul]
      rcases sq_eq_one_iff.mp hn2_sq with h | h <;> simp [h]
    let p₀ : Space := mk3 0 0 (d / n 2)
    let φQ := planeIso p₀ (mk3 1 0 0) (mk3 0 1 0)
      (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
    have hφQ_range : Set.range φQ = (Q.val : Set Space) := by
      rw [hQ_eq]
      exact range_planeIso hn (by rw [inner_space]; simp [p₀, hn0, hn1, mul_div_cancel₀ _ hn2_ne])
        _ _ _ (by rw [inner_space]; simp [hn0]) (by rw [inner_space]; simp [hn1])
    have hdn : (d / n 2) ^ 2 = d ^ 2 := by rw [div_pow, hn2_sq, div_one]
    by_cases hd_big : 1 ≤ 4 * d ^ 2
    · have hvol0 : volume (toProd2 '' (φQ ⁻¹' oblateEllipsoid)) = 0 := by
        have hsub : toProd2 '' (φQ ⁻¹' oblateEllipsoid) ⊆ {(0, 0)} := by
          rintro _ ⟨z, hz, rfl⟩
          change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
            4 * (d / n 2 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 at hz
          simp only [zero_add, mul_one, mul_zero, add_zero, hdn] at hz
          have h0 : z 0 = 0 := by nlinarith
          have h1 : z 1 = 0 := by nlinarith
          simp [toProd2, h0, h1]
        exact measure_mono_null hsub (measure_singleton _)
      refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
        (hclosedK.preimage φP.continuous).measurableSet
        (hclosedK.preimage φQ.continuous).measurableSet ?_
      rw [hvol0, hφP_pre]; exact volume_unitDisk2_pos
    · push Not at hd_big
      let r := Real.sqrt (1 - 4 * d ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_lt : r < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_ne_zero hd_ne]
      have hφQ_pre : φQ ⁻¹' oblateEllipsoid = {z : Plane2 | (z 0 / r) ^ 2 + (z 1 / r) ^ 2 ≤ 1} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hr_sq : r ^ 2 = 1 - 4 * d ^ 2 := Real.sq_sqrt (by linarith)
        change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
          4 * (d / n 2 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 ↔ (z 0 / r) ^ 2 + (z 1 / r) ^ 2 ≤ 1
        simp only [zero_add, mul_one, mul_zero, add_zero, hdn]
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr_pos), hr_sq]
        constructor <;> intro h <;> linarith
      refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
        (hclosedK.preimage φP.continuous).measurableSet
        (hclosedK.preimage φQ.continuous).measurableSet ?_
      rw [hφP_pre, hφQ_pre]; exact volume_ellipse_lt_disk hr_pos hr_pos (by nlinarith)
  · obtain ⟨φQ, hφQ_range, hρ_pos, hD_pos, hquad⟩ := oblate_nonhoriz_frame (d := d) hn hxy
    rw [← hQ_eq] at hφQ_range
    let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
    let D := ρ ^ 2 + (n 2) ^ 2 / 4
    by_cases hrem : 1 ≤ d ^ 2 / D
    · have hvol0 : volume (toProd2 '' (φQ ⁻¹' oblateEllipsoid)) = 0 := by
        have hsub : toProd2 '' (φQ ⁻¹' oblateEllipsoid) ⊆ {(0, 0)} := by
          rintro _ ⟨z, hz, rfl⟩
          change (φQ z 0) ^ 2 + (φQ z 1) ^ 2 + 4 * (φQ z 2) ^ 2 ≤ 1 at hz
          rw [hquad z] at hz
          have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg ρ]
          have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg ρ]
          simp [toProd2, h0, h1]
        exact measure_mono_null hsub (measure_singleton _)
      refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
        (hclosedK.preimage φP.continuous).measurableSet
        (hclosedK.preimage φQ.continuous).measurableSet ?_
      rw [hvol0, hφP_pre]; exact volume_unitDisk2_pos
    · push Not at hrem
      let c := 1 - d ^ 2 / D
      have hc_pos : 0 < c := by linarith
      have hc_le : c ≤ 1 := by
        have hnn : 0 ≤ d ^ 2 / D := by positivity
        linarith
      let r₁ := Real.sqrt c
      let r₂ := Real.sqrt (c / (1 + 3 * ρ ^ 2))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hc_pos
      have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
      have hprod_lt : r₁ * r₂ < 1 := by
        have h1 : r₁ * r₂ = Real.sqrt (c ^ 2 / (1 + 3 * ρ ^ 2)) := by
          rw [← Real.sqrt_mul hc_pos.le]; congr 1; ring
        have hden : 0 < 1 + 3 * ρ ^ 2 := by positivity
        rw [h1, Real.sqrt_lt' one_pos, one_pow, div_lt_one hden]
        nlinarith [sq_pos_of_pos hρ_pos]
      have hφQ_pre : φQ ⁻¹' oblateEllipsoid = {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        change (φQ z 0) ^ 2 + (φQ z 1) ^ 2 + 4 * (φQ z 2) ^ 2 ≤ 1 ↔ _
        rw [hquad z, div_pow, div_pow, Real.sq_sqrt hc_pos.le,
          Real.sq_sqrt (div_pos hc_pos (by positivity)).le, div_div_eq_mul_div, ← add_div,
          div_le_one hc_pos]
        constructor <;> intro h <;> linarith
      refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
        (hclosedK.preimage φP.continuous).measurableSet
        (hclosedK.preimage φQ.continuous).measurableSet ?_
      rw [hφP_pre, hφQ_pre]; exact volume_ellipse_lt_disk hr₁_pos hr₂_pos hprod_lt

private lemma oblate_unique_perimeter : UniqueMax (sectionPerimeter oblateEllipsoid) planeZ0 := by
  let φP := planeIso 0 (mk3 1 0 0) (mk3 0 1 0)
    (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
  have hφP_range : Set.range φP = (planeZ0.val : Set Space) :=
    range_planeIso norm_e3Vec (by simp) _ _ _ (by rw [inner_space]; simp [e3Vec])
      (by rw [inner_space]; simp [e3Vec])
  have hφP_pre : φP ⁻¹' oblateEllipsoid = unitDisk2 := by
    ext z
    simp only [Set.mem_preimage, oblateEllipsoid, unitDisk2, Set.mem_ofPred_eq, φP, planeIso]
    change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
      4 * (0 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 ↔ ‖z‖ ≤ 1
    rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_plane2]
    simp only [zero_add, mul_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact ⟨fun h => Real.sqrt_le_one.mpr h, fun h => by
      have := Real.sq_sqrt (by positivity : 0 ≤ (z 0) ^ 2 + (z 1) ^ 2)
      nlinarith [Real.sqrt_nonneg ((z 0) ^ 2 + (z 1) ^ 2)]⟩
  have hperP : sectionPerimeter oblateEllipsoid planeZ0 = Measure.hausdorffMeasure 1 unitCircle2 := by
    have hint : (interior (φP ⁻¹' oblateEllipsoid)).Nonempty := by
      rw [hφP_pre]
      refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun z hz => ?_, Metric.isOpen_ball,
        Metric.mem_ball_self one_pos⟩⟩
      simp only [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    rw [sectionPerimeter_eq_frontier φP hφP_range hint, hφP_pre, frontier_unitDisk2]
  intro Q hQP
  rw [hperP]
  obtain ⟨n, d, hn, hQ_eq⟩ := exists_unit_normal Q
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  by_cases hxy : (n 0) ^ 2 + (n 1) ^ 2 = 0
  · have hn0 : n 0 = 0 := by nlinarith
    have hn1 : n 1 = 0 := by nlinarith
    have hn2_sq : (n 2) ^ 2 = 1 := by linarith
    have hn2_ne : n 2 ≠ 0 := by intro h; simp [h] at hn2_sq
    have hd_ne : d ≠ 0 := by
      intro hd0; apply hQP; apply Subtype.ext; apply AffineSubspace.ext
      intro x; change x ∈ (Q.val : Set Space) ↔ x ∈ (planeZ0.val : Set Space)
      rw [hQ_eq, hd0]
      change inner ℝ n x = 0 ↔ inner ℝ e3Vec x = 0
      rw [inner_space, inner_space]; simp only [hn0, hn1, e3Vec, mk3_apply_0, mk3_apply_1,
        mk3_apply_2, zero_mul, zero_add, one_mul]
      rcases sq_eq_one_iff.mp hn2_sq with h | h <;> simp [h]
    let p₀ : Space := mk3 0 0 (d / n 2)
    let φQ := planeIso p₀ (mk3 1 0 0) (mk3 0 1 0)
      (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
    have hφQ_range : Set.range φQ = (Q.val : Set Space) := by
      rw [hQ_eq]
      exact range_planeIso hn (by rw [inner_space]; simp [p₀, hn0, hn1, mul_div_cancel₀ _ hn2_ne])
        _ _ _ (by rw [inner_space]; simp [hn0]) (by rw [inner_space]; simp [hn1])
    have hdn : (d / n 2) ^ 2 = d ^ 2 := by rw [div_pow, hn2_sq, div_one]
    by_cases hd_big : 1 ≤ 4 * d ^ 2
    · have hsub : slice oblateEllipsoid Q ⊆ {p₀} := by
        intro x ⟨hxK, hxQ⟩
        rw [← hφQ_range] at hxQ; obtain ⟨z, rfl⟩ := hxQ
        change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
          4 * (d / n 2 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 at hxK
        simp only [zero_add, mul_one, mul_zero, add_zero, hdn] at hxK
        have h0 : z 0 = 0 := by nlinarith
        have h1 : z 1 = 0 := by nlinarith
        change p₀ + z 0 • mk3 1 0 0 + z 1 • mk3 0 1 0 = p₀
        simp [h0, h1]
      have hdiam0 : Metric.ediam (slice oblateEllipsoid Q) = 0 :=
        le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
      have hfr0 : Module.finrank ℝ (affineSpan ℝ (slice oblateEllipsoid Q)).direction ≠ 2 := by
        intro h2
        have hle2 := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
        rw [direction_affineSpan, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hle2
        rw [direction_affineSpan] at h2
        omega
      change (if Module.finrank ℝ (affineSpan ℝ (slice oblateEllipsoid Q)).direction = 2
        then Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (slice oblateEllipsoid Q))
        else 2 * Metric.ediam (slice oblateEllipsoid Q)) < _
      rw [if_neg hfr0, hdiam0, mul_zero]
      exact hausdorff1_unitCircle2_pos
    · push Not at hd_big
      let r := Real.sqrt (1 - 4 * d ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_lt : r < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_ne_zero hd_ne]
      have hφQ_pre : φQ ⁻¹' oblateEllipsoid = {z : Plane2 | (z 0 / r) ^ 2 + (z 1 / r) ^ 2 ≤ 1} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hr_sq : r ^ 2 = 1 - 4 * d ^ 2 := Real.sq_sqrt (by linarith)
        change (0 + z 0 * 1 + z 1 * 0) ^ 2 + (0 + z 0 * 0 + z 1 * 1) ^ 2 +
          4 * (d / n 2 + z 0 * 0 + z 1 * 0) ^ 2 ≤ 1 ↔ (z 0 / r) ^ 2 + (z 1 / r) ^ 2 ≤ 1
        simp only [zero_add, mul_one, mul_zero, add_zero, hdn]
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr_pos), hr_sq]
        constructor <;> intro h <;> linarith
      have hint : (interior (φQ ⁻¹' oblateEllipsoid)).Nonempty := by
        rw [hφQ_pre]
        refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 r, fun z hz => ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hr_pos⟩⟩
        simp only [Metric.mem_ball, dist_zero_right] at hz
        have hsq : (z 0) ^ 2 + (z 1) ^ 2 < r ^ 2 := by
          rw [← norm_sq_plane2]; nlinarith [norm_nonneg z]
        change (z 0 / r) ^ 2 + (z 1 / r) ^ 2 ≤ 1
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr_pos)]; exact hsq.le
      rw [sectionPerimeter_eq_frontier φQ hφQ_range hint, hφQ_pre]
      exact hausdorff1_ellipse_lt_circle hr_pos hr_pos hr_lt.le hr_lt
  · obtain ⟨φQ, hφQ_range, hρ_pos, hD_pos, hquad⟩ := oblate_nonhoriz_frame (d := d) hn hxy
    rw [← hQ_eq] at hφQ_range
    let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
    let D := ρ ^ 2 + (n 2) ^ 2 / 4
    by_cases hrem : 1 ≤ d ^ 2 / D
    · have hsub : slice oblateEllipsoid Q ⊆ {φQ 0} := by
        intro x ⟨hxK, hxQ⟩
        rw [← hφQ_range] at hxQ; obtain ⟨z, rfl⟩ := hxQ
        change (φQ z 0) ^ 2 + (φQ z 1) ^ 2 + 4 * (φQ z 2) ^ 2 ≤ 1 at hxK
        rw [hquad z] at hxK
        have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg ρ]
        have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg ρ]
        have hz0 : z = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        simp [hz0]
      have hdiam0 : Metric.ediam (slice oblateEllipsoid Q) = 0 :=
        le_antisymm ((Metric.ediam_mono hsub).trans (by simp)) bot_le
      have hfr0 : Module.finrank ℝ (affineSpan ℝ (slice oblateEllipsoid Q)).direction ≠ 2 := by
        intro h2
        have hle2 := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
        rw [direction_affineSpan, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hle2
        rw [direction_affineSpan] at h2
        omega
      change (if Module.finrank ℝ (affineSpan ℝ (slice oblateEllipsoid Q)).direction = 2
        then Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (slice oblateEllipsoid Q))
        else 2 * Metric.ediam (slice oblateEllipsoid Q)) < _
      rw [if_neg hfr0, hdiam0, mul_zero]
      exact hausdorff1_unitCircle2_pos
    · push Not at hrem
      let c := 1 - d ^ 2 / D
      have hc_pos : 0 < c := by linarith
      have hc_le : c ≤ 1 := by
        have hnn : 0 ≤ d ^ 2 / D := by positivity
        linarith
      let r₁ := Real.sqrt c
      let r₂ := Real.sqrt (c / (1 + 3 * ρ ^ 2))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hc_pos
      have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
      have hr₁_le : r₁ ≤ 1 := Real.sqrt_le_one.mpr hc_le
      have hr₂_lt : r₂ < 1 := by
        have hden : 0 < 1 + 3 * ρ ^ 2 := by positivity
        rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hden]; nlinarith [sq_pos_of_pos hρ_pos]
      have hφQ_pre : φQ ⁻¹' oblateEllipsoid = {z : Plane2 | (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1} := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        change (φQ z 0) ^ 2 + (φQ z 1) ^ 2 + 4 * (φQ z 2) ^ 2 ≤ 1 ↔ _
        rw [hquad z, div_pow, div_pow, Real.sq_sqrt hc_pos.le,
          Real.sq_sqrt (div_pos hc_pos (by positivity)).le, div_div_eq_mul_div, ← add_div,
          div_le_one hc_pos]
        constructor <;> intro h <;> linarith
      have hint : (interior (φQ ⁻¹' oblateEllipsoid)).Nonempty := by
        rw [hφQ_pre]
        refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 r₂, fun z hz => ?_, Metric.isOpen_ball,
          Metric.mem_ball_self hr₂_pos⟩⟩
        simp only [Metric.mem_ball, dist_zero_right] at hz
        have hsq : (z 0) ^ 2 + (z 1) ^ 2 < r₂ ^ 2 := by
          rw [← norm_sq_plane2]; nlinarith [norm_nonneg z]
        have hr2_le_r1 : r₂ ^ 2 ≤ r₁ ^ 2 := by
          rw [Real.sq_sqrt (div_pos hc_pos (by positivity)).le, Real.sq_sqrt hc_pos.le]
          exact div_le_self hc_pos.le (by nlinarith [sq_nonneg ρ])
        have h1 : (z 0 / r₁) ^ 2 ≤ (z 0 / r₂) ^ 2 := by
          rw [div_pow, div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr₂_pos) hr2_le_r1
        have h2 : (z 0 / r₂) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1 := by
          rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr₂_pos)]; exact hsq.le
        change (z 0 / r₁) ^ 2 + (z 1 / r₂) ^ 2 ≤ 1
        linarith
      rw [sectionPerimeter_eq_frontier φQ hφQ_range hint, hφQ_pre]
      exact hausdorff1_ellipse_lt_circle hr₁_pos hr₂_pos hr₁_le hr₂_lt

private lemma oblate_case_zero :
    ∃ (K : Set Space) (P Q : Plane), IsCompact K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ UniqueMax (sectionArea K) P ∧
      UniqueMax (sectionPerimeter K) Q ∧ AtAngle P Q 0 := by
  have hclosedK : IsClosed oblateEllipsoid := isClosed_le (by fun_prop) continuous_const
  refine ⟨oblateEllipsoid, planeZ0, planeZ0, ?_, ?_, ?_,
    oblate_unique_area, oblate_unique_perimeter, ?_⟩
  · have hbdd : Bornology.IsBounded oblateEllipsoid := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 1 := by
        rw [norm_sq_space]; change (x 0) ^ 2 + (x 1) ^ 2 + 4 * (x 2) ^ 2 ≤ 1 at hx
        nlinarith [sq_nonneg (x 2)]
      nlinarith [norm_nonneg x]
    exact Metric.isCompact_of_isClosed_isBounded hclosedK hbdd
  · intro x hx y hy a b ha hb hab
    change (x 0) ^ 2 + (x 1) ^ 2 + 4 * (x 2) ^ 2 ≤ 1 at hx
    change (y 0) ^ 2 + (y 1) ^ 2 + 4 * (y 2) ^ 2 ≤ 1 at hy
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 + 4 * (a * x 2 + b * y 2) ^ 2 ≤ 1
    have hq (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq] at hb ⊢
      nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]
    nlinarith [hq (x 0) (y 0), hq (x 1) (y 1), hq (x 2) (y 2)]
  · refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx
    simp only [Metric.mem_ball, dist_zero_right] at hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < 1 / 4 := by
      rw [← norm_sq_space]; nlinarith [norm_nonneg x]
    change (x 0) ^ 2 + (x 1) ^ 2 + 4 * (x 2) ^ 2 ≤ 1
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · refine ⟨e3Vec, e3Vec, norm_e3Vec, norm_e3Vec,
      fun w hw => (planeOfNormal_direction e3Vec norm_e3Vec 0 w).mp hw,
      fun w hw => (planeOfNormal_direction e3Vec norm_e3Vec 0 w).mp hw, ?_⟩
    rw [real_inner_self_eq_norm_sq, norm_e3Vec, Real.cos_zero]; norm_num

/-! ### Section 3: Case theta in (0, pi/2] — Oblique double cone and area uniqueness -/

private noncomputable def cA : ℝ := 201 / 200
private noncomputable def cL : ℝ := 63 / 50

private lemma cA_gt_one : 1 < cA := by norm_num [cA]
private lemma cA_pos : 0 < cA := by norm_num [cA]
private lemma cL_pos : 0 < cL := by norm_num [cL]
private lemma cA_lt_cL : cA < cL := by norm_num [cA, cL]

private lemma cL_lt_four_div_pi : cL < 4 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  have hpi := Real.pi_lt_d2
  norm_num [cL]
  linarith

private def stdCone : Set Space :=
  {x | Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2| ≤ 1}

private lemma stdCone_norm_subadd (x y : Space) :
    Real.sqrt ((x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2) + |x 2 + y 2| ≤
      (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2|) +
      (Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) + |y 2|) := by
  have h1 : Real.sqrt ((x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2) ≤
      Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) := by
    have htri := norm_add_le (mk2 (x 0) (x 1)) (mk2 (y 0) (y 1))
    have hsum : mk2 (x 0) (x 1) + mk2 (y 0) (y 1) = mk2 (x 0 + y 0) (x 1 + y 1) := by
      ext i; fin_cases i <;> simp [mk2]
    rw [hsum, norm_mk2, norm_mk2, norm_mk2] at htri
    exact htri
  have h2 : |x 2 + y 2| ≤ |x 2| + |y 2| := abs_add_le _ _
  linarith

private lemma stdCone_compact : IsCompact stdCone := by
  have hclosed : IsClosed stdCone := by
    refine isClosed_le ?_ continuous_const
    fun_prop
  have hbdd : Bornology.IsBounded stdCone := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    change Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2| ≤ 1 at hx
    have hr : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ 1 := by linarith [abs_nonneg (x 2)]
    have hz : |x 2| ≤ 1 := by linarith [Real.sqrt_nonneg ((x 0) ^ 2 + (x 1) ^ 2)]
    have hxy : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ (x 0) ^ 2 + (x 1) ^ 2)
      nlinarith [Real.sqrt_nonneg ((x 0) ^ 2 + (x 1) ^ 2)]
    have hz2 : (x 2) ^ 2 ≤ 1 := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by rw [norm_sq_space]; linarith
    nlinarith [norm_nonneg x]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma stdCone_convex : Convex ℝ stdCone := by
  intro x hx y hy a b ha hb hab
  change Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2| ≤ 1 at hx
  change Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) + |y 2| ≤ 1 at hy
  change Real.sqrt ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) + |a * x 2 + b * y 2| ≤ 1
  have hsub := stdCone_norm_subadd (a • x) (b • y)
  have hsmul (t : ℝ) (ht : 0 ≤ t) (u : Space) :
      Real.sqrt (((t • u) 0) ^ 2 + ((t • u) 1) ^ 2) + |(t • u) 2| =
        t * (Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) + |u 2|) := by
    have h1 : ((t • u) 0) ^ 2 + ((t • u) 1) ^ 2 = t ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by
      change (t * u 0) ^ 2 + (t * u 1) ^ 2 = _; ring
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    change t * Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) + |t * u 2| = _
    rw [abs_mul, abs_of_nonneg ht]; ring
  rw [hsmul a ha x, hsmul b hb y] at hsub
  calc Real.sqrt ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) + |a * x 2 + b * y 2|
      ≤ a * (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2|) +
        b * (Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2) + |y 2|) := hsub
    _ ≤ a * 1 + b * 1 := by nlinarith
    _ = 1 := by linarith

private lemma stdCone_interior_nonempty : (interior stdCone).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  simp only [Metric.mem_ball, dist_zero_right] at hx
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < 1 / 4 := by
    rw [← norm_sq_space]; nlinarith [norm_nonneg x]
  have hr : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (x 2)]⟩
  have hz : |x 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
                by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  change Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) + |x 2| ≤ 1
  linarith

private noncomputable def coneLinEquiv (θ : ℝ) (hsin : Real.sin θ ≠ 0) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun u => mk3 (cA * u 0) (u 1 + cL * Real.cos θ * u 2) (-(cL * Real.sin θ) * u 2)
    invFun := fun x => mk3 (x 0 / cA) (x 1 + (Real.cos θ / Real.sin θ) * x 2)
      (-x 2 / (cL * Real.sin θ))
    map_add' := fun u v => by ext i; fin_cases i <;> simp [mk3] <;> ring
    map_smul' := fun r u => by ext i; fin_cases i <;> simp [mk3] <;> ring
    left_inv := fun u => by
      have h1 : cA ≠ 0 := cA_pos.ne'
      have h2 : cL * Real.sin θ ≠ 0 := mul_ne_zero cL_pos.ne' hsin
      ext i; fin_cases i
      · simp [mk3, mul_div_cancel_left₀ _ h1]
      · simp [mk3]; field_simp [hsin]; ring
      · simp [mk3]; field_simp [cL_pos.ne', hsin]
    right_inv := fun x => by
      have h1 : cA ≠ 0 := cA_pos.ne'
      have h2 : cL * Real.sin θ ≠ 0 := mul_ne_zero cL_pos.ne' hsin
      ext i; fin_cases i
      · simp [mk3, mul_div_cancel₀ _ h1]
      · simp [mk3]; field_simp [cL_pos.ne', hsin]; ring
      · simp [mk3]; field_simp [cL_pos.ne', hsin]
  }

private noncomputable def coneK (θ : ℝ) (hsin : Real.sin θ ≠ 0) : Set Space :=
  coneLinEquiv θ hsin '' stdCone

private lemma coneK_compact (θ : ℝ) (hsin : Real.sin θ ≠ 0) : IsCompact (coneK θ hsin) :=
  stdCone_compact.image (coneLinEquiv θ hsin).continuous

private lemma coneK_convex (θ : ℝ) (hsin : Real.sin θ ≠ 0) : Convex ℝ (coneK θ hsin) :=
  stdCone_convex.linear_image (coneLinEquiv θ hsin).toLinearMap

private lemma coneK_interior_nonempty (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (interior (coneK θ hsin)).Nonempty := by
  have heq : interior (coneK θ hsin) = (coneLinEquiv θ hsin) '' interior stdCone :=
    (coneLinEquiv θ hsin).toHomeomorph.image_interior stdCone |>.symm
  rw [heq]
  exact stdCone_interior_nonempty.image _

private noncomputable def nQVec (θ : ℝ) : Space := mk3 0 (Real.sin θ) (Real.cos θ)

private lemma norm_nQVec (θ : ℝ) : ‖nQVec θ‖ = 1 := by
  rw [nQVec, norm_mk3]
  have h1 : (0 : ℝ) ^ 2 + Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  rw [h1, Real.sqrt_one]

private noncomputable def planeQ (θ : ℝ) : Plane := planeOfNormal (nQVec θ) (norm_nQVec θ) 0

private lemma cone_atAngle {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    AtAngle planeZ0 (planeQ θ) θ := by
  refine ⟨e3Vec, nQVec θ, norm_e3Vec, norm_nQVec θ,
    fun w hw => (planeOfNormal_direction e3Vec norm_e3Vec 0 w).mp hw,
    fun w hw => (planeOfNormal_direction (nQVec θ) (norm_nQVec θ) 0 w).mp hw, ?_⟩
  rw [inner_space]
  simp only [e3Vec, nQVec, mk3_apply_0, mk3_apply_1, mk3_apply_2, zero_mul, zero_add, one_mul]
  exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)

/-! #### Exact 1D integrals and Area_XY upper bound -/

private lemma integral_sqrt_one_sub_sq_Icc :
    ∫ y in (-1 : ℝ)..1, Real.sqrt (1 - y ^ 2) = Real.pi / 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun u => -Real.sin u)
    (g := fun y => Real.sqrt (1 - y ^ 2))
    (fun x _ => Real.hasDerivAt_cos x)
    (Real.continuous_sin.neg.continuousOn)
    (by fun_prop)
  rw [Real.cos_zero, Real.cos_pi] at hsub
  rw [intervalIntegral.integral_symm 1 (-1)]
  have hneg : -(∫ y in (1 : ℝ)..(-1), Real.sqrt (1 - y ^ 2)) =
      ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ 2 := by
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
    have h1 : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by
      have := Real.sin_sq_add_cos_sq u; linarith
    simp only [Function.comp_apply, h1, Real.sqrt_sq hsin_nn]
    ring
  rw [hneg, integral_sin_sq]
  simp

private lemma volume_ellipse_cA :
    volume {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + p.2 ^ 2) ≤ 1} =
      ENNReal.ofReal (Real.pi * cA) := by
  let S : Set (ℝ × ℝ) := {p | Real.sqrt ((p.1 / cA) ^ 2 + p.2 ^ 2) ≤ 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
  have hslice (y : ℝ) :
      volume ((fun x => (x, y)) ⁻¹' S) =
        if y ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (2 * cA * Real.sqrt (1 - y ^ 2)) else 0 := by
    split_ifs with hy
    · have heq : ((fun x => (x, y)) ⁻¹' S) =
          Icc (-(cA * Real.sqrt (1 - y ^ 2))) (cA * Real.sqrt (1 - y ^ 2)) := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc]
        rw [Real.sqrt_le_one]
        have hcA2 : 0 < cA ^ 2 := sq_pos_of_pos cA_pos
        have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        constructor
        · intro h
          have hx2 : x ^ 2 ≤ (cA * Real.sqrt (1 - y ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h1y]
            rw [div_pow] at h
            have h' : x ^ 2 / cA ^ 2 ≤ 1 - y ^ 2 := by linarith
            linarith [(div_le_iff₀ hcA2).mp h']
          exact abs_le.mp (by
            have hnn : 0 ≤ cA * Real.sqrt (1 - y ^ 2) := mul_nonneg cA_pos.le (Real.sqrt_nonneg _)
            nlinarith [sq_abs x, abs_nonneg x])
        · intro ⟨hlo, hhi⟩
          have hx2 : x ^ 2 ≤ (cA * Real.sqrt (1 - y ^ 2)) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
          rw [mul_pow, Real.sq_sqrt h1y] at hx2
          rw [div_pow]
          have : x ^ 2 / cA ^ 2 ≤ 1 - y ^ 2 := (div_le_iff₀ hcA2).mpr (by linarith)
          linarith
      rw [heq, Real.volume_Icc]
      congr 1; ring
    · have hemp : ((fun x => (x, y)) ⁻¹' S) = ∅ := by
        ext x; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have h1 := Real.sqrt_le_one.mp h
        have hy2 : 1 < y ^ 2 := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h' | h' <;> nlinarith
        nlinarith [sq_nonneg (x / cA)]
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hcont : ContinuousOn (fun y : ℝ => 2 * cA * Real.sqrt (1 - y ^ 2)) (Icc (-1) 1) := by
    fun_prop
  have hint : IntegrableOn (fun y : ℝ => 2 * cA * Real.sqrt (1 - y ^ 2)) (Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  have hlin : (∫⁻ y : ℝ, if y ∈ Icc (-1 : ℝ) 1 then
      ENNReal.ofReal (2 * cA * Real.sqrt (1 - y ^ 2)) else 0) =
      ∫⁻ y in Icc (-1 : ℝ) 1, ENNReal.ofReal (2 * cA * Real.sqrt (1 - y ^ 2)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext y; by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg (by norm_num) cA_pos.le) (Real.sqrt_nonneg _)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_Icc]
  congr 1; ring

private lemma area_XY_bound {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    volume {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + (c * p.2) ^ 2) + s * |p.2| ≤ 1} ≤
      ENNReal.ofReal (Real.pi / (c + (4 / Real.pi) * s)) := by
  have hcs_pos : 0 < c + s := by nlinarith [mul_nonneg hc hs]
  let S : Set (ℝ × ℝ) := {p | Real.sqrt (p.1 ^ 2 + (c * p.2) ^ 2) + s * |p.2| ≤ 1}
  have hS_meas : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
  let R : ℝ := 1 / (c + s)
  have hR_pos : 0 < R := div_pos one_pos hcs_pos
  let g : ℝ → ℝ := fun y => Real.sqrt ((1 - (c + s) * |y|) * (1 + (c - s) * |y|))
  have hquad_id (y : ℝ) :
      (1 - s * |y|) ^ 2 - (c * y) ^ 2 = (1 - (c + s) * |y|) * (1 + (c - s) * |y|) := by
    have habs : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [habs]
  have hslice (y : ℝ) :
      volume ((fun x => (x, y)) ⁻¹' S) = if y ∈ Icc (-R) R then ENNReal.ofReal (2 * g y) else 0 := by
    split_ifs with hy
    · have habs_le : |y| ≤ R := abs_le.mpr hy
      have h1_nn : 0 ≤ 1 - (c + s) * |y| := by
        have := (mul_le_mul_of_nonneg_left habs_le hcs_pos.le)
        rw [mul_one_div_cancel hcs_pos.ne'] at this; linarith
      have h2_nn : 0 ≤ 1 + (c - s) * |y| := by
        have hle : s * |y| ≤ (c + s) * |y| := by nlinarith [abs_nonneg y]
        nlinarith [mul_nonneg hc (abs_nonneg y)]
      have h1s_nn : 0 ≤ 1 - s * |y| := by nlinarith [mul_nonneg hc (abs_nonneg y)]
      have heq : ((fun x => (x, y)) ⁻¹' S) = Icc (-g y) (g y) := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc]
        have hiff : Real.sqrt (x ^ 2 + (c * y) ^ 2) + s * |y| ≤ 1 ↔
            x ^ 2 ≤ (1 - (c + s) * |y|) * (1 + (c - s) * |y|) := by
          rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
          constructor
          · intro ⟨_, h⟩; linarith [hquad_id y]
          · intro h; refine ⟨h1s_nn, ?_⟩; linarith [hquad_id y]
        rw [hiff]
        have hg_sq : (g y) ^ 2 = (1 - (c + s) * |y|) * (1 + (c - s) * |y|) :=
          Real.sq_sqrt (mul_nonneg h1_nn h2_nn)
        rw [← hg_sq]
        constructor
        · intro hx2
          exact abs_le.mp (by nlinarith [sq_abs x, abs_nonneg x, Real.sqrt_nonneg ((1 - (c + s) * |y|) * (1 + (c - s) * |y|))])
        · intro ⟨hlo, hhi⟩
          nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
      rw [heq, Real.volume_Icc]
      congr 1; ring
    · have hemp : ((fun x => (x, y)) ⁻¹' S) = ∅ := by
        ext x; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hge : c * |y| ≤ Real.sqrt (x ^ 2 + (c * y) ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, sq_abs]; nlinarith [sq_nonneg x]
        have habs_gt : R < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h' | h'
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs y)
          · exact lt_of_lt_of_le h' (le_abs_self y)
        have hgt : 1 < (c + s) * |y| := by
          have := mul_lt_mul_of_pos_left habs_gt hcs_pos
          rwa [mul_one_div_cancel hcs_pos.ne'] at this
        linarith
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hcont : ContinuousOn (fun y => 2 * g y) (Icc (-R) R) := by fun_prop
  have hint : IntegrableOn (fun y => 2 * g y) (Icc (-R) R) volume := hcont.integrableOn_Icc
  have hlin : (∫⁻ y : ℝ, if y ∈ Icc (-R) R then ENNReal.ofReal (2 * g y) else 0) =
      ENNReal.ofReal (∫ y in (-R)..R, 2 * g y) := by
    have h1 : (∫⁻ y : ℝ, if y ∈ Icc (-R) R then ENNReal.ofReal (2 * g y) else 0) =
        ∫⁻ y in Icc (-R) R, ENNReal.ofReal (2 * g y) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext y; by_cases hy : y ∈ Icc (-R) R <;> simp [hy]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => by positivity),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [hlin]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Symmetry: integral on [-R, R] = 2 * integral on [0, R]
  have heven : ∫ y in (-R)..R, 2 * g y = 4 * ∫ y in (0 : ℝ)..R,
      Real.sqrt ((1 - (c + s) * y) * (1 + (c - s) * y)) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -R) (b := 0) (c := R)
      ((by fun_prop : Continuous (fun y => 2 * g y)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun y => 2 * g y)).intervalIntegrable _ _)).symm
    rw [hsplit]
    have hneg : ∫ y in (-R)..0, 2 * g y = ∫ y in (0 : ℝ)..R, 2 * g y := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun y => 2 * g y)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [g, abs_neg]
    rw [hneg, ← two_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hR_pos.le] at hy
    simp only [g, abs_of_nonneg hy.1]; ring
  rw [heven]
  -- Substitute y = cos u / (c + s) for u in [0, pi/2]
  let lam : ℝ := (c - s) / (c + s)
  have hsub : ∫ y in (0 : ℝ)..R, Real.sqrt ((1 - (c + s) * y) * (1 + (c - s) * y)) =
      (1 / (c + s)) * ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => Real.cos t / (c + s)) (-Real.sin u / (c + s)) u :=
      fun u _ => (Real.hasDerivAt_cos u).div_const (c + s)
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun t => Real.cos t / (c + s))
      (f' := fun t => -Real.sin t / (c + s))
      (g := fun y => Real.sqrt ((1 - (c + s) * y) * (1 + (c - s) * y)))
      hderiv
      ((Real.continuous_sin.neg.div_const (c + s)).continuousOn)
      (by fun_prop)
    rw [Real.cos_zero, Real.cos_pi_div_two, zero_div] at hcomp
    rw [intervalIntegral.integral_symm R 0]
    have hneg_eq : -(∫ y in R..(0 : ℝ), Real.sqrt ((1 - (c + s) * y) * (1 + (c - s) * y))) =
        (1 / (c + s)) * ∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u := by
      rw [← hcomp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Function.comp_apply, lam]
      have h1 : (c + s) * (Real.cos u / (c + s)) = Real.cos u := mul_div_cancel₀ _ hcs_pos.ne'
      have h2 : (c - s) * (Real.cos u / (c + s)) = (c - s) / (c + s) * Real.cos u := by ring
      rw [h1, h2]; ring
    exact hneg_eq
  rw [hsub]
  -- Pointwise tangent-line bound on [0, pi/2]:
  -- sqrt((1 - cos u)*(1 + lam*cos u)) * sin u <= sin^2 u - (s/(c+s))*(cos u - cos^2 u)
  have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
      Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u ≤
        Real.sin u ^ 2 - (s / (c + s)) * (Real.cos u - Real.cos u ^ 2) := by
    have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hcos_le : Real.cos u ≤ 1 := Real.cos_le_one u
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have h1mc : 0 ≤ 1 - Real.cos u := by linarith
    have h1pc : 0 < 1 + Real.cos u := by linarith
    have h1plam : 0 ≤ 1 + lam * Real.cos u := by
      have hlam_ge : -1 ≤ lam := by
        dsimp [lam]; rw [le_div_iff₀ hcs_pos]; linarith
      nlinarith
    have hsqrt_amgm : Real.sqrt (1 + lam * Real.cos u) ≤
        Real.sqrt (1 + Real.cos u) +
          ((lam - 1) * Real.cos u) / (2 * Real.sqrt (1 + Real.cos u)) := by
      have hden : 0 < 2 * Real.sqrt (1 + Real.cos u) := by positivity
      rw [← sub_nonneg]
      have : Real.sqrt (1 + Real.cos u) + ((lam - 1) * Real.cos u) / (2 * Real.sqrt (1 + Real.cos u)) -
          Real.sqrt (1 + lam * Real.cos u) =
          (Real.sqrt (1 + Real.cos u) - Real.sqrt (1 + lam * Real.cos u)) ^ 2 /
            (2 * Real.sqrt (1 + Real.cos u)) := by
        field_simp [hden.ne']
        rw [sub_sq, Real.sq_sqrt h1pc.le, show Real.cos u * lam = lam * Real.cos u by ring,
          Real.sq_sqrt h1plam]
        ring
      rw [this]; positivity
    have hlam1 : (lam - 1) / 2 = -(s / (c + s)) := by
      dsimp [lam]; field_simp [hcs_pos.ne']; ring
    have hsin2 : (1 - Real.cos u) * (1 + Real.cos u) = Real.sin u ^ 2 := by
      have := Real.sin_sq_add_cos_sq u; nlinarith
    have hprod_sqrt : Real.sqrt (1 - Real.cos u) * Real.sqrt (1 + Real.cos u) = Real.sin u := by
      rw [← Real.sqrt_mul h1mc, hsin2, Real.sqrt_sq hsin_nn]
    calc Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u
        = Real.sqrt (1 - Real.cos u) * Real.sin u * Real.sqrt (1 + lam * Real.cos u) := by
            rw [Real.sqrt_mul h1mc]; ring
      _ ≤ Real.sqrt (1 - Real.cos u) * Real.sin u *
            (Real.sqrt (1 + Real.cos u) +
              ((lam - 1) * Real.cos u) / (2 * Real.sqrt (1 + Real.cos u))) :=
            mul_le_mul_of_nonneg_left hsqrt_amgm (by positivity)
      _ = Real.sin u ^ 2 - (s / (c + s)) * (Real.cos u - Real.cos u ^ 2) := by
            have hsr_ne : Real.sqrt (1 + Real.cos u) ≠ 0 := (Real.sqrt_pos.mpr h1pc).ne'
            have hkey : Real.sqrt (1 - Real.cos u) * Real.sin u / Real.sqrt (1 + Real.cos u) =
                1 - Real.cos u := by
              rw [div_eq_iff hsr_ne]
              calc Real.sqrt (1 - Real.cos u) * Real.sin u
                  = Real.sqrt (1 - Real.cos u) * (Real.sqrt (1 - Real.cos u) * Real.sqrt (1 + Real.cos u)) := by
                      rw [hprod_sqrt]
                _ = (Real.sqrt (1 - Real.cos u) * Real.sqrt (1 - Real.cos u)) * Real.sqrt (1 + Real.cos u) := by ring
                _ = (1 - Real.cos u) * Real.sqrt (1 + Real.cos u) := by rw [Real.mul_self_sqrt h1mc]
            calc Real.sqrt (1 - Real.cos u) * Real.sin u *
                  (Real.sqrt (1 + Real.cos u) +
                    ((lam - 1) * Real.cos u) / (2 * Real.sqrt (1 + Real.cos u)))
                = (Real.sqrt (1 - Real.cos u) * Real.sqrt (1 + Real.cos u)) * Real.sin u +
                  ((lam - 1) / 2) * Real.cos u *
                    (Real.sqrt (1 - Real.cos u) * Real.sin u / Real.sqrt (1 + Real.cos u)) := by
                    field_simp [hsr_ne]
              _ = Real.sin u ^ 2 + (-(s / (c + s))) * Real.cos u * (1 - Real.cos u) := by
                    rw [hprod_sqrt, hlam1, hkey]; ring
              _ = Real.sin u ^ 2 - (s / (c + s)) * (Real.cos u - Real.cos u ^ 2) := by ring
  have hint_le : ∫ u in (0 : ℝ)..(Real.pi / 2),
      Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u ≤
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (Real.sin u ^ 2 - (s / (c + s)) * (Real.cos u - Real.cos u ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ hpt
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_rhs : ∫ u in (0 : ℝ)..(Real.pi / 2),
      (Real.sin u ^ 2 - (s / (c + s)) * (Real.cos u - Real.cos u ^ 2)) =
      Real.pi / 4 - (s / (c + s)) * (1 - Real.pi / 4) := by
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous (fun u => Real.sin u ^ 2)).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
          (Real.continuous_cos.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun u => Real.cos u ^ 2)).intervalIntegrable _ _),
      integral_sin_sq, integral_cos, integral_cos_sq]
    simp; ring
  have hstep1 : 4 * ((1 / (c + s)) * ∫ u in (0 : ℝ)..(Real.pi / 2),
      Real.sqrt ((1 - Real.cos u) * (1 + lam * Real.cos u)) * Real.sin u) ≤
      (Real.pi * c + (2 * Real.pi - 4) * s) / (c + s) ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 4 * (1 / (c + s)))
    rw [hint_rhs] at hle
    have heq : 4 * (1 / (c + s)) * (Real.pi / 4 - s / (c + s) * (1 - Real.pi / 4)) =
        (Real.pi * c + (2 * Real.pi - 4) * s) / (c + s) ^ 2 := by
      field_simp [hcs_pos.ne']; ring
    linarith
  refine hstep1.trans ?_
  have hden_pos : 0 < c + (4 / Real.pi) * s := by
    have h1 : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have : 0 ≤ (4 / Real.pi - 1) * s := mul_nonneg (by
      rw [sub_nonneg, one_le_div Real.pi_pos]; linarith [Real.pi_lt_d2]) hs
    linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hcs_pos) hden_pos]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hgap : (Real.pi * c + (2 * Real.pi - 4) * s) * (c + (4 / Real.pi) * s) +
      ((Real.pi - 4) ^ 2 / Real.pi) * s ^ 2 = Real.pi * (c + s) ^ 2 := by
    field_simp [hpi_ne]; ring
  nlinarith [sq_nonneg (Real.pi - 4), sq_nonneg s, Real.pi_pos,
    div_nonneg (sq_nonneg (Real.pi - 4)) Real.pi_pos.le]

/-! #### 1D concavity reduction from affine section S_d to central section S_0 -/

private lemma volume_cone_shift_le_central (c s v₀ w₀ : ℝ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    volume {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + (v₀ + c * p.2) ^ 2) + |w₀ - s * p.2| ≤ 1} ≤
      volume {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + (c * p.2) ^ 2) + s * |p.2| ≤ 1} := by
  let S_d : Set (ℝ × ℝ) := {p | Real.sqrt (p.1 ^ 2 + (v₀ + c * p.2) ^ 2) + |w₀ - s * p.2| ≤ 1}
  let S_0 : Set (ℝ × ℝ) := {p | Real.sqrt (p.1 ^ 2 + (c * p.2) ^ 2) + s * |p.2| ≤ 1}
  have hSd_meas : MeasurableSet S_d := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hS0_meas : MeasurableSet S_0 := (isClosed_le (by fun_prop) continuous_const).measurableSet
  let I : Set ℝ := {y | |v₀ + c * y| + |w₀ - s * y| ≤ 1}
  by_cases hIne : I.Nonempty
  · have hI_closed : IsClosed I := isClosed_le (by fun_prop) continuous_const
    have hI_bdd : Bornology.IsBounded I := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 + |v₀| + |w₀|, fun y hy => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |v₀ + c * y| + |w₀ - s * y| ≤ 1 at hy
      have hcy : c * |y| ≤ 1 + |v₀| := by
        have h1 : |c * y| ≤ |v₀ + c * y| + |v₀| := by
          calc |c * y| = |(v₀ + c * y) - v₀| := by ring_nf
            _ ≤ |v₀ + c * y| + |v₀| := abs_sub _ _
        rw [abs_mul, abs_of_nonneg hc] at h1
        linarith [abs_nonneg (w₀ - s * y)]
      have hsy : s * |y| ≤ 1 + |w₀| := by
        have h1 : |s * y| ≤ |w₀ - s * y| + |w₀| := by
          calc |s * y| = |w₀ - (w₀ - s * y)| := by ring_nf
            _ ≤ |w₀| + |w₀ - s * y| := abs_sub _ _
            _ = |w₀ - s * y| + |w₀| := add_comm _ _
        rw [abs_mul, abs_of_nonneg hs] at h1
        linarith [abs_nonneg (v₀ + c * y)]
      have hcs1 : 1 ≤ c + s := by nlinarith [mul_nonneg hc hs]
      nlinarith [abs_nonneg y]
    have hI_comp : IsCompact I := Metric.isCompact_of_isClosed_isBounded hI_closed hI_bdd
    have hI_conv : Convex ℝ I := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change |v₀ + c * y₁| + |w₀ - s * y₁| ≤ 1 at hy₁
      change |v₀ + c * y₂| + |w₀ - s * y₂| ≤ 1 at hy₂
      change |v₀ + c * (a * y₁ + b * y₂)| + |w₀ - s * (a * y₁ + b * y₂)| ≤ 1
      have h1 : v₀ + c * (a * y₁ + b * y₂) = a * (v₀ + c * y₁) + b * (v₀ + c * y₂) := by
        linear_combination -v₀ * hab
      have h2 : w₀ - s * (a * y₁ + b * y₂) = a * (w₀ - s * y₁) + b * (w₀ - s * y₂) := by
        linear_combination -w₀ * hab
      rw [h1, h2]
      have ha1 : |a * (v₀ + c * y₁) + b * (v₀ + c * y₂)| ≤ a * |v₀ + c * y₁| + b * |v₀ + c * y₂| := by
        calc _ ≤ |a * (v₀ + c * y₁)| + |b * (v₀ + c * y₂)| := abs_add_le _ _
          _ = a * |v₀ + c * y₁| + b * |v₀ + c * y₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have ha2 : |a * (w₀ - s * y₁) + b * (w₀ - s * y₂)| ≤ a * |w₀ - s * y₁| + b * |w₀ - s * y₂| := by
        calc _ ≤ |a * (w₀ - s * y₁)| + |b * (w₀ - s * y₂)| := abs_add_le _ _
          _ = a * |w₀ - s * y₁| + b * |w₀ - s * y₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith
    let aI := sInf I
    let bI := sSup I
    have haI_mem : aI ∈ I := hI_comp.sInf_mem hIne
    have hbI_mem : bI ∈ I := hI_comp.sSup_mem hIne
    have hI_eq : I = Icc aI bI := by
      ext y; constructor
      · intro hy
        exact ⟨csInf_le hI_comp.bddBelow hy, le_csSup hI_comp.bddAbove hy⟩
      · intro ⟨h1, h2⟩
        exact hI_conv.ordConnected.out haI_mem hbI_mem ⟨h1, h2⟩
    let y₀ := (aI + bI) / 2
    -- For every t, y0 + t in I <-> y0 - t in I!
    have hsym (t : ℝ) : y₀ + t ∈ I ↔ y₀ - t ∈ I := by
      rw [hI_eq, Set.mem_Icc, Set.mem_Icc]; dsimp [y₀]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    -- Express both volumes via prod_apply_symm
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hSd_meas, Measure.prod_apply_symm hS0_meas]
    let f_d : ℝ → ℝ≥0∞ := fun y => volume ((fun x => (x, y)) ⁻¹' S_d)
    let f_0 : ℝ → ℝ≥0∞ := fun y => volume ((fun x => (x, y)) ⁻¹' S_0)
    change (∫⁻ y, f_d y) ≤ ∫⁻ y, f_0 y
    -- Shift integral: 2 * ∫⁻ y, f_d y = ∫⁻ t, (f_d (y0 + t) + f_d (y0 - t))
    have hshift1 : ∫⁻ t : ℝ, f_d (y₀ + t) = ∫⁻ y : ℝ, f_d y :=
      lintegral_add_left_eq_self f_d y₀
    have hshift2 : ∫⁻ t : ℝ, f_d (y₀ - t) = ∫⁻ y : ℝ, f_d y := by
      have h1 : (fun t => f_d (y₀ - t)) = (fun t => f_d (y₀ + (-t))) := by ext t; ring_nf
      have hmeas : Measurable (fun t : ℝ => f_d (y₀ + t)) :=
        (measurable_measure_prodMk_right hSd_meas).comp (measurable_const_add y₀)
      have hneg : ∫⁻ t : ℝ, f_d (y₀ + (-t)) = ∫⁻ t : ℝ, f_d (y₀ + t) := by
        rw [← lintegral_map hmeas measurable_neg, Measure.map_neg_eq_self]
      rw [h1, hneg, hshift1]
    have hpt (t : ℝ) : f_d (y₀ + t) + f_d (y₀ - t) ≤ 2 * f_0 t := by
      -- Compute f_d y explicitly
      have hfd_val (y : ℝ) : f_d y =
          if y ∈ I then ENNReal.ofReal (2 * Real.sqrt ((1 - |w₀ - s * y|) ^ 2 - (v₀ + c * y) ^ 2))
          else 0 := by
        split_ifs with hy
        · have hw : |w₀ - s * y| ≤ 1 := by
            change |v₀ + c * y| + |w₀ - s * y| ≤ 1 at hy; linarith [abs_nonneg (v₀ + c * y)]
          have hnn : 0 ≤ (1 - |w₀ - s * y|) ^ 2 - (v₀ + c * y) ^ 2 := by
            change |v₀ + c * y| + |w₀ - s * y| ≤ 1 at hy
            have hv : |v₀ + c * y| ≤ 1 - |w₀ - s * y| := by linarith
            have := pow_le_pow_left₀ (abs_nonneg _) hv 2
            rw [sq_abs] at this; linarith
          let r := Real.sqrt ((1 - |w₀ - s * y|) ^ 2 - (v₀ + c * y) ^ 2)
          have heq : ((fun x => (x, y)) ⁻¹' S_d) = Icc (-r) r := by
            ext x; simp only [Set.mem_preimage, S_d, Set.mem_ofPred_eq, Set.mem_Icc]
            rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
            have hr_sq : r ^ 2 = (1 - |w₀ - s * y|) ^ 2 - (v₀ + c * y) ^ 2 := Real.sq_sqrt hnn
            constructor
            · intro ⟨_, hx⟩
              have hx2 : x ^ 2 ≤ r ^ 2 := by linarith
              exact abs_le.mp (by nlinarith [sq_abs x, abs_nonneg x, Real.sqrt_nonneg ((1 - |w₀ - s * y|) ^ 2 - (v₀ + c * y) ^ 2)])
            · intro ⟨hlo, hhi⟩
              refine ⟨by linarith, ?_⟩
              have hx2 : x ^ 2 ≤ r ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
              linarith
          change volume ((fun x => (x, y)) ⁻¹' S_d) = _
          rw [heq, Real.volume_Icc]; congr 1; ring
        · have hemp : ((fun x => (x, y)) ⁻¹' S_d) = ∅ := by
            ext x; simp only [Set.mem_preimage, S_d, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hx
            apply hy; change |v₀ + c * y| + |w₀ - s * y| ≤ 1
            have hge : |v₀ + c * y| ≤ Real.sqrt (x ^ 2 + (v₀ + c * y) ^ 2) :=
              Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg x])
            linarith
          change volume ((fun x => (x, y)) ⁻¹' S_d) = 0
          rw [hemp, measure_empty]
      rw [hfd_val (y₀ + t), hfd_val (y₀ - t)]
      by_cases ht : y₀ + t ∈ I
      · have ht' : y₀ - t ∈ I := (hsym t).mp ht
        rw [if_pos ht, if_pos ht']
        let r₁ := Real.sqrt ((1 - |w₀ - s * (y₀ + t)|) ^ 2 - (v₀ + c * (y₀ + t)) ^ 2)
        let r₂ := Real.sqrt ((1 - |w₀ - s * (y₀ - t)|) ^ 2 - (v₀ + c * (y₀ - t)) ^ 2)
        have hmem1 : mk3 r₁ (v₀ + c * (y₀ + t)) (w₀ - s * (y₀ + t)) ∈ stdCone := by
          change Real.sqrt (r₁ ^ 2 + (v₀ + c * (y₀ + t)) ^ 2) + |w₀ - s * (y₀ + t)| ≤ 1
          have hnn : 0 ≤ (1 - |w₀ - s * (y₀ + t)|) ^ 2 - (v₀ + c * (y₀ + t)) ^ 2 := by
            change |v₀ + c * (y₀ + t)| + |w₀ - s * (y₀ + t)| ≤ 1 at ht
            have hv : |v₀ + c * (y₀ + t)| ≤ 1 - |w₀ - s * (y₀ + t)| := by linarith
            have := pow_le_pow_left₀ (abs_nonneg _) hv 2; rw [sq_abs] at this; linarith
          have hw : |w₀ - s * (y₀ + t)| ≤ 1 := by
            change |v₀ + c * (y₀ + t)| + |w₀ - s * (y₀ + t)| ≤ 1 at ht; linarith [abs_nonneg (v₀ + c * (y₀ + t))]
          rw [Real.sq_sqrt hnn, sub_add_cancel, Real.sqrt_sq (by linarith)]; linarith
        have hmem2 : mk3 r₂ (-(v₀ + c * (y₀ - t))) (-(w₀ - s * (y₀ - t))) ∈ stdCone := by
          change Real.sqrt (r₂ ^ 2 + (-(v₀ + c * (y₀ - t))) ^ 2) + |-(w₀ - s * (y₀ - t))| ≤ 1
          rw [neg_sq, abs_neg]
          have hnn : 0 ≤ (1 - |w₀ - s * (y₀ - t)|) ^ 2 - (v₀ + c * (y₀ - t)) ^ 2 := by
            change |v₀ + c * (y₀ - t)| + |w₀ - s * (y₀ - t)| ≤ 1 at ht'
            have hv : |v₀ + c * (y₀ - t)| ≤ 1 - |w₀ - s * (y₀ - t)| := by linarith
            have := pow_le_pow_left₀ (abs_nonneg _) hv 2; rw [sq_abs] at this; linarith
          have hw : |w₀ - s * (y₀ - t)| ≤ 1 := by
            change |v₀ + c * (y₀ - t)| + |w₀ - s * (y₀ - t)| ≤ 1 at ht'; linarith [abs_nonneg (v₀ + c * (y₀ - t))]
          rw [Real.sq_sqrt hnn, sub_add_cancel, Real.sqrt_sq (by linarith)]; linarith
        have hmid := stdCone_convex hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hmid_val : Real.sqrt (((r₁ + r₂) / 2) ^ 2 + (c * t) ^ 2) + s * |t| ≤ 1 := by
          change Real.sqrt ((1 / 2 * r₁ + 1 / 2 * r₂) ^ 2 +
            (1 / 2 * (v₀ + c * (y₀ + t)) + 1 / 2 * -(v₀ + c * (y₀ - t))) ^ 2) +
            |1 / 2 * (w₀ - s * (y₀ + t)) + 1 / 2 * -(w₀ - s * (y₀ - t))| ≤ 1 at hmid
          have e1 : 1 / 2 * r₁ + 1 / 2 * r₂ = (r₁ + r₂) / 2 := by ring
          have e2 : 1 / 2 * (v₀ + c * (y₀ + t)) + 1 / 2 * -(v₀ + c * (y₀ - t)) = c * t := by ring
          have e3 : 1 / 2 * (w₀ - s * (y₀ + t)) + 1 / 2 * -(w₀ - s * (y₀ - t)) = -(s * t) := by ring
          rw [e1, e2, e3, abs_neg, abs_mul, abs_of_nonneg hs] at hmid
          exact hmid
        -- Hence Icc (-(r1+r2)/2) ((r1+r2)/2) ⊆ ((fun x => (x, t)) ⁻¹' S_0)!
        have hsub : Icc (-((r₁ + r₂) / 2)) ((r₁ + r₂) / 2) ⊆ ((fun x => (x, t)) ⁻¹' S_0) := by
          intro x ⟨hlo, hhi⟩
          simp only [Set.mem_preimage, S_0, Set.mem_ofPred_eq]
          have hx2 : x ^ 2 ≤ ((r₁ + r₂) / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
          have hsr : Real.sqrt (x ^ 2 + (c * t) ^ 2) ≤ Real.sqrt (((r₁ + r₂) / 2) ^ 2 + (c * t) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          linarith
        have hvol_le : ENNReal.ofReal (r₁ + r₂) ≤ f_0 t := by
          calc ENNReal.ofReal (r₁ + r₂)
              = volume (Icc (-((r₁ + r₂) / 2)) ((r₁ + r₂) / 2)) := by
                  rw [Real.volume_Icc]; congr 1; ring
            _ ≤ f_0 t := measure_mono hsub
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h2eq : ENNReal.ofReal (2 * r₁ + 2 * r₂) = 2 * ENNReal.ofReal (r₁ + r₂) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        rw [h2eq]
        exact mul_le_mul_of_nonneg_left hvol_le bot_le
      · have ht' : y₀ - t ∉ I := mt (hsym t).mpr ht
        rw [if_neg ht, if_neg ht', add_zero]; exact bot_le
    have h2le : 2 * ∫⁻ y, f_d y ≤ 2 * ∫⁻ y, f_0 y := by
      calc 2 * ∫⁻ y, f_d y
          = (∫⁻ y, f_d y) + (∫⁻ y, f_d y) := two_mul _
        _ = (∫⁻ t, f_d (y₀ + t)) + (∫⁻ t, f_d (y₀ - t)) := by rw [hshift1, hshift2]
        _ = ∫⁻ t, (f_d (y₀ + t) + f_d (y₀ - t)) :=
            (lintegral_add_left (Measurable.comp (measurable_measure_prodMk_right hSd_meas)
              (measurable_const_add y₀)) _).symm
        _ ≤ ∫⁻ t, 2 * f_0 t := lintegral_mono hpt
        _ = 2 * ∫⁻ t, f_0 t := lintegral_const_mul' 2 f_0 (by norm_num)
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h2le (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hlt)
  · -- I is empty, so S_d is empty, volume = 0
    have hemp : S_d = ∅ := by
      ext ⟨x, y⟩; simp only [S_d, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; apply hIne; refine ⟨y, ?_⟩
      change |v₀ + c * y| + |w₀ - s * y| ≤ 1
      have hge : |v₀ + c * y| ≤ Real.sqrt (x ^ 2 + (v₀ + c * y) ^ 2) :=
        Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg x])
      linarith
    change volume S_d ≤ volume S_0
    rw [hemp, measure_empty]; exact bot_le

/-! #### Strict trig inequality for cone area uniqueness -/

private lemma trig_area_strict {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (n : Space) (hn : ‖n‖ = 1) (hxy : (n 0) ^ 2 + (n 1) ^ 2 ≠ 0) :
    cL * Real.sin θ <
      |cL * (Real.cos θ * n 1 - Real.sin θ * n 2)| +
        (4 / Real.pi) * Real.sqrt ((cA * n 0) ^ 2 + (n 1) ^ 2) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
  have hρ_sq : ρ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_le1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (n 2)])
  have hr_ge : ρ ≤ Real.sqrt ((cA * n 0) ^ 2 + (n 1) ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
    have : (cA * n 0) ^ 2 = cA ^ 2 * (n 0) ^ 2 := by ring
    nlinarith [sq_nonneg (n 0)]
  have hny_le : |n 1| ≤ ρ :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (n 0)])
  have hnz_eq : |n 2| = Real.sqrt (1 - ρ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  -- Angle φ = arcsin ρ in (0, pi/2]
  let φ := Real.arcsin ρ
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hρ_pos
  have hφ_le : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two ρ
  have hsin_φ : Real.sin φ = ρ := Real.sin_arcsin (by linarith) hρ_le1
  have hcos_φ : Real.cos φ = |n 2| := by
    rw [Real.cos_arcsin, hnz_eq]
  have h4pi_gt : cL < 4 / Real.pi := cL_lt_four_div_pi
  by_cases hφθ : θ ≤ φ
  · have hsin_le : Real.sin θ ≤ ρ := by
      rw [← hsin_φ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ_le hφθ
    have h4pi_pos : (0 : ℝ) < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have h1 : cL * Real.sin θ < (4 / Real.pi) * Real.sin θ :=
      mul_lt_mul_of_pos_right h4pi_gt hsin_pos
    have h2 : (4 / Real.pi) * Real.sin θ ≤ (4 / Real.pi) * Real.sqrt ((cA * n 0) ^ 2 + (n 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (hsin_le.trans hr_ge) h4pi_pos.le
    linarith [abs_nonneg (cL * (Real.cos θ * n 1 - Real.sin θ * n 2))]
  · push Not at hφθ
    have hterm_ge : Real.sin (θ - φ) ≤ |Real.cos θ * n 1 - Real.sin θ * n 2| := by
      rw [Real.sin_sub, hsin_φ, hcos_φ]
      have h1 : |Real.cos θ * n 1| ≤ Real.cos θ * ρ := by
        rw [abs_mul, abs_of_nonneg hcos_nn]
        exact mul_le_mul_of_nonneg_left hny_le hcos_nn
      have h2 : |Real.sin θ * n 2| = Real.sin θ * |n 2| := by
        rw [abs_mul, abs_of_pos hsin_pos]
      have htri : |Real.sin θ * n 2| ≤ |Real.cos θ * n 1 - Real.sin θ * n 2| + |Real.cos θ * n 1| := by
        have := abs_add_le (Real.sin θ * n 2 - Real.cos θ * n 1) (Real.cos θ * n 1)
        rw [sub_add_cancel, abs_sub_comm] at this
        exact this
      linarith
    have hsin_add : Real.sin θ ≤ Real.sin (θ - φ) + Real.sin φ := by
      have hsum : Real.sin (θ - φ) + Real.sin φ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2 - φ) := by
        have hA := Real.sin_add (θ / 2) (θ / 2 - φ)
        have hB := Real.sin_sub (θ / 2) (θ / 2 - φ)
        rw [show θ / 2 + (θ / 2 - φ) = θ - φ by ring] at hA
        rw [show θ / 2 - (θ / 2 - φ) = φ by ring] at hB
        linarith
      have hdbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h1 : θ = 2 * (θ / 2) := by ring
        conv_lhs => rw [h1, Real.sin_two_mul]
      rw [hsum, hdbl]
      have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have habs_le : |θ / 2 - φ| ≤ θ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos_le : Real.cos (θ / 2) ≤ Real.cos (θ / 2 - φ) := by
        rw [← Real.cos_abs (θ / 2 - φ)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs_le
      nlinarith
    have hmul_abs : cL * Real.sin (θ - φ) ≤ |cL * (Real.cos θ * n 1 - Real.sin θ * n 2)| := by
      rw [abs_mul, abs_of_pos cL_pos]
      exact mul_le_mul_of_nonneg_left hterm_ge cL_pos.le
    have h4pi_pos : (0 : ℝ) < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hstrict : cL * ρ < (4 / Real.pi) * ρ := mul_lt_mul_of_pos_right h4pi_gt hρ_pos
    have hr_mul : (4 / Real.pi) * ρ ≤ (4 / Real.pi) * Real.sqrt ((cA * n 0) ^ 2 + (n 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hr_ge h4pi_pos.le
    rw [hsin_φ] at hsin_add
    nlinarith [cL_pos]

/-! #### Upper-triangular 2D volume scaling and cone area uniqueness -/

private lemma volume_upperTriang_image {a₁₁ a₁₂ a₂₂ : ℝ} (h11 : a₁₁ ≠ 0) (_h22 : a₂₂ ≠ 0)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume ((fun p : ℝ × ℝ => (a₁₁ * p.1 + a₁₂ * p.2, a₂₂ * p.2)) '' S) =
      ENNReal.ofReal |a₁₁ * a₂₂| * volume S := by
  let t := a₁₂ / a₁₁
  let shear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun p => (p.1 + t * p.2, p.2)
    invFun := fun p => (p.1 - t * p.2, p.2)
    left_inv := fun ⟨x, y⟩ => by simp
    right_inv := fun ⟨x, y⟩ => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }
  let diag : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prodMap (LinearMap.lsmul ℝ ℝ a₁₁) (LinearMap.lsmul ℝ ℝ a₂₂)
  have himg : (fun p : ℝ × ℝ => (a₁₁ * p.1 + a₁₂ * p.2, a₂₂ * p.2)) '' S =
      diag '' (shear '' S) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, diag, LinearMap.prodMap_apply, LinearMap.lsmul_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨u, v⟩, huv, hxy⟩
      refine ⟨(u + t * v, v), ⟨(u, v), huv, rfl⟩, ?_⟩
      have hx : a₁₁ * u + a₁₂ * v = x := congrArg Prod.fst hxy
      have hy : a₂₂ * v = y := congrArg Prod.snd hxy
      ext
      · change a₁₁ * (u + t * v) = x
        dsimp [t]; field_simp [h11]; linarith
      · exact hy
    · rintro ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, hxy⟩
      refine ⟨(u, v), huv, ?_⟩
      have hx : a₁₁ * (u + t * v) = x := congrArg Prod.fst hxy
      have hy : a₂₂ * v = y := congrArg Prod.snd hxy
      ext
      · change a₁₁ * u + a₁₂ * v = x
        dsimp [t] at hx; field_simp [h11] at hx; linarith
      · exact hy
  have hshear_meas : MeasurableSet (shear '' S) := shear.measurableEmbedding.measurableSet_image.mpr hS
  have hshear_vol : volume (shear '' S) = volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hshear_meas, Measure.prod_apply_symm hS]
    refine lintegral_congr fun y => ?_
    have hpre : ((fun x => (x, y)) ⁻¹' (shear '' S)) =
        (fun x => x + (-(t * y))) ⁻¹' ((fun x => (x, y)) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨⟨u, v⟩, huv, hxy⟩
        have hx : u + t * v = x := congrArg Prod.fst hxy
        have hv : v = y := congrArg Prod.snd hxy
        subst hv
        have hu : x + -(t * v) = u := by linarith
        simpa [hu] using huv
      · intro h
        refine ⟨(x + -(t * y), y), h, ?_⟩
        ext
        · change (x + -(t * y)) + t * y = x; ring
        · rfl
    rw [hpre, measure_preimage_add_right]
  rw [himg, Measure.addHaar_image_linearMap, hshear_vol]
  have hdet : LinearMap.det diag = a₁₁ * a₂₂ := by simp [diag, LinearMap.det_prodMap]
  rw [hdet]

private lemma cone_nonhoriz_area {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    {Q : Plane} {n : Space} {d : ℝ} (hn : ‖n‖ = 1)
    (hQ_eq : (Q.val : Set Space) = {x | inner ℝ n x = d})
    (hxy : (n 0) ^ 2 + (n 1) ^ 2 ≠ 0) :
    ∃ (φQ : Plane2 →ᵃⁱ[ℝ] Space),
      Set.range φQ = (Q.val : Set Space) ∧
      volume (toProd2 '' (φQ ⁻¹' coneK θ (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne')) <
        ENNReal.ofReal (Real.pi * cA) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_ne
  let m₀ : ℝ := cA * n 0
  let m₁ : ℝ := n 1
  let m₂ : ℝ := cL * (Real.cos θ * n 1 - Real.sin θ * n 2)
  let r := Real.sqrt (m₀ ^ 2 + m₁ ^ 2)
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
    have h1 : m₀ ^ 2 + m₁ ^ 2 = cA ^ 2 * (n 0) ^ 2 + (n 1) ^ 2 := by dsimp [m₀, m₁]; ring
    nlinarith [sq_nonneg (n 0), sq_pos_of_pos hρ_pos, hρ_sq]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = m₀ ^ 2 + m₁ ^ 2 := Real.sq_sqrt (by positivity)
  let M := Real.sqrt (r ^ 2 + m₂ ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg m₂])
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hM_sq : M ^ 2 = r ^ 2 + m₂ ^ 2 := Real.sq_sqrt (by positivity)
  let σ : ℝ := if 0 ≤ m₂ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_m2 : σ * m₂ = |m₂| := by
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let c : ℝ := |m₂| / M
  let s : ℝ := r / M
  have hc_nn : 0 ≤ c := div_nonneg (abs_nonneg _) hM_pos.le
  have hs_pos : 0 < s := div_pos hr_pos hM_pos
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, sq_abs, add_comm, ← hM_sq,
      div_self (pow_ne_zero 2 hM_ne)]
  let u₁ : Space := mk3 (-n 1 / ρ) (n 0 / ρ) 0
  let u₂ : Space := mk3 (n 2 * n 0 / ρ) (n 2 * n 1 / ρ) (-ρ)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_mk3]
    have h1 : (-n 1 / ρ) ^ 2 + (n 0 / ρ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, zero_pow two_ne_zero, add_zero, ← add_div, add_comm,
        ← hρ_sq, div_self hρ2_ne]
    rw [h1, Real.sqrt_one]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_mk3]
    have h1 : (n 2 * n 0 / ρ) ^ 2 + (n 2 * n 1 / ρ) ^ 2 + (-ρ) ^ 2 = 1 := by
      have hnum : (n 2 * n 0) ^ 2 + (n 2 * n 1) ^ 2 = (n 2) ^ 2 * ρ ^ 2 := by rw [hρ_sq]; ring
      rw [div_pow, div_pow, ← add_div, hnum, mul_div_cancel_right₀ _ hρ2_ne, neg_sq]
      linarith [hρ_sq, hn_sq]
    rw [h1, Real.sqrt_one]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    rw [inner_space]; simp only [u₁, u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn1 : inner ℝ n u₁ = 0 := by
    rw [inner_space]; simp only [u₁, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn2 : inner ℝ n u₂ = 0 := by
    rw [inner_space]; simp only [u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have : n 0 * (n 2 * n 0 / ρ) + n 1 * (n 2 * n 1 / ρ) + n 2 * -ρ =
        n 2 * (((n 0) ^ 2 + (n 1) ^ 2) - ρ ^ 2) / ρ := by field_simp [hρ_ne]; ring
    rw [this, ← hρ_sq, sub_self, mul_zero, zero_div]
  let eX : Space := mk3 (-m₁ / r) (m₀ / r) 0
  let eY : Space := mk3 (c * m₀ / r) (c * m₁ / r) (-(σ * s))
  let eM : Space := mk3 (s * m₀ / r) (s * m₁ / r) (σ * c)
  let u₀ : Space := (d / M) • eM
  let p₀ : Space := T u₀
  have hinner_T (u : Space) : inner ℝ n (T u) = m₀ * u 0 + m₁ * u 1 + m₂ * u 2 := by
    rw [inner_space]
    change n 0 * (cA * u 0) + n 1 * (u 1 + cL * Real.cos θ * u 2) +
      n 2 * (-(cL * Real.sin θ) * u 2) = m₀ * u 0 + m₁ * u 1 + m₂ * u 2
    dsimp [m₀, m₁, m₂]; ring
  have hm_eX : m₀ * eX 0 + m₁ * eX 1 + m₂ * eX 2 = 0 := by
    simp only [eX, mk3_apply_0, mk3_apply_1, mk3_apply_2]; field_simp [hr_ne]; ring
  have hm_eY : m₀ * eY 0 + m₁ * eY 1 + m₂ * eY 2 = 0 := by
    simp only [eY, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : m₀ * (c * m₀ / r) + m₁ * (c * m₁ / r) = c * (m₀ ^ 2 + m₁ ^ 2) / r := by ring
    rw [h1, ← hr_sq, show c * r ^ 2 / r = c * r by field_simp [hr_ne]]
    dsimp [c, s]
    have h2 : m₂ * -(σ * (r / M)) = -((σ * m₂) * r / M) := by ring
    rw [h2, hσ_m2]; ring
  have hm_eM : m₀ * eM 0 + m₁ * eM 1 + m₂ * eM 2 = M := by
    simp only [eM, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : m₀ * (s * m₀ / r) + m₁ * (s * m₁ / r) = s * (m₀ ^ 2 + m₁ ^ 2) / r := by ring
    rw [h1, ← hr_sq, show s * r ^ 2 / r = s * r by field_simp [hr_ne]]
    dsimp [c, s]
    have h2 : m₂ * (σ * (|m₂| / M)) = (σ * m₂) * |m₂| / M := by ring
    rw [h2, hσ_m2, ← sq, sq_abs]
    have h3 : r / M * r + m₂ ^ 2 / M = (r ^ 2 + m₂ ^ 2) / M := by ring
    rw [h3, ← hM_sq]; field_simp [hM_ne]
  have hp₀ : inner ℝ n p₀ = d := by
    rw [hinner_T]
    change m₀ * ((d / M) * eM 0) + m₁ * ((d / M) * eM 1) + m₂ * ((d / M) * eM 2) = d
    calc _ = (d / M) * (m₀ * eM 0 + m₁ * eM 1 + m₂ * eM 2) := by ring
      _ = (d / M) * M := by rw [hm_eM]
      _ = d := div_mul_cancel₀ d hM_ne
  let φQ := planeIso p₀ u₁ u₂ hu₁ hu₂ h12
  have hφQ_range : Set.range φQ = (Q.val : Set Space) := by
    rw [hQ_eq]; exact range_planeIso hn hp₀ hu₁ hu₂ h12 hn1 hn2
  let vX : Space := T eX
  let vY : Space := T eY
  have hn_vX : inner ℝ n vX = 0 := by rw [hinner_T]; exact hm_eX
  have hn_vY : inner ℝ n vY = 0 := by rw [hinner_T]; exact hm_eY
  let a₁₁ : ℝ := inner ℝ u₁ vX
  let a₁₂ : ℝ := inner ℝ u₁ vY
  let a₂₂ : ℝ := inner ℝ u₂ vY
  have ha₁₁_eq : a₁₁ = cA * ρ / r := by
    dsimp [a₁₁, vX, T, coneLinEquiv, eX, u₁]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]
    dsimp [m₀, m₁]
    have h1 : -n 1 / ρ * (cA * (-n 1 / r)) + n 0 / ρ * (cA * n 0 / r + cL * Real.cos θ * 0) +
        0 * (-(cL * Real.sin θ) * 0) = cA * ((n 0) ^ 2 + (n 1) ^ 2) / (ρ * r) := by ring
    rw [h1, ← hρ_sq]; field_simp [hρ_ne, hr_ne]
  have ha₂₁_eq : inner ℝ u₂ vX = 0 := by
    dsimp [vX, T, coneLinEquiv, eX, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]
    dsimp [m₀, m₁]; ring
  have ha₂₂_eq : a₂₂ = -(σ * (cL * r * Real.sin θ / (M * ρ))) := by
    dsimp [a₂₂, vY, T, coneLinEquiv, eY, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : n 2 * n 0 / ρ * (cA * (c * m₀ / r)) +
        n 2 * n 1 / ρ * (c * m₁ / r + cL * Real.cos θ * -(σ * s)) +
        -ρ * (-(cL * Real.sin θ) * -(σ * s)) =
        n 2 * c * ((cA * n 0) * m₀ + n 1 * m₁) / (ρ * r) -
        σ * s * cL * (n 2 * n 1 * Real.cos θ + ρ ^ 2 * Real.sin θ) / ρ := by
      field_simp [hρ_ne, hr_ne]; ring
    rw [h1]
    have h2 : (cA * n 0) * m₀ + n 1 * m₁ = r ^ 2 := by rw [hr_sq]; dsimp [m₀, m₁]; ring
    rw [h2]
    have hc_eq : c = σ * m₂ / M := by dsimp [c]; rw [← hσ_m2]
    rw [hc_eq]; dsimp [s, m₂]
    have h3 : n 2 * (σ * (cL * (Real.cos θ * n 1 - Real.sin θ * n 2)) / M) * r ^ 2 / (ρ * r) -
        σ * (r / M) * cL * (n 2 * n 1 * Real.cos θ + ρ ^ 2 * Real.sin θ) / ρ =
        -(σ * cL * r * Real.sin θ * ((n 2) ^ 2 + ρ ^ 2)) / (M * ρ) := by
      field_simp [hM_ne, hρ_ne, hr_ne]; ring
    rw [h3, show (n 2) ^ 2 + ρ ^ 2 = 1 by linarith [hρ_sq, hn_sq]]; ring
  have ha₁₁_ne : a₁₁ ≠ 0 := by rw [ha₁₁_eq]; exact (div_pos (mul_pos cA_pos hρ_pos) hr_pos).ne'
  have ha₂₂_ne : a₂₂ ≠ 0 := by
    rw [ha₂₂_eq]
    have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ_sq; norm_num at hσ_sq
    have hpos : 0 < cL * r * Real.sin θ / (M * ρ) :=
      div_pos (mul_pos (mul_pos cL_pos hr_pos) hsin_pos) (mul_pos hM_pos hρ_pos)
    exact neg_ne_zero.mpr (mul_ne_zero hσ_ne hpos.ne')
  have hjac_pos : 0 < cA * cL * Real.sin θ / M :=
    div_pos (mul_pos (mul_pos cA_pos cL_pos) hsin_pos) hM_pos
  have hprod_abs : |a₁₁ * a₂₂| = cA * cL * Real.sin θ / M := by
    rw [ha₁₁_eq, ha₂₂_eq]
    have h1 : cA * ρ / r * -(σ * (cL * r * Real.sin θ / (M * ρ))) =
        -(σ * (cA * cL * Real.sin θ / M)) := by field_simp [hr_ne, hρ_ne, hM_ne]
    rw [h1, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos hjac_pos]
  let v₀ : ℝ := (d / M) * s
  let w₀ : ℝ := (d / M) * c
  let S_d : Set (ℝ × ℝ) := {p | Real.sqrt (p.1 ^ 2 + (v₀ + c * p.2) ^ 2) + |w₀ - s * p.2| ≤ 1}
  have hSd_meas : MeasurableSet S_d := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hmap_u (X Y : ℝ) :
      T (u₀ + X • eX + Y • eY) = φQ (mk2 (a₁₁ * X + a₁₂ * Y) (a₂₂ * Y)) := by
    have hvX_dec : vX = a₁₁ • u₁ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vX
      rw [ha₂₁_eq, hn_vX, zero_smul, zero_smul, add_zero, add_zero] at hdec
      exact hdec
    have hvY_dec : vY = a₁₂ • u₁ + a₂₂ • u₂ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vY
      rw [hn_vY, zero_smul, add_zero] at hdec
      exact hdec
    have hlin : T (u₀ + X • eX + Y • eY) = p₀ + X • vX + Y • vY := by
      calc T (u₀ + X • eX + Y • eY)
          = T (u₀ + X • eX) + T (Y • eY) := map_add T _ _
        _ = (T u₀ + T (X • eX)) + T (Y • eY) := by rw [map_add]
        _ = p₀ + X • vX + Y • vY := by rw [map_smul T X eX, map_smul T Y eY]
    change T (u₀ + X • eX + Y • eY) = p₀ + (a₁₁ * X + a₁₂ * Y) • u₁ + (a₂₂ * Y) • u₂
    rw [hlin, hvX_dec, hvY_dec, smul_add, smul_smul, smul_smul, smul_smul, add_smul,
      show a₁₁ * X = X * a₁₁ by ring, show a₁₂ * Y = Y * a₁₂ by ring,
      show a₂₂ * Y = Y * a₂₂ by ring]
    abel
  have hmem_cone_iff (X Y : ℝ) :
      u₀ + X • eX + Y • eY ∈ stdCone ↔ (X, Y) ∈ S_d := by
    change Real.sqrt (((u₀ + X • eX + Y • eY) 0) ^ 2 + ((u₀ + X • eX + Y • eY) 1) ^ 2) +
        |(u₀ + X • eX + Y • eY) 2| ≤ 1 ↔
      Real.sqrt (X ^ 2 + (v₀ + c * Y) ^ 2) + |w₀ - s * Y| ≤ 1
    have h0 : (u₀ + X • eX + Y • eY) 0 = (v₀ + c * Y) * (m₀ / r) - X * (m₁ / r) := by
      simp only [u₀, eM, eX, eY, v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_apply_0]; ring
    have h1 : (u₀ + X • eX + Y • eY) 1 = (v₀ + c * Y) * (m₁ / r) + X * (m₀ / r) := by
      simp only [u₀, eM, eX, eY, v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_apply_1]; ring
    have h2 : (u₀ + X • eX + Y • eY) 2 = σ * (w₀ - s * Y) := by
      simp only [u₀, eM, eX, eY, w₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk3_apply_2]; ring
    have hsq : ((u₀ + X • eX + Y • eY) 0) ^ 2 + ((u₀ + X • eX + Y • eY) 1) ^ 2 =
        X ^ 2 + (v₀ + c * Y) ^ 2 := by
      rw [h0, h1]
      have hcalc : ((v₀ + c * Y) * (m₀ / r) - X * (m₁ / r)) ^ 2 +
          ((v₀ + c * Y) * (m₁ / r) + X * (m₀ / r)) ^ 2 =
          ((m₀ ^ 2 + m₁ ^ 2) / r ^ 2) * (X ^ 2 + (v₀ + c * Y) ^ 2) := by ring
      rw [hcalc, ← hr_sq, div_self (pow_ne_zero 2 hr_ne), one_mul]
    rw [hsq, h2, abs_mul, hσ_abs, one_mul]
  have himg_eq : toProd2 '' (φQ ⁻¹' K) =
      (fun p : ℝ × ℝ => (a₁₁ * p.1 + a₁₂ * p.2, a₂₂ * p.2)) '' S_d := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hx : z 0 = x := congrArg Prod.fst hzx
      have hy : z 1 = y := congrArg Prod.snd hzx
      let Y : ℝ := y / a₂₂
      let X : ℝ := (x - a₁₂ * Y) / a₁₁
      have hX_eq : a₁₁ * X + a₁₂ * Y = x := by dsimp [X]; rw [mul_div_cancel₀ _ ha₁₁_ne]; ring
      have hY_eq : a₂₂ * Y = y := by dsimp [Y]; exact mul_div_cancel₀ _ ha₂₂_ne
      refine ⟨(X, Y), ?_, Prod.ext hX_eq hY_eq⟩
      rw [← hmem_cone_iff]
      have hEq : T (u₀ + X • eX + Y • eY) = φQ z := by
        rw [hmap_u]
        congr 1
        ext i; fin_cases i
        · simp [mk2, hx, hX_eq]
        · simp [mk2, hy, hY_eq]
      rcases hz with ⟨u, hu, hu_eq⟩
      have : u₀ + X • eX + Y • eY = u := T.injective (hEq.trans hu_eq.symm)
      rwa [this]
    · rintro ⟨⟨X, Y⟩, hXY, hxy⟩
      refine ⟨mk2 x y, ?_, rfl⟩
      have hx : a₁₁ * X + a₁₂ * Y = x := congrArg Prod.fst hxy
      have hy : a₂₂ * Y = y := congrArg Prod.snd hxy
      refine ⟨u₀ + X • eX + Y • eY, (hmem_cone_iff X Y).mpr hXY, ?_⟩
      rw [hmap_u, hx, hy]
  refine ⟨φQ, hφQ_range, ?_⟩
  change volume (toProd2 '' (φQ ⁻¹' K)) < _
  rw [himg_eq, volume_upperTriang_image ha₁₁_ne ha₂₂_ne S_d hSd_meas, hprod_abs]
  have hvol_le : volume S_d ≤ ENNReal.ofReal (Real.pi / (c + (4 / Real.pi) * s)) :=
    (volume_cone_shift_le_central c s v₀ w₀ hc_nn hs_pos.le hcs_sq).trans
      (area_XY_bound hc_nn hs_pos.le hcs_sq)
  have hden_pos : 0 < |m₂| + (4 / Real.pi) * r := by
    have : 0 < (4 / Real.pi) * r := mul_pos (div_pos (by norm_num) Real.pi_pos) hr_pos
    linarith [abs_nonneg m₂]
  have htrig : cL * Real.sin θ < |m₂| + (4 / Real.pi) * r := trig_area_strict hθ0 hθpi n hn hxy
  have hcs_den_pos : 0 < c + (4 / Real.pi) * s := by
    have : 0 < (4 / Real.pi) * s := mul_pos (div_pos (by norm_num) Real.pi_pos) hs_pos
    linarith
  have hsimp : (cA * cL * Real.sin θ / M) * (Real.pi / (c + (4 / Real.pi) * s)) =
      (Real.pi * cA) * (cL * Real.sin θ) / (|m₂| + (4 / Real.pi) * r) := by
    have hM_mul : M * (c + (4 / Real.pi) * s) = |m₂| + (4 / Real.pi) * r := by
      dsimp [c, s]; field_simp [hM_ne]
    rw [← hM_mul]
    field_simp [hM_ne, hcs_den_pos.ne']
  calc ENNReal.ofReal (cA * cL * Real.sin θ / M) * volume S_d
      ≤ ENNReal.ofReal (cA * cL * Real.sin θ / M) *
          ENNReal.ofReal (Real.pi / (c + (4 / Real.pi) * s)) :=
        mul_le_mul_of_nonneg_left hvol_le bot_le
    _ = ENNReal.ofReal ((cA * cL * Real.sin θ / M) * (Real.pi / (c + (4 / Real.pi) * s))) :=
        (ENNReal.ofReal_mul hjac_pos.le).symm
    _ = ENNReal.ofReal ((Real.pi * cA) * (cL * Real.sin θ) / (|m₂| + (4 / Real.pi) * r)) := by
        rw [hsimp]
    _ < ENNReal.ofReal (Real.pi * cA) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos Real.pi_pos cA_pos)).mpr ?_
        rw [div_lt_iff₀ hden_pos]
        exact mul_lt_mul_of_pos_left htrig (mul_pos Real.pi_pos cA_pos)

private lemma cone_unique_area {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    UniqueMax (sectionArea (coneK θ (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'))
      planeZ0 := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hK_closed : IsClosed K := (coneK_compact θ hsin_ne).isClosed
  let φP := planeIso 0 (mk3 1 0 0) (mk3 0 1 0)
    (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
  have hφP_app (w : Plane2) : φP w = mk3 (w 0) (w 1) 0 := by
    ext i; fin_cases i
    · change (0 + w 0 * 1 + w 1 * 0 : ℝ) = w 0; ring
    · change (0 + w 0 * 0 + w 1 * 1 : ℝ) = w 1; ring
    · change (0 + w 0 * 0 + w 1 * 0 : ℝ) = 0; ring
  have hφP_range : Set.range φP = (planeZ0.val : Set Space) :=
    range_planeIso norm_e3Vec (by simp) _ _ _ (by rw [inner_space]; simp [e3Vec])
      (by rw [inner_space]; simp [e3Vec])
  have hφP_vol : volume (toProd2 '' (φP ⁻¹' K)) = ENNReal.ofReal (Real.pi * cA) := by
    have heq : toProd2 '' (φP ⁻¹' K) = {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + p.2 ^ 2) ≤ 1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hx : z 0 = x := congrArg Prod.fst hzx
        have hy : z 1 = y := congrArg Prod.snd hzx
        have hmem : T.symm (φP z) ∈ stdCone := by
          rcases hz with ⟨u, hu, hu_eq⟩
          have : T.symm (φP z) = u := by rw [← hu_eq]; exact T.symm_apply_apply u
          rwa [this]
        have hval : T.symm (φP z) = mk3 (x / cA) y 0 := by
          rw [hφP_app, hx, hy]
          ext i; fin_cases i <;> simp [T, coneLinEquiv, mk3]
        rw [hval] at hmem
        change Real.sqrt ((x / cA) ^ 2 + y ^ 2) + |(0 : ℝ)| ≤ 1 at hmem
        simpa using hmem
      · intro hxy
        refine ⟨mk2 x y, ?_, rfl⟩
        refine ⟨mk3 (x / cA) y 0, ?_, ?_⟩
        · change Real.sqrt ((x / cA) ^ 2 + y ^ 2) + |(0 : ℝ)| ≤ 1; simpa using hxy
        · rw [hφP_app]
          ext i; fin_cases i <;> simp [coneLinEquiv, mk3, mk2, mul_div_cancel₀ _ cA_pos.ne']
    rw [heq, volume_ellipse_cA]
  intro Q hQP
  obtain ⟨n, d, hn, hQ_eq⟩ := exists_unit_normal Q
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  by_cases hxy : (n 0) ^ 2 + (n 1) ^ 2 = 0
  · have hn0 : n 0 = 0 := by nlinarith
    have hn1 : n 1 = 0 := by nlinarith
    have hn2_sq : (n 2) ^ 2 = 1 := by linarith
    have hn2_ne : n 2 ≠ 0 := by intro h; simp [h] at hn2_sq
    have hd_ne : d ≠ 0 := by
      intro hd0; apply hQP; apply Subtype.ext; apply AffineSubspace.ext
      intro x; change x ∈ (Q.val : Set Space) ↔ x ∈ (planeZ0.val : Set Space)
      rw [hQ_eq, hd0]
      change inner ℝ n x = 0 ↔ inner ℝ e3Vec x = 0
      rw [inner_space, inner_space]; simp only [hn0, hn1, e3Vec, mk3_apply_0, mk3_apply_1,
        mk3_apply_2, zero_mul, zero_add, one_mul]
      rcases sq_eq_one_iff.mp hn2_sq with h | h <;> simp [h]
    let z₀ : ℝ := d / n 2
    have hz₀_abs : |z₀| = |d| := by
      rw [abs_div]
      have h1 : |n 2| = 1 := by rcases sq_eq_one_iff.mp hn2_sq with h | h <;> simp [h]
      rw [h1, div_one]
    let p₀ : Space := mk3 0 0 z₀
    let φQ := planeIso p₀ (mk3 1 0 0) (mk3 0 1 0)
      (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
    have hφQ_app (w : Plane2) : φQ w = mk3 (w 0) (w 1) z₀ := by
      ext i; fin_cases i
      · change (0 + w 0 * 1 + w 1 * 0 : ℝ) = w 0; ring
      · change (0 + w 0 * 0 + w 1 * 1 : ℝ) = w 1; ring
      · change (z₀ + w 0 * 0 + w 1 * 0 : ℝ) = z₀; ring
    have hφQ_range : Set.range φQ = (Q.val : Set Space) := by
      rw [hQ_eq]
      exact range_planeIso hn (by rw [inner_space]; simp [p₀, z₀, hn0, hn1, mul_div_cancel₀ _ hn2_ne])
        _ _ _ (by rw [inner_space]; simp [hn0]) (by rw [inner_space]; simp [hn1])
    let w₀ : ℝ := |z₀| / (cL * Real.sin θ)
    have hw₀_pos : 0 < w₀ := div_pos (by rw [hz₀_abs]; exact abs_pos.mpr hd_ne) (mul_pos cL_pos hsin_pos)
    let sh : ℝ := (Real.cos θ / Real.sin θ) * z₀
    have hpre_eq : toProd2 '' (φQ ⁻¹' K) =
        {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + (p.2 + sh) ^ 2) + w₀ ≤ 1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
      have habs_w : |-z₀ / (cL * Real.sin θ)| = w₀ := by
        rw [abs_div, abs_neg, abs_of_pos (mul_pos cL_pos hsin_pos)]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hx : z 0 = x := congrArg Prod.fst hzx
        have hy : z 1 = y := congrArg Prod.snd hzx
        have hmem : T.symm (φQ z) ∈ stdCone := by
          rcases hz with ⟨u, hu, hu_eq⟩
          have : T.symm (φQ z) = u := by rw [← hu_eq]; exact T.symm_apply_apply u
          rwa [this]
        have hval : T.symm (φQ z) = mk3 (x / cA) (y + sh) (-z₀ / (cL * Real.sin θ)) := by
          rw [hφQ_app, hx, hy]
          ext i; fin_cases i <;> simp [T, coneLinEquiv, sh, mk3]
        rw [hval] at hmem
        change Real.sqrt ((x / cA) ^ 2 + (y + sh) ^ 2) + |-z₀ / (cL * Real.sin θ)| ≤ 1 at hmem
        rwa [habs_w] at hmem
      · intro hxy
        refine ⟨mk2 x y, ?_, rfl⟩
        refine ⟨mk3 (x / cA) (y + sh) (-z₀ / (cL * Real.sin θ)), ?_, ?_⟩
        · change Real.sqrt ((x / cA) ^ 2 + (y + sh) ^ 2) + |-z₀ / (cL * Real.sin θ)| ≤ 1
          rwa [habs_w]
        · rw [hφQ_app]
          ext i; fin_cases i
          · simp [coneLinEquiv, mk3, mk2, mul_div_cancel₀ _ cA_pos.ne']
          · simp [coneLinEquiv, sh, mk3, mk2]; field_simp [cL_pos.ne', hsin_ne]; ring
          · simp [coneLinEquiv, mk3]; field_simp [cL_pos.ne', hsin_ne]
    refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
      (hK_closed.preimage φP.continuous).measurableSet
      (hK_closed.preimage φQ.continuous).measurableSet ?_
    rw [hφP_vol, hpre_eq]
    by_cases hw1 : 1 ≤ w₀
    · have hsub : {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + (p.2 + sh) ^ 2) + w₀ ≤ 1} ⊆ {(0, -sh)} := by
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hxy ⊢
        have hsr0 : Real.sqrt ((x / cA) ^ 2 + (y + sh) ^ 2) = 0 :=
          le_antisymm (by linarith) (Real.sqrt_nonneg _)
        have hsq0 : (x / cA) ^ 2 + (y + sh) ^ 2 = 0 := by
          have := Real.sq_sqrt (by positivity : 0 ≤ (x / cA) ^ 2 + (y + sh) ^ 2)
          rw [hsr0] at this; linarith
        have hx0 : x / cA = 0 := by nlinarith
        have hy0 : y + sh = 0 := by nlinarith
        exact ⟨(div_eq_zero_iff.mp hx0).resolve_right cA_pos.ne', by linarith⟩
      rw [measure_mono_null hsub (measure_singleton _)]
      exact ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos cA_pos)
    · push Not at hw1
      let r : ℝ := 1 - w₀
      have hr_pos : 0 < r := by linarith
      have hr_lt : r < 1 := by linarith
      let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + p.2 ^ 2) ≤ 1}
      have hE_meas : MeasurableSet E := (isClosed_le (by fun_prop) continuous_const).measurableSet
      have htr : {p : ℝ × ℝ | Real.sqrt ((p.1 / cA) ^ 2 + (p.2 + sh) ^ 2) + w₀ ≤ 1} =
          (fun p : ℝ × ℝ => p + (0, sh)) ⁻¹'
            ((fun p : ℝ × ℝ => (r * p.1 + 0 * p.2, r * p.2)) '' E) := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, E, Prod.mk_add_mk,
          add_zero, zero_mul]
        constructor
        · intro h
          refine ⟨(x / r, (y + sh) / r), ?_, ?_⟩
          · have h1 : ((x / r) / cA) ^ 2 + ((y + sh) / r) ^ 2 =
                ((x / cA) ^ 2 + (y + sh) ^ 2) / r ^ 2 := by ring
            rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le, div_le_one hr_pos]
            linarith
          · ext <;> simp [mul_div_cancel₀ _ hr_pos.ne']
        · rintro ⟨⟨u, v⟩, huv, hxy⟩
          have hx : r * u = x := congrArg Prod.fst hxy
          have hy : r * v = y + sh := congrArg Prod.snd hxy
          rw [← hx, ← hy]
          have h1 : (r * u / cA) ^ 2 + (r * v) ^ 2 = r ^ 2 * ((u / cA) ^ 2 + v ^ 2) := by ring
          rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
          have : r * Real.sqrt ((u / cA) ^ 2 + v ^ 2) ≤ r * 1 :=
            mul_le_mul_of_nonneg_left huv hr_pos.le
          linarith
      rw [htr, measure_preimage_add_right, volume_upperTriang_image hr_pos.ne' hr_pos.ne' E hE_meas,
        volume_ellipse_cA, abs_of_pos (mul_pos hr_pos hr_pos),
        ← ENNReal.ofReal_mul (mul_pos hr_pos hr_pos).le]
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos Real.pi_pos cA_pos)).mpr ?_
      have hr2 : r * r < 1 := by nlinarith
      nlinarith [mul_pos Real.pi_pos cA_pos]
  · obtain ⟨φQ, hφQ_range, hvol_lt⟩ := cone_nonhoriz_area hθ0 hθpi hn hQ_eq hxy
    refine sectionArea_lt_of_volume_lt φP φQ hφP_range hφQ_range
      (hK_closed.preimage φP.continuous).measurableSet
      (hK_closed.preimage φQ.continuous).measurableSet ?_
    rw [hφP_vol]
    exact hvol_lt

/-! ### Section 4: Perimeter uniqueness for the oblique double cone -/

/-! #### 4A. 2D convex nearest-point projection and supporting-polygon perimeter bound -/

private lemma hausdorff1_frontier_mono {A P : Set Plane2}
    (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty)
    (hP_comp : IsCompact P) (hAP : A ⊆ P) :
    Measure.hausdorffMeasure 1 (frontier A) ≤ Measure.hausdorffMeasure 1 (frontier P) := by
  have hA_ne : A.Nonempty := hA_int.mono interior_subset
  have hA_closed : IsClosed A := hA_comp.isClosed
  have hproj_ex : ∀ x : Plane2, ∃ w ∈ A, ‖x - w‖ = ⨅ y : A, ‖x - (y : Plane2)‖ :=
    fun x => exists_norm_eq_iInf_of_complete_convex hA_ne hA_closed.isComplete hA_conv x
  let π : Plane2 → Plane2 := fun x => Classical.choose (hproj_ex x)
  have hπ_mem : ∀ x, π x ∈ A := fun x => (Classical.choose_spec (hproj_ex x)).1
  have hπ_inf : ∀ x, ‖x - π x‖ = ⨅ y : A, ‖x - (y : Plane2)‖ :=
    fun x => (Classical.choose_spec (hproj_ex x)).2
  have hπ_inner : ∀ x, ∀ y ∈ A, inner ℝ (x - π x) (y - π x) ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hA_conv (hπ_mem x)).mp (hπ_inf x)
  have hπ_lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 : inner ℝ (x - π x) (π y - π x) ≤ 0 := hπ_inner x (π y) (hπ_mem y)
    have h2 : inner ℝ (y - π y) (π x - π y) ≤ 0 := hπ_inner y (π x) (hπ_mem x)
    have hdiff : inner ℝ (π x - π y) (π x - π y) ≤ inner ℝ (x - y) (π x - π y) := by
      have hid : inner ℝ (x - y) (π x - π y) - inner ℝ (π x - π y) (π x - π y) =
          -(inner ℝ (x - π x) (π y - π x) + inner ℝ (y - π y) (π x - π y)) := by
        have e1 : x - y - (π x - π y) = (x - π x) - (y - π y) := by abel
        calc inner ℝ (x - y) (π x - π y) - inner ℝ (π x - π y) (π x - π y)
            = inner ℝ ((x - y) - (π x - π y)) (π x - π y) := (inner_sub_left _ _ _).symm
          _ = inner ℝ ((x - π x) - (y - π y)) (π x - π y) := by rw [e1]
          _ = inner ℝ (x - π x) (π x - π y) - inner ℝ (y - π y) (π x - π y) := inner_sub_left _ _ _
          _ = -inner ℝ (x - π x) (π y - π x) - inner ℝ (y - π y) (π x - π y) := by
              rw [show π x - π y = -(π y - π x) by abel, inner_neg_right]
          _ = -(inner ℝ (x - π x) (π y - π x) + inner ℝ (y - π y) (π x - π y)) := by ring
      linarith
    rw [real_inner_self_eq_norm_sq] at hdiff
    have hcs : inner ℝ (x - y) (π x - π y) ≤ ‖x - y‖ * ‖π x - π y‖ := real_inner_le_norm _ _
    have hsq : ‖π x - π y‖ ^ 2 ≤ ‖x - y‖ * ‖π x - π y‖ := hdiff.trans hcs
    by_cases h0 : ‖π x - π y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖π x - π y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hπ_uniq : ∀ q x : Plane2, x ∈ A → (∀ y ∈ A, inner ℝ (q - x) (y - x) ≤ 0) → π q = x := by
    intro q x hx hq
    have h1 : inner ℝ (q - π q) (x - π q) ≤ 0 := hπ_inner q x hx
    have h2 : inner ℝ (q - x) (π q - x) ≤ 0 := hq (π q) (hπ_mem q)
    have hsq : ‖π q - x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : inner ℝ (π q - x) (π q - x) =
          inner ℝ (q - x) (π q - x) + inner ℝ (q - π q) (x - π q) := by
        calc inner ℝ (π q - x) (π q - x)
            = inner ℝ ((q - x) - (q - π q)) (π q - x) := by rw [show (q - x) - (q - π q) = π q - x by abel]
          _ = inner ℝ (q - x) (π q - x) - inner ℝ (q - π q) (π q - x) := inner_sub_left _ _ _
          _ = inner ℝ (q - x) (π q - x) + inner ℝ (q - π q) (x - π q) := by
              conv_lhs => rhs; rw [show π q - x = -(x - π q) by abel, inner_neg_right]
              ring
      linarith
    have hn0 : ‖π q - x‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (π q - x)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  have hsub : frontier A ⊆ π '' frontier P := by
    intro x hx
    have hxA : x ∈ A := by
      have := hx.1; rwa [hA_closed.closure_eq] at this
    have hx_not_int : x ∉ interior A := hx.2
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hA_conv.interior isOpen_interior hx_not_int
    let w : Plane2 := mk2 (f (mk2 1 0)) (f (mk2 0 1))
    have hf_eq : ∀ z : Plane2, f z = inner ℝ w z := by
      intro z
      have hdec : z = z 0 • mk2 1 0 + z 1 • mk2 0 1 := by
        ext i; fin_cases i <;> simp [mk2]
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_plane2]
      simp only [w, mk2_apply_0, mk2_apply_1]; ring
    have ⟨x₀, hx₀⟩ := hA_int
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlt := hf x₀ hx₀
      rw [hf_eq, hf_eq, hw0, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hle_A : ∀ y ∈ A, inner ℝ w (y - x) ≤ 0 := by
      have hcl : closure (interior A) = A := by
        rw [hA_conv.closure_interior_eq_closure_of_nonempty_interior hA_int, hA_closed.closure_eq]
      have hsub_cl : closure (interior A) ⊆ {y : Plane2 | f y ≤ f x} := by
        refine closure_minimal ?_ (isClosed_le f.continuous continuous_const)
        intro y hy; exact (hf y hy).le
      intro y hy
      rw [← hcl] at hy
      have hfy : f y ≤ f x := hsub_cl hy
      rw [hf_eq, hf_eq] at hfy
      rw [inner_sub_right]; linarith
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • w ∈ P}
    have hT_ne : T.Nonempty := ⟨0, le_rfl, by simpa using hAP hxA⟩
    have hT_closed : IsClosed T :=
      isClosed_Ici.inter (hP_comp.isClosed.preimage (by fun_prop))
    have hT_bdd : BddAbove T := by
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane2) |>.mp hP_comp.isBounded
      refine ⟨(R + ‖x‖) / ‖w‖, fun t ht => ?_⟩
      have hball : ‖x + t • w‖ ≤ R := by
        have := hR ht.2; simpa [Metric.mem_closedBall, dist_zero_right] using this
      have htri : ‖t • w‖ ≤ ‖x + t • w‖ + ‖x‖ := by
        calc ‖t • w‖ = ‖(x + t • w) - x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x + t • w‖ + ‖x‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
      rw [le_div_iff₀ hw_pos]; linarith
    let tStar : ℝ := sSup T
    have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    let q : Plane2 := x + tStar • w
    have hqP : q ∈ P := htStar_mem.2
    have hq_not_int : q ∉ interior P := by
      intro hq_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq_int
      obtain ⟨ε, hε, hball⟩ := hq_int
      let δ : ℝ := ε / (2 * ‖w‖)
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      have hmemP : x + (tStar + δ) • w ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub_eq : x + (tStar + δ) • w - q = δ • w := by dsimp [q]; rw [add_smul]; abel
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        dsimp [δ]; field_simp [hw_pos.ne']; linarith
      have hle := le_csSup hT_bdd (show tStar + δ ∈ T from ⟨by linarith [htStar_mem.1], hmemP⟩)
      linarith
    have hq_fr : q ∈ frontier P := ⟨subset_closure hqP, hq_not_int⟩
    have hπq : π q = x := by
      refine hπ_uniq q x hxA fun y hy => ?_
      have hqx : q - x = tStar • w := by dsimp [q]; abel
      rw [hqx, inner_smul_left]
      simp only [conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos htStar_mem.1 (hle_A y hy)
    exact ⟨q, hq_fr, hπq⟩
  calc Measure.hausdorffMeasure 1 (frontier A)
      ≤ Measure.hausdorffMeasure 1 (π '' frontier P) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (frontier P) :=
        hπ_lip.hausdorffMeasure_image_le (d := 1) (by norm_num) _
    _ = Measure.hausdorffMeasure 1 (frontier P) := by simp

private def det2 (u v : Plane2) : ℝ := u 0 * v 1 - u 1 * v 0

private noncomputable def rot90 (u : Plane2) : Plane2 := mk2 (-u 1) (u 0)

private lemma norm_rot90 (u : Plane2) : ‖rot90 u‖ = ‖u‖ := by
  have h1 : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_plane2, norm_sq_plane2]
    simp only [rot90, mk2_apply_0, mk2_apply_1]; ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma inner_rot90_self (u : Plane2) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_plane2]; simp only [rot90, mk2_apply_0, mk2_apply_1]; ring

private lemma inner_rot90_eq_det2 (u v : Plane2) : inner ℝ v (rot90 u) = det2 u v := by
  rw [inner_plane2, det2]; simp only [rot90, mk2_apply_0, mk2_apply_1]; ring

private lemma plucker_plane2 (a b c : Plane2) :
    det2 a c • b = det2 b c • a + det2 a b • c := by
  ext i; fin_cases i
  · change det2 a c * b 0 = det2 b c * a 0 + det2 a b * c 0
    rw [det2, det2, det2]; ring
  · change det2 a c * b 1 = det2 b c * a 1 + det2 a b * c 1
    rw [det2, det2, det2]; ring

private lemma decomp_unit_rot90 {u : Plane2} (hu : ‖u‖ = 1) (x : Plane2) :
    x = inner ℝ u x • u + inner ℝ (rot90 u) x • rot90 u := by
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := norm_sq_plane2 u; rw [hu, one_pow] at this; exact this.symm
  ext i; fin_cases i
  · change x 0 = inner ℝ u x * u 0 + inner ℝ (rot90 u) x * (rot90 u) 0
    rw [inner_plane2, inner_plane2]; simp only [rot90, mk2_apply_0, mk2_apply_1]
    linear_combination -(x 0) * hu2
  · change x 1 = inner ℝ u x * u 1 + inner ℝ (rot90 u) x * (rot90 u) 1
    rw [inner_plane2, inner_plane2]; simp only [rot90, mk2_apply_0, mk2_apply_1]
    linear_combination -(x 1) * hu2

private lemma det2_unit_decomp {a b c : Plane2} (hb : ‖b‖ = 1) :
    det2 a c = inner ℝ a b * det2 b c + inner ℝ b c * det2 a b := by
  have hb2 : (b 0) ^ 2 + (b 1) ^ 2 = 1 := by
    have := norm_sq_plane2 b; rw [hb, one_pow] at this; exact this.symm
  rw [det2, det2, det2, inner_plane2, inner_plane2]
  linear_combination -(a 0 * c 1 - a 1 * c 0) * hb2

private lemma support_telescoping_sum {m : ℕ} [NeZero m]
    (u : ZMod m → Plane2) (h : ZMod m → ℝ) :
    (∑ j : ZMod m,
      ((h (j + 1) - inner ℝ (u j) (u (j + 1)) * h j) / det2 (u j) (u (j + 1)) -
       (inner ℝ (u (j - 1)) (u j) * h j - h (j - 1)) / det2 (u (j - 1)) (u j))) =
    ∑ j : ZMod m,
      ((1 - inner ℝ (u (j - 1)) (u j)) / det2 (u (j - 1)) (u j) +
       (1 - inner ℝ (u j) (u (j + 1))) / det2 (u j) (u (j + 1))) * h j := by
  have hsplit : ∀ j : ZMod m,
      (h (j + 1) - inner ℝ (u j) (u (j + 1)) * h j) / det2 (u j) (u (j + 1)) -
        (inner ℝ (u (j - 1)) (u j) * h j - h (j - 1)) / det2 (u (j - 1)) (u j) =
      (h (j + 1) / det2 (u j) (u (j + 1)) + h (j - 1) / det2 (u (j - 1)) (u j)) -
      (inner ℝ (u j) (u (j + 1)) / det2 (u j) (u (j + 1)) +
        inner ℝ (u (j - 1)) (u j) / det2 (u (j - 1)) (u j)) * h j := fun j => by ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ j : ZMod m, h (j + 1) / det2 (u j) (u (j + 1))) =
      ∑ j : ZMod m, h j / det2 (u (j - 1)) (u j) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun j => ?_
    simp [add_sub_cancel_right]
  have hs2 : (∑ j : ZMod m, h (j - 1) / det2 (u (j - 1)) (u j)) =
      ∑ j : ZMod m, h j / det2 (u j) (u (j + 1)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod m)) _ _ fun j => ?_
    simp [sub_add_cancel]
  rw [hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hausdorff1_frontier_le_weighted_support {n : ℕ} (hn : 2 ≤ n)
    (u : ZMod (2 * n) → Plane2)
    (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_symm : ∀ j, u (j + (n : ZMod (2 * n))) = -u j)
    (hdet1 : ∀ j, 0 < det2 (u j) (u (j + 1)))
    {A : Set Plane2} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty)
    (H : ZMod (2 * n) → ℝ)
    (hH_bound : ∀ x ∈ A, ∀ y ∈ A, ∀ j, inner ℝ (u j) ((1 / 2 : ℝ) • (x - y)) ≤ H j) :
    have : NeZero (2 * n) := ⟨by omega⟩
    Measure.hausdorffMeasure 1 (frontier A) ≤
      ENNReal.ofReal (∑ j : ZMod (2 * n),
        ((1 - inner ℝ (u (j - 1)) (u j)) / det2 (u (j - 1)) (u j) +
         (1 - inner ℝ (u j) (u (j + 1))) / det2 (u j) (u (j + 1))) * H j) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hA_ne : A.Nonempty := hA_int.mono interior_subset
  let h : ZMod (2 * n) → ℝ := fun j => sSup ((fun x => inner ℝ (u j) x) '' A)
  have h_att : ∀ j, ∃ x ∈ A, inner ℝ (u j) x = h j := by
    intro j
    obtain ⟨x, hxA, hx_max⟩ := hA_comp.exists_isMaxOn hA_ne
      (Continuous.continuousOn (by fun_prop : Continuous fun x : Plane2 => inner ℝ (u j) x))
    refine ⟨x, hxA, ?_⟩
    have hcomp_img : IsCompact ((fun y => inner ℝ (u j) y) '' A) :=
      hA_comp.image (by fun_prop)
    have hle1 : inner ℝ (u j) x ≤ h j := le_csSup hcomp_img.bddAbove ⟨x, hxA, rfl⟩
    have hle2 : h j ≤ inner ℝ (u j) x :=
      csSup_le (hA_ne.image _) (by rintro _ ⟨y, hyA, rfl⟩; exact hx_max hyA)
    exact le_antisymm hle1 hle2
  have h_le : ∀ j, ∀ x ∈ A, inner ℝ (u j) x ≤ h j := by
    intro j x hx
    have hcomp_img : IsCompact ((fun y => inner ℝ (u j) y) '' A) := hA_comp.image (by fun_prop)
    exact le_csSup hcomp_img.bddAbove ⟨x, hx, rfl⟩
  let P : Set Plane2 := {x | ∀ j : ZMod (2 * n), inner ℝ (u j) x ≤ h j}
  have hAP : A ⊆ P := fun x hx j => h_le j x hx
  have hP_closed : IsClosed P := by
    have : P = ⋂ j : ZMod (2 * n), {x : Plane2 | inner ℝ (u j) x ≤ h j} := by
      ext x; simp [P]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hP_bdd : Bornology.IsBounded P := by
    let B : ℝ := max (|h 0|) (max (|h (0 + (n : ZMod (2 * n)))|)
      (max (|h 1|) (|h (1 + (n : ZMod (2 * n)))|)))
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
    let D : ℝ := det2 (u 0) (u 1)
    have hD_pos : 0 < D := by simpa [D] using hdet1 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨4 * B / D, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have ha0 : |inner ℝ (u 0) x| ≤ B := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hneg := hx (0 + (n : ZMod (2 * n)))
        rw [hu_symm 0, inner_neg_left] at hneg
        have : |h (0 + (n : ZMod (2 * n)))| ≤ B :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [le_abs_self (h (0 + (n : ZMod (2 * n))))]
      · exact (hx 0).trans ((le_abs_self _).trans (le_max_left _ _))
    have ha1 : |inner ℝ (u 1) x| ≤ B := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hneg := hx (1 + (n : ZMod (2 * n)))
        rw [hu_symm 1, inner_neg_left] at hneg
        have : |h (1 + (n : ZMod (2 * n)))| ≤ B :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith [le_abs_self (h (1 + (n : ZMod (2 * n))))]
      · have : |h 1| ≤ B :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact (hx 1).trans ((le_abs_self _).trans this)
    have hc0 : D * x 0 = u 1 1 * inner ℝ (u 0) x - u 0 1 * inner ℝ (u 1) x := by
      dsimp [D]; rw [det2, inner_plane2, inner_plane2]; ring
    have hc1 : D * x 1 = -(u 1 0) * inner ℝ (u 0) x + u 0 0 * inner ℝ (u 1) x := by
      dsimp [D]; rw [det2, inner_plane2, inner_plane2]; ring
    have hu0_0 : |u 0 0| ≤ 1 := (abs_coord_le_norm_plane2 (u 0)).1.trans (hu_norm 0).le
    have hu0_1 : |u 0 1| ≤ 1 := (abs_coord_le_norm_plane2 (u 0)).2.trans (hu_norm 0).le
    have hu1_0 : |u 1 0| ≤ 1 := (abs_coord_le_norm_plane2 (u 1)).1.trans (hu_norm 1).le
    have hu1_1 : |u 1 1| ≤ 1 := (abs_coord_le_norm_plane2 (u 1)).2.trans (hu_norm 1).le
    have hx0 : D * |x 0| ≤ 2 * B := by
      calc D * |x 0| = |D * x 0| := by rw [abs_mul, abs_of_pos hD_pos]
        _ = |u 1 1 * inner ℝ (u 0) x - u 0 1 * inner ℝ (u 1) x| := by rw [hc0]
        _ ≤ |u 1 1 * inner ℝ (u 0) x| + |u 0 1 * inner ℝ (u 1) x| := abs_sub _ _
        _ = |u 1 1| * |inner ℝ (u 0) x| + |u 0 1| * |inner ℝ (u 1) x| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * B + 1 * B := by nlinarith [abs_nonneg (inner ℝ (u 0) x), abs_nonneg (inner ℝ (u 1) x)]
        _ = 2 * B := by ring
    have hx1 : D * |x 1| ≤ 2 * B := by
      calc D * |x 1| = |D * x 1| := by rw [abs_mul, abs_of_pos hD_pos]
        _ = |-(u 1 0) * inner ℝ (u 0) x + u 0 0 * inner ℝ (u 1) x| := by rw [hc1]
        _ ≤ |-(u 1 0) * inner ℝ (u 0) x| + |u 0 0 * inner ℝ (u 1) x| := abs_add_le _ _
        _ = |u 1 0| * |inner ℝ (u 0) x| + |u 0 0| * |inner ℝ (u 1) x| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * B + 1 * B := by nlinarith [abs_nonneg (inner ℝ (u 0) x), abs_nonneg (inner ℝ (u 1) x)]
        _ = 2 * B := by ring
    have hnorm_le : ‖x‖ ≤ |x 0| + |x 1| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
        rw [norm_sq_plane2, add_sq, sq_abs, sq_abs]
        nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
      nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]
    rw [le_div_iff₀ hD_pos]; nlinarith
  have hP_comp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hP_closed hP_bdd
  -- Edge endpoints on each line j
  let tLo : ZMod (2 * n) → ℝ := fun j =>
    (inner ℝ (u (j - 1)) (u j) * h j - h (j - 1)) / det2 (u (j - 1)) (u j)
  let tHi : ZMod (2 * n) → ℝ := fun j =>
    (h (j + 1) - inner ℝ (u j) (u (j + 1)) * h j) / det2 (u j) (u (j + 1))
  let vLo : ZMod (2 * n) → Plane2 := fun j => h j • u j + tLo j • rot90 (u j)
  let vHi : ZMod (2 * n) → Plane2 := fun j => h j • u j + tHi j • rot90 (u j)
  have hdet_prev (j : ZMod (2 * n)) : 0 < det2 (u (j - 1)) (u j) := by
    have := hdet1 (j - 1); rwa [sub_add_cancel] at this
  have ht_le (j : ZMod (2 * n)) : tLo j ≤ tHi j := by
    have hd1 : 0 < det2 (u (j - 1)) (u j) := hdet_prev j
    have hd2 : 0 < det2 (u j) (u (j + 1)) := hdet1 j
    have hdiff : tHi j - tLo j =
        (det2 (u j) (u (j + 1)) * h (j - 1) + det2 (u (j - 1)) (u j) * h (j + 1) -
          det2 (u (j - 1)) (u (j + 1)) * h j) /
        (det2 (u (j - 1)) (u j) * det2 (u j) (u (j + 1))) := by
      dsimp [tLo, tHi]
      rw [det2_unit_decomp (a := u (j - 1)) (c := u (j + 1)) (hu_norm j)]
      field_simp [hd1.ne', hd2.ne']; ring
    rw [← sub_nonneg, hdiff]
    refine div_nonneg ?_ (mul_pos hd1 hd2).le
    obtain ⟨x, hxA, hx_eq⟩ := h_att j
    have hpl := plucker_plane2 (u (j - 1)) (u j) (u (j + 1))
    have hpl_in : det2 (u (j - 1)) (u (j + 1)) * inner ℝ (u j) x =
        det2 (u j) (u (j + 1)) * inner ℝ (u (j - 1)) x +
        det2 (u (j - 1)) (u j) * inner ℝ (u (j + 1)) x := by
      have := congrArg (fun v => inner ℝ v x) hpl
      simpa only [inner_add_left, inner_smul_left, conj_trivial] using this
    rw [hx_eq] at hpl_in
    have h1 := h_le (j - 1) x hxA
    have h2 := h_le (j + 1) x hxA
    nlinarith
  have hfr_sub : frontier P ⊆ ⋃ j : ZMod (2 * n), segment ℝ (vLo j) (vHi j) := by
    intro x hx
    have hxP : x ∈ P := by have := hx.1; rwa [hP_closed.closure_eq] at this
    have hex : ∃ j : ZMod (2 * n), inner ℝ (u j) x = h j := by
      by_contra hall
      push Not at hall
      have hopen : IsOpen (⋂ j : ZMod (2 * n), {y : Plane2 | inner ℝ (u j) y < h j}) :=
        isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
      have hx_in : x ∈ ⋂ j : ZMod (2 * n), {y : Plane2 | inner ℝ (u j) y < h j} := by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro j; exact lt_of_le_of_ne (hxP j) (hall j)
      have hsub_P : (⋂ j : ZMod (2 * n), {y : Plane2 | inner ℝ (u j) y < h j}) ⊆ P := by
        intro y hy j; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy; exact (hy j).le
      exact hx.2 (mem_interior.mpr ⟨_, hsub_P, hopen, hx_in⟩)
    obtain ⟨j, hj⟩ := hex
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    let t : ℝ := inner ℝ (rot90 (u j)) x
    have hx_dec : x = h j • u j + t • rot90 (u j) := by
      have := decomp_unit_rot90 (hu_norm j) x
      rwa [hj] at this
    have hlo : tLo j ≤ t := by
      have hprev := hxP (j - 1)
      have hcalc : inner ℝ (u (j - 1)) x =
          inner ℝ (u (j - 1)) (u j) * h j - det2 (u (j - 1)) (u j) * t := by
        conv_lhs => rw [hx_dec]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_eq_det2]
        have hskew : det2 (u j) (u (j - 1)) = -det2 (u (j - 1)) (u j) := by
          rw [det2, det2]; ring
        rw [hskew]; ring
      rw [hcalc] at hprev
      dsimp [tLo]; rw [div_le_iff₀ (hdet_prev j)]; linarith
    have hhi : t ≤ tHi j := by
      have hnext := hxP (j + 1)
      have hcalc : inner ℝ (u (j + 1)) x =
          inner ℝ (u j) (u (j + 1)) * h j + det2 (u j) (u (j + 1)) * t := by
        conv_lhs => rw [hx_dec]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_eq_det2, real_inner_comm]
        ring
      rw [hcalc] at hnext
      dsimp [tHi]; rw [le_div_iff₀ (hdet1 j)]; linarith
    rw [segment_eq_image]
    by_cases heq : tHi j = tLo j
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have ht_eq : t = tLo j := le_antisymm (by linarith) hlo
      rw [hx_dec, ht_eq]; simp [vLo]
    · have hpos : 0 < tHi j - tLo j := lt_of_le_of_ne (sub_nonneg.mpr (ht_le j)) (Ne.symm (sub_ne_zero.mpr heq))
      let lam : ℝ := (t - tLo j) / (tHi j - tLo j)
      refine ⟨lam, ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - lam = (tHi j - t) / (tHi j - tLo j) := by
        dsimp [lam]; field_simp [hpos.ne']; ring
      have hcoef : (1 - lam) * tLo j + lam * tHi j = t := by
        rw [h1]; dsimp [lam]; field_simp [hpos.ne']; ring
      dsimp [vLo, vHi]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hx_dec]
      calc ((1 - lam) * h j) • u j + ((1 - lam) * tLo j) • rot90 (u j) +
            ((lam * h j) • u j + (lam * tHi j) • rot90 (u j))
          = ((1 - lam) * h j + lam * h j) • u j +
            ((1 - lam) * tLo j + lam * tHi j) • rot90 (u j) := by rw [add_smul, add_smul]; abel
        _ = h j • u j + t • rot90 (u j) := by rw [hcoef, show (1 - lam) * h j + lam * h j = h j by ring]
  have hdist (j : ZMod (2 * n)) : dist (vLo j) (vHi j) = tHi j - tLo j := by
    rw [dist_eq_norm]
    have hsub_v : vLo j - vHi j = (-(tHi j - tLo j)) • rot90 (u j) := by
      dsimp [vLo, vHi]; rw [neg_sub, sub_smul]; abel
    rw [hsub_v, norm_smul, norm_rot90, hu_norm j, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (ht_le j))]
  -- Weight nonnegativity and symmetry
  let w : ZMod (2 * n) → ℝ := fun j =>
    (1 - inner ℝ (u (j - 1)) (u j)) / det2 (u (j - 1)) (u j) +
    (1 - inner ℝ (u j) (u (j + 1))) / det2 (u j) (u (j + 1))
  have hw_nn (j : ZMod (2 * n)) : 0 ≤ w j := by
    have h1 : inner ℝ (u (j - 1)) (u j) ≤ 1 := by
      calc inner ℝ (u (j - 1)) (u j) ≤ ‖u (j - 1)‖ * ‖u j‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hu_norm, hu_norm, mul_one]
    have h2 : inner ℝ (u j) (u (j + 1)) ≤ 1 := by
      calc inner ℝ (u j) (u (j + 1)) ≤ ‖u j‖ * ‖u (j + 1)‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hu_norm, hu_norm, mul_one]
    exact add_nonneg (div_nonneg (by linarith) (hdet_prev j).le)
      (div_nonneg (by linarith) (hdet1 j).le)
  have hw_symm (j : ZMod (2 * n)) : w (j + (n : ZMod (2 * n))) = w j := by
    have hdet_neg (a b : Plane2) : det2 (-a) (-b) = det2 a b := by
      rw [det2, det2]; simp only [PiLp.neg_apply]; ring
    dsimp [w]
    have e1 : j + (n : ZMod (2 * n)) - 1 = (j - 1) + (n : ZMod (2 * n)) := by ring
    have e2 : j + (n : ZMod (2 * n)) + 1 = (j + 1) + (n : ZMod (2 * n)) := by ring
    rw [e1, e2, hu_symm (j - 1), hu_symm j, hu_symm (j + 1),
      inner_neg_left, inner_neg_right, neg_neg,
      inner_neg_left, inner_neg_right, neg_neg,
      hdet_neg, hdet_neg]
  have hsum_le : (∑ j : ZMod (2 * n), w j * h j) ≤ ∑ j : ZMod (2 * n), w j * H j := by
    have hshift : (∑ j : ZMod (2 * n), w j * h j) =
        ∑ j : ZMod (2 * n), w j * h (j + (n : ZMod (2 * n))) := by
      have h2n (j : ZMod (2 * n)) : j + (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = j := by
        rw [add_assoc, ← Nat.cast_add, show n + n = 2 * n by omega, ZMod.natCast_self, add_zero]
      refine Fintype.sum_equiv (Equiv.addRight (n : ZMod (2 * n))) _ _ fun j => ?_
      simp [hw_symm, h2n]
    have h2 : 2 * (∑ j : ZMod (2 * n), w j * h j) =
        ∑ j : ZMod (2 * n), w j * (h j + h (j + (n : ZMod (2 * n)))) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hshift]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpair (j : ZMod (2 * n)) : h j + h (j + (n : ZMod (2 * n))) ≤ 2 * H j := by
      obtain ⟨x, hxA, hx_eq⟩ := h_att j
      obtain ⟨y, hyA, hy_eq⟩ := h_att (j + (n : ZMod (2 * n)))
      have hb := hH_bound x hxA y hyA j
      rw [inner_smul_right, inner_sub_right] at hb
      rw [hu_symm j, inner_neg_left] at hy_eq
      linarith
    have h2le : 2 * (∑ j : ZMod (2 * n), w j * h j) ≤ 2 * (∑ j : ZMod (2 * n), w j * H j) := by
      rw [h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hpair j) (hw_nn j)
      linarith
    linarith
  calc Measure.hausdorffMeasure 1 (frontier A)
      ≤ Measure.hausdorffMeasure 1 (frontier P) := hausdorff1_frontier_mono hA_comp hA_conv hA_int hP_comp hAP
    _ ≤ Measure.hausdorffMeasure 1 (⋃ j : ZMod (2 * n), segment ℝ (vLo j) (vHi j)) := measure_mono hfr_sub
    _ ≤ ∑ j : ZMod (2 * n), Measure.hausdorffMeasure 1 (segment ℝ (vLo j) (vHi j)) := measure_iUnion_fintype_le _ _
    _ = ∑ j : ZMod (2 * n), ENNReal.ofReal (tHi j - tLo j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.hausdorffMeasure_segment, edist_dist, hdist j]
    _ = ENNReal.ofReal (∑ j : ZMod (2 * n), (tHi j - tLo j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.mpr (ht_le j)).symm
    _ = ENNReal.ofReal (∑ j : ZMod (2 * n), w j * h j) := by
        congr 1; exact support_telescoping_sum u h
    _ ≤ ENNReal.ofReal (∑ j : ZMod (2 * n), w j * H j) := ENNReal.ofReal_le_ofReal hsum_le

/-! Bound perimeter of A by any centrally symmetric convex 2k-gon directly via edge normals -/

private lemma hausdorff1_frontier_le_symm_poly_verts {k : ℕ} (hk : 2 ≤ k)
    (z : ZMod (2 * k) → Plane2)
    (hz_symm : ∀ j, z (j + (k : ZMod (2 * k))) = -z j)
    (he_ne : ∀ j, z j - z (j - 1) ≠ 0)
    (he_ccw : ∀ j, 0 < det2 (z j - z (j - 1)) (z (j + 1) - z j))
    {A : Set Plane2} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty)
    (hA_in : ∀ x ∈ A, ∀ y ∈ A, ∀ j : ZMod (2 * k),
      det2 ((1 / 2 : ℝ) • (x - y)) (z j - z (j - 1)) ≤ det2 (z j) (z j - z (j - 1))) :
    haveI : NeZero (2 * k) := ⟨by omega⟩
    Measure.hausdorffMeasure 1 (frontier A) ≤
      ENNReal.ofReal (∑ j : ZMod (2 * k), ‖z j - z (j - 1)‖) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let e : ZMod (2 * k) → Plane2 := fun j => z j - z (j - 1)
  have he_pos (j : ZMod (2 * k)) : 0 < ‖e j‖ := norm_pos_iff.mpr (he_ne j)
  let u : ZMod (2 * k) → Plane2 := fun j => (1 / ‖e j‖) • mk2 (e j 1) (-(e j 0))
  have hu_norm (j : ZMod (2 * k)) : ‖u j‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (he_pos j))]
    have hmn : ‖mk2 (e j 1) (-(e j 0))‖ = ‖e j‖ := by
      have hsq : ‖mk2 (e j 1) (-(e j 0))‖ ^ 2 = ‖e j‖ ^ 2 := by
        rw [norm_sq_plane2, norm_sq_plane2]; simp [mk2]; ring
      nlinarith [norm_nonneg (mk2 (e j 1) (-(e j 0))), norm_nonneg (e j)]
    rw [hmn, one_div_mul_cancel (he_pos j).ne']
  have hu_inner (j : ZMod (2 * k)) (p : Plane2) :
      inner ℝ (u j) p = det2 p (e j) / ‖e j‖ := by
    dsimp [u]; rw [inner_smul_left, conj_trivial, inner_plane2, det2]
    simp only [mk2_apply_0, mk2_apply_1]; ring
  have hu_rot90 (j : ZMod (2 * k)) : rot90 (u j) = (1 / ‖e j‖) • e j := by
    ext i; fin_cases i <;> simp [rot90, u, mk2]
  have hu_det (j : ZMod (2 * k)) :
      det2 (u j) (u (j + 1)) = det2 (e j) (e (j + 1)) / (‖e j‖ * ‖e (j + 1)‖) := by
    dsimp [u]; rw [det2, det2]
    simp only [PiLp.smul_apply, smul_eq_mul, mk2_apply_0, mk2_apply_1]; ring
  have hu_det_pos (j : ZMod (2 * k)) : 0 < det2 (u j) (u (j + 1)) := by
    have hnum : 0 < det2 (e j) (e (j + 1)) := by
      have he1 : e (j + 1) = z (j + 1) - z j := by dsimp [e]; rw [add_sub_cancel_right]
      rw [he1]; exact he_ccw j
    rw [hu_det]; exact div_pos hnum (mul_pos (he_pos j) (he_pos (j + 1)))
  have he_symm (j : ZMod (2 * k)) : e (j + (k : ZMod (2 * k))) = -e j := by
    dsimp [e]
    rw [show j + (k : ZMod (2 * k)) - 1 = (j - 1) + (k : ZMod (2 * k)) by ring,
      hz_symm j, hz_symm (j - 1)]
    abel
  have hu_symm (j : ZMod (2 * k)) : u (j + (k : ZMod (2 * k))) = -u j := by
    dsimp [u]; rw [he_symm j, norm_neg]
    ext i; fin_cases i <;> simp [mk2]
  let H : ZMod (2 * k) → ℝ := fun j => inner ℝ (u j) (z j)
  have hH_prev (j : ZMod (2 * k)) : inner ℝ (u j) (z (j - 1)) = H j := by
    dsimp [H]; rw [hu_inner, hu_inner]
    have hdiff : det2 (z j) (e j) - det2 (z (j - 1)) (e j) = det2 (e j) (e j) := by
      dsimp [e]; rw [det2, det2, det2]; simp only [PiLp.sub_apply]; ring
    have h0 : det2 (e j) (e j) = 0 := by rw [det2]; ring
    congr 1; linarith
  have hH_bound : ∀ x ∈ A, ∀ y ∈ A, ∀ j : ZMod (2 * k),
      inner ℝ (u j) ((1 / 2 : ℝ) • (x - y)) ≤ H j := by
    intro x hx y hy j
    dsimp [H]; rw [hu_inner, hu_inner]
    exact div_le_div_of_nonneg_right (hA_in x hx y hy j) (he_pos j).le
  have hstep1 := hausdorff1_frontier_le_weighted_support hk u hu_norm hu_symm hu_det_pos
    hA_comp hA_conv hA_int H hH_bound
  have hsum_eq :
      (∑ j : ZMod (2 * k),
        ((1 - inner ℝ (u (j - 1)) (u j)) / det2 (u (j - 1)) (u j) +
         (1 - inner ℝ (u j) (u (j + 1))) / det2 (u j) (u (j + 1))) * H j) =
      ∑ j : ZMod (2 * k), ‖e j‖ := by
    rw [← support_telescoping_sum u H]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : det2 (u j) (u (j + 1)) ≠ 0 := (hu_det_pos j).ne'
    have hd0_pos : 0 < det2 (u (j - 1)) (u j) := by
      have := hu_det_pos (j - 1); rwa [sub_add_cancel] at this
    have hd0 : det2 (u (j - 1)) (u j) ≠ 0 := hd0_pos.ne'
    have hHsucc : H (j + 1) = inner ℝ (u (j + 1)) (z j) := by
      have := hH_prev (j + 1); rw [add_sub_cancel_right] at this; exact this.symm
    have hHi_prev : H j = inner ℝ (u j) (z (j - 1)) := (hH_prev j).symm
    have hcoord (v w : Plane2) (hv : ‖v‖ = 1) (hd : det2 v w ≠ 0) (p : Plane2) :
        (inner ℝ w p - inner ℝ v w * inner ℝ v p) / det2 v w = inner ℝ (rot90 v) p := by
      have hp := decomp_unit_rot90 hv p
      have hin : inner ℝ w p = inner ℝ v w * inner ℝ v p + det2 v w * inner ℝ (rot90 v) p := by
        conv_lhs => rw [hp]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_eq_det2, real_inner_comm v w]
        ring
      rw [hin]; field_simp [hd]; ring
    have hcoord_prev (v w : Plane2) (hw : ‖w‖ = 1) (hd : det2 v w ≠ 0) (p : Plane2) :
        (inner ℝ v w * inner ℝ w p - inner ℝ v p) / det2 v w = inner ℝ (rot90 w) p := by
      have hp := decomp_unit_rot90 hw p
      have hin : inner ℝ v p = inner ℝ v w * inner ℝ w p - det2 v w * inner ℝ (rot90 w) p := by
        conv_lhs => rw [hp]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_eq_det2]
        have hskew : det2 w v = -det2 v w := by rw [det2, det2]; ring
        rw [hskew]; ring
      rw [hin]; field_simp [hd]; ring
    have ht1 : (H (j + 1) - inner ℝ (u j) (u (j + 1)) * H j) / det2 (u j) (u (j + 1)) =
        inner ℝ (rot90 (u j)) (z j) := by
      rw [hHsucc]; exact hcoord _ _ (hu_norm j) hd1 (z j)
    have ht0 : (inner ℝ (u (j - 1)) (u j) * H j - H (j - 1)) / det2 (u (j - 1)) (u j) =
        inner ℝ (rot90 (u j)) (z (j - 1)) := by
      rw [hHi_prev]; exact hcoord_prev _ _ (hu_norm j) hd0 (z (j - 1))
    rw [ht1, ht0, ← inner_sub_right, hu_rot90 j, inner_smul_left, conj_trivial]
    change (1 / ‖e j‖) * inner ℝ (e j) (e j) = ‖e j‖
    rw [real_inner_self_eq_norm_sq]
    field_simp [(he_pos j).ne']
  dsimp only at hstep1
  rw [hsum_eq] at hstep1
  exact hstep1

private def det2Prod (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

private lemma hausdorff1_frontier_le_linear_poly {k : ℕ} (hk : 2 ≤ k)
    (L : ℝ × ℝ →ₗ[ℝ] Plane2) (hL_det : det2 (L (1, 0)) (L (0, 1)) ≠ 0)
    (w : ZMod (2 * k) → ℝ × ℝ)
    (hw_symm : ∀ j, w (j + (k : ZMod (2 * k))) = (- (w j).1, - (w j).2))
    (hwe_ne : ∀ j, (w j).1 - (w (j - 1)).1 ≠ 0 ∨ (w j).2 - (w (j - 1)).2 ≠ 0)
    (hwe_ccw : ∀ j, 0 < det2Prod ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2)
      ((w (j + 1)).1 - (w j).1, (w (j + 1)).2 - (w j).2))
    {A : Set Plane2} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty)
    (hA_in : ∀ x ∈ A, ∀ y ∈ A, ∃ q : ℝ × ℝ, L q = (1 / 2 : ℝ) • (x - y) ∧
      ∀ j : ZMod (2 * k),
        det2Prod q ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) ≤
        det2Prod (w j) ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2)) :
    haveI : NeZero (2 * k) := ⟨by omega⟩
    Measure.hausdorffMeasure 1 (frontier A) ≤
      ENNReal.ofReal (∑ j : ZMod (2 * k), ‖L ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2)‖) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  -- Helper: det2 (L p) (L q) = det2 (L (1, 0)) (L (0, 1)) * det2Prod p q
  have hdet_L (M : ℝ × ℝ →ₗ[ℝ] Plane2) (p q : ℝ × ℝ) :
      det2 (M p) (M q) = det2 (M (1, 0)) (M (0, 1)) * det2Prod p q := by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp, hq, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rw [det2, det2, det2Prod]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpos_case (M : ℝ × ℝ →ₗ[ℝ] Plane2) (hM_pos : 0 < det2 (M (1, 0)) (M (0, 1)))
      {B : Set Plane2} (hB_comp : IsCompact B) (hB_conv : Convex ℝ B) (hB_int : (interior B).Nonempty)
      (hB_in : ∀ x ∈ B, ∀ y ∈ B, ∃ q : ℝ × ℝ, M q = (1 / 2 : ℝ) • (x - y) ∧
        ∀ j : ZMod (2 * k),
          det2Prod q ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) ≤
          det2Prod (w j) ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2)) :
      Measure.hausdorffMeasure 1 (frontier B) ≤
        ENNReal.ofReal (∑ j : ZMod (2 * k), ‖M ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2)‖) := by
    let z : ZMod (2 * k) → Plane2 := fun j => M (w j)
    have hz_diff (j : ZMod (2 * k)) :
        z j - z (j - 1) = M ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) := by
      dsimp [z]; rw [← map_sub]; rfl
    have hz_symm (j : ZMod (2 * k)) : z (j + (k : ZMod (2 * k))) = -z j := by
      dsimp [z]; rw [hw_symm j, show (-(w j).1, -(w j).2) = -(w j) by ext <;> simp, map_neg]
    have hM_inj : Function.Injective M := by
      intro p₁ p₂ hEq
      have h0 : M (p₁ - p₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hd1 : det2 (M (p₁ - p₂)) (M (0, 1)) = 0 := by rw [h0, det2]; simp
      have hd2 : det2 (M (1, 0)) (M (p₁ - p₂)) = 0 := by rw [h0, det2]; simp
      rw [hdet_L] at hd1 hd2
      have h1 : det2Prod (p₁ - p₂) (0, 1) = 0 := (mul_eq_zero.mp hd1).resolve_left hM_pos.ne'
      have h2 : det2Prod (1, 0) (p₁ - p₂) = 0 := (mul_eq_zero.mp hd2).resolve_left hM_pos.ne'
      rw [det2Prod] at h1 h2
      ext
      · simp at h1; linarith
      · simp at h2; linarith
    have hze_ne (j : ZMod (2 * k)) : z j - z (j - 1) ≠ 0 := by
      rw [hz_diff]
      intro h0
      have hq0 : ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) = (0, 0) :=
        hM_inj (h0.trans (map_zero M).symm)
      rcases hwe_ne j with h1 | h2
      · exact h1 (congrArg Prod.fst hq0)
      · exact h2 (congrArg Prod.snd hq0)
    have hze_ccw (j : ZMod (2 * k)) : 0 < det2 (z j - z (j - 1)) (z (j + 1) - z j) := by
      rw [hz_diff j, show z (j + 1) - z j = M ((w (j + 1)).1 - (w j).1, (w (j + 1)).2 - (w j).2) by
        have := hz_diff (j + 1); rwa [add_sub_cancel_right] at this, hdet_L]
      exact mul_pos hM_pos (hwe_ccw j)
    have hB_in' : ∀ x ∈ B, ∀ y ∈ B, ∀ j : ZMod (2 * k),
        det2 ((1 / 2 : ℝ) • (x - y)) (z j - z (j - 1)) ≤ det2 (z j) (z j - z (j - 1)) := by
      intro x hx y hy j
      obtain ⟨q, hMq, hq_le⟩ := hB_in x hx y hy
      rw [← hMq, hz_diff j, hdet_L M q, show z j = M (w j) from rfl, hdet_L M (w j)]
      exact mul_le_mul_of_nonneg_left (hq_le j) hM_pos.le
    have hres := hausdorff1_frontier_le_symm_poly_verts hk z hz_symm hze_ne hze_ccw
      hB_comp hB_conv hB_int hB_in'
    simpa only [hz_diff] using hres
  rcases lt_or_gt_of_ne hL_det with hneg | hpos
  · -- Flip orientation via isometric reflection R (x, y) = (x, -y)
    let reflIso : Plane2 ≃ₗᵢ[ℝ] Plane2 := {
      toFun := fun p => mk2 (p 0) (-(p 1))
      invFun := fun p => mk2 (p 0) (-(p 1))
      map_add' := fun p q => by
        ext i; fin_cases i
        · simp [mk2]
        · simp [mk2]; ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [mk2]
      left_inv := fun p => by ext i; fin_cases i <;> simp [mk2]
      right_inv := fun p => by ext i; fin_cases i <;> simp [mk2]
      norm_map' := fun p => by
        change ‖mk2 (p 0) (-(p 1))‖ = ‖p‖
        have hsq : ‖mk2 (p 0) (-(p 1))‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_sq_plane2, norm_sq_plane2]; simp [mk2]
        nlinarith [norm_nonneg (mk2 (p 0) (-(p 1))), norm_nonneg p]
    }
    let M : ℝ × ℝ →ₗ[ℝ] Plane2 := reflIso.toLinearMap.comp L
    have hM_pos : 0 < det2 (M (1, 0)) (M (0, 1)) := by
      have hflip : det2 (M (1, 0)) (M (0, 1)) = -det2 (L (1, 0)) (L (0, 1)) := by
        dsimp [M]; rw [det2, det2]
        change (L (1, 0) 0) * (-(L (0, 1) 1)) - (-(L (1, 0) 1)) * (L (0, 1) 0) = _
        ring
      linarith
    have hRA_comp : IsCompact (reflIso '' A) := hA_comp.image reflIso.continuous
    have hRA_conv : Convex ℝ (reflIso '' A) := hA_conv.linear_image reflIso.toLinearMap
    have hRA_int : (interior (reflIso '' A)).Nonempty := by
      change (interior (reflIso.toHomeomorph '' A)).Nonempty
      rw [← reflIso.toHomeomorph.image_interior A]
      exact hA_int.image _
    have hRA_in : ∀ x ∈ reflIso '' A, ∀ y ∈ reflIso '' A, ∃ q : ℝ × ℝ, M q = (1 / 2 : ℝ) • (x - y) ∧
        ∀ j : ZMod (2 * k),
          det2Prod q ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) ≤
          det2Prod (w j) ((w j).1 - (w (j - 1)).1, (w j).2 - (w (j - 1)).2) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨q, hLq, hq_le⟩ := hA_in x hx y hy
      refine ⟨q, ?_, hq_le⟩
      change reflIso (L q) = (1 / 2 : ℝ) • (reflIso x - reflIso y)
      rw [hLq, map_smul, map_sub]
    have hbound := hpos_case M hM_pos hRA_comp hRA_conv hRA_int hRA_in
    have hfr_img : frontier (reflIso '' A) = reflIso '' frontier A := by
      change frontier (reflIso.toHomeomorph '' A) = reflIso.toHomeomorph '' frontier A
      exact (reflIso.toHomeomorph.image_frontier A).symm
    rw [hfr_img, reflIso.isometry.hausdorffMeasure_image (Or.inl (by norm_num))] at hbound
    have hnorm_M (p : ℝ × ℝ) : ‖M p‖ = ‖L p‖ := reflIso.norm_map (L p)
    simpa only [hnorm_M] using hbound
  · exact hpos_case L hpos hA_comp hA_conv hA_int hA_in

/-! #### 4B. Exact perimeter of the optimal section coneK θ ∩ planeQ θ -/

private noncomputable def Tstar : ℝ := Real.sqrt (cA ^ 2 + cL ^ 2)

private lemma Tstar_sq : Tstar ^ 2 = cA ^ 2 + cL ^ 2 := Real.sq_sqrt (by positivity)

private lemma Tstar_pos : 0 < Tstar := Real.sqrt_pos.mpr (by nlinarith [cA_pos, cL_pos])

private lemma Tstar_bounds : (16117 : ℝ) / 10000 < Tstar ∧ Tstar < 16118 / 10000 := by
  constructor
  · rw [Tstar, Real.lt_sqrt (by norm_num)]
    norm_num [cA, cL]
  · rw [Tstar, Real.sqrt_lt' (by norm_num)]
    norm_num [cA, cL]

private lemma cL_lt_Tstar : cL < Tstar := by
  rw [Tstar, Real.lt_sqrt cL_pos.le]
  nlinarith [sq_pos_of_pos cA_pos]

private lemma hausdorff1_singleton_zero (x : Plane2) :
    Measure.hausdorffMeasure 1 ({x} : Set Plane2) = 0 := by
  rw [← segment_same ℝ x, MeasureTheory.hausdorffMeasure_segment, edist_self]

private def coneDiamond : Set Plane2 := {z | |z 0| / cA + |z 1| / cL ≤ 1}

private lemma coneDiamond_compact : IsCompact coneDiamond := by
  have hcl : IsClosed coneDiamond := isClosed_le (by fun_prop) continuous_const
  have hbd : Bornology.IsBounded coneDiamond := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨cA + cL, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    change |z 0| / cA + |z 1| / cL ≤ 1 at hz
    have h0 : |z 0| ≤ cA := by
      have : |z 0| / cA ≤ 1 := by linarith [div_nonneg (abs_nonneg (z 1)) cL_pos.le]
      rwa [div_le_one cA_pos] at this
    have h1 : |z 1| ≤ cL := by
      have : |z 1| / cL ≤ 1 := by linarith [div_nonneg (abs_nonneg (z 0)) cA_pos.le]
      rwa [div_le_one cL_pos] at this
    have hsq : ‖z‖ ^ 2 ≤ (cA + cL) ^ 2 := by
      rw [norm_sq_plane2]
      have s0 : (z 0) ^ 2 ≤ cA ^ 2 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0), cA_pos]
      have s1 : (z 1) ^ 2 ≤ cL ^ 2 := by nlinarith [sq_abs (z 1), abs_nonneg (z 1), cL_pos]
      nlinarith [cA_pos, cL_pos]
    nlinarith [norm_nonneg z, cA_pos, cL_pos]
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma coneDiamond_interior_nonempty : (interior coneDiamond).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro z hz
  simp only [Metric.mem_ball, dist_zero_right] at hz
  have h0 : |z 0| ≤ 1 / 2 := (abs_coord_le_norm_plane2 z).1.trans hz.le
  have h1 : |z 1| ≤ 1 / 2 := (abs_coord_le_norm_plane2 z).2.trans hz.le
  change |z 0| / cA + |z 1| / cL ≤ 1
  have d0 : |z 0| / cA ≤ 1 / 2 := by rw [div_le_iff₀ cA_pos]; linarith [cA_gt_one]
  have d1 : |z 1| / cL ≤ 1 / 2 := by rw [div_le_iff₀ cL_pos]; linarith [cA_gt_one, cA_lt_cL]
  linarith

private lemma frontier_coneDiamond :
    frontier coneDiamond = {z : Plane2 | |z 0| / cA + |z 1| / cL = 1} := by
  have hcl : IsClosed coneDiamond := coneDiamond_compact.isClosed
  ext z
  rw [frontier, hcl.closure_eq, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzD, hz_nint⟩
    change |z 0| / cA + |z 1| / cL ≤ 1 at hzD
    refine le_antisymm hzD ?_
    by_contra hlt
    push Not at hlt
    apply hz_nint
    refine mem_interior.mpr ⟨{w : Plane2 | |w 0| / cA + |w 1| / cL < 1},
      fun w hw => show |w 0| / cA + |w 1| / cL ≤ 1 from hw.le,
      isOpen_lt (by fun_prop) continuous_const, hlt⟩
  · intro heq
    refine ⟨heq.le, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0] at heq; simp at heq
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let δ : ℝ := ε / (2 * ‖z‖)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hmem : (1 + δ) • z ∈ coneDiamond := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have : (1 + δ) • z - z = δ • z := by rw [add_smul, one_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      dsimp [δ]; field_simp [hz_pos.ne']; linarith
    change |(1 + δ) * z 0| / cA + |(1 + δ) * z 1| / cL ≤ 1 at hmem
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + δ)] at hmem
    have hfac : (1 + δ) * (|z 0| / cA + |z 1| / cL) =
        (1 + δ) * |z 0| / cA + (1 + δ) * |z 1| / cL := by ring
    have : (1 + δ) * (|z 0| / cA + |z 1| / cL) ≤ 1 := by linarith
    rw [heq, mul_one] at this
    linarith

private lemma hausdorff1_frontier_coneDiamond :
    Measure.hausdorffMeasure 1 (frontier coneDiamond) = ENNReal.ofReal (4 * Tstar) := by
  let p1 : Plane2 := mk2 cA 0
  let p2 : Plane2 := mk2 0 cL
  let p3 : Plane2 := mk2 (-cA) 0
  let p4 : Plane2 := mk2 0 (-cL)
  let C : Set Plane2 := ({p1} ∪ {p2}) ∪ ({p3} ∪ {p4})
  have hC_null : Measure.hausdorffMeasure 1 C = 0 := by
    have h12 : Measure.hausdorffMeasure 1 ({p1} ∪ {p2} : Set Plane2) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hausdorff1_singleton_zero, hausdorff1_singleton_zero, add_zero])) bot_le
    have h34 : Measure.hausdorffMeasure 1 ({p3} ∪ {p4} : Set Plane2) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hausdorff1_singleton_zero, hausdorff1_singleton_zero, add_zero])) bot_le
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h12, h34, add_zero])) bot_le
  have hC_meas : MeasurableSet C :=
    ((MeasurableSet.singleton p1).union (MeasurableSet.singleton p2)).union
      ((MeasurableSet.singleton p3).union (MeasurableSet.singleton p4))
  let S1 : Set Plane2 := segment ℝ p1 p2
  let S2 : Set Plane2 := segment ℝ p2 p3
  let S3 : Set Plane2 := segment ℝ p3 p4
  let S4 : Set Plane2 := segment ℝ p4 p1
  have hS1_eq : S1 = {z : Plane2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 / cA + z 1 / cL = 1} := by
    ext z; dsimp only [S1]; rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : ((1 - t) • p1 + t • p2) 0 = (1 - t) * cA := by simp [p1, p2, mk2]
      have h1 : ((1 - t) • p1 + t • p2) 1 = t * cL := by simp [p1, p2, mk2]
      rw [h0, h1]
      refine ⟨mul_nonneg (by linarith) cA_pos.le, mul_nonneg ht0 cL_pos.le, ?_⟩
      rw [mul_div_cancel_right₀ _ cA_pos.ne', mul_div_cancel_right₀ _ cL_pos.ne']; ring
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨z 1 / cL, ⟨div_nonneg h1 cL_pos.le, by linarith [div_nonneg h0 cA_pos.le]⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - z 1 / cL) * cA + (z 1 / cL) * 0 = z 0
        have : 1 - z 1 / cL = z 0 / cA := by linarith
        rw [this, div_mul_cancel₀ _ cA_pos.ne', mul_zero, add_zero]
      · change (1 - z 1 / cL) * 0 + (z 1 / cL) * cL = z 1
        rw [mul_zero, zero_add, div_mul_cancel₀ _ cL_pos.ne']
  have hS2_eq : S2 = {z : Plane2 | z 0 ≤ 0 ∧ 0 ≤ z 1 ∧ (-z 0) / cA + z 1 / cL = 1} := by
    ext z; dsimp only [S2]; rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : ((1 - t) • p2 + t • p3) 0 = -(t * cA) := by simp [p2, p3, mk2]
      have h1 : ((1 - t) • p2 + t • p3) 1 = (1 - t) * cL := by simp [p2, p3, mk2]
      rw [h0, h1]
      refine ⟨by nlinarith [cA_pos], mul_nonneg (by linarith) cL_pos.le, ?_⟩
      rw [neg_neg, mul_div_cancel_right₀ _ cA_pos.ne', mul_div_cancel_right₀ _ cL_pos.ne']; ring
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨(-z 0) / cA, ⟨div_nonneg (by linarith) cA_pos.le, by linarith [div_nonneg h1 cL_pos.le]⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - (-z 0) / cA) * 0 + ((-z 0) / cA) * (-cA) = z 0
        rw [mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ cA_pos.ne', neg_neg]
      · change (1 - (-z 0) / cA) * cL + ((-z 0) / cA) * 0 = z 1
        have : 1 - (-z 0) / cA = z 1 / cL := by linarith
        rw [this, div_mul_cancel₀ _ cL_pos.ne', mul_zero, add_zero]
  have hS3_eq : S3 = {z : Plane2 | z 0 ≤ 0 ∧ z 1 ≤ 0 ∧ (-z 0) / cA + (-z 1) / cL = 1} := by
    ext z; dsimp only [S3]; rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : ((1 - t) • p3 + t • p4) 0 = -((1 - t) * cA) := by simp [p3, p4, mk2]
      have h1 : ((1 - t) • p3 + t • p4) 1 = -(t * cL) := by simp [p3, p4, mk2]
      rw [h0, h1]
      refine ⟨by nlinarith [cA_pos], by nlinarith [cL_pos], ?_⟩
      rw [neg_neg, neg_neg, mul_div_cancel_right₀ _ cA_pos.ne', mul_div_cancel_right₀ _ cL_pos.ne']; ring
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨(-z 1) / cL, ⟨div_nonneg (by linarith) cL_pos.le, by linarith [div_nonneg (by linarith : 0 ≤ -z 0) cA_pos.le]⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - (-z 1) / cL) * (-cA) + ((-z 1) / cL) * 0 = z 0
        have : 1 - (-z 1) / cL = (-z 0) / cA := by linarith
        rw [this, mul_neg, div_mul_cancel₀ _ cA_pos.ne', neg_neg, mul_zero, add_zero]
      · change (1 - (-z 1) / cL) * 0 + ((-z 1) / cL) * (-cL) = z 1
        rw [mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ cL_pos.ne', neg_neg]
  have hS4_eq : S4 = {z : Plane2 | 0 ≤ z 0 ∧ z 1 ≤ 0 ∧ z 0 / cA + (-z 1) / cL = 1} := by
    ext z; dsimp only [S4]; rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0 : ((1 - t) • p4 + t • p1) 0 = t * cA := by simp [p4, p1, mk2]
      have h1 : ((1 - t) • p4 + t • p1) 1 = -((1 - t) * cL) := by simp [p4, p1, mk2]
      rw [h0, h1]
      refine ⟨mul_nonneg ht0 cA_pos.le, by nlinarith [cL_pos], ?_⟩
      rw [neg_neg, mul_div_cancel_right₀ _ cA_pos.ne', mul_div_cancel_right₀ _ cL_pos.ne']; ring
    · rintro ⟨h0, h1, hsum⟩
      refine ⟨z 0 / cA, ⟨div_nonneg h0 cA_pos.le, by linarith [div_nonneg (by linarith : 0 ≤ -z 1) cL_pos.le]⟩, ?_⟩
      ext i; fin_cases i
      · change (1 - z 0 / cA) * 0 + (z 0 / cA) * cA = z 0
        rw [mul_zero, zero_add, div_mul_cancel₀ _ cA_pos.ne']
      · change (1 - z 0 / cA) * (-cL) + (z 0 / cA) * 0 = z 1
        have : 1 - z 0 / cA = (-z 1) / cL := by linarith
        rw [this, mul_neg, div_mul_cancel₀ _ cL_pos.ne', neg_neg, mul_zero, add_zero]
  have hfr_eq : frontier coneDiamond = (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    rw [frontier_coneDiamond, hS1_eq, hS2_eq, hS3_eq, hS4_eq]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro heq
      by_cases h0 : 0 ≤ z 0 <;> by_cases h1 : 0 ≤ z 1
      · left; left; refine ⟨h0, h1, ?_⟩; rwa [abs_of_nonneg h0, abs_of_nonneg h1] at heq
      · push Not at h1; right; right; refine ⟨h0, h1.le, ?_⟩; rwa [abs_of_nonneg h0, abs_of_neg h1] at heq
      · push Not at h0; left; right; refine ⟨h0.le, h1, ?_⟩; rwa [abs_of_neg h0, abs_of_nonneg h1] at heq
      · push Not at h0 h1; right; left; refine ⟨h0.le, h1.le, ?_⟩; rwa [abs_of_neg h0, abs_of_neg h1] at heq
    · rintro ((⟨h0, h1, h⟩ | ⟨h0, h1, h⟩) | (⟨h0, h1, h⟩ | ⟨h0, h1, h⟩))
      · rwa [abs_of_nonneg h0, abs_of_nonneg h1]
      · rwa [abs_of_nonpos h0, abs_of_nonneg h1]
      · rwa [abs_of_nonpos h0, abs_of_nonpos h1]
      · rwa [abs_of_nonneg h0, abs_of_nonpos h1]
  have hS_meas (a b : Plane2) : MeasurableSet (segment ℝ a b) := by
    rw [segment_eq_image]
    exact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (by fun_prop : Continuous fun t : ℝ => (1 - t) • a + t • b)).isClosed.measurableSet
  have hdiff_mem : ∀ z ∈ frontier coneDiamond \ C, z 0 ≠ 0 ∧ z 1 ≠ 0 := by
    rintro z ⟨hzF, hzC⟩
    rw [frontier_coneDiamond] at hzF
    change |z 0| / cA + |z 1| / cL = 1 at hzF
    simp only [C, Set.mem_union, Set.mem_singleton_iff] at hzC
    constructor
    · intro h0
      rw [h0, abs_zero, zero_div, zero_add, div_eq_one_iff_eq cL_pos.ne'] at hzF
      rcases eq_or_eq_neg_of_abs_eq hzF with h1 | h1
      · apply hzC; left; right; ext i; fin_cases i <;> simp [p2, mk2, h0, h1]
      · apply hzC; right; right; ext i; fin_cases i <;> simp [p4, mk2, h0, h1]
    · intro h1
      rw [h1, abs_zero, zero_div, add_zero, div_eq_one_iff_eq cA_pos.ne'] at hzF
      rcases eq_or_eq_neg_of_abs_eq hzF with h0 | h0
      · apply hzC; left; left; ext i; fin_cases i <;> simp [p1, mk2, h0, h1]
      · apply hzC; right; left; ext i; fin_cases i <;> simp [p3, mk2, h0, h1]
  have hS1_strict : ∀ z ∈ S1 \ C, 0 < z 0 ∧ 0 < z 1 := fun z ⟨h1, hC⟩ => by
    have hnz := hdiff_mem z ⟨by rw [hfr_eq]; left; left; exact h1, hC⟩
    rw [hS1_eq] at h1
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm hnz.1), lt_of_le_of_ne h1.2.1 (Ne.symm hnz.2)⟩
  have hS2_strict : ∀ z ∈ S2 \ C, z 0 < 0 ∧ 0 < z 1 := fun z ⟨h2, hC⟩ => by
    have hnz := hdiff_mem z ⟨by rw [hfr_eq]; left; right; exact h2, hC⟩
    rw [hS2_eq] at h2
    exact ⟨lt_of_le_of_ne h2.1 hnz.1, lt_of_le_of_ne h2.2.1 (Ne.symm hnz.2)⟩
  have hS3_strict : ∀ z ∈ S3 \ C, z 0 < 0 ∧ z 1 < 0 := fun z ⟨h3, hC⟩ => by
    have hnz := hdiff_mem z ⟨by rw [hfr_eq]; right; left; exact h3, hC⟩
    rw [hS3_eq] at h3
    exact ⟨lt_of_le_of_ne h3.1 hnz.1, lt_of_le_of_ne h3.2.1 hnz.2⟩
  have hS4_strict : ∀ z ∈ S4 \ C, 0 < z 0 ∧ z 1 < 0 := fun z ⟨h4, hC⟩ => by
    have hnz := hdiff_mem z ⟨by rw [hfr_eq]; right; right; exact h4, hC⟩
    rw [hS4_eq] at h4
    exact ⟨lt_of_le_of_ne h4.1 (Ne.symm hnz.1), lt_of_le_of_ne h4.2.1 hnz.2⟩
  have hd12 : Disjoint (S1 \ C) (S2 \ C) := Set.disjoint_left.mpr fun z h1 h2 =>
    by linarith [(hS1_strict z h1).1, (hS2_strict z h2).1]
  have hd34 : Disjoint (S3 \ C) (S4 \ C) := Set.disjoint_left.mpr fun z h3 h4 =>
    by linarith [(hS3_strict z h3).1, (hS4_strict z h4).1]
  have hd12_34 : Disjoint ((S1 \ C) ∪ (S2 \ C)) ((S3 \ C) ∪ (S4 \ C)) :=
    Set.disjoint_left.mpr fun z h12 h34 => by
      have hy_pos : 0 < z 1 := h12.elim (fun h => (hS1_strict z h).2) (fun h => (hS2_strict z h).2)
      have hy_neg : z 1 < 0 := h34.elim (fun h => (hS3_strict z h).2) (fun h => (hS4_strict z h).2)
      linarith
  have hdist_eq (a b : Plane2) (hsq : dist a b ^ 2 = cA ^ 2 + cL ^ 2) :
      Measure.hausdorffMeasure 1 (segment ℝ a b \ C) = ENNReal.ofReal Tstar := by
    rw [measure_sdiff_null hC_null, MeasureTheory.hausdorffMeasure_segment, edist_dist]
    congr 1
    have hd : dist a b = Tstar := by
      have := Tstar_sq; nlinarith [dist_nonneg (x := a) (y := b), Tstar_pos]
    exact hd
  have hm1 : Measure.hausdorffMeasure 1 (S1 \ C) = ENNReal.ofReal Tstar :=
    hdist_eq p1 p2 (by rw [dist_mk2, Real.sq_sqrt (by positivity)]; ring)
  have hm2 : Measure.hausdorffMeasure 1 (S2 \ C) = ENNReal.ofReal Tstar :=
    hdist_eq p2 p3 (by rw [dist_mk2, Real.sq_sqrt (by positivity)]; ring)
  have hm3 : Measure.hausdorffMeasure 1 (S3 \ C) = ENNReal.ofReal Tstar :=
    hdist_eq p3 p4 (by rw [dist_mk2, Real.sq_sqrt (by positivity)]; ring)
  have hm4 : Measure.hausdorffMeasure 1 (S4 \ C) = ENNReal.ofReal Tstar :=
    hdist_eq p4 p1 (by rw [dist_mk2, Real.sq_sqrt (by positivity)]; ring)
  have hunion : frontier coneDiamond \ C = ((S1 \ C) ∪ (S2 \ C)) ∪ ((S3 \ C) ∪ (S4 \ C)) := by
    rw [hfr_eq]; ext z; simp only [Set.mem_sdiff, Set.mem_union]; tauto
  rw [← measure_sdiff_null hC_null (s := frontier coneDiamond)]
  rw [hunion, measure_union hd12_34 (((hS_meas _ _).diff hC_meas).union ((hS_meas _ _).diff hC_meas)),
    measure_union hd12 ((hS_meas _ _).diff hC_meas),
    measure_union hd34 ((hS_meas _ _).diff hC_meas),
    hm1, hm2, hm3, hm4]
  rw [← ENNReal.ofReal_add Tstar_pos.le Tstar_pos.le,
    ← ENNReal.ofReal_add (by linarith [Tstar_pos]) (by linarith [Tstar_pos])]
  congr 1; ring

private noncomputable def eQ1 : Space := mk3 1 0 0
private noncomputable def eQ2 (θ : ℝ) : Space := mk3 0 (Real.cos θ) (-(Real.sin θ))

private lemma norm_eQ1 : ‖eQ1‖ = 1 := by rw [eQ1, norm_mk3]; norm_num
private lemma norm_eQ2 (θ : ℝ) : ‖eQ2 θ‖ = 1 := by
  rw [eQ2, norm_mk3]
  have h1 : (0 : ℝ) ^ 2 + Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [h1, Real.sqrt_one]
private lemma inner_eQ1_eQ2 (θ : ℝ) : inner ℝ eQ1 (eQ2 θ) = 0 := by
  rw [inner_space]; simp [eQ1, eQ2]
private lemma inner_nQ_eQ1 (θ : ℝ) : inner ℝ (nQVec θ) eQ1 = 0 := by
  rw [inner_space]; simp [nQVec, eQ1]
private lemma inner_nQ_eQ2 (θ : ℝ) : inner ℝ (nQVec θ) (eQ2 θ) = 0 := by
  rw [inner_space]; simp [nQVec, eQ2]; ring

private lemma sectionPerimeter_cone_Q {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    sectionPerimeter (coneK θ hsin) (planeQ θ) = ENNReal.ofReal (4 * Tstar) := by
  let T := coneLinEquiv θ hsin
  let φQ0 := planeIso 0 eQ1 (eQ2 θ) norm_eQ1 (norm_eQ2 θ) (inner_eQ1_eQ2 θ)
  have hφQ0_app (z : Plane2) : φQ0 z = mk3 (z 0) (z 1 * Real.cos θ) (-(z 1 * Real.sin θ)) := by
    ext i; fin_cases i
    · change (0 + z 0 * 1 + z 1 * 0 : ℝ) = z 0; ring
    · change (0 + z 0 * 0 + z 1 * Real.cos θ : ℝ) = z 1 * Real.cos θ; ring
    · change (0 + z 0 * 0 + z 1 * -(Real.sin θ) : ℝ) = -(z 1 * Real.sin θ); ring
  have hφQ0_range : Set.range φQ0 = ((planeQ θ).val : Set Space) :=
    range_planeIso (norm_nQVec θ) (by simp) norm_eQ1 (norm_eQ2 θ) (inner_eQ1_eQ2 θ)
      (inner_nQ_eQ1 θ) (inner_nQ_eQ2 θ)
  have hpre : φQ0 ⁻¹' coneK θ hsin = coneDiamond := by
    ext z
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨u, hu, hu_eq⟩
      have hu_val : u = T.symm (φQ0 z) := by rw [← hu_eq]; exact (T.symm_apply_apply u).symm
      rw [hu_val, hφQ0_app] at hu
      have hsymm : T.symm (mk3 (z 0) (z 1 * Real.cos θ) (-(z 1 * Real.sin θ))) =
          mk3 (z 0 / cA) 0 (z 1 / cL) := by
        ext i; fin_cases i
        · simp [T, coneLinEquiv, mk3]
        · simp [T, coneLinEquiv, mk3]; field_simp [hsin]; ring
        · simp [T, coneLinEquiv, mk3]; field_simp [cL_pos.ne', hsin]
      rw [hsymm] at hu
      change Real.sqrt ((z 0 / cA) ^ 2 + (0 : ℝ) ^ 2) + |z 1 / cL| ≤ 1 at hu
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_div,
        abs_of_pos cA_pos, abs_of_pos cL_pos] at hu
      exact hu
    · intro hz
      refine ⟨mk3 (z 0 / cA) 0 (z 1 / cL), ?_, ?_⟩
      · change Real.sqrt ((z 0 / cA) ^ 2 + (0 : ℝ) ^ 2) + |z 1 / cL| ≤ 1
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_div,
          abs_of_pos cA_pos, abs_of_pos cL_pos]
        exact hz
      · rw [hφQ0_app]
        ext i; fin_cases i
        · simp [coneLinEquiv, mk3, mul_div_cancel₀ _ cA_pos.ne']
        · simp [coneLinEquiv, mk3]; field_simp [cL_pos.ne']
        · simp [coneLinEquiv, mk3]; field_simp [cL_pos.ne']
  rw [sectionPerimeter_eq_frontier φQ0 hφQ0_range (by rw [hpre]; exact coneDiamond_interior_nonempty),
    hpre, hausdorff1_frontier_coneDiamond]

/-! #### 4C. Degenerate, horizontal, parallel-to-Q, and c = 0 perimeter bounds -/

private lemma coneK_norm_le_cL {θ : ℝ} (hsin : Real.sin θ ≠ 0) {x : Space}
    (hx : x ∈ coneK θ hsin) : ‖x‖ ≤ cL := by
  rcases hx with ⟨u, hu, rfl⟩
  change Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) + |u 2| ≤ 1 at hu
  let v1 : Space := mk3 (cA * u 0) (u 1) 0
  let v2 : Space := u 2 • mk3 0 (cL * Real.cos θ) (-(cL * Real.sin θ))
  have hdec : coneLinEquiv θ hsin u = v1 + v2 := by
    ext i; fin_cases i <;> simp [coneLinEquiv, v1, v2, mk3] <;> ring
  rw [hdec]
  have hv1 : ‖v1‖ ≤ cL * Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
    dsimp only [v1]
    rw [norm_mk3, zero_pow two_ne_zero, add_zero]
    have hcA2 : cA ^ 2 ≤ cL ^ 2 := by nlinarith [cA_pos, cA_lt_cL]
    have h1 : 1 ≤ cL ^ 2 := by nlinarith [cA_gt_one, cA_lt_cL]
    have hsq : (cA * u 0) ^ 2 + (u 1) ^ 2 ≤ cL ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by
      have : (cA * u 0) ^ 2 = cA ^ 2 * (u 0) ^ 2 := by ring
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    calc Real.sqrt ((cA * u 0) ^ 2 + (u 1) ^ 2)
        ≤ Real.sqrt (cL ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = cL * Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg cL), Real.sqrt_sq cL_pos.le]
  have hv2 : ‖v2‖ = cL * |u 2| := by
    dsimp [v2]
    rw [norm_smul, Real.norm_eq_abs, norm_mk3]
    have h1 : (0 : ℝ) ^ 2 + (cL * Real.cos θ) ^ 2 + (-(cL * Real.sin θ)) ^ 2 = cL ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linear_combination cL ^ 2 * this
    rw [h1, Real.sqrt_sq cL_pos.le]; ring
  calc ‖v1 + v2‖ ≤ ‖v1‖ + ‖v2‖ := norm_add_le v1 v2
    _ ≤ cL * Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) + cL * |u 2| := by linarith
    _ = cL * (Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) + |u 2|) := by ring
    _ ≤ cL * 1 := mul_le_mul_of_nonneg_left hu cL_pos.le
    _ = cL := mul_one cL

private lemma cone_ediam_lt {θ : ℝ} (hsin : Real.sin θ ≠ 0) (H : Plane) :
    2 * Metric.ediam (slice (coneK θ hsin) H) < ENNReal.ofReal (4 * Tstar) := by
  have hed : Metric.ediam (slice (coneK θ hsin) H) ≤ ENNReal.ofReal (2 * cL) := by
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
    have h1 := coneK_norm_le_cL hsin hx.1
    have h2 := coneK_norm_le_cL hsin hy.1
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * cL := by linarith
  calc 2 * Metric.ediam (slice (coneK θ hsin) H)
      ≤ 2 * ENNReal.ofReal (2 * cL) := mul_le_mul_of_nonneg_left hed bot_le
    _ = ENNReal.ofReal (4 * cL) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ < ENNReal.ofReal (4 * Tstar) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [Tstar_pos])).mpr (by linarith [cL_lt_Tstar])

private lemma preimage_planeIso_interior_of_span_top {K : Set Space}
    (hK_conv : Convex ℝ K) (φ : Plane2 →ᵃⁱ[ℝ] Space)
    (hspan : affineSpan ℝ (φ ⁻¹' K) = ⊤) :
    (interior (φ ⁻¹' K)).Nonempty := by
  have hconv : Convex ℝ (φ ⁻¹' K) := hK_conv.affine_preimage φ.toAffineMap
  rw [← hconv.convexHull_eq]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan

private lemma cone_perim_horiz {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    {H : Plane} {n : Space} {d : ℝ} (hn : ‖n‖ = 1)
    (hH_eq : (H.val : Set Space) = {x | inner ℝ n x = d})
    (hxy : (n 0) ^ 2 + (n 1) ^ 2 = 0) :
    sectionPerimeter (coneK θ hsin_pos.ne') H < ENNReal.ofReal (4 * Tstar) := by
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  have hn0 : n 0 = 0 := by nlinarith
  have hn1 : n 1 = 0 := by nlinarith
  have hn2_sq : (n 2) ^ 2 = 1 := by linarith
  have hn2_ne : n 2 ≠ 0 := by intro h; simp [h] at hn2_sq
  let z₀ : ℝ := d / n 2
  let p₀ : Space := mk3 0 0 z₀
  let φH := planeIso p₀ (mk3 1 0 0) (mk3 0 1 0)
    (by rw [norm_mk3]; norm_num) (by rw [norm_mk3]; norm_num) (by rw [inner_space]; simp)
  have hφH_app (w : Plane2) : φH w = mk3 (w 0) (w 1) z₀ := by
    ext i; fin_cases i
    · change (0 + w 0 * 1 + w 1 * 0 : ℝ) = w 0; ring
    · change (0 + w 0 * 0 + w 1 * 1 : ℝ) = w 1; ring
    · change (z₀ + w 0 * 0 + w 1 * 0 : ℝ) = z₀; ring
  have hφH_range : Set.range φH = (H.val : Set Space) := by
    rw [hH_eq]
    exact range_planeIso hn (by rw [inner_space]; simp [p₀, z₀, hn0, hn1, mul_div_cancel₀ _ hn2_ne])
      _ _ _ (by rw [inner_space]; simp [hn0]) (by rw [inner_space]; simp [hn1])
  refine sectionPerimeter_lt_of_bounds φH hφH_range (cone_ediam_lt hsin_ne H) fun hspan => ?_
  let A : Set Plane2 := φH ⁻¹' K
  have hA_comp : IsCompact A :=
    φH.isometry.isClosedEmbedding.isCompact_preimage (coneK_compact θ hsin_ne)
  have hA_conv : Convex ℝ A := (coneK_convex θ hsin_ne).affine_preimage φH.toAffineMap
  have hA_int : (interior A).Nonempty :=
    preimage_planeIso_interior_of_span_top (coneK_convex θ hsin_ne) φH hspan
  let sh : ℝ := (Real.cos θ / Real.sin θ) * z₀
  let v : Plane2 := mk2 0 sh
  let A' : Set Plane2 := (fun w => v + w) '' A
  let B : Set Plane2 := (fun w : Plane2 => cA • w) '' unitDisk2
  have hA'_sub : A' ⊆ B := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with ⟨u, hu, hu_eq⟩
    have hu_val : u = T.symm (φH w) := by rw [← hu_eq]; exact (T.symm_apply_apply u).symm
    rw [hu_val, hφH_app] at hu
    have hsymm : T.symm (mk3 (w 0) (w 1) z₀) = mk3 (w 0 / cA) (w 1 + sh) (-z₀ / (cL * Real.sin θ)) := by
      ext i; fin_cases i <;> simp [T, coneLinEquiv, sh, mk3]
    rw [hsymm] at hu
    change Real.sqrt ((w 0 / cA) ^ 2 + (w 1 + sh) ^ 2) + |-z₀ / (cL * Real.sin θ)| ≤ 1 at hu
    have hsr : Real.sqrt ((w 0 / cA) ^ 2 + (w 1 + sh) ^ 2) ≤ 1 := by linarith [abs_nonneg (-z₀ / (cL * Real.sin θ))]
    have hsq1 : (w 0 / cA) ^ 2 + (w 1 + sh) ^ 2 ≤ 1 := Real.sqrt_le_one.mp hsr
    refine ⟨(1 / cA) • (v + w), ?_, ?_⟩
    · change ‖(1 / cA) • (v + w)‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos cA_pos), one_div_mul_eq_div,
        div_le_one cA_pos]
      have hvw_sq : ‖v + w‖ ^ 2 ≤ cA ^ 2 := by
        rw [norm_sq_plane2]
        have h0 : (v + w) 0 = w 0 := by simp [v, mk2]
        have h1 : (v + w) 1 = w 1 + sh := by simp [v, mk2]; ring
        rw [h0, h1]
        have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
        have he1 : (w 0) ^ 2 = cA ^ 2 * (w 0 / cA) ^ 2 := by field_simp [cA_pos.ne']
        nlinarith [sq_nonneg (w 1 + sh)]
      nlinarith [norm_nonneg (v + w), cA_pos]
    · dsimp only; rw [smul_smul, mul_one_div_cancel cA_pos.ne', one_smul]
  have hB_comp : IsCompact B := by
    have heq : B = Metric.closedBall 0 cA := by
      ext z; simp only [B, Set.mem_image, unitDisk2, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos cA_pos]; nlinarith [cA_pos]
      · intro hz
        refine ⟨(1 / cA) • z, ?_, by rw [smul_smul, mul_one_div_cancel cA_pos.ne', one_smul]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos cA_pos), one_div_mul_eq_div,
          div_le_one cA_pos]; exact hz
    rw [heq]; exact isCompact_closedBall 0 cA
  have hB_fr : frontier B = (fun w : Plane2 => cA • w) '' unitCircle2 := by
    let sm : Plane2 ≃ₜ Plane2 := Homeomorph.smulOfNeZero cA cA_pos.ne'
    have h1 : frontier B = sm '' frontier unitDisk2 := by
      change frontier (sm '' unitDisk2) = _
      exact (sm.image_frontier unitDisk2).symm
    rw [h1, frontier_unitDisk2]; rfl
  have hA'_fr : frontier A' = (fun w => v + w) '' frontier A := by
    let tr : Plane2 ≃ₜ Plane2 := Homeomorph.addLeft v
    change frontier (tr '' A) = tr '' frontier A
    exact (tr.image_frontier A).symm
  have hA'_int : (interior A').Nonempty := by
    let tr : Plane2 ≃ₜ Plane2 := Homeomorph.addLeft v
    change (interior (tr '' A)).Nonempty
    rw [← tr.image_interior A]; exact hA_int.image _
  let cANN : ℝ≥0 := ⟨cA, cA_pos.le⟩
  have hlip_cA : LipschitzWith cANN (fun w : Plane2 => cA • w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [cANN, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos cA_pos]; rfl
  calc Measure.hausdorffMeasure 1 (frontier A)
      = Measure.hausdorffMeasure 1 (frontier A') := by
          rw [hA'_fr, (isometry_add_left v).hausdorffMeasure_image (Or.inl (by norm_num))]
    _ ≤ Measure.hausdorffMeasure 1 (frontier B) :=
          hausdorff1_frontier_mono (hA_comp.image (by fun_prop))
            (hA_conv.translate v) hA'_int hB_comp hA'_sub
    _ = Measure.hausdorffMeasure 1 ((fun w : Plane2 => cA • w) '' unitCircle2) := by rw [hB_fr]
    _ ≤ (cANN : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 unitCircle2 :=
          hlip_cA.hausdorffMeasure_image_le (d := 1) (by norm_num) _
    _ ≤ ENNReal.ofReal cA * ENNReal.ofReal (2 * Real.pi) := by
          rw [ENNReal.rpow_one, show (cANN : ℝ≥0∞) = ENNReal.ofReal cA from (ENNReal.ofReal_eq_coe_nnreal cA_pos.le).symm]
          exact mul_le_mul_of_nonneg_left hausdorff1_unitCircle2_le_two_pi bot_le
    _ = ENNReal.ofReal (cA * (2 * Real.pi)) := (ENNReal.ofReal_mul cA_pos.le).symm
    _ < ENNReal.ofReal (4 * Tstar) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [Tstar_pos])).mpr ?_
          have hpi := Real.pi_lt_d2
          have hT := Tstar_bounds.1
          norm_num [cA] at *
          linarith

private lemma cone_perim_parallel_Q {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    {H : Plane} {n : Space} {d : ℝ} (hn : ‖n‖ = 1)
    (hH_eq : (H.val : Set Space) = {x | inner ℝ n x = d})
    (hHQ : H ≠ planeQ θ)
    (hn0 : n 0 = 0) (hm2 : Real.cos θ * n 1 - Real.sin θ * n 2 = 0) :
    sectionPerimeter (coneK θ hsin_pos.ne') H < ENNReal.ofReal (4 * Tstar) := by
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let cQ : ℝ := inner ℝ n (nQVec θ)
  have hcQ_sq : cQ ^ 2 = 1 := by
    have hcQ_val : cQ = n 1 * Real.sin θ + n 2 * Real.cos θ := by
      dsimp [cQ]; rw [inner_space]; simp [nQVec, hn0]
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hcQ_val]
    have hid : (n 1 * Real.sin θ + n 2 * Real.cos θ) ^ 2 +
        (Real.cos θ * n 1 - Real.sin θ * n 2) ^ 2 =
        ((n 1) ^ 2 + (n 2) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [hm2, zero_pow two_ne_zero, add_zero, htrig, mul_one] at hid
    nlinarith [hn0, hn_sq]
  have hcQ_ne : cQ ≠ 0 := by intro h; rw [h] at hcQ_sq; norm_num at hcQ_sq
  have hn_eq_smul : n = cQ • nQVec θ := by
    have h1 : n 1 = cQ * Real.sin θ := by
      have hcQ_val : cQ = n 1 * Real.sin θ + n 2 * Real.cos θ := by
        dsimp [cQ]; rw [inner_space]; simp [nQVec, hn0]
      have htrig := Real.sin_sq_add_cos_sq θ
      rw [hcQ_val]
      linear_combination -(n 1) * htrig + Real.cos θ * hm2
    have h2 : n 2 = cQ * Real.cos θ := by
      have hcQ_val : cQ = n 1 * Real.sin θ + n 2 * Real.cos θ := by
        dsimp [cQ]; rw [inner_space]; simp [nQVec, hn0]
      have htrig := Real.sin_sq_add_cos_sq θ
      rw [hcQ_val]
      linear_combination -(n 2) * htrig - Real.sin θ * hm2
    ext i; fin_cases i
    · change n 0 = cQ * 0; linarith
    · change n 1 = cQ * Real.sin θ; exact h1
    · change n 2 = cQ * Real.cos θ; exact h2
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hHQ; apply Subtype.ext; apply AffineSubspace.ext
    intro x; change x ∈ (H.val : Set Space) ↔ x ∈ ((planeQ θ).val : Set Space)
    rw [hH_eq, hd0]
    change inner ℝ n x = 0 ↔ inner ℝ (nQVec θ) x = 0
    rw [hn_eq_smul, inner_smul_left, conj_trivial]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hcQ_ne, fun h => by rw [h, mul_zero]⟩
  let t : ℝ := d / cQ
  have ht_ne : t ≠ 0 := div_ne_zero hd_ne hcQ_ne
  let p₀ : Space := t • nQVec θ
  let φH := planeIso p₀ eQ1 (eQ2 θ) norm_eQ1 (norm_eQ2 θ) (inner_eQ1_eQ2 θ)
  have hφH_app (w : Plane2) :
      φH w = mk3 (w 0) (t * Real.sin θ + w 1 * Real.cos θ) (t * Real.cos θ - w 1 * Real.sin θ) := by
    ext i; fin_cases i
    · change (t * 0 + w 0 * 1 + w 1 * 0 : ℝ) = w 0; ring
    · change (t * Real.sin θ + w 0 * 0 + w 1 * Real.cos θ : ℝ) = t * Real.sin θ + w 1 * Real.cos θ; ring
    · change (t * Real.cos θ + w 0 * 0 + w 1 * -(Real.sin θ) : ℝ) = t * Real.cos θ - w 1 * Real.sin θ; ring
  have hφH_range : Set.range φH = (H.val : Set Space) := by
    rw [hH_eq]
    refine range_planeIso hn ?_ norm_eQ1 (norm_eQ2 θ) (inner_eQ1_eQ2 θ) ?_ ?_
    · rw [inner_smul_right]; exact div_mul_cancel₀ d hcQ_ne
    · rw [hn_eq_smul, inner_smul_left, inner_nQ_eQ1, mul_zero]
    · rw [hn_eq_smul, inner_smul_left, inner_nQ_eQ2, mul_zero]
  refine sectionPerimeter_lt_of_bounds φH hφH_range (cone_ediam_lt hsin_ne H) fun hspan => ?_
  let A : Set Plane2 := φH ⁻¹' K
  have hA_comp : IsCompact A :=
    φH.isometry.isClosedEmbedding.isCompact_preimage (coneK_compact θ hsin_ne)
  have hA_conv : Convex ℝ A := (coneK_convex θ hsin_ne).affine_preimage φH.toAffineMap
  have hA_int : (interior A).Nonempty :=
    preimage_planeIso_interior_of_span_top (coneK_convex θ hsin_ne) φH hspan
  let α : ℝ := t / Real.sin θ
  let β : ℝ := t * Real.cos θ / (cL * Real.sin θ)
  have hα_ne : α ≠ 0 := div_ne_zero ht_ne hsin_ne
  have hmem_A (w : Plane2) (hw : w ∈ A) :
      Real.sqrt ((w 0 / cA) ^ 2 + α ^ 2) + |w 1 / cL - β| ≤ 1 := by
    rcases hw with ⟨u, hu, hu_eq⟩
    have hu_val : u = T.symm (φH w) := by rw [← hu_eq]; exact (T.symm_apply_apply u).symm
    rw [hu_val, hφH_app] at hu
    have hsymm : T.symm (mk3 (w 0) (t * Real.sin θ + w 1 * Real.cos θ) (t * Real.cos θ - w 1 * Real.sin θ)) =
        mk3 (w 0 / cA) α (w 1 / cL - β) := by
      have htrig := Real.sin_sq_add_cos_sq θ
      ext i; fin_cases i
      · change w 0 / cA = w 0 / cA; rfl
      · change (t * Real.sin θ + w 1 * Real.cos θ) +
            (Real.cos θ / Real.sin θ) * (t * Real.cos θ - w 1 * Real.sin θ) = t / Real.sin θ
        field_simp [hsin_ne]; linear_combination t * htrig
      · change -(t * Real.cos θ - w 1 * Real.sin θ) / (cL * Real.sin θ) =
            w 1 / cL - t * Real.cos θ / (cL * Real.sin θ)
        field_simp [cL_pos.ne', hsin_ne]; ring
    rw [hsymm] at hu
    exact hu
  have hα_lt1 : |α| < 1 := by
    by_contra hge
    push Not at hge
    obtain ⟨w₀, hw₀⟩ := hA_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw₀
    obtain ⟨ε, hε, hball⟩ := hw₀
    have hw_mem : w₀ + mk2 (ε / 2) 0 ∈ A := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm]
      have : w₀ + mk2 (ε / 2) 0 - w₀ = mk2 (ε / 2) 0 := by abel
      rw [this, norm_mk2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]; linarith
    have hw0_mem : w₀ ∈ A := hball (Metric.mem_ball_self hε)
    have h1 := hmem_A w₀ hw0_mem
    have h2 := hmem_A (w₀ + mk2 (ε / 2) 0) hw_mem
    have hzero (w : Plane2) (hw : Real.sqrt ((w 0 / cA) ^ 2 + α ^ 2) + |w 1 / cL - β| ≤ 1) : w 0 = 0 := by
      have hsr : Real.sqrt ((w 0 / cA) ^ 2 + α ^ 2) ≤ 1 := by linarith [abs_nonneg (w 1 / cL - β)]
      have hsq : (w 0 / cA) ^ 2 + α ^ 2 ≤ 1 := Real.sqrt_le_one.mp hsr
      have hα2 : 1 ≤ α ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
      have hw0_div : w 0 / cA = 0 := by nlinarith
      exact (div_eq_zero_iff.mp hw0_div).resolve_right cA_pos.ne'
    have hz1 := hzero w₀ h1
    have hz2 := hzero (w₀ + mk2 (ε / 2) 0) h2
    have : (w₀ + mk2 (ε / 2) 0) 0 = w₀ 0 + ε / 2 := by simp [mk2]
    linarith
  have hα2_lt1 : α ^ 2 < 1 := by nlinarith [sq_abs α, abs_nonneg α]
  let ρ : ℝ := Real.sqrt (1 - α ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt1 : ρ < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_ne_zero hα_ne]
  let v : Plane2 := mk2 0 (-(cL * β))
  let A' : Set Plane2 := (fun w => v + w) '' A
  let Dρ : Set Plane2 := (fun w : Plane2 => ρ • w) '' coneDiamond
  have hA'_sub : A' ⊆ Dρ := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hmem_A w hw
    let x : ℝ := |w 0| / cA
    let y : ℝ := |w 1 / cL - β|
    have hx_nn : 0 ≤ x := div_nonneg (abs_nonneg _) cA_pos.le
    have hy_nn : 0 ≤ y := abs_nonneg _
    have hxy_le : x + y ≤ ρ := by
      have hsr : Real.sqrt (x ^ 2 + α ^ 2) ≤ 1 - y := by
        have hx2 : x ^ 2 = (w 0 / cA) ^ 2 := by dsimp [x]; rw [div_pow, sq_abs, ← div_pow]
        rw [hx2]; linarith
      have hy_le_ρ : y ≤ ρ := by
        have hα_le : |α| ≤ Real.sqrt (x ^ 2 + α ^ 2) :=
          Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg x])
        have hy_le : y ≤ 1 - |α| := by linarith
        have h1m : 1 - |α| ≤ ρ :=
          Real.le_sqrt_of_sq_le (by nlinarith [sq_abs α, abs_nonneg α])
        linarith
      have hsq_le : x ^ 2 ≤ (ρ - y) ^ 2 := by
        have h1 : x ^ 2 + α ^ 2 ≤ (1 - y) ^ 2 := (Real.sqrt_le_iff.mp hsr).2
        have hρ2 : ρ ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
        nlinarith [hρ_lt1, hy_nn]
      nlinarith
    refine ⟨(1 / ρ) • (v + w), ?_, by dsimp only; rw [smul_smul, mul_one_div_cancel hρ_pos.ne', one_smul]⟩
    change |(1 / ρ) * (v + w) 0| / cA + |(1 / ρ) * (v + w) 1| / cL ≤ 1
    have h0 : (v + w) 0 = w 0 := by simp [v, mk2]
    have h1 : (v + w) 1 = w 1 - cL * β := by simp [v, mk2]; ring
    rw [h0, h1, abs_mul, abs_mul, abs_of_pos (div_pos one_pos hρ_pos)]
    have hdiv : |w 1 - cL * β| / cL = y := by
      dsimp [y]
      rw [show w 1 - cL * β = cL * (w 1 / cL - β) by field_simp [cL_pos.ne'],
        abs_mul, abs_of_pos cL_pos, mul_div_cancel_left₀ _ cL_pos.ne']
    have hcalc : (1 / ρ) * |w 0| / cA + (1 / ρ) * |w 1 - cL * β| / cL = (x + y) / ρ := by
      dsimp [x]; rw [← hdiv]; ring
    rw [hcalc, div_le_one hρ_pos]
    exact hxy_le
  have hDρ_comp : IsCompact Dρ := coneDiamond_compact.image (by fun_prop)
  have hDρ_fr : frontier Dρ = (fun w : Plane2 => ρ • w) '' frontier coneDiamond := by
    let sm : Plane2 ≃ₜ Plane2 := Homeomorph.smulOfNeZero ρ hρ_pos.ne'
    change frontier (sm '' coneDiamond) = sm '' frontier coneDiamond
    exact (sm.image_frontier coneDiamond).symm
  have hA'_fr : frontier A' = (fun w => v + w) '' frontier A := by
    let tr : Plane2 ≃ₜ Plane2 := Homeomorph.addLeft v
    change frontier (tr '' A) = tr '' frontier A
    exact (tr.image_frontier A).symm
  have hA'_int : (interior A').Nonempty := by
    let tr : Plane2 ≃ₜ Plane2 := Homeomorph.addLeft v
    change (interior (tr '' A)).Nonempty
    rw [← tr.image_interior A]; exact hA_int.image _
  let ρNN : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hlip_ρ : LipschitzWith ρNN (fun w : Plane2 => ρ • w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [ρNN, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; rfl
  calc Measure.hausdorffMeasure 1 (frontier A)
      = Measure.hausdorffMeasure 1 (frontier A') := by
          rw [hA'_fr, (isometry_add_left v).hausdorffMeasure_image (Or.inl (by norm_num))]
    _ ≤ Measure.hausdorffMeasure 1 (frontier Dρ) :=
          hausdorff1_frontier_mono (hA_comp.image (by fun_prop))
            (hA_conv.translate v) hA'_int hDρ_comp hA'_sub
    _ = Measure.hausdorffMeasure 1 ((fun w : Plane2 => ρ • w) '' frontier coneDiamond) := by rw [hDρ_fr]
    _ ≤ (ρNN : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (frontier coneDiamond) :=
          hlip_ρ.hausdorffMeasure_image_le (d := 1) (by norm_num) _
    _ = ENNReal.ofReal ρ * ENNReal.ofReal (4 * Tstar) := by
          rw [ENNReal.rpow_one, show (ρNN : ℝ≥0∞) = ENNReal.ofReal ρ from (ENNReal.ofReal_eq_coe_nnreal hρ_pos.le).symm,
            hausdorff1_frontier_coneDiamond]
    _ = ENNReal.ofReal (ρ * (4 * Tstar)) := (ENNReal.ofReal_mul hρ_pos.le).symm
    _ < ENNReal.ofReal (4 * Tstar) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [Tstar_pos])).mpr ?_
          nlinarith [Tstar_pos]

private lemma norm_sum_add_norm_sub_le (u v : Plane2) :
    ‖u + v‖ + ‖u - v‖ ≤ 2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hcs : (‖u + v‖ + ‖u - v‖) ^ 2 ≤ 2 * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u + v‖ - ‖u - v‖)]
  have hsq : (‖u + v‖ + ‖u - v‖) ^ 2 ≤ (2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [norm_nonneg (u + v), norm_nonneg (u - v), Real.sqrt_nonneg (‖u‖ ^ 2 + ‖v‖ ^ 2)]

private def diamond4Vert (j : ZMod 4) : ℝ × ℝ :=
  match j.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private lemma diamond4Vert_0 : diamond4Vert 0 = (1, 0) := by
  unfold diamond4Vert; rw [show (0 : ZMod 4).val = 0 by decide]; rfl
private lemma diamond4Vert_1 : diamond4Vert 1 = (0, 1) := by
  unfold diamond4Vert; rw [show (1 : ZMod 4).val = 1 by decide]; rfl
private lemma diamond4Vert_2 : diamond4Vert 2 = (-1, 0) := by
  unfold diamond4Vert; rw [show (2 : ZMod 4).val = 2 by decide]; rfl
private lemma diamond4Vert_3 : diamond4Vert 3 = (0, -1) := by
  unfold diamond4Vert; rw [show (3 : ZMod 4).val = 3 by decide]; rfl

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  have hlt : j.val < 4 := ZMod.val_lt j
  have hcast : j = (j.val : ZMod 4) := (ZMod.natCast_zmod_val j).symm
  interval_cases h : j.val <;> simp [hcast]

private lemma diamond4_props (L : ℝ × ℝ →ₗ[ℝ] Plane2) :
    (∀ j : ZMod 4, diamond4Vert (j + (2 : ZMod 4)) = (-(diamond4Vert j).1, -(diamond4Vert j).2)) ∧
    (∀ j : ZMod 4, (diamond4Vert j).1 - (diamond4Vert (j - 1)).1 ≠ 0 ∨
      (diamond4Vert j).2 - (diamond4Vert (j - 1)).2 ≠ 0) ∧
    (∀ j : ZMod 4, 0 < det2Prod ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
      (diamond4Vert j).2 - (diamond4Vert (j - 1)).2)
      ((diamond4Vert (j + 1)).1 - (diamond4Vert j).1,
       (diamond4Vert (j + 1)).2 - (diamond4Vert j).2)) ∧
    (∀ X Y : ℝ, |X| + |Y| ≤ 1 → ∀ j : ZMod 4,
      det2Prod (X, Y) ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
        (diamond4Vert j).2 - (diamond4Vert (j - 1)).2) ≤
      det2Prod (diamond4Vert j) ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
        (diamond4Vert j).2 - (diamond4Vert (j - 1)).2)) ∧
    (∑ j : ZMod 4, ‖L ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
        (diamond4Vert j).2 - (diamond4Vert (j - 1)).2)‖) =
      2 * (‖L (1, 0) + L (0, 1)‖ + ‖L (1, 0) - L (0, 1)‖) := by
  have he0 : ((diamond4Vert 0).1 - (diamond4Vert (0 - 1)).1,
      (diamond4Vert 0).2 - (diamond4Vert (0 - 1)).2) = (1, 1) := by
    rw [show (0 - 1 : ZMod 4) = 3 by decide, diamond4Vert_0, diamond4Vert_3]; norm_num
  have he1 : ((diamond4Vert 1).1 - (diamond4Vert (1 - 1)).1,
      (diamond4Vert 1).2 - (diamond4Vert (1 - 1)).2) = (-1, 1) := by
    rw [show (1 - 1 : ZMod 4) = 0 by decide, diamond4Vert_1, diamond4Vert_0]; norm_num
  have he2 : ((diamond4Vert 2).1 - (diamond4Vert (2 - 1)).1,
      (diamond4Vert 2).2 - (diamond4Vert (2 - 1)).2) = (-1, -1) := by
    rw [show (2 - 1 : ZMod 4) = 1 by decide, diamond4Vert_2, diamond4Vert_1]; norm_num
  have he3 : ((diamond4Vert 3).1 - (diamond4Vert (3 - 1)).1,
      (diamond4Vert 3).2 - (diamond4Vert (3 - 1)).2) = (1, -1) := by
    rw [show (3 - 1 : ZMod 4) = 2 by decide, diamond4Vert_3, diamond4Vert_2]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [show (0 + 2 : ZMod 4) = 2 by decide, diamond4Vert_2, diamond4Vert_0]; norm_num
    · rw [show (1 + 2 : ZMod 4) = 3 by decide, diamond4Vert_3, diamond4Vert_1]; norm_num
    · rw [show (2 + 2 : ZMod 4) = 0 by decide, diamond4Vert_0, diamond4Vert_2]; norm_num
    · rw [show (3 + 2 : ZMod 4) = 1 by decide, diamond4Vert_1, diamond4Vert_3]; norm_num
  · intro j; rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [show (0 - 1 : ZMod 4) = 3 by decide, diamond4Vert_0, diamond4Vert_3]; norm_num
    · rw [show (1 - 1 : ZMod 4) = 0 by decide, diamond4Vert_1, diamond4Vert_0]; norm_num
    · rw [show (2 - 1 : ZMod 4) = 1 by decide, diamond4Vert_2, diamond4Vert_1]; norm_num
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, diamond4Vert_3, diamond4Vert_2]; norm_num
  · intro j; rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [show (0 - 1 : ZMod 4) = 3 by decide, show (0 + 1 : ZMod 4) = 1 by decide,
        diamond4Vert_0, diamond4Vert_1, diamond4Vert_3, det2Prod]; norm_num
    · rw [show (1 - 1 : ZMod 4) = 0 by decide, show (1 + 1 : ZMod 4) = 2 by decide,
        diamond4Vert_1, diamond4Vert_2, diamond4Vert_0, det2Prod]; norm_num
    · rw [show (2 - 1 : ZMod 4) = 1 by decide, show (2 + 1 : ZMod 4) = 3 by decide,
        diamond4Vert_2, diamond4Vert_3, diamond4Vert_1, det2Prod]; norm_num
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, show (3 + 1 : ZMod 4) = 0 by decide,
        diamond4Vert_3, diamond4Vert_0, diamond4Vert_2, det2Prod]; norm_num
  · intro X Y hXY j; rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [he0, det2Prod, det2Prod, diamond4Vert_0]; dsimp only; linarith [le_abs_self X, neg_le_abs Y]
    · rw [he1, det2Prod, det2Prod, diamond4Vert_1]; dsimp only; linarith [le_abs_self X, le_abs_self Y]
    · rw [he2, det2Prod, det2Prod, diamond4Vert_2]; dsimp only; linarith [neg_le_abs X, le_abs_self Y]
    · rw [he3, det2Prod, det2Prod, diamond4Vert_3]; dsimp only; linarith [neg_le_abs X, neg_le_abs Y]
  · have hsum : (∑ j : ZMod 4, ‖L ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
        (diamond4Vert j).2 - (diamond4Vert (j - 1)).2)‖) =
        ‖L ((diamond4Vert 0).1 - (diamond4Vert (0 - 1)).1, (diamond4Vert 0).2 - (diamond4Vert (0 - 1)).2)‖ +
        ‖L ((diamond4Vert 1).1 - (diamond4Vert (1 - 1)).1, (diamond4Vert 1).2 - (diamond4Vert (1 - 1)).2)‖ +
        ‖L ((diamond4Vert 2).1 - (diamond4Vert (2 - 1)).1, (diamond4Vert 2).2 - (diamond4Vert (2 - 1)).2)‖ +
        ‖L ((diamond4Vert 3).1 - (diamond4Vert (3 - 1)).1, (diamond4Vert 3).2 - (diamond4Vert (3 - 1)).2)‖ := by
      have huniv : (Finset.univ : Finset (ZMod 4)) =
          (Finset.range 4).image (fun k : ℕ => (k : ZMod 4)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
        exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
      rw [huniv, Finset.sum_image]
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      · intro a ha b hb hab
        have ha' : a < 4 := Finset.mem_range.mp ha
        have hb' : b < 4 := Finset.mem_range.mp hb
        have h := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h
    rw [hsum, he0, he1, he2, he3]
    have h0 : L (1, 1) = L (1, 0) + L (0, 1) := by rw [← map_add]; congr 1; ext <;> norm_num
    have h1 : L (-1, 1) = -(L (1, 0) - L (0, 1)) := by rw [← map_sub, ← map_neg]; congr 1; ext <;> norm_num
    have h2 : L (-1, -1) = -(L (1, 0) + L (0, 1)) := by rw [← map_add, ← map_neg]; congr 1; ext <;> norm_num
    have h3 : L (1, -1) = L (1, 0) - L (0, 1) := by rw [← map_sub]; congr 1; ext <;> norm_num
    rw [h0, h1, h2, h3, norm_neg, norm_neg]; ring

private lemma cA_sq_ratio_lt (n0 n1 : ℝ) (hn0 : n0 ≠ 0) :
    (cA * Real.sqrt (n0 ^ 2 + n1 ^ 2) / Real.sqrt ((cA * n0) ^ 2 + n1 ^ 2)) ^ 2 < cA ^ 2 := by
  have hden : 0 < (cA * n0) ^ 2 + n1 ^ 2 := by
    have : 0 < (cA * n0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero cA_pos.ne' hn0)
    linarith [sq_nonneg n1]
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hden.le, div_lt_iff₀ hden]
  have hlt : n0 ^ 2 + n1 ^ 2 < (cA * n0) ^ 2 + n1 ^ 2 := by
    have hcA2 : 1 < cA ^ 2 := by nlinarith [cA_gt_one]
    have h1 : (cA * n0) ^ 2 = cA ^ 2 * n0 ^ 2 := by ring
    nlinarith [sq_pos_of_ne_zero hn0]
  exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos cA_pos)

private lemma cA_sq_ratio_le (n0 n1 : ℝ) (hxy : n0 ^ 2 + n1 ^ 2 ≠ 0) :
    cA * Real.sqrt (n0 ^ 2 + n1 ^ 2) / Real.sqrt ((cA * n0) ^ 2 + n1 ^ 2) ≤ cA := by
  have hden : 0 < (cA * n0) ^ 2 + n1 ^ 2 := by
    have hpos : 0 < n0 ^ 2 + n1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
    have h1 : (cA * n0) ^ 2 = cA ^ 2 * n0 ^ 2 := by ring
    nlinarith [sq_nonneg n0]
  have hsq : (cA * Real.sqrt (n0 ^ 2 + n1 ^ 2) / Real.sqrt ((cA * n0) ^ 2 + n1 ^ 2)) ^ 2 ≤ cA ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hden.le, div_le_iff₀ hden]
    have hle : n0 ^ 2 + n1 ^ 2 ≤ (cA * n0) ^ 2 + n1 ^ 2 := by
      have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
      have h1 : (cA * n0) ^ 2 = cA ^ 2 * n0 ^ 2 := by ring
      nlinarith [sq_nonneg n0]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg cA)
  have hnn : 0 ≤ cA * Real.sqrt (n0 ^ 2 + n1 ^ 2) / Real.sqrt ((cA * n0) ^ 2 + n1 ^ 2) :=
    div_nonneg (mul_nonneg cA_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith [cA_pos]

private lemma cone_perim_c0 {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    {H : Plane} {n : Space} {d : ℝ} (hn : ‖n‖ = 1)
    (hH_eq : (H.val : Set Space) = {x | inner ℝ n x = d})
    (hxy : (n 0) ^ 2 + (n 1) ^ 2 ≠ 0)
    (hm2 : Real.cos θ * n 1 - Real.sin θ * n 2 = 0)
    (hn0_ne : n 0 ≠ 0) :
    sectionPerimeter (coneK θ hsin_pos.ne') H < ENNReal.ofReal (4 * Tstar) := by
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_ne
  let m₀ : ℝ := cA * n 0
  let m₁ : ℝ := n 1
  let r := Real.sqrt (m₀ ^ 2 + m₁ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero (mul_ne_zero cA_pos.ne' hn0_ne), sq_nonneg m₁])
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = m₀ ^ 2 + m₁ ^ 2 := Real.sq_sqrt (by positivity)
  let u₁ : Space := mk3 (-n 1 / ρ) (n 0 / ρ) 0
  let u₂ : Space := mk3 (n 2 * n 0 / ρ) (n 2 * n 1 / ρ) (-ρ)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_mk3]
    have h1 : (-n 1 / ρ) ^ 2 + (n 0 / ρ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, zero_pow two_ne_zero, add_zero, ← add_div, add_comm,
        ← hρ_sq, div_self hρ2_ne]
    rw [h1, Real.sqrt_one]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_mk3]
    have h1 : (n 2 * n 0 / ρ) ^ 2 + (n 2 * n 1 / ρ) ^ 2 + (-ρ) ^ 2 = 1 := by
      have hnum : (n 2 * n 0) ^ 2 + (n 2 * n 1) ^ 2 = (n 2) ^ 2 * ρ ^ 2 := by rw [hρ_sq]; ring
      rw [div_pow, div_pow, ← add_div, hnum, mul_div_cancel_right₀ _ hρ2_ne, neg_sq]
      linarith [hρ_sq, hn_sq]
    rw [h1, Real.sqrt_one]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    rw [inner_space]; simp only [u₁, u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn1 : inner ℝ n u₁ = 0 := by
    rw [inner_space]; simp only [u₁, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn2 : inner ℝ n u₂ = 0 := by
    rw [inner_space]; simp only [u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have : n 0 * (n 2 * n 0 / ρ) + n 1 * (n 2 * n 1 / ρ) + n 2 * -ρ =
        n 2 * (((n 0) ^ 2 + (n 1) ^ 2) - ρ ^ 2) / ρ := by field_simp [hρ_ne]; ring
    rw [this, ← hρ_sq, sub_self, mul_zero, zero_div]
  let eX : Space := mk3 (-m₁ / r) (m₀ / r) 0
  let eY : Space := mk3 0 0 (-1)
  let eM : Space := mk3 (m₀ / r) (m₁ / r) 0
  let u₀ : Space := (d / r) • eM
  let p₀ : Space := T u₀
  have hinner_T (u : Space) : inner ℝ n (T u) = m₀ * u 0 + m₁ * u 1 := by
    rw [inner_space]
    change n 0 * (cA * u 0) + n 1 * (u 1 + cL * Real.cos θ * u 2) +
      n 2 * (-(cL * Real.sin θ) * u 2) = m₀ * u 0 + m₁ * u 1
    dsimp [m₀, m₁]; linear_combination cL * u 2 * hm2
  have hp₀ : inner ℝ n p₀ = d := by
    rw [hinner_T]
    change m₀ * ((d / r) * (m₀ / r)) + m₁ * ((d / r) * (m₁ / r)) = d
    have h1 : m₀ * (d / r * (m₀ / r)) + m₁ * (d / r * (m₁ / r)) = d * (m₀ ^ 2 + m₁ ^ 2) / r ^ 2 := by ring
    rw [h1, ← hr_sq, mul_div_cancel_right₀ d (pow_ne_zero 2 hr_ne)]
  let φH := planeIso p₀ u₁ u₂ hu₁ hu₂ h12
  have hφH_range : Set.range φH = (H.val : Set Space) := by
    rw [hH_eq]; exact range_planeIso hn hp₀ hu₁ hu₂ h12 hn1 hn2
  refine sectionPerimeter_lt_of_bounds φH hφH_range (cone_ediam_lt hsin_ne H) fun hspan => ?_
  let A : Set Plane2 := φH ⁻¹' K
  have hA_comp : IsCompact A :=
    φH.isometry.isClosedEmbedding.isCompact_preimage (coneK_compact θ hsin_ne)
  have hA_conv : Convex ℝ A := (coneK_convex θ hsin_ne).affine_preimage φH.toAffineMap
  have hA_int : (interior A).Nonempty :=
    preimage_planeIso_interior_of_span_top (coneK_convex θ hsin_ne) φH hspan
  let vX : Space := T eX
  let vY : Space := T eY
  have hn_vX : inner ℝ n vX = 0 := by rw [hinner_T]; simp [eX, mk3]; field_simp [hr_ne]; ring
  have hn_vY : inner ℝ n vY = 0 := by rw [hinner_T]; simp [eY, mk3]
  let a₁₁ : ℝ := inner ℝ u₁ vX
  let a₁₂ : ℝ := inner ℝ u₁ vY
  let a₂₂ : ℝ := inner ℝ u₂ vY
  have ha₁₁_eq : a₁₁ = cA * ρ / r := by
    dsimp [a₁₁, vX, T, coneLinEquiv, eX, u₁]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]; dsimp [m₀, m₁]
    have h1 : -n 1 / ρ * (cA * (-n 1 / r)) + n 0 / ρ * (cA * n 0 / r + cL * Real.cos θ * 0) +
        0 * (-(cL * Real.sin θ) * 0) = cA * ((n 0) ^ 2 + (n 1) ^ 2) / (ρ * r) := by ring
    rw [h1, ← hρ_sq]; field_simp [hρ_ne, hr_ne]
  have ha₂₁_eq : inner ℝ u₂ vX = 0 := by
    dsimp [vX, T, coneLinEquiv, eX, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]; dsimp [m₀, m₁]; ring
  have ha₂₂_eq : a₂₂ = -(cL * Real.sin θ / ρ) := by
    dsimp [a₂₂, vY, T, coneLinEquiv, eY, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : n 2 * n 0 / ρ * (cA * 0) + n 2 * n 1 / ρ * (0 + cL * Real.cos θ * -1) +
        -ρ * (-(cL * Real.sin θ) * -1) =
        -(cL * (n 2 * (Real.cos θ * n 1) + ρ ^ 2 * Real.sin θ)) / ρ := by field_simp [hρ_ne]; ring
    rw [h1]
    have hcos : Real.cos θ * n 1 = Real.sin θ * n 2 := by linarith
    rw [hcos]
    have h2 : n 2 * (Real.sin θ * n 2) + ρ ^ 2 * Real.sin θ = Real.sin θ * ((n 2) ^ 2 + ρ ^ 2) := by ring
    rw [h2, show (n 2) ^ 2 + ρ ^ 2 = 1 by linarith [hρ_sq, hn_sq]]; ring
  have ha₁₁_ne : a₁₁ ≠ 0 := by rw [ha₁₁_eq]; exact (div_pos (mul_pos cA_pos hρ_pos) hr_pos).ne'
  have ha₂₂_ne : a₂₂ ≠ 0 := by rw [ha₂₂_eq]; exact neg_ne_zero.mpr (div_pos (mul_pos cL_pos hsin_pos) hρ_pos).ne'
  let L : ℝ × ℝ →ₗ[ℝ] Plane2 := {
    toFun := fun p => mk2 (a₁₁ * p.1 + a₁₂ * p.2) (a₂₂ * p.2)
    map_add' := fun p q => by ext i; fin_cases i <;> (simp [mk2]; ring)
    map_smul' := fun t p => by ext i; fin_cases i <;> (simp [mk2]; ring)
  }
  have hL_det : det2 (L (1, 0)) (L (0, 1)) ≠ 0 := by
    rw [det2]; simp [L, mk2]; exact ⟨ha₁₁_ne, ha₂₂_ne⟩
  have hmap_u (X Y : ℝ) : T (u₀ + X • eX + Y • eY) = φH (L (X, Y)) := by
    have hvX_dec : vX = a₁₁ • u₁ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vX
      rw [ha₂₁_eq, hn_vX, zero_smul, zero_smul, add_zero, add_zero] at hdec; exact hdec
    have hvY_dec : vY = a₁₂ • u₁ + a₂₂ • u₂ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vY
      rw [hn_vY, zero_smul, add_zero] at hdec; exact hdec
    have hlin : T (u₀ + X • eX + Y • eY) = p₀ + X • vX + Y • vY := by
      calc T (u₀ + X • eX + Y • eY)
          = T (u₀ + X • eX) + T (Y • eY) := map_add T _ _
        _ = (T u₀ + T (X • eX)) + T (Y • eY) := by rw [map_add]
        _ = p₀ + X • vX + Y • vY := by rw [map_smul T X eX, map_smul T Y eY]
    change T (u₀ + X • eX + Y • eY) = p₀ + (a₁₁ * X + a₁₂ * Y) • u₁ + (a₂₂ * Y) • u₂
    rw [hlin, hvX_dec, hvY_dec, smul_add, smul_smul, smul_smul, smul_smul, add_smul,
      show a₁₁ * X = X * a₁₁ by ring, show a₁₂ * Y = Y * a₁₂ by ring,
      show a₂₂ * Y = Y * a₂₂ by ring]
    abel
  obtain ⟨hw_symm, hwe_ne, hwe_ccw, hw_in, hsum4⟩ := diamond4_props L
  have hA_in : ∀ x ∈ A, ∀ y ∈ A, ∃ q : ℝ × ℝ, L q = (1 / 2 : ℝ) • (x - y) ∧
      ∀ j : ZMod 4,
        det2Prod q ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
                    (diamond4Vert j).2 - (diamond4Vert (j - 1)).2) ≤
        det2Prod (diamond4Vert j) ((diamond4Vert j).1 - (diamond4Vert (j - 1)).1,
                                   (diamond4Vert j).2 - (diamond4Vert (j - 1)).2) := by
    intro x hx y hy
    let Y1 : ℝ := x 1 / a₂₂
    let X1 : ℝ := (x 0 - a₁₂ * Y1) / a₁₁
    let Y2 : ℝ := y 1 / a₂₂
    let X2 : ℝ := (y 0 - a₁₂ * Y2) / a₁₁
    have hL1 : L (X1, Y1) = x := by
      ext i; fin_cases i
      · change a₁₁ * X1 + a₁₂ * Y1 = x 0; dsimp [X1]; rw [mul_div_cancel₀ _ ha₁₁_ne]; ring
      · change a₂₂ * Y1 = x 1; dsimp [Y1]; exact mul_div_cancel₀ _ ha₂₂_ne
    have hL2 : L (X2, Y2) = y := by
      ext i; fin_cases i
      · change a₁₁ * X2 + a₁₂ * Y2 = y 0; dsimp [X2]; rw [mul_div_cancel₀ _ ha₁₁_ne]; ring
      · change a₂₂ * Y2 = y 1; dsimp [Y2]; exact mul_div_cancel₀ _ ha₂₂_ne
    have hu1_mem : u₀ + X1 • eX + Y1 • eY ∈ stdCone := by
      rcases hx with ⟨u, hu, hu_eq⟩
      have hEq : T (u₀ + X1 • eX + Y1 • eY) = T u := by rw [hmap_u, hL1, hu_eq]
      rwa [T.injective hEq]
    have hu2_mem : u₀ + X2 • eX + Y2 • eY ∈ stdCone := by
      rcases hy with ⟨u, hu, hu_eq⟩
      have hEq : T (u₀ + X2 • eX + Y2 • eY) = T u := by rw [hmap_u, hL2, hu_eq]
      rwa [T.injective hEq]
    have hneg2_mem : -(u₀ + X2 • eX + Y2 • eY) ∈ stdCone := by
      change Real.sqrt ((-(u₀ + X2 • eX + Y2 • eY) 0) ^ 2 + (-(u₀ + X2 • eX + Y2 • eY) 1) ^ 2) +
        |-(u₀ + X2 • eX + Y2 • eY) 2| ≤ 1
      rw [neg_sq, neg_sq, abs_neg]; exact hu2_mem
    have hmid := stdCone_convex hu1_mem hneg2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    let X : ℝ := (X1 - X2) / 2
    let Y : ℝ := (Y1 - Y2) / 2
    have hmid_eq : (1 / 2 : ℝ) • (u₀ + X1 • eX + Y1 • eY) +
        (1 / 2 : ℝ) • -(u₀ + X2 • eX + Y2 • eY) = X • eX + Y • eY := by
      ext i; fin_cases i <;>
        simp only [X, Y, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
    rw [hmid_eq] at hmid
    have hXY_le : |X| + |Y| ≤ 1 := by
      change Real.sqrt ((X * (-m₁ / r) + Y * 0) ^ 2 + (X * (m₀ / r) + Y * 0) ^ 2) + |X * 0 + Y * (-1)| ≤ 1 at hmid
      have hsq : (X * (-m₁ / r) + Y * 0) ^ 2 + (X * (m₀ / r) + Y * 0) ^ 2 = X ^ 2 := by
        have : (X * (-m₁ / r) + Y * 0) ^ 2 + (X * (m₀ / r) + Y * 0) ^ 2 =
            X ^ 2 * ((m₀ ^ 2 + m₁ ^ 2) / r ^ 2) := by ring
        rw [this, ← hr_sq, div_self (pow_ne_zero 2 hr_ne), mul_one]
      rw [hsq, Real.sqrt_sq_eq_abs, mul_zero, zero_add, mul_neg_one, abs_neg] at hmid
      exact hmid
    refine ⟨(X, Y), ?_, hw_in X Y hXY_le⟩
    have hsub_q : (X, Y) = (1 / 2 : ℝ) • ((X1, Y1) - (X2, Y2)) := by
      ext <;> simp [X, Y] <;> ring
    rw [hsub_q, map_smul, map_sub, hL1, hL2]
  have hbound := hausdorff1_frontier_le_linear_poly (k := 2) (by norm_num) L hL_det
    diamond4Vert hw_symm hwe_ne hwe_ccw hA_comp hA_conv hA_int hA_in
  have hnorm1_lt : ‖L (1, 0)‖ ^ 2 < cA ^ 2 := by
    have h1 : ‖L (1, 0)‖ ^ 2 = a₁₁ ^ 2 := by rw [norm_sq_plane2]; simp [L, mk2]
    rw [h1, ha₁₁_eq]
    exact cA_sq_ratio_lt (n 0) (n 1) hn0_ne
  have hnorm2_eq : ‖L (0, 1)‖ ^ 2 = cL ^ 2 := by
    have hφ_norm : ‖φH (L (0, 1)) - φH 0‖ = ‖L (0, 1)‖ := by
      have := φH.isometry.dist_eq (L (0, 1)) 0
      simpa [dist_eq_norm] using this
    have hdiff : φH (L (0, 1)) - φH 0 = vY := by
      have h0 : φH 0 = p₀ := by change p₀ + (0 : ℝ) • u₁ + (0 : ℝ) • u₂ = p₀; simp
      have h1 := hmap_u 0 1
      rw [zero_smul, add_zero, one_smul, map_add] at h1
      rw [← h1, h0]; change T u₀ + T eY - T u₀ = T eY; abel
    rw [← hφ_norm, hdiff, norm_sq_space]
    change (cA * 0) ^ 2 + (0 + cL * Real.cos θ * (-1)) ^ 2 + (-(cL * Real.sin θ) * (-1)) ^ 2 = cL ^ 2
    have htrig := Real.sin_sq_add_cos_sq θ
    linear_combination cL ^ 2 * htrig
  have hstrict_r : 2 * (‖L (1, 0) + L (0, 1)‖ + ‖L (1, 0) - L (0, 1)‖) < 4 * Tstar := by
    have hcs := norm_sum_add_norm_sub_le (L (1, 0)) (L (0, 1))
    have hsum_sq_lt : ‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2 < cA ^ 2 + cL ^ 2 := by linarith
    have hsr_lt : Real.sqrt (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) < Tstar :=
      Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_sq_lt
    linarith
  calc Measure.hausdorffMeasure 1 (frontier A)
      ≤ ENNReal.ofReal (2 * (‖L (1, 0) + L (0, 1)‖ + ‖L (1, 0) - L (0, 1)‖)) := by
          rwa [hsum4] at hbound
    _ < ENNReal.ofReal (4 * Tstar) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [Tstar_pos])).mpr hstrict_r

/-! #### 4D. 18-gon Pythagorean tangent certificate for c > 0 and complete perimeter uniqueness -/

private noncomputable def poly18Vert (p : ℝ) (j : ZMod 18) : ℝ × ℝ :=
  let u0 := 5 * p / (1 + 4 * p)
  let v0 := 1 / (1 + 4 * p)
  let u1 := 16 * p / (11 + 8 * p)
  let v1 := 11 / (11 + 8 * p)
  let u2 := 15 * p / (23 + 4 * p)
  let v2 := 23 / (23 + 4 * p)
  let u3 := p / 5
  match j.val with
  | 0 => (1, 0)
  | 1 => (u0, v0)
  | 2 => (u1, v1)
  | 3 => (u2, v2)
  | 4 => (u3, 1)
  | 5 => (-u3, 1)
  | 6 => (-u2, v2)
  | 7 => (-u1, v1)
  | 8 => (-u0, v0)
  | 9 => (-1, 0)
  | 10 => (-u0, -v0)
  | 11 => (-u1, -v1)
  | 12 => (-u2, -v2)
  | 13 => (-u3, -1)
  | 14 => (u3, -1)
  | 15 => (u2, -v2)
  | 16 => (u1, -v1)
  | _ => (u0, -v0)

private lemma poly18Vert_0 (p : ℝ) : poly18Vert p 0 = (1, 0) := by
  unfold poly18Vert; rw [show (0 : ZMod 18).val = 0 by decide]; rfl
private lemma poly18Vert_1 (p : ℝ) : poly18Vert p 1 = (5 * p / (1 + 4 * p), 1 / (1 + 4 * p)) := by
  unfold poly18Vert; rw [show (1 : ZMod 18).val = 1 by decide]; rfl
private lemma poly18Vert_2 (p : ℝ) : poly18Vert p 2 = (16 * p / (11 + 8 * p), 11 / (11 + 8 * p)) := by
  unfold poly18Vert; rw [show (2 : ZMod 18).val = 2 by decide]; rfl
private lemma poly18Vert_3 (p : ℝ) : poly18Vert p 3 = (15 * p / (23 + 4 * p), 23 / (23 + 4 * p)) := by
  unfold poly18Vert; rw [show (3 : ZMod 18).val = 3 by decide]; rfl
private lemma poly18Vert_4 (p : ℝ) : poly18Vert p 4 = (p / 5, 1) := by
  unfold poly18Vert; rw [show (4 : ZMod 18).val = 4 by decide]; rfl
private lemma poly18Vert_5 (p : ℝ) : poly18Vert p 5 = (-(p / 5), 1) := by
  unfold poly18Vert; rw [show (5 : ZMod 18).val = 5 by decide]; rfl
private lemma poly18Vert_6 (p : ℝ) : poly18Vert p 6 = (-(15 * p / (23 + 4 * p)), 23 / (23 + 4 * p)) := by
  unfold poly18Vert; rw [show (6 : ZMod 18).val = 6 by decide]; rfl
private lemma poly18Vert_7 (p : ℝ) : poly18Vert p 7 = (-(16 * p / (11 + 8 * p)), 11 / (11 + 8 * p)) := by
  unfold poly18Vert; rw [show (7 : ZMod 18).val = 7 by decide]; rfl
private lemma poly18Vert_8 (p : ℝ) : poly18Vert p 8 = (-(5 * p / (1 + 4 * p)), 1 / (1 + 4 * p)) := by
  unfold poly18Vert; rw [show (8 : ZMod 18).val = 8 by decide]; rfl
private lemma poly18Vert_9 (p : ℝ) : poly18Vert p 9 = (-1, 0) := by
  unfold poly18Vert; rw [show (9 : ZMod 18).val = 9 by decide]; rfl
private lemma poly18Vert_10 (p : ℝ) : poly18Vert p 10 = (-(5 * p / (1 + 4 * p)), -(1 / (1 + 4 * p))) := by
  unfold poly18Vert; rw [show (10 : ZMod 18).val = 10 by decide]; rfl
private lemma poly18Vert_11 (p : ℝ) : poly18Vert p 11 = (-(16 * p / (11 + 8 * p)), -(11 / (11 + 8 * p))) := by
  unfold poly18Vert; rw [show (11 : ZMod 18).val = 11 by decide]; rfl
private lemma poly18Vert_12 (p : ℝ) : poly18Vert p 12 = (-(15 * p / (23 + 4 * p)), -(23 / (23 + 4 * p))) := by
  unfold poly18Vert; rw [show (12 : ZMod 18).val = 12 by decide]; rfl
private lemma poly18Vert_13 (p : ℝ) : poly18Vert p 13 = (-(p / 5), -1) := by
  unfold poly18Vert; rw [show (13 : ZMod 18).val = 13 by decide]; rfl
private lemma poly18Vert_14 (p : ℝ) : poly18Vert p 14 = (p / 5, -1) := by
  unfold poly18Vert; rw [show (14 : ZMod 18).val = 14 by decide]; rfl
private lemma poly18Vert_15 (p : ℝ) : poly18Vert p 15 = (15 * p / (23 + 4 * p), -(23 / (23 + 4 * p))) := by
  unfold poly18Vert; rw [show (15 : ZMod 18).val = 15 by decide]; rfl
private lemma poly18Vert_16 (p : ℝ) : poly18Vert p 16 = (16 * p / (11 + 8 * p), -(11 / (11 + 8 * p))) := by
  unfold poly18Vert; rw [show (16 : ZMod 18).val = 16 by decide]; rfl
private lemma poly18Vert_17 (p : ℝ) : poly18Vert p 17 = (5 * p / (1 + 4 * p), -(1 / (1 + 4 * p))) := by
  unfold poly18Vert; rw [show (17 : ZMod 18).val = 17 by decide]; rfl

private lemma zmod18_cases (j : ZMod 18) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
    j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by
  have hlt : j.val < 18 := ZMod.val_lt j
  have hcast : j = (j.val : ZMod 18) := (ZMod.natCast_zmod_val j).symm
  interval_cases h : j.val <;> simp [hcast]

private noncomputable def poly18Edge (p : ℝ) (j : ZMod 18) : ℝ × ℝ :=
  ((poly18Vert p j).1 - (poly18Vert p (j - 1)).1,
   (poly18Vert p j).2 - (poly18Vert p (j - 1)).2)

private lemma tangent_pythag_bound {u v p c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (h : Real.sqrt (u ^ 2 + (p * v) ^ 2) + (1 - p) * |v| ≤ 1) :
    c * |u| + (s * p + (1 - p)) * |v| ≤ 1 := by
  have hcs_sq : (c * |u| + s * (p * |v|)) ^ 2 ≤ u ^ 2 + (p * v) ^ 2 := by
    have h1 : (c * |u| + s * (p * |v|)) ^ 2 + (c * (p * |v|) - s * |u|) ^ 2 =
        (c ^ 2 + s ^ 2) * (|u| ^ 2 + (p * |v|) ^ 2) := by ring
    rw [hcs, one_mul, sq_abs, mul_pow, sq_abs, ← mul_pow] at h1
    nlinarith [sq_nonneg (c * (p * |v|) - s * |u|)]
  have hle : c * |u| + s * (p * |v|) ≤ Real.sqrt (u ^ 2 + (p * v) ^ 2) :=
    Real.le_sqrt_of_sq_le hcs_sq
  linarith

private lemma poly18_edge_forms {p : ℝ} (hp0 : 0 < p) :
    let v0 := 1 / (1 + 4 * p)
    let d1 := 39 * p / ((1 + 4 * p) * (11 + 8 * p))
    let d2 := 203 * p / ((11 + 8 * p) * (23 + 4 * p))
    let d3 := (52 / 5) * p / (23 + 4 * p)
    let b0 := 1 - p
    let b1 := 1 - (8 / 13) * p
    let b2 := 1 - (8 / 29) * p
    let b3 := 1 - (1 / 13) * p
    poly18Edge p 0  = (v0 * b0, v0) ∧
    poly18Edge p 1  = (-(v0 * b0), v0) ∧
    poly18Edge p 2  = (-(d1 * b1), d1 * (12 / 13)) ∧
    poly18Edge p 3  = (-(d2 * b2), d2 * (20 / 29)) ∧
    poly18Edge p 4  = (-(d3 * b3), d3 * (5 / 13)) ∧
    poly18Edge p 5  = (-(2 * p / 5), 0) ∧
    poly18Edge p 6  = (-(d3 * b3), -(d3 * (5 / 13))) ∧
    poly18Edge p 7  = (-(d2 * b2), -(d2 * (20 / 29))) ∧
    poly18Edge p 8  = (-(d1 * b1), -(d1 * (12 / 13))) ∧
    poly18Edge p 9  = (-(v0 * b0), -v0) ∧
    poly18Edge p 10 = (v0 * b0, -v0) ∧
    poly18Edge p 11 = (d1 * b1, -(d1 * (12 / 13))) ∧
    poly18Edge p 12 = (d2 * b2, -(d2 * (20 / 29))) ∧
    poly18Edge p 13 = (d3 * b3, -(d3 * (5 / 13))) ∧
    poly18Edge p 14 = (2 * p / 5, 0) ∧
    poly18Edge p 15 = (d3 * b3, d3 * (5 / 13)) ∧
    poly18Edge p 16 = (d2 * b2, d2 * (20 / 29)) ∧
    poly18Edge p 17 = (d1 * b1, d1 * (12 / 13)) := by
  have hD0 : (1 + 4 * p : ℝ) ≠ 0 := by linarith
  have hD1 : (11 + 8 * p : ℝ) ≠ 0 := by linarith
  have hD2 : (23 + 4 * p : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [poly18Edge]; rw [show (0 - 1 : ZMod 18) = 17 by decide, poly18Vert_0, poly18Vert_17]
    ext <;> (dsimp only; field_simp [hD0]; ring)
  · dsimp only [poly18Edge]; rw [show (1 - 1 : ZMod 18) = 0 by decide, poly18Vert_1, poly18Vert_0]
    ext <;> (dsimp only; field_simp [hD0]; ring)
  · dsimp only [poly18Edge]; rw [show (2 - 1 : ZMod 18) = 1 by decide, poly18Vert_2, poly18Vert_1]
    ext <;> (dsimp only; field_simp [hD0, hD1]; ring)
  · dsimp only [poly18Edge]; rw [show (3 - 1 : ZMod 18) = 2 by decide, poly18Vert_3, poly18Vert_2]
    ext <;> (dsimp only; field_simp [hD1, hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (4 - 1 : ZMod 18) = 3 by decide, poly18Vert_4, poly18Vert_3]
    ext <;> (dsimp only; field_simp [hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (5 - 1 : ZMod 18) = 4 by decide, poly18Vert_5, poly18Vert_4]
    ext <;> (dsimp only; ring)
  · dsimp only [poly18Edge]; rw [show (6 - 1 : ZMod 18) = 5 by decide, poly18Vert_6, poly18Vert_5]
    ext <;> (dsimp only; field_simp [hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (7 - 1 : ZMod 18) = 6 by decide, poly18Vert_7, poly18Vert_6]
    ext <;> (dsimp only; field_simp [hD1, hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (8 - 1 : ZMod 18) = 7 by decide, poly18Vert_8, poly18Vert_7]
    ext <;> (dsimp only; field_simp [hD0, hD1]; ring)
  · dsimp only [poly18Edge]; rw [show (9 - 1 : ZMod 18) = 8 by decide, poly18Vert_9, poly18Vert_8]
    ext <;> (dsimp only; field_simp [hD0]; ring)
  · dsimp only [poly18Edge]; rw [show (10 - 1 : ZMod 18) = 9 by decide, poly18Vert_10, poly18Vert_9]
    ext <;> (dsimp only; field_simp [hD0]; ring)
  · dsimp only [poly18Edge]; rw [show (11 - 1 : ZMod 18) = 10 by decide, poly18Vert_11, poly18Vert_10]
    ext <;> (dsimp only; field_simp [hD0, hD1]; ring)
  · dsimp only [poly18Edge]; rw [show (12 - 1 : ZMod 18) = 11 by decide, poly18Vert_12, poly18Vert_11]
    ext <;> (dsimp only; field_simp [hD1, hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (13 - 1 : ZMod 18) = 12 by decide, poly18Vert_13, poly18Vert_12]
    ext <;> (dsimp only; field_simp [hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (14 - 1 : ZMod 18) = 13 by decide, poly18Vert_14, poly18Vert_13]
    ext <;> (dsimp only; ring)
  · dsimp only [poly18Edge]; rw [show (15 - 1 : ZMod 18) = 14 by decide, poly18Vert_15, poly18Vert_14]
    ext <;> (dsimp only; field_simp [hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (16 - 1 : ZMod 18) = 15 by decide, poly18Vert_16, poly18Vert_15]
    ext <;> (dsimp only; field_simp [hD1, hD2]; ring)
  · dsimp only [poly18Edge]; rw [show (17 - 1 : ZMod 18) = 16 by decide, poly18Vert_17, poly18Vert_16]
    ext <;> (dsimp only; field_simp [hD0, hD1]; ring)

private lemma poly18_symm_ne_ccw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ j : ZMod 18, poly18Vert p (j + (9 : ZMod 18)) = (-(poly18Vert p j).1, -(poly18Vert p j).2)) ∧
    (∀ j : ZMod 18, (poly18Edge p j).1 ≠ 0 ∨ (poly18Edge p j).2 ≠ 0) ∧
    (∀ j : ZMod 18, 0 < det2Prod (poly18Edge p j) (poly18Edge p (j + 1))) := by
  have hD0_pos : (0 : ℝ) < 1 + 4 * p := by linarith
  have hD1_pos : (0 : ℝ) < 11 + 8 * p := by linarith
  have hD2_pos : (0 : ℝ) < 23 + 4 * p := by linarith
  have hv0_pos : (0 : ℝ) < 1 / (1 + 4 * p) := div_pos one_pos hD0_pos
  have hd1_pos : (0 : ℝ) < 39 * p / ((1 + 4 * p) * (11 + 8 * p)) := by positivity
  have hd2_pos : (0 : ℝ) < 203 * p / ((11 + 8 * p) * (23 + 4 * p)) := by positivity
  have hd3_pos : (0 : ℝ) < (52 / 5) * p / (23 + 4 * p) := by positivity
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16, he17⟩ :=
    poly18_edge_forms hp0
  refine ⟨?_, ?_, ?_⟩
  · intro j; rcases zmod18_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (0 + 9 : ZMod 18) = 9 by decide, poly18Vert_9, poly18Vert_0]; dsimp only; rw [neg_zero]
    · rw [show (1 + 9 : ZMod 18) = 10 by decide, poly18Vert_10, poly18Vert_1]
    · rw [show (2 + 9 : ZMod 18) = 11 by decide, poly18Vert_11, poly18Vert_2]
    · rw [show (3 + 9 : ZMod 18) = 12 by decide, poly18Vert_12, poly18Vert_3]
    · rw [show (4 + 9 : ZMod 18) = 13 by decide, poly18Vert_13, poly18Vert_4]
    · rw [show (5 + 9 : ZMod 18) = 14 by decide, poly18Vert_14, poly18Vert_5]; dsimp only; rw [neg_neg]
    · rw [show (6 + 9 : ZMod 18) = 15 by decide, poly18Vert_15, poly18Vert_6]; dsimp only; rw [neg_neg]
    · rw [show (7 + 9 : ZMod 18) = 16 by decide, poly18Vert_16, poly18Vert_7]; dsimp only; rw [neg_neg]
    · rw [show (8 + 9 : ZMod 18) = 17 by decide, poly18Vert_17, poly18Vert_8]; dsimp only; rw [neg_neg]
    · rw [show (9 + 9 : ZMod 18) = 0 by decide, poly18Vert_0, poly18Vert_9]; dsimp only; rw [neg_neg, neg_zero]
    · rw [show (10 + 9 : ZMod 18) = 1 by decide, poly18Vert_1, poly18Vert_10]; dsimp only; rw [neg_neg, neg_neg]
    · rw [show (11 + 9 : ZMod 18) = 2 by decide, poly18Vert_2, poly18Vert_11]; dsimp only; rw [neg_neg, neg_neg]
    · rw [show (12 + 9 : ZMod 18) = 3 by decide, poly18Vert_3, poly18Vert_12]; dsimp only; rw [neg_neg, neg_neg]
    · rw [show (13 + 9 : ZMod 18) = 4 by decide, poly18Vert_4, poly18Vert_13]; dsimp only; rw [neg_neg, neg_neg]
    · rw [show (14 + 9 : ZMod 18) = 5 by decide, poly18Vert_5, poly18Vert_14]; dsimp only; rw [neg_neg]
    · rw [show (15 + 9 : ZMod 18) = 6 by decide, poly18Vert_6, poly18Vert_15]; dsimp only; rw [neg_neg]
    · rw [show (16 + 9 : ZMod 18) = 7 by decide, poly18Vert_7, poly18Vert_16]; dsimp only; rw [neg_neg]
    · rw [show (17 + 9 : ZMod 18) = 8 by decide, poly18Vert_8, poly18Vert_17]; dsimp only; rw [neg_neg]
  · intro j; rcases zmod18_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [he0]; right; exact hv0_pos.ne'
    · rw [he1]; right; exact hv0_pos.ne'
    · rw [he2]; right; dsimp only; positivity
    · rw [he3]; right; dsimp only; positivity
    · rw [he4]; right; dsimp only; positivity
    · rw [he5]; left; dsimp only; linarith
    · rw [he6]; right; dsimp only; linarith
    · rw [he7]; right; dsimp only; linarith
    · rw [he8]; right; dsimp only; linarith
    · rw [he9]; right; dsimp only; linarith
    · rw [he10]; right; dsimp only; linarith
    · rw [he11]; right; dsimp only; linarith
    · rw [he12]; right; dsimp only; linarith
    · rw [he13]; right; dsimp only; linarith
    · rw [he14]; left; dsimp only; linarith
    · rw [he15]; right; dsimp only; positivity
    · rw [he16]; right; dsimp only; positivity
    · rw [he17]; right; dsimp only; positivity
  · have hmul_pos (s₁ s₂ : ℝ) (hs1 : 0 < s₁) (hs2 : 0 < s₂) (x : ℝ) (hx : 0 < x) :
        0 < s₁ * s₂ * x := mul_pos (mul_pos hs1 hs2) hx
    intro j; rcases zmod18_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (0 + 1 : ZMod 18) = 1 by decide, he0, he1, det2Prod]; nlinarith [sq_pos_of_pos hv0_pos]
    · rw [show (1 + 1 : ZMod 18) = 2 by decide, he1, he2, det2Prod]
      have : -(1 / (1 + 4 * p) * (1 - p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
          1 / (1 + 4 * p) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
          (1 / (1 + 4 * p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((1 + 4 * p) / 13) := by ring
      rw [this]; exact hmul_pos _ _ hv0_pos hd1_pos _ (by linarith)
    · rw [show (2 + 1 : ZMod 18) = 3 by decide, he2, he3, det2Prod]
      have : -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) *
            (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
          39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13) *
            -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
          (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * (203 * p / ((11 + 8 * p) * (23 + 4 * p))) *
            ((88 + 64 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd1_pos hd2_pos _ (by linarith)
    · rw [show (3 + 1 : ZMod 18) = 4 by decide, he3, he4, det2Prod]
      have : -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) *
            (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
          203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29) *
            -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
          (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * (52 / 5 * p / (23 + 4 * p)) *
            ((115 + 20 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd2_pos hd3_pos _ (by linarith)
    · rw [show (4 + 1 : ZMod 18) = 5 by decide, he4, he5, det2Prod]
      have : -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) * 0 -
          52 / 5 * p / (23 + 4 * p) * (5 / 13) * -(2 * p / 5) =
          (52 / 5 * p / (23 + 4 * p)) * (2 * p / 5) * (5 / 13) := by ring
      rw [this]; exact hmul_pos _ _ hd3_pos (by linarith) _ (by norm_num)
    · rw [show (5 + 1 : ZMod 18) = 6 by decide, he5, he6, det2Prod]
      have : -(2 * p / 5) * -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
          0 * -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
          (2 * p / 5) * (52 / 5 * p / (23 + 4 * p)) * (5 / 13) := by ring
      rw [this]; exact hmul_pos _ _ (by linarith) hd3_pos _ (by norm_num)
    · rw [show (6 + 1 : ZMod 18) = 7 by decide, he6, he7, det2Prod]
      have : -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) *
            -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
          -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) *
            -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
          (52 / 5 * p / (23 + 4 * p)) * (203 * p / ((11 + 8 * p) * (23 + 4 * p))) *
            ((115 + 20 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd3_pos hd2_pos _ (by linarith)
    · rw [show (7 + 1 : ZMod 18) = 8 by decide, he7, he8, det2Prod]
      have : -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) *
            -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
          -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) *
            -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
          (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * (39 * p / ((1 + 4 * p) * (11 + 8 * p))) *
            ((88 + 64 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd2_pos hd1_pos _ (by linarith)
    · rw [show (8 + 1 : ZMod 18) = 9 by decide, he8, he9, det2Prod]
      have : -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) * -(1 / (1 + 4 * p)) -
          -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) * -(1 / (1 + 4 * p) * (1 - p)) =
          (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * (1 / (1 + 4 * p)) * ((1 + 4 * p) / 13) := by ring
      rw [this]; exact hmul_pos _ _ hd1_pos hv0_pos _ (by linarith)
    · rw [show (9 + 1 : ZMod 18) = 10 by decide, he9, he10, det2Prod]; nlinarith [sq_pos_of_pos hv0_pos]
    · rw [show (10 + 1 : ZMod 18) = 11 by decide, he10, he11, det2Prod]
      have : 1 / (1 + 4 * p) * (1 - p) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
          -(1 / (1 + 4 * p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
          (1 / (1 + 4 * p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((1 + 4 * p) / 13) := by ring
      rw [this]; exact hmul_pos _ _ hv0_pos hd1_pos _ (by linarith)
    · rw [show (11 + 1 : ZMod 18) = 12 by decide, he11, he12, det2Prod]
      have : 39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p) *
            -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
          -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) *
            (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
          (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * (203 * p / ((11 + 8 * p) * (23 + 4 * p))) *
            ((88 + 64 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd1_pos hd2_pos _ (by linarith)
    · rw [show (12 + 1 : ZMod 18) = 13 by decide, he12, he13, det2Prod]
      have : 203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p) *
            -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
          -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) *
            (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
          (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * (52 / 5 * p / (23 + 4 * p)) *
            ((115 + 20 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd2_pos hd3_pos _ (by linarith)
    · rw [show (13 + 1 : ZMod 18) = 14 by decide, he13, he14, det2Prod]
      have : 52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p) * 0 -
          -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) * (2 * p / 5) =
          (52 / 5 * p / (23 + 4 * p)) * (2 * p / 5) * (5 / 13) := by ring
      rw [this]; exact hmul_pos _ _ hd3_pos (by linarith) _ (by norm_num)
    · rw [show (14 + 1 : ZMod 18) = 15 by decide, he14, he15, det2Prod]
      have : 2 * p / 5 * (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
          0 * (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
          (2 * p / 5) * (52 / 5 * p / (23 + 4 * p)) * (5 / 13) := by ring
      rw [this]; exact hmul_pos _ _ (by linarith) hd3_pos _ (by norm_num)
    · rw [show (15 + 1 : ZMod 18) = 16 by decide, he15, he16, det2Prod]
      have : 52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p) *
            (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
          52 / 5 * p / (23 + 4 * p) * (5 / 13) *
            (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
          (52 / 5 * p / (23 + 4 * p)) * (203 * p / ((11 + 8 * p) * (23 + 4 * p))) *
            ((115 + 20 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd3_pos hd2_pos _ (by linarith)
    · rw [show (16 + 1 : ZMod 18) = 17 by decide, he16, he17, det2Prod]
      have : 203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p) *
            (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
          203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29) *
            (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
          (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * (39 * p / ((1 + 4 * p) * (11 + 8 * p))) *
            ((88 + 64 * p) / 377) := by ring
      rw [this]; exact hmul_pos _ _ hd2_pos hd1_pos _ (by linarith)
    · rw [show (17 + 1 : ZMod 18) = 0 by decide, he17, he0, det2Prod]
      have : 39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p) * (1 / (1 + 4 * p)) -
          39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13) * (1 / (1 + 4 * p) * (1 - p)) =
          (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * (1 / (1 + 4 * p)) * ((1 + 4 * p) / 13) := by ring
      rw [this]; exact hmul_pos _ _ hd1_pos hv0_pos _ (by linarith)

private lemma lin_comb_le_one {a b x X y Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ X) (hy : y ≤ Y) (h : a * X + b * Y ≤ 1) : a * x + b * y ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith

private lemma poly18_contains_cone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (q : ℝ × ℝ) (hq : Real.sqrt (q.1 ^ 2 + (p * q.2) ^ 2) + (1 - p) * |q.2| ≤ 1)
    (j : ZMod 18) :
    det2Prod q (poly18Edge p j) ≤ det2Prod (poly18Vert p j) (poly18Edge p j) := by
  have hD0_pos : (0 : ℝ) < 1 + 4 * p := by linarith
  have hD1_pos : (0 : ℝ) < 11 + 8 * p := by linarith
  have hD2_pos : (0 : ℝ) < 23 + 4 * p := by linarith
  have hv0_pos : (0 : ℝ) < 1 / (1 + 4 * p) := div_pos one_pos hD0_pos
  have hd1_pos : (0 : ℝ) < 39 * p / ((1 + 4 * p) * (11 + 8 * p)) := by positivity
  have hd2_pos : (0 : ℝ) < 203 * p / ((11 + 8 * p) * (23 + 4 * p)) := by positivity
  have hd3_pos : (0 : ℝ) < (52 / 5) * p / (23 + 4 * p) := by positivity
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16, he17⟩ :=
    poly18_edge_forms hp0
  have ht0 : 1 * |q.1| + (1 - p) * |q.2| ≤ 1 := by
    have := tangent_pythag_bound (c := 1) (s := 0) (by norm_num) hq; linarith
  have ht1 : (12 / 13) * |q.1| + (1 - 8 / 13 * p) * |q.2| ≤ 1 := by
    have := tangent_pythag_bound (c := 12 / 13) (s := 5 / 13) (by norm_num) hq; linarith
  have ht2 : (20 / 29) * |q.1| + (1 - 8 / 29 * p) * |q.2| ≤ 1 := by
    have := tangent_pythag_bound (c := 20 / 29) (s := 21 / 29) (by norm_num) hq; linarith
  have ht3 : (5 / 13) * |q.1| + (1 - 1 / 13 * p) * |q.2| ≤ 1 := by
    have := tangent_pythag_bound (c := 5 / 13) (s := 12 / 13) (by norm_num) hq; linarith
  have ht4 : |q.2| ≤ 1 := by
    have := tangent_pythag_bound (c := 0) (s := 1) (by norm_num) hq; linarith
  have hq1_le : q.1 ≤ |q.1| := le_abs_self q.1
  have hq1_neg : -q.1 ≤ |q.1| := neg_le_abs q.1
  have hq2_le : q.2 ≤ |q.2| := le_abs_self q.2
  have hq2_neg : -q.2 ≤ |q.2| := neg_le_abs q.2
  have hb0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hb1 : (0 : ℝ) ≤ 1 - 8 / 13 * p := by linarith
  have hb2 : (0 : ℝ) ≤ 1 - 8 / 29 * p := by linarith
  have hb3 : (0 : ℝ) ≤ 1 - 1 / 13 * p := by linarith
  rcases zmod18_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [he0, det2Prod, det2Prod, poly18Vert_0]; dsimp only
    have h1 : q.1 * (1 / (1 + 4 * p)) - q.2 * (1 / (1 + 4 * p) * (1 - p)) =
        (1 / (1 + 4 * p)) * (1 * q.1 + (1 - p) * (-q.2)) := by ring
    have h2 : (1 : ℝ) * (1 / (1 + 4 * p)) - 0 * (1 / (1 + 4 * p) * (1 - p)) = (1 / (1 + 4 * p)) * 1 := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one zero_le_one hb0 hq1_le hq2_neg ht0) hv0_pos.le
  · rw [he1, det2Prod, det2Prod, poly18Vert_1]; dsimp only
    have h1 : q.1 * (1 / (1 + 4 * p)) - q.2 * -(1 / (1 + 4 * p) * (1 - p)) =
        (1 / (1 + 4 * p)) * (1 * q.1 + (1 - p) * q.2) := by ring
    have h2 : 5 * p / (1 + 4 * p) * (1 / (1 + 4 * p)) -
        1 / (1 + 4 * p) * -(1 / (1 + 4 * p) * (1 - p)) = (1 / (1 + 4 * p)) * 1 := by
      field_simp [hD0_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one zero_le_one hb0 hq1_le hq2_le ht0) hv0_pos.le
  · rw [he2, det2Prod, det2Prod, poly18Vert_2]; dsimp only
    have h1 : q.1 * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        q.2 * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((12 / 13) * q.1 + (1 - 8 / 13 * p) * q.2) := by ring
    have h2 : 16 * p / (11 + 8 * p) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        11 / (11 + 8 * p) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * 1 := by
      field_simp [hD0_pos.ne', hD1_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb1 hq1_le hq2_le ht1) hd1_pos.le
  · rw [he3, det2Prod, det2Prod, poly18Vert_3]; dsimp only
    have h1 : q.1 * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        q.2 * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * ((20 / 29) * q.1 + (1 - 8 / 29 * p) * q.2) := by ring
    have h2 : 15 * p / (23 + 4 * p) * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        23 / (23 + 4 * p) * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * 1 := by
      field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb2 hq1_le hq2_le ht2) hd2_pos.le
  · rw [he4, det2Prod, det2Prod, poly18Vert_4]; dsimp only
    have h1 : q.1 * (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        q.2 * -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * ((5 / 13) * q.1 + (1 - 1 / 13 * p) * q.2) := by ring
    have h2 : p / 5 * (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        1 * -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * 1 := by
      field_simp [hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb3 hq1_le hq2_le ht3) hd3_pos.le
  · rw [he5, det2Prod, det2Prod, poly18Vert_5]; dsimp only
    have := mul_le_mul_of_nonneg_left (hq2_le.trans ht4) (by linarith : (0 : ℝ) ≤ 2 * p / 5); linarith
  · rw [he6, det2Prod, det2Prod, poly18Vert_6]; dsimp only
    have h1 : q.1 * -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        q.2 * -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * ((5 / 13) * (-q.1) + (1 - 1 / 13 * p) * q.2) := by ring
    have h2 : -(15 * p / (23 + 4 * p)) * -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        23 / (23 + 4 * p) * -(52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * 1 := by
      field_simp [hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb3 hq1_neg hq2_le ht3) hd3_pos.le
  · rw [he7, det2Prod, det2Prod, poly18Vert_7]; dsimp only
    have h1 : q.1 * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        q.2 * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * ((20 / 29) * (-q.1) + (1 - 8 / 29 * p) * q.2) := by ring
    have h2 : -(16 * p / (11 + 8 * p)) * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        11 / (11 + 8 * p) * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * 1 := by
      field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb2 hq1_neg hq2_le ht2) hd2_pos.le
  · rw [he8, det2Prod, det2Prod, poly18Vert_8]; dsimp only
    have h1 : q.1 * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        q.2 * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((12 / 13) * (-q.1) + (1 - 8 / 13 * p) * q.2) := by ring
    have h2 : -(5 * p / (1 + 4 * p)) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        1 / (1 + 4 * p) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * 1 := by
      field_simp [hD0_pos.ne', hD1_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb1 hq1_neg hq2_le ht1) hd1_pos.le
  · rw [he9, det2Prod, det2Prod, poly18Vert_9]; dsimp only
    have h1 : q.1 * -(1 / (1 + 4 * p)) - q.2 * -(1 / (1 + 4 * p) * (1 - p)) =
        (1 / (1 + 4 * p)) * (1 * (-q.1) + (1 - p) * q.2) := by ring
    have h2 : (-1 : ℝ) * -(1 / (1 + 4 * p)) - 0 * -(1 / (1 + 4 * p) * (1 - p)) = (1 / (1 + 4 * p)) * 1 := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one zero_le_one hb0 hq1_neg hq2_le ht0) hv0_pos.le
  · rw [he10, det2Prod, det2Prod, poly18Vert_10]; dsimp only
    have h1 : q.1 * -(1 / (1 + 4 * p)) - q.2 * (1 / (1 + 4 * p) * (1 - p)) =
        (1 / (1 + 4 * p)) * (1 * (-q.1) + (1 - p) * (-q.2)) := by ring
    have h2 : -(5 * p / (1 + 4 * p)) * -(1 / (1 + 4 * p)) -
        -(1 / (1 + 4 * p)) * (1 / (1 + 4 * p) * (1 - p)) = (1 / (1 + 4 * p)) * 1 := by
      field_simp [hD0_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one zero_le_one hb0 hq1_neg hq2_neg ht0) hv0_pos.le
  · rw [he11, det2Prod, det2Prod, poly18Vert_11]; dsimp only
    have h1 : q.1 * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        q.2 * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((12 / 13) * (-q.1) + (1 - 8 / 13 * p) * (-q.2)) := by ring
    have h2 : -(16 * p / (11 + 8 * p)) * -(39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        -(11 / (11 + 8 * p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * 1 := by
      field_simp [hD0_pos.ne', hD1_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb1 hq1_neg hq2_neg ht1) hd1_pos.le
  · rw [he12, det2Prod, det2Prod, poly18Vert_12]; dsimp only
    have h1 : q.1 * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        q.2 * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * ((20 / 29) * (-q.1) + (1 - 8 / 29 * p) * (-q.2)) := by ring
    have h2 : -(15 * p / (23 + 4 * p)) * -(203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        -(23 / (23 + 4 * p)) * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * 1 := by
      field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb2 hq1_neg hq2_neg ht2) hd2_pos.le
  · rw [he13, det2Prod, det2Prod, poly18Vert_13]; dsimp only
    have h1 : q.1 * -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        q.2 * (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * ((5 / 13) * (-q.1) + (1 - 1 / 13 * p) * (-q.2)) := by ring
    have h2 : -(p / 5) * -(52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        (-1 : ℝ) * (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * 1 := by
      field_simp [hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb3 hq1_neg hq2_neg ht3) hd3_pos.le
  · rw [he14, det2Prod, det2Prod, poly18Vert_14]; dsimp only
    have := mul_le_mul_of_nonneg_left (hq2_neg.trans ht4) (by linarith : (0 : ℝ) ≤ 2 * p / 5); linarith
  · rw [he15, det2Prod, det2Prod, poly18Vert_15]; dsimp only
    have h1 : q.1 * (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        q.2 * (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * ((5 / 13) * q.1 + (1 - 1 / 13 * p) * (-q.2)) := by ring
    have h2 : 15 * p / (23 + 4 * p) * (52 / 5 * p / (23 + 4 * p) * (5 / 13)) -
        -(23 / (23 + 4 * p)) * (52 / 5 * p / (23 + 4 * p) * (1 - 1 / 13 * p)) =
        (52 / 5 * p / (23 + 4 * p)) * 1 := by
      field_simp [hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb3 hq1_le hq2_neg ht3) hd3_pos.le
  · rw [he16, det2Prod, det2Prod, poly18Vert_16]; dsimp only
    have h1 : q.1 * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        q.2 * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * ((20 / 29) * q.1 + (1 - 8 / 29 * p) * (-q.2)) := by ring
    have h2 : 16 * p / (11 + 8 * p) * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (20 / 29)) -
        -(11 / (11 + 8 * p)) * (203 * p / ((11 + 8 * p) * (23 + 4 * p)) * (1 - 8 / 29 * p)) =
        (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * 1 := by
      field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb2 hq1_le hq2_neg ht2) hd2_pos.le
  · rw [he17, det2Prod, det2Prod, poly18Vert_17]; dsimp only
    have h1 : q.1 * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        q.2 * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * ((12 / 13) * q.1 + (1 - 8 / 13 * p) * (-q.2)) := by ring
    have h2 : 5 * p / (1 + 4 * p) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (12 / 13)) -
        -(1 / (1 + 4 * p)) * (39 * p / ((1 + 4 * p) * (11 + 8 * p)) * (1 - 8 / 13 * p)) =
        (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * 1 := by
      field_simp [hD0_pos.ne', hD1_pos.ne']; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (lin_comb_le_one (by norm_num) hb1 hq1_le hq2_neg ht1) hd1_pos.le

private lemma sum_zmod18 (f : ZMod 18 → ℝ) :
    (∑ j : ZMod 18, f j) =
      (f 0 + f 1 + f 9 + f 10) +
      (f 2 + f 8 + f 11 + f 17) +
      (f 3 + f 7 + f 12 + f 16) +
      (f 4 + f 6 + f 13 + f 15) +
      (f 5 + f 14) := by
  have huniv : (Finset.univ : Finset (ZMod 18)) =
      (Finset.range 18).image (fun k : ℕ => (k : ZMod 18)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  rw [huniv, Finset.sum_image]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  · intro a ha b hb hab
    have ha' : a < 18 := Finset.mem_range.mp ha
    have hb' : b < 18 := Finset.mem_range.mp hb
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h

private lemma poly18_sqrt0_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sqrt (((1 - p) * cA) ^ 2 + ((1 - p) * cL + p * cA) ^ 2) ≤
      Tstar - (8259 / 10000) * p + (22 / 100) * p ^ 2 := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := by linarith
  have hTlo : (16117 : ℝ) / 10000 < Tstar := Tstar_bounds.1
  have hThi : Tstar < (16118 : ℝ) / 10000 := Tstar_bounds.2
  refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
  have hid : (Tstar - (8259 / 10000) * p + (22 / 100) * p ^ 2) ^ 2 -
      ((q * cA) ^ 2 + (q * cL + p * cA) ^ 2) -
      p * ((6969 / 25000000) * q ^ 3 + (31704509 / 100000000) * p * q ^ 2 +
        (2698579 / 10000000) * p ^ 2 * q + (149157 / 100000000) * p ^ 3) =
      (Tstar ^ 2 - (cA ^ 2 + cL ^ 2)) +
      2 * (8259 / 10000) * (16118 / 10000 - Tstar) * p +
      2 * (22 / 100) * (Tstar - 16117 / 10000) * p ^ 2 := by
    dsimp only [q, cA, cL]; ring
  rw [Tstar_sq, sub_self, zero_add] at hid
  have h1 : 0 ≤ 2 * (8259 / 10000) * (16118 / 10000 - Tstar) * p := by nlinarith
  have h2 : 0 ≤ 2 * (22 / 100) * (Tstar - 16117 / 10000) * p ^ 2 := by nlinarith [sq_nonneg p]
  have h3 : 0 ≤ p * ((6969 / 25000000) * q ^ 3 + (31704509 / 100000000) * p * q ^ 2 +
      (2698579 / 10000000) * p ^ 2 * q + (149157 / 100000000) * p ^ 3) := by positivity
  linarith

private lemma poly18_bernstein_ineq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    let H := q * cL + p * cA
    (1 / (1 + 4 * p)) * Real.sqrt ((q * cA) ^ 2 + H ^ 2) +
    (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * Real.sqrt (((1 - 8 / 13 * p) * cA) ^ 2 + ((12 / 13) * H) ^ 2) +
    (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * Real.sqrt (((1 - 8 / 29 * p) * cA) ^ 2 + ((20 / 29) * H) ^ 2) +
    ((52 / 5) * p / (23 + 4 * p)) * Real.sqrt (((1 - 1 / 13 * p) * cA) ^ 2 + ((5 / 13) * H) ^ 2) +
    (p / 5) * cA < Tstar := by
  let q : ℝ := 1 - p
  let H : ℝ := q * cL + p * cA
  have hq0 : 0 < q := by linarith
  have hD0 : (0 : ℝ) < 1 + 4 * p := by linarith
  have hD1 : (0 : ℝ) < 11 + 8 * p := by linarith
  have hD2 : (0 : ℝ) < 23 + 4 * p := by linarith
  have hTlo : (16117 : ℝ) / 10000 < Tstar := Tstar_bounds.1
  have hsr0 := poly18_sqrt0_bound hp0 hp1
  have hsr1 : Real.sqrt (((1 - 8 / 13 * p) * cA) ^ 2 + ((12 / 13) * H) ^ 2) ≤
      q * (3843 / 2500) + p * cA := by
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith [cA_pos], ?_⟩
    have hid : (q * (3843 / 2500) + p * cA) ^ 2 - (((1 - 8 / 13 * p) * cA) ^ 2 + ((12 / 13) * H) ^ 2) =
        (891099 / 4225000000) * q ^ 2 + (13086909 / 84500000) * q * p := by
      dsimp only [H, q, cA, cL]; ring
    have hnn : 0 ≤ (891099 / 4225000000) * q ^ 2 + (13086909 / 84500000) * q * p := by positivity
    linarith
  have hsr2 : Real.sqrt (((1 - 8 / 29 * p) * cA) ^ 2 + ((20 / 29) * H) ^ 2) ≤
      q * (6643 / 5000) + p * cA := by
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith [cA_pos], ?_⟩
    have hid : (q * (6643 / 5000) + p * cA) ^ 2 - (((1 - 8 / 29 * p) * cA) ^ 2 + ((20 / 29) * H) ^ 2) =
        (136373 / 2628125000) * q ^ 2 + (657069 / 210250000) * q * p := by
      dsimp only [H, q, cA, cL]; ring
    have hnn : 0 ≤ (136373 / 2628125000) * q ^ 2 + (657069 / 210250000) * q * p := by positivity
    linarith
  have hsr3 : Real.sqrt (((1 - 1 / 13 * p) * cA) ^ 2 + ((5 / 13) * H) ^ 2) ≤
      q * (5579 / 5000) + p * cA := by
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith [cA_pos], ?_⟩
    have hid : (q * (5579 / 5000) + p * cA) ^ 2 - (((1 - 1 / 13 * p) * cA) ^ 2 + ((5 / 13) * H) ^ 2) =
        (70013 / 528125000) * q ^ 2 + (291651 / 84500000) * q * p := by
      dsimp only [H, q, cA, cL]; ring
    have hnn : 0 ≤ (70013 / 528125000) * q ^ 2 + (291651 / 84500000) * q * p := by positivity
    linarith
  have hm0 := mul_le_mul_of_nonneg_left hsr0 (by positivity : (0 : ℝ) ≤ 1 / (1 + 4 * p))
  have hm1 := mul_le_mul_of_nonneg_left hsr1 (by positivity : (0 : ℝ) ≤ 39 * p / ((1 + 4 * p) * (11 + 8 * p)))
  have hm2 := mul_le_mul_of_nonneg_left hsr2 (by positivity : (0 : ℝ) ≤ 203 * p / ((11 + 8 * p) * (23 + 4 * p)))
  have hm3 := mul_le_mul_of_nonneg_left hsr3 (by positivity : (0 : ℝ) ≤ (52 / 5) * p / (23 + 4 * p))
  have hsub_le :
      (1 / (1 + 4 * p)) * (Tstar - (8259 / 10000) * p + (22 / 100) * p ^ 2) - Tstar ≤
      ((-4 * (16117 / 10000) - 8259 / 10000 + (22 / 100) * p) * p) / (1 + 4 * p) := by
    have hid : (1 / (1 + 4 * p)) * (Tstar - (8259 / 10000) * p + (22 / 100) * p ^ 2) - Tstar -
        ((-4 * (16117 / 10000) - 8259 / 10000 + (22 / 100) * p) * p) / (1 + 4 * p) =
        (-4 * p * (Tstar - 16117 / 10000)) / (1 + 4 * p) := by
      field_simp [hD0.ne']; ring
    have hneg : (-4 * p * (Tstar - 16117 / 10000)) / (1 + 4 * p) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD0.le
    linarith
  have hQ_eq :
      ((-4 * (16117 / 10000) - 8259 / 10000 + (22 / 100) * p) * p) / (1 + 4 * p) +
      (39 * p / ((1 + 4 * p) * (11 + 8 * p))) * (q * (3843 / 2500) + p * cA) +
      (203 * p / ((11 + 8 * p) * (23 + 4 * p))) * (q * (6643 / 5000) + p * cA) +
      ((52 / 5) * p / (23 + 4 * p)) * (q * (5579 / 5000) + p * cA) +
      (p / 5) * cA =
      (p * (-(645919 / 50000) * q ^ 3 - (1286471 / 50000) * p * q ^ 2 -
        (398949 / 10000) * p ^ 2 * q - (311901 / 10000) * p ^ 3)) /
        ((1 + 4 * p) * (11 + 8 * p) * (23 + 4 * p)) := by
    dsimp only [q, cA]
    field_simp [hD0.ne', hD1.ne', hD2.ne']; ring
  have hQ_neg :
      (p * (-(645919 / 50000) * q ^ 3 - (1286471 / 50000) * p * q ^ 2 -
        (398949 / 10000) * p ^ 2 * q - (311901 / 10000) * p ^ 3)) /
        ((1 + 4 * p) * (11 + 8 * p) * (23 + 4 * p)) < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have h1 : 0 < (645919 / 50000) * q ^ 3 := by positivity
    have h2 : 0 < (1286471 / 50000) * p * q ^ 2 := by positivity
    have h3 : 0 < (398949 / 10000) * p ^ 2 * q := by positivity
    have h4 : 0 < (311901 / 10000) * p ^ 3 := by positivity
    nlinarith
  linarith

private lemma poly18_perim_lt_four_Tstar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℝ × ℝ →ₗ[ℝ] Plane2)
    (h1 : ‖L (1, 0)‖ ≤ cA) (h2 : ‖L (0, 1)‖ ≤ (1 - p) * cL + p * cA) :
    (∑ j : ZMod 18, ‖L (poly18Edge p j)‖) < 4 * Tstar := by
  let v1 := L (1, 0)
  let v2 := L (0, 1)
  have hL_app (x y : ℝ) : L (x, y) = x • v1 + y • v2 := by
    have hp : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
  let q : ℝ := 1 - p
  let H : ℝ := q * cL + p * cA
  have hD0_pos : (0 : ℝ) < 1 + 4 * p := by linarith
  have hD1_pos : (0 : ℝ) < 11 + 8 * p := by linarith
  have hD2_pos : (0 : ℝ) < 23 + 4 * p := by linarith
  let v0 : ℝ := 1 / (1 + 4 * p)
  let d1 : ℝ := 39 * p / ((1 + 4 * p) * (11 + 8 * p))
  let d2 : ℝ := 203 * p / ((11 + 8 * p) * (23 + 4 * p))
  let d3 : ℝ := (52 / 5) * p / (23 + 4 * p)
  have hv0_pos : 0 < v0 := div_pos one_pos hD0_pos
  have hd1_pos : 0 < d1 := div_pos (by linarith) (mul_pos hD0_pos hD1_pos)
  have hd2_pos : 0 < d2 := div_pos (by linarith) (mul_pos hD1_pos hD2_pos)
  have hd3_pos : 0 < d3 := div_pos (by linarith) hD2_pos
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16, he17⟩ :=
    poly18_edge_forms hp0
  have hquad_bound (s β c : ℝ) (hs : 0 < s) (hβ : 0 ≤ β) (hc : 0 ≤ c) :
      ‖L (-(s * β), s * c)‖ + ‖L (-(s * β), -(s * c))‖ +
      ‖L (s * β, -(s * c))‖ + ‖L (s * β, s * c)‖ ≤
      4 * s * Real.sqrt ((β * cA) ^ 2 + (c * H) ^ 2) := by
    let U : Plane2 := β • v1
    let V : Plane2 := c • v2
    have eA : L (-(s * β), s * c) = s • (-(U - V)) := by
      rw [hL_app]; dsimp [U, V]; rw [smul_neg, smul_sub, smul_smul, smul_smul, neg_smul]; abel
    have eB : L (-(s * β), -(s * c)) = s • (-(U + V)) := by
      rw [hL_app]; dsimp [U, V]; rw [smul_neg, smul_add, smul_smul, smul_smul, neg_smul, neg_smul]; abel
    have eC : L (s * β, -(s * c)) = s • (U - V) := by
      rw [hL_app]; dsimp [U, V]; rw [smul_sub, smul_smul, smul_smul, neg_smul]; abel
    have eD : L (s * β, s * c) = s • (U + V) := by
      rw [hL_app]; dsimp [U, V]; rw [smul_add, smul_smul, smul_smul]
    rw [eA, eB, eC, eD, norm_smul, norm_smul, norm_smul, norm_smul, norm_neg, norm_neg,
      Real.norm_eq_abs, abs_of_pos hs]
    have hcs := norm_sum_add_norm_sub_le U V
    have hU : ‖U‖ ≤ β * cA := by
      dsimp [U]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left h1 hβ
    have hV : ‖V‖ ≤ c * H := by
      dsimp [V]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left h2 hc
    have hsr : Real.sqrt (‖U‖ ^ 2 + ‖V‖ ^ 2) ≤ Real.sqrt ((β * cA) ^ 2 + (c * H) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hU2 : ‖U‖ ^ 2 ≤ (β * cA) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
      have hV2 : ‖V‖ ^ 2 ≤ (c * H) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
      linarith
    nlinarith
  have hg0 : ‖L (poly18Edge p 0)‖ + ‖L (poly18Edge p 1)‖ + ‖L (poly18Edge p 9)‖ + ‖L (poly18Edge p 10)‖ ≤
      4 * v0 * Real.sqrt ((q * cA) ^ 2 + H ^ 2) := by
    have h := hquad_bound v0 q 1 hv0_pos (by dsimp [q]; linarith) zero_le_one
    rw [one_mul, mul_one] at h
    rw [he0, he1, he9, he10]
    dsimp only [v0, q] at h ⊢; linarith
  have hg1 : ‖L (poly18Edge p 2)‖ + ‖L (poly18Edge p 8)‖ + ‖L (poly18Edge p 11)‖ + ‖L (poly18Edge p 17)‖ ≤
      4 * d1 * Real.sqrt (((1 - 8 / 13 * p) * cA) ^ 2 + ((12 / 13) * H) ^ 2) := by
    rw [he2, he8, he11, he17]
    exact hquad_bound d1 (1 - 8 / 13 * p) (12 / 13) hd1_pos (by linarith) (by norm_num)
  have hg2 : ‖L (poly18Edge p 3)‖ + ‖L (poly18Edge p 7)‖ + ‖L (poly18Edge p 12)‖ + ‖L (poly18Edge p 16)‖ ≤
      4 * d2 * Real.sqrt (((1 - 8 / 29 * p) * cA) ^ 2 + ((20 / 29) * H) ^ 2) := by
    rw [he3, he7, he12, he16]
    exact hquad_bound d2 (1 - 8 / 29 * p) (20 / 29) hd2_pos (by linarith) (by norm_num)
  have hg3 : ‖L (poly18Edge p 4)‖ + ‖L (poly18Edge p 6)‖ + ‖L (poly18Edge p 13)‖ + ‖L (poly18Edge p 15)‖ ≤
      4 * d3 * Real.sqrt (((1 - 1 / 13 * p) * cA) ^ 2 + ((5 / 13) * H) ^ 2) := by
    rw [he4, he6, he13, he15]
    exact hquad_bound d3 (1 - 1 / 13 * p) (5 / 13) hd3_pos (by linarith) (by norm_num)
  have hg4 : ‖L (poly18Edge p 5)‖ + ‖L (poly18Edge p 14)‖ ≤ 4 * (p / 5) * cA := by
    rw [he5, he14, hL_app, hL_app, zero_smul, add_zero, add_zero,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by linarith : 0 < 2 * p / 5)]
    nlinarith
  have hbern := poly18_bernstein_ineq hp0 hp1
  rw [sum_zmod18]
  dsimp only [v0, d1, d2, d3, q, H] at hg0 hg1 hg2 hg3 hg4 hbern
  linarith

private lemma coneLinEquiv_eY_norm_le {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    {c s σ m₀ m₁ r : ℝ} (hc : 0 < c) (hs : 0 < s) (hσ : |σ| = 1)
    (hr : 0 < r) (hr_sq : r ^ 2 = m₀ ^ 2 + m₁ ^ 2) :
    ‖coneLinEquiv θ hsin (mk3 (c * m₀ / r) (c * m₁ / r) (-(σ * s)))‖ ≤ c * cA + s * cL := by
  let w1 : Space := mk3 (cA * (m₀ / r)) (m₁ / r) 0
  let w2 : Space := mk3 0 (cL * Real.cos θ) (-(cL * Real.sin θ))
  have hsplit : coneLinEquiv θ hsin (mk3 (c * m₀ / r) (c * m₁ / r) (-(σ * s))) =
      c • w1 + (-(σ * s)) • w2 := by
    ext i; fin_cases i <;> (simp [coneLinEquiv, w1, w2, mk3]; ring)
  have hw1 : ‖w1‖ ≤ cA := by
    have hsq : ‖w1‖ ^ 2 ≤ cA ^ 2 := by
      rw [norm_sq_space]; simp only [w1, mk3_apply_0, mk3_apply_1, mk3_apply_2,
        zero_pow two_ne_zero, add_zero]
      have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
      have hcalc : (cA * (m₀ / r)) ^ 2 + (m₁ / r) ^ 2 = (cA ^ 2 * m₀ ^ 2 + m₁ ^ 2) / r ^ 2 := by ring
      rw [hcalc, div_le_iff₀ (sq_pos_of_pos hr), hr_sq]
      nlinarith [sq_nonneg m₁]
    nlinarith [norm_nonneg w1, cA_pos]
  have hw2 : ‖w2‖ = cL := by
    have hsq : ‖w2‖ ^ 2 = cL ^ 2 := by
      rw [norm_sq_space]; simp only [w2, mk3_apply_0, mk3_apply_1, mk3_apply_2,
        zero_pow two_ne_zero, zero_add]
      have htrig := Real.sin_sq_add_cos_sq θ
      linear_combination cL ^ 2 * htrig
    nlinarith [norm_nonneg w2, cL_pos]
  calc ‖coneLinEquiv θ hsin (mk3 (c * m₀ / r) (c * m₁ / r) (-(σ * s)))‖
      = ‖c • w1 + (-(σ * s)) • w2‖ := by rw [hsplit]
    _ ≤ ‖c • w1‖ + ‖(-(σ * s)) • w2‖ := norm_add_le _ _
    _ = c * ‖w1‖ + s * ‖w2‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
          abs_neg, abs_mul, hσ, one_mul, abs_of_pos hs]
    _ ≤ c * cA + s * cL := by rw [hw2]; nlinarith

private lemma cone_perim_cpos {θ : ℝ} (hsin_pos : 0 < Real.sin θ)
    {H : Plane} {n : Space} {d : ℝ} (hn : ‖n‖ = 1)
    (hH_eq : (H.val : Set Space) = {x | inner ℝ n x = d})
    (hxy : (n 0) ^ 2 + (n 1) ^ 2 ≠ 0)
    (hm2_ne : Real.cos θ * n 1 - Real.sin θ * n 2 ≠ 0) :
    sectionPerimeter (coneK θ hsin_pos.ne') H < ENNReal.ofReal (4 * Tstar) := by
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let T := coneLinEquiv θ hsin_ne
  let K := coneK θ hsin_ne
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have := norm_sq_space n; rw [hn, one_pow] at this; exact this.symm
  let ρ := Real.sqrt ((n 0) ^ 2 + (n 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_ne
  let m₀ : ℝ := cA * n 0
  let m₁ : ℝ := n 1
  let m₂ : ℝ := cL * (Real.cos θ * n 1 - Real.sin θ * n 2)
  have hm2_nz : m₂ ≠ 0 := mul_ne_zero cL_pos.ne' hm2_ne
  let r := Real.sqrt (m₀ ^ 2 + m₁ ^ 2)
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    have hcA2 : 1 ≤ cA ^ 2 := by nlinarith [cA_gt_one]
    have h1 : m₀ ^ 2 + m₁ ^ 2 = cA ^ 2 * (n 0) ^ 2 + (n 1) ^ 2 := by dsimp [m₀, m₁]; ring
    nlinarith [sq_nonneg (n 0), sq_pos_of_pos hρ_pos, hρ_sq]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = m₀ ^ 2 + m₁ ^ 2 := Real.sq_sqrt (by positivity)
  let M := Real.sqrt (r ^ 2 + m₂ ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg m₂])
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hM_sq : M ^ 2 = r ^ 2 + m₂ ^ 2 := Real.sq_sqrt (by positivity)
  let σ : ℝ := if 0 ≤ m₂ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_m2 : σ * m₂ = |m₂| := by
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let c : ℝ := |m₂| / M
  let s : ℝ := r / M
  have hc_pos : 0 < c := div_pos (abs_pos.mpr hm2_nz) hM_pos
  have hs_pos : 0 < s := div_pos hr_pos hM_pos
  have hcs_pos : 0 < c + s := add_pos hc_pos hs_pos
  let p : ℝ := c / (c + s)
  have hp0 : 0 < p := div_pos hc_pos hcs_pos
  have hp1 : p < 1 := (div_lt_one hcs_pos).mpr (by linarith)
  have h1mp : 1 - p = s / (c + s) := by dsimp [p]; field_simp [hcs_pos.ne']; ring
  let u₁ : Space := mk3 (-n 1 / ρ) (n 0 / ρ) 0
  let u₂ : Space := mk3 (n 2 * n 0 / ρ) (n 2 * n 1 / ρ) (-ρ)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_mk3]
    have h1 : (-n 1 / ρ) ^ 2 + (n 0 / ρ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, zero_pow two_ne_zero, add_zero, ← add_div, add_comm,
        ← hρ_sq, div_self hρ2_ne]
    rw [h1, Real.sqrt_one]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_mk3]
    have h1 : (n 2 * n 0 / ρ) ^ 2 + (n 2 * n 1 / ρ) ^ 2 + (-ρ) ^ 2 = 1 := by
      have hnum : (n 2 * n 0) ^ 2 + (n 2 * n 1) ^ 2 = (n 2) ^ 2 * ρ ^ 2 := by rw [hρ_sq]; ring
      rw [div_pow, div_pow, ← add_div, hnum, mul_div_cancel_right₀ _ hρ2_ne, neg_sq]
      linarith [hρ_sq, hn_sq]
    rw [h1, Real.sqrt_one]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    rw [inner_space]; simp only [u₁, u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn1 : inner ℝ n u₁ = 0 := by
    rw [inner_space]; simp only [u₁, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    field_simp [hρ_ne]; ring
  have hn2 : inner ℝ n u₂ = 0 := by
    rw [inner_space]; simp only [u₂, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have : n 0 * (n 2 * n 0 / ρ) + n 1 * (n 2 * n 1 / ρ) + n 2 * -ρ =
        n 2 * (((n 0) ^ 2 + (n 1) ^ 2) - ρ ^ 2) / ρ := by field_simp [hρ_ne]; ring
    rw [this, ← hρ_sq, sub_self, mul_zero, zero_div]
  let eX : Space := mk3 (-m₁ / r) (m₀ / r) 0
  let eY : Space := mk3 (c * m₀ / r) (c * m₁ / r) (-(σ * s))
  let eM : Space := mk3 (s * m₀ / r) (s * m₁ / r) (σ * c)
  let u₀ : Space := (d / M) • eM
  let p₀ : Space := T u₀
  have hinner_T (u : Space) : inner ℝ n (T u) = m₀ * u 0 + m₁ * u 1 + m₂ * u 2 := by
    rw [inner_space]
    change n 0 * (cA * u 0) + n 1 * (u 1 + cL * Real.cos θ * u 2) +
      n 2 * (-(cL * Real.sin θ) * u 2) = m₀ * u 0 + m₁ * u 1 + m₂ * u 2
    dsimp [m₀, m₁, m₂]; ring
  have hm_eX : m₀ * eX 0 + m₁ * eX 1 + m₂ * eX 2 = 0 := by
    simp only [eX, mk3_apply_0, mk3_apply_1, mk3_apply_2]; field_simp [hr_ne]; ring
  have hm_eY : m₀ * eY 0 + m₁ * eY 1 + m₂ * eY 2 = 0 := by
    simp only [eY, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : m₀ * (c * m₀ / r) + m₁ * (c * m₁ / r) = c * (m₀ ^ 2 + m₁ ^ 2) / r := by ring
    rw [h1, ← hr_sq, show c * r ^ 2 / r = c * r by field_simp [hr_ne]]
    dsimp [c, s]
    have h2 : m₂ * -(σ * (r / M)) = -((σ * m₂) * r / M) := by ring
    rw [h2, hσ_m2]; ring
  have hm_eM : m₀ * eM 0 + m₁ * eM 1 + m₂ * eM 2 = M := by
    simp only [eM, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : m₀ * (s * m₀ / r) + m₁ * (s * m₁ / r) = s * (m₀ ^ 2 + m₁ ^ 2) / r := by ring
    rw [h1, ← hr_sq, show s * r ^ 2 / r = s * r by field_simp [hr_ne]]
    dsimp [c, s]
    have h2 : m₂ * (σ * (|m₂| / M)) = (σ * m₂) * |m₂| / M := by ring
    rw [h2, hσ_m2, ← sq, sq_abs]
    have h3 : r / M * r + m₂ ^ 2 / M = (r ^ 2 + m₂ ^ 2) / M := by ring
    rw [h3, ← hM_sq]; field_simp [hM_ne]
  have hp₀ : inner ℝ n p₀ = d := by
    rw [hinner_T]
    change m₀ * ((d / M) * eM 0) + m₁ * ((d / M) * eM 1) + m₂ * ((d / M) * eM 2) = d
    calc _ = (d / M) * (m₀ * eM 0 + m₁ * eM 1 + m₂ * eM 2) := by ring
      _ = (d / M) * M := by rw [hm_eM]
      _ = d := div_mul_cancel₀ d hM_ne
  let φH := planeIso p₀ u₁ u₂ hu₁ hu₂ h12
  have hφH_range : Set.range φH = (H.val : Set Space) := by
    rw [hH_eq]; exact range_planeIso hn hp₀ hu₁ hu₂ h12 hn1 hn2
  refine sectionPerimeter_lt_of_bounds φH hφH_range (cone_ediam_lt hsin_ne H) fun hspan => ?_
  let A : Set Plane2 := φH ⁻¹' K
  have hA_comp : IsCompact A :=
    φH.isometry.isClosedEmbedding.isCompact_preimage (coneK_compact θ hsin_ne)
  have hA_conv : Convex ℝ A := (coneK_convex θ hsin_ne).affine_preimage φH.toAffineMap
  have hA_int : (interior A).Nonempty :=
    preimage_planeIso_interior_of_span_top (coneK_convex θ hsin_ne) φH hspan
  let vX : Space := T eX
  let vY : Space := T eY
  have hn_vX : inner ℝ n vX = 0 := by rw [hinner_T]; exact hm_eX
  have hn_vY : inner ℝ n vY = 0 := by rw [hinner_T]; exact hm_eY
  let a₁₁ : ℝ := inner ℝ u₁ vX
  let a₁₂ : ℝ := inner ℝ u₁ vY
  let a₂₂ : ℝ := inner ℝ u₂ vY
  have ha₁₁_eq : a₁₁ = cA * ρ / r := by
    dsimp [a₁₁, vX, T, coneLinEquiv, eX, u₁]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]; dsimp [m₀, m₁]
    have h1 : -n 1 / ρ * (cA * (-n 1 / r)) + n 0 / ρ * (cA * n 0 / r + cL * Real.cos θ * 0) +
        0 * (-(cL * Real.sin θ) * 0) = cA * ((n 0) ^ 2 + (n 1) ^ 2) / (ρ * r) := by ring
    rw [h1, ← hρ_sq]; field_simp [hρ_ne, hr_ne]
  have ha₂₁_eq : inner ℝ u₂ vX = 0 := by
    dsimp [vX, T, coneLinEquiv, eX, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]; dsimp [m₀, m₁]; ring
  have ha₂₂_eq : a₂₂ = -(σ * (cL * r * Real.sin θ / (M * ρ))) := by
    dsimp [a₂₂, vY, T, coneLinEquiv, eY, u₂]
    rw [inner_space]; simp only [mk3_apply_0, mk3_apply_1, mk3_apply_2]
    have h1 : n 2 * n 0 / ρ * (cA * (c * m₀ / r)) +
        n 2 * n 1 / ρ * (c * m₁ / r + cL * Real.cos θ * -(σ * s)) +
        -ρ * (-(cL * Real.sin θ) * -(σ * s)) =
        n 2 * c * ((cA * n 0) * m₀ + n 1 * m₁) / (ρ * r) -
        σ * s * cL * (n 2 * n 1 * Real.cos θ + ρ ^ 2 * Real.sin θ) / ρ := by
      field_simp [hρ_ne, hr_ne]; ring
    rw [h1]
    have h2 : (cA * n 0) * m₀ + n 1 * m₁ = r ^ 2 := by rw [hr_sq]; dsimp [m₀, m₁]; ring
    rw [h2]
    have hc_eq : c = σ * m₂ / M := by dsimp [c]; rw [← hσ_m2]
    rw [hc_eq]; dsimp [s, m₂]
    have h3 : n 2 * (σ * (cL * (Real.cos θ * n 1 - Real.sin θ * n 2)) / M) * r ^ 2 / (ρ * r) -
        σ * (r / M) * cL * (n 2 * n 1 * Real.cos θ + ρ ^ 2 * Real.sin θ) / ρ =
        -(σ * cL * r * Real.sin θ * ((n 2) ^ 2 + ρ ^ 2)) / (M * ρ) := by
      field_simp [hM_ne, hρ_ne, hr_ne]; ring
    rw [h3, show (n 2) ^ 2 + ρ ^ 2 = 1 by linarith [hρ_sq, hn_sq]]; ring
  have ha₁₁_ne : a₁₁ ≠ 0 := by rw [ha₁₁_eq]; exact (div_pos (mul_pos cA_pos hρ_pos) hr_pos).ne'
  have ha₂₂_ne : a₂₂ ≠ 0 := by
    rw [ha₂₂_eq]
    have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ_sq; norm_num at hσ_sq
    have hpos : 0 < cL * r * Real.sin θ / (M * ρ) :=
      div_pos (mul_pos (mul_pos cL_pos hr_pos) hsin_pos) (mul_pos hM_pos hρ_pos)
    exact neg_ne_zero.mpr (mul_ne_zero hσ_ne hpos.ne')
  let b₁₂ : ℝ := a₁₂ / (c + s)
  let b₂₂ : ℝ := a₂₂ / (c + s)
  have hb₂₂_ne : b₂₂ ≠ 0 := div_ne_zero ha₂₂_ne hcs_pos.ne'
  let L : ℝ × ℝ →ₗ[ℝ] Plane2 := {
    toFun := fun q => mk2 (a₁₁ * q.1 + b₁₂ * q.2) (b₂₂ * q.2)
    map_add' := fun q₁ q₂ => by ext i; fin_cases i <;> (simp [mk2]; ring)
    map_smul' := fun t q => by ext i; fin_cases i <;> (simp [mk2]; ring)
  }
  have hL_det : det2 (L (1, 0)) (L (0, 1)) ≠ 0 := by
    rw [det2]; simp [L, mk2]; exact ⟨ha₁₁_ne, hb₂₂_ne⟩
  have hmap_u (X Y : ℝ) : T (u₀ + X • eX + Y • eY) = φH (L (X, (c + s) * Y)) := by
    have hvX_dec : vX = a₁₁ • u₁ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vX
      rw [ha₂₁_eq, hn_vX, zero_smul, zero_smul, add_zero, add_zero] at hdec; exact hdec
    have hvY_dec : vY = a₁₂ • u₁ + a₂₂ • u₂ := by
      have hdec := orthonormal_decomp3 hu₁ hu₂ hn h12 (by rw [real_inner_comm]; exact hn1)
        (by rw [real_inner_comm]; exact hn2) vY
      rw [hn_vY, zero_smul, add_zero] at hdec; exact hdec
    have hlin : T (u₀ + X • eX + Y • eY) = p₀ + X • vX + Y • vY := by
      calc T (u₀ + X • eX + Y • eY)
          = T (u₀ + X • eX) + T (Y • eY) := map_add T _ _
        _ = (T u₀ + T (X • eX)) + T (Y • eY) := by rw [map_add]
        _ = p₀ + X • vX + Y • vY := by rw [map_smul T X eX, map_smul T Y eY]
    have hb1 : b₁₂ * ((c + s) * Y) = a₁₂ * Y := by dsimp [b₁₂]; field_simp [hcs_pos.ne']
    have hb2 : b₂₂ * ((c + s) * Y) = a₂₂ * Y := by dsimp [b₂₂]; field_simp [hcs_pos.ne']
    change T (u₀ + X • eX + Y • eY) = p₀ + (a₁₁ * X + b₁₂ * ((c + s) * Y)) • u₁ + (b₂₂ * ((c + s) * Y)) • u₂
    rw [hlin, hvX_dec, hvY_dec, hb1, hb2, smul_add, smul_smul, smul_smul, smul_smul, add_smul,
      show a₁₁ * X = X * a₁₁ by ring, show a₁₂ * Y = Y * a₁₂ by ring,
      show a₂₂ * Y = Y * a₂₂ by ring]
    abel
  obtain ⟨hw_symm, hwe_ne, hwe_ccw⟩ := poly18_symm_ne_ccw hp0 hp1
  have hA_in : ∀ x ∈ A, ∀ y ∈ A, ∃ q : ℝ × ℝ, L q = (1 / 2 : ℝ) • (x - y) ∧
      ∀ j : ZMod 18,
        det2Prod q (poly18Edge p j) ≤ det2Prod (poly18Vert p j) (poly18Edge p j) := by
    intro x hx y hy
    let v1 : ℝ := x 1 / b₂₂
    let u1 : ℝ := (x 0 - b₁₂ * v1) / a₁₁
    let v2 : ℝ := y 1 / b₂₂
    let u2 : ℝ := (y 0 - b₁₂ * v2) / a₁₁
    have hL1 : L (u1, v1) = x := by
      ext i; fin_cases i
      · change a₁₁ * u1 + b₁₂ * v1 = x 0; dsimp [u1]; rw [mul_div_cancel₀ _ ha₁₁_ne]; ring
      · change b₂₂ * v1 = x 1; dsimp [v1]; exact mul_div_cancel₀ _ hb₂₂_ne
    have hL2 : L (u2, v2) = y := by
      ext i; fin_cases i
      · change a₁₁ * u2 + b₁₂ * v2 = y 0; dsimp [u2]; rw [mul_div_cancel₀ _ ha₁₁_ne]; ring
      · change b₂₂ * v2 = y 1; dsimp [v2]; exact mul_div_cancel₀ _ hb₂₂_ne
    let Y1 : ℝ := v1 / (c + s)
    let Y2 : ℝ := v2 / (c + s)
    have hu1_mem : u₀ + u1 • eX + Y1 • eY ∈ stdCone := by
      rcases hx with ⟨u, hu, hu_eq⟩
      have hEq : T (u₀ + u1 • eX + Y1 • eY) = T u := by
        rw [hmap_u, show (c + s) * Y1 = v1 by dsimp [Y1]; exact mul_div_cancel₀ _ hcs_pos.ne', hL1, hu_eq]
      rwa [T.injective hEq]
    have hu2_mem : u₀ + u2 • eX + Y2 • eY ∈ stdCone := by
      rcases hy with ⟨u, hu, hu_eq⟩
      have hEq : T (u₀ + u2 • eX + Y2 • eY) = T u := by
        rw [hmap_u, show (c + s) * Y2 = v2 by dsimp [Y2]; exact mul_div_cancel₀ _ hcs_pos.ne', hL2, hu_eq]
      rwa [T.injective hEq]
    have hneg2_mem : -(u₀ + u2 • eX + Y2 • eY) ∈ stdCone := by
      change Real.sqrt ((-(u₀ + u2 • eX + Y2 • eY) 0) ^ 2 + (-(u₀ + u2 • eX + Y2 • eY) 1) ^ 2) +
        |-(u₀ + u2 • eX + Y2 • eY) 2| ≤ 1
      rw [neg_sq, neg_sq, abs_neg]; exact hu2_mem
    have hmid := stdCone_convex hu1_mem hneg2_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    let u : ℝ := (u1 - u2) / 2
    let v : ℝ := (v1 - v2) / 2
    let Y : ℝ := v / (c + s)
    have hmid_eq : (1 / 2 : ℝ) • (u₀ + u1 • eX + Y1 • eY) +
        (1 / 2 : ℝ) • -(u₀ + u2 • eX + Y2 • eY) = u • eX + Y • eY := by
      ext i; fin_cases i <;>
        simp only [u, Y, v, Y1, Y2, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
    rw [hmid_eq] at hmid
    have huv_cone : Real.sqrt (u ^ 2 + (p * v) ^ 2) + (1 - p) * |v| ≤ 1 := by
      change Real.sqrt ((u * (-m₁ / r) + Y * (c * m₀ / r)) ^ 2 +
        (u * (m₀ / r) + Y * (c * m₁ / r)) ^ 2) + |u * 0 + Y * (-(σ * s))| ≤ 1 at hmid
      have hsq : (u * (-m₁ / r) + Y * (c * m₀ / r)) ^ 2 + (u * (m₀ / r) + Y * (c * m₁ / r)) ^ 2 =
          u ^ 2 + (p * v) ^ 2 := by
        have hY : c * Y = p * v := by dsimp [p, Y]; ring
        have hcalc : (u * (-m₁ / r) + Y * (c * m₀ / r)) ^ 2 + (u * (m₀ / r) + Y * (c * m₁ / r)) ^ 2 =
            ((m₀ ^ 2 + m₁ ^ 2) / r ^ 2) * (u ^ 2 + (c * Y) ^ 2) := by ring
        rw [hcalc, ← hr_sq, div_self (pow_ne_zero 2 hr_ne), one_mul, hY]
      have habs : |u * 0 + Y * -(σ * s)| = (1 - p) * |v| := by
        rw [mul_zero, zero_add, h1mp]
        have : Y * -(σ * s) = (-σ) * (s / (c + s) * v) := by dsimp [Y]; ring
        rw [this, abs_mul, abs_neg, hσ_abs, one_mul, abs_mul, abs_of_pos (div_pos hs_pos hcs_pos)]
      rwa [hsq, habs] at hmid
    refine ⟨(u, v), ?_, poly18_contains_cone hp0 hp1 (u, v) huv_cone⟩
    have hsub_q : (u, v) = (1 / 2 : ℝ) • ((u1, v1) - (u2, v2)) := by
      ext <;> simp [u, v] <;> ring
    rw [hsub_q, map_smul, map_sub, hL1, hL2]
  have hnorm1_le : ‖L (1, 0)‖ ≤ cA := by
    have h1 : ‖L (1, 0)‖ = |a₁₁| := by
      rw [show L (1, 0) = mk2 a₁₁ 0 by ext i; fin_cases i <;> simp [L, mk2],
        norm_mk2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [h1, ha₁₁_eq, abs_of_pos (div_pos (mul_pos cA_pos hρ_pos) hr_pos)]
    exact cA_sq_ratio_le (n 0) (n 1) hxy
  have hnorm2_le : ‖L (0, 1)‖ ≤ (1 - p) * cL + p * cA := by
    have hφ_norm : ‖φH (L (0, 1)) - φH 0‖ = ‖L (0, 1)‖ := by
      have := φH.isometry.dist_eq (L (0, 1)) 0
      simpa [dist_eq_norm] using this
    have hdiff : φH (L (0, 1)) - φH 0 = (1 / (c + s)) • vY := by
      have h0 : φH 0 = p₀ := by change p₀ + (0 : ℝ) • u₁ + (0 : ℝ) • u₂ = p₀; simp
      have h1 := hmap_u 0 (1 / (c + s))
      rw [zero_smul, add_zero, mul_one_div_cancel hcs_pos.ne', map_add] at h1
      rw [← h1, h0, map_smul T (1 / (c + s)) eY]
      change p₀ + (1 / (c + s)) • vY - p₀ = (1 / (c + s)) • vY
      abel
    rw [← hφ_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hcs_pos),
      one_div_mul_eq_div, h1mp]
    have hvY_le : ‖vY‖ ≤ c * cA + s * cL :=
      coneLinEquiv_eY_norm_le hsin_ne hc_pos hs_pos hσ_abs hr_pos hr_sq
    have heq : (c * cA + s * cL) / (c + s) = (s / (c + s)) * cL + p * cA := by
      dsimp [p]; field_simp [hcs_pos.ne']; ring
    rw [← heq]
    exact div_le_div_of_nonneg_right hvY_le hcs_pos.le
  have hpoly := hausdorff1_frontier_le_linear_poly (k := 9) (by norm_num) L hL_det
    (poly18Vert p) hw_symm hwe_ne
    (fun j => by simpa only [poly18Edge, add_sub_cancel_right] using hwe_ccw j)
    hA_comp hA_conv hA_int hA_in
  have hlt := poly18_perim_lt_four_Tstar hp0 hp1 L hnorm1_le hnorm2_le
  exact lt_of_le_of_lt hpoly ((ENNReal.ofReal_lt_ofReal_iff (by linarith [Tstar_pos])).mpr hlt)

private lemma cone_unique_perimeter {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    UniqueMax (sectionPerimeter (coneK θ (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'))
      (planeQ θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  rw [UniqueMax]
  intro H hHQ
  rw [sectionPerimeter_cone_Q hsin_pos.ne']
  obtain ⟨n, d, hn, hH_eq⟩ := exists_unit_normal H
  by_cases hxy : (n 0) ^ 2 + (n 1) ^ 2 = 0
  · exact cone_perim_horiz hsin_pos hn hH_eq hxy
  · by_cases hm2 : Real.cos θ * n 1 - Real.sin θ * n 2 = 0
    · by_cases hn0 : n 0 = 0
      · exact cone_perim_parallel_Q hsin_pos hn hH_eq hHQ hn0 hm2
      · exact cone_perim_c0 hsin_pos hn hH_eq hxy hm2 hn0
    · exact cone_perim_cpos hsin_pos hn hH_eq hxy hm2

private lemma cone_case_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    ∃ (K : Set Space) (P Q : Plane), IsCompact K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ UniqueMax (sectionArea K) P ∧
      UniqueMax (sectionPerimeter K) Q ∧ AtAngle P Q θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  refine ⟨coneK θ hsin_pos.ne', planeZ0, planeQ θ,
    coneK_compact θ hsin_pos.ne', coneK_convex θ hsin_pos.ne',
    coneK_interior_nonempty θ hsin_pos.ne',
    cone_unique_area hθ0 hθpi,
    cone_unique_perimeter hθ0 hθpi,
    cone_atAngle ⟨hθ0.le, hθpi⟩⟩

end OMA_mo_511000

theorem OMA.solution : type_of% @OMA.S_mo_511000.main := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · exact OMA_mo_511000.oblate_case_zero
  · exact OMA_mo_511000.cone_case_pos hpos hθ.2
