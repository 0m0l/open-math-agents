import OMAReductions.R_mo_421333_R1

-- Step mo-421333.R1.H1: hypothesis H1 of reduction mo-421333.R1
-- Credit: @zlutao663939-hub

namespace OMA.Proof_mo_421333_R1_H1

open OMA.S_mo_421333 Set MeasureTheory Filter
open scoped ENNReal Topology Pointwise

noncomputable section

/-! 平面二维行列式、内积、旋转等距与基本几何引理 -/

private def det2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private def dot2 (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private lemma det2_self (u : Plane) : det2 u u = 0 := by
  simp [det2]; ring

private lemma det2_antisymm (u v : Plane) : det2 u v = -det2 v u := by
  simp [det2]; ring

private lemma det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

private lemma det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]; ring

private lemma det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

private lemma det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]; ring

private lemma det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

private lemma det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

private lemma det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  simp [det2]; ring

private lemma det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp [det2]; ring

private lemma zsmul_plane (m : ℤ) (v : Plane) : m • v = (m : ℝ) • v :=
  (Int.cast_smul_eq_zsmul ℝ m v).symm

private lemma dot2_self_pos {u : Plane} (hu : u ≠ 0) : 0 < dot2 u u := by
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · dsimp [dot2]; nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
  · dsimp [dot2]; nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]

private lemma plane_ext_of_det2 {u v x : Plane} (huv : det2 u v ≠ 0) :
    x = ((det2 x v) / det2 u v) • u + ((det2 u x) / det2 u v) • v := by
  have hne : u 0 * v 1 - u 1 * v 0 ≠ 0 := huv
  ext i
  fin_cases i
  · change x 0 = (((det2 x v) / det2 u v) • u + ((det2 u x) / det2 u v) • v) 0
    apply mul_right_cancel₀ hne
    have h0 : (((det2 x v) / det2 u v) • u + ((det2 u x) / det2 u v) • v) 0 *
        (u 0 * v 1 - u 1 * v 0) = x 0 * (u 0 * v 1 - u 1 * v 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm _ (u 0), div_mul_cancel₀ _ hne,
        mul_right_comm _ (v 0), div_mul_cancel₀ _ hne]
      ring
    exact h0.symm
  · change x 1 = (((det2 x v) / det2 u v) • u + ((det2 u x) / det2 u v) • v) 1
    apply mul_right_cancel₀ hne
    have h1 : (((det2 x v) / det2 u v) • u + ((det2 u x) / det2 u v) • v) 1 *
        (u 0 * v 1 - u 1 * v 0) = x 1 * (u 0 * v 1 - u 1 * v 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm _ (u 1), div_mul_cancel₀ _ hne,
        mul_right_comm _ (v 1), div_mul_cancel₀ _ hne]
      ring
    exact h1.symm

/-! 平面逆时针旋转线性映射与等距同构 -/

private def rotFun (θ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

private lemma rotFun_apply_0 (θ : ℝ) (x : Plane) :
    rotFun θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl

private lemma rotFun_apply_1 (θ : ℝ) (x : Plane) :
    rotFun θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

private lemma rotFun_add (θ : ℝ) (x y : Plane) : rotFun θ (x + y) = rotFun θ x + rotFun θ y := by
  ext i
  fin_cases i <;> simp [rotFun_apply_0, rotFun_apply_1] <;> ring

private lemma rotFun_sub (θ : ℝ) (x y : Plane) : rotFun θ (x - y) = rotFun θ x - rotFun θ y := by
  ext i
  fin_cases i <;> simp [rotFun_apply_0, rotFun_apply_1] <;> ring

private lemma rotFun_smul (θ c : ℝ) (x : Plane) : rotFun θ (c • x) = c • rotFun θ x := by
  ext i
  fin_cases i <;> simp [rotFun_apply_0, rotFun_apply_1] <;> ring

private lemma rotFun_neg (θ : ℝ) (x : Plane) : rotFun θ (-x) = -rotFun θ x := by
  ext i
  fin_cases i <;> simp [rotFun_apply_0, rotFun_apply_1] <;> ring

private lemma rotFun_zero (x : Plane) : rotFun 0 x = x := by
  ext i
  fin_cases i <;> simp [rotFun_apply_0, rotFun_apply_1]

private lemma rotFun_comp_neg (θ : ℝ) (x : Plane) : rotFun (-θ) (rotFun θ x) = x := by
  ext i
  fin_cases i
  · change rotFun (-θ) (rotFun θ x) 0 = x 0
    have h1 : rotFun (-θ) (rotFun θ x) 0 = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 0 := by
      simp only [rotFun_apply_0, rotFun_apply_1, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, Real.sin_sq_add_cos_sq, one_mul]
  · change rotFun (-θ) (rotFun θ x) 1 = x 1
    have h1 : rotFun (-θ) (rotFun θ x) 1 = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 1 := by
      simp only [rotFun_apply_0, rotFun_apply_1, Real.cos_neg, Real.sin_neg]; ring
    rw [h1, Real.sin_sq_add_cos_sq, one_mul]

private lemma rotFun_dist (θ : ℝ) (x y : Plane) : dist (rotFun θ x) (rotFun θ y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, rotFun_apply_0, rotFun_apply_1]
  have hsc := Real.sin_sq_add_cos_sq θ
  have h1 :
      (Real.cos θ * x 0 - Real.sin θ * x 1 - (Real.cos θ * y 0 - Real.sin θ * y 1)) ^ 2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1 - (Real.sin θ * y 0 + Real.cos θ * y 1)) ^ 2 =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
  rw [h1, hsc, one_mul]

private def negRotIso (θ : ℝ) (d : Plane) : Plane ≃ᵢ Plane where
  toFun := fun x => d - rotFun θ x
  invFun := fun y => rotFun (-θ) (d - y)
  left_inv := fun x => by simp [rotFun_comp_neg]
  right_inv := fun y => by
    dsimp only
    have h : rotFun θ (rotFun (-θ) (d - y)) = d - y := by
      simpa using rotFun_comp_neg (-θ) (d - y)
    rw [h]; abel
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_sub_left, rotFun_dist]

@[simp] private lemma negRotIso_apply (θ : ℝ) (d x : Plane) :
    negRotIso θ d x = d - rotFun θ x := rfl

private lemma det2_rot_left (θ : ℝ) (u v : Plane) :
    det2 (rotFun θ u) v = det2 u v * Real.cos θ - dot2 u v * Real.sin θ := by
  simp only [det2, dot2, rotFun_apply_0, rotFun_apply_1]; ring

private lemma det2_rot_right (θ : ℝ) (u v : Plane) :
    det2 u (rotFun θ v) = det2 u v * Real.cos θ + dot2 u v * Real.sin θ := by
  simp only [det2, dot2, rotFun_apply_0, rotFun_apply_1]; ring

private lemma det2_rot_both (θ : ℝ) (u v : Plane) :
    det2 (rotFun θ u) (rotFun θ v) = det2 u v := by
  have h1 : det2 (rotFun θ u) (rotFun θ v) = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * det2 u v := by
    simp only [det2, rotFun_apply_0, rotFun_apply_1]; ring
  rw [h1, Real.sin_sq_add_cos_sq, one_mul]

/-! 线性映射到 Plane 与体积计算（利用 EuclideanSpace 与 Fin 2 → ℝ 的保测等价） -/

private def pairToPlane (u v : Plane) : (Fin 2 → ℝ) →ₗ[ℝ] Plane where
  toFun := fun p => p 0 • u + p 1 • v
  map_add' := fun p q => by simp [add_smul]; abel
  map_smul' := fun c p => by simp [smul_add, mul_smul]

private def pairMatrix (u v : Plane) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp (pairToPlane u v)

private lemma pairMatrix_det (u v : Plane) : (pairMatrix u v).det = det2 u v := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
  rw [Matrix.det_fin_two]
  simp [pairMatrix, pairToPlane, det2, Pi.basisFun_apply]; ring

private lemma volume_image_pairToPlane (u v : Plane) (S : Set (Fin 2 → ℝ)) :
    volume ((pairToPlane u v) '' S) = ENNReal.ofReal |det2 u v| * volume S := by
  have hpre : (pairToPlane u v) '' S =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' ((pairMatrix u v) '' S) := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨p, hp, ?_⟩
      exact WithLp.ofLp_injective 2 hx
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding,
    Measure.addHaar_image_linearMap, pairMatrix_det]

/-! 标准单位单纯形 Δ 体积为 1/2，标准半开正方形体积为 1 -/

private def stdSimplex : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

private def stdBox : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)

private def stdSquare : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)

private lemma volume_stdBox : volume stdBox = 1 := by
  simp [stdBox, Real.volume_pi_Ico]

private lemma volume_stdSquare : volume stdSquare = 1 := by
  rw [stdSquare, show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma volume_stdSimplex : volume stdSimplex = 1 / 2 := by
  let S2 : Set (Fin 2 → ℝ) := {p | p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ 1 ≤ p 0 + p 1}
  let diag : Set (Fin 2 → ℝ) := {p | p 0 + p 1 = 1}
  have hunion : stdSimplex ∪ S2 = stdSquare := by
    ext p
    simp only [mem_union, stdSimplex, S2, stdSquare, Set.mem_pi, mem_univ, mem_Icc, true_implies,
      mem_setOf_eq, Fin.forall_fin_two]
    constructor
    · rintro (⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩) <;> constructor <;> constructor <;> linarith
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      by_cases hs : p 0 + p 1 ≤ 1
      · exact Or.inl ⟨h0a, h1a, hs⟩
      · exact Or.inr ⟨h0b, h1b, le_of_not_ge hs⟩
  have hinter : stdSimplex ∩ S2 ⊆ diag := by
    intro p ⟨h1, h2⟩
    dsimp [stdSimplex, S2, diag] at *
    linarith
  have hdiag_zero : volume diag = 0 := by
    let v0 : Fin 2 → ℝ := ![1, 0]
    let sub : Submodule ℝ (Fin 2 → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))
    have hsub_ne : sub ≠ ⊤ := by
      intro htop
      have hmem : v0 ∈ sub := htop ▸ Submodule.mem_top
      have : (1 : ℝ) + 0 = 0 := by simpa [sub, v0] using hmem
      norm_num at this
    have hdiag_eq : diag = v0 +ᵥ (sub : Set (Fin 2 → ℝ)) := by
      ext p
      simp only [diag, mem_setOf_eq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe, sub,
        LinearMap.mem_ker, LinearMap.add_apply, LinearMap.proj_apply]
      constructor
      · intro hp
        refine ⟨p - v0, ?_, by abel⟩
        simp [v0]; linarith
      · rintro ⟨x, hx, rfl⟩
        simp [v0]; linarith
    rw [hdiag_eq, measure_vadd]
    exact Measure.addHaar_submodule volume sub hsub_ne
  have hmeas1 : MeasurableSet stdSimplex := by
    have h1 : MeasurableSet {p : Fin 2 → ℝ | 0 ≤ p 0} :=
      measurableSet_le measurable_const (measurable_pi_apply 0)
    have h2 : MeasurableSet {p : Fin 2 → ℝ | 0 ≤ p 1} :=
      measurableSet_le measurable_const (measurable_pi_apply 1)
    have h3 : MeasurableSet {p : Fin 2 → ℝ | p 0 + p 1 ≤ 1} :=
      measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
    exact h1.inter (h2.inter h3)
  have hmeas2 : MeasurableSet S2 := by
    have h1 : MeasurableSet {p : Fin 2 → ℝ | p 0 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have h2 : MeasurableSet {p : Fin 2 → ℝ | p 1 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 1) measurable_const
    have h3 : MeasurableSet {p : Fin 2 → ℝ | 1 ≤ p 0 + p 1} :=
      measurableSet_le measurable_const ((measurable_pi_apply 0).add (measurable_pi_apply 1))
    exact h1.inter (h2.inter h3)
  have hvol_eq : volume S2 = volume stdSimplex := by
    let c : Fin 2 → ℝ := ![1, 1]
    have hS2 : S2 = c +ᵥ (-stdSimplex) := by
      ext p
      simp only [S2, stdSimplex, mem_setOf_eq, Set.mem_vadd_set, Set.mem_neg, vadd_eq_add]
      constructor
      · intro ⟨h0, h1, hs⟩
        refine ⟨p - c, ?_, by abel⟩
        simp only [Pi.neg_apply, Pi.sub_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨q, ⟨h0, h1, hs⟩, rfl⟩
        simp only [Pi.neg_apply] at h0 h1 hs
        simp only [Pi.add_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        exact ⟨by linarith, by linarith, by linarith⟩
    rw [hS2, measure_vadd, Measure.measure_neg]
  have hadd := measure_union_add_inter (μ := volume) stdSimplex hmeas2
  have hiz : volume (stdSimplex ∩ S2) = 0 := measure_mono_null hinter hdiag_zero
  rw [hunion, volume_stdSquare, hvol_eq, hiz, add_zero] at hadd
  have h2 : (2 : ℝ≥0∞) * volume stdSimplex = 1 := by
    rw [two_mul]; exact hadd.symm
  have hne2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    volume stdSimplex = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * volume stdSimplex) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne2 htop2, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by simp [div_eq_mul_inv]

/-! 三角形凸包与标准单纯形的等价刻画 -/

private lemma convexHull_three_eq_image (a b c : Plane) :
    convexHull ℝ (range ![a, b, c]) =
      (fun y => y + a) '' ((pairToPlane (b - a) (c - a)) '' stdSimplex) := by
  ext x
  rw [convexHull_range_eq_exists_affineCombination]
  simp only [mem_image, stdSimplex, mem_setOf_eq, pairToPlane, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨s, w, hw, hsum, rfl⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s _ _ hsum a]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, vadd_eq_add, sub_self, smul_zero]
    let w1 : ℝ := if (1 : Fin 3) ∈ s then w 1 else 0
    let w2 : ℝ := if (2 : Fin 3) ∈ s then w 2 else 0
    have hw0_nonneg : 0 ≤ (if (0 : Fin 3) ∈ s then w 0 else 0) := by
      split_ifs with h <;> [exact hw 0 h; exact le_rfl]
    have hw1_nonneg : 0 ≤ w1 := by dsimp [w1]; split_ifs with h <;> [exact hw 1 h; exact le_rfl]
    have hw2_nonneg : 0 ≤ w2 := by dsimp [w2]; split_ifs with h <;> [exact hw 2 h; exact le_rfl]
    have hsum_all : (if (0 : Fin 3) ∈ s then w 0 else 0) + w1 + w2 = 1 := by
      have hfilt : ∑ i : Fin 3, (if i ∈ s then w i else 0) = ∑ i ∈ s, w i := by
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      rw [Fin.sum_univ_three] at hfilt
      dsimp [w1, w2]; linarith [hfilt, hsum]
    have hvec : (∑ i ∈ s, w i • (![a, b, c] i - a)) = w1 • (b - a) + w2 • (c - a) := by
      have : ∑ i ∈ s, w i • (![a, b, c] i - a) =
          ∑ i : Fin 3, (if i ∈ s then w i • (![a, b, c] i - a) else 0) := by
        rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter]
      rw [this, Fin.sum_univ_three]
      simp [w1, w2, sub_self]
    refine ⟨w1 • (b - a) + w2 • (c - a), ⟨![w1, w2], ⟨hw1_nonneg, hw2_nonneg, by simp; linarith⟩, by simp⟩, ?_⟩
    rw [hvec]
  · rintro ⟨_, ⟨p, ⟨h0, h1, hs⟩, rfl⟩, rfl⟩
    refine ⟨Finset.univ, ![1 - p 0 - p 1, p 0, p 1], ?_, ?_, ?_⟩
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one Finset.univ _ _
        (by simp [Fin.sum_univ_three]; ring) a]
      simp [Fin.sum_univ_three, Finset.weightedVSubOfPoint_apply, vsub_eq_sub, vadd_eq_add]

private lemma volume_convexHull_three (a b c : Plane) :
    volume (convexHull ℝ (range ![a, b, c])) = ENNReal.ofReal |det2 (b - a) (c - a)| * (1 / 2) := by
  rw [convexHull_three_eq_image]
  have htrans : volume ((fun y => y + a) '' ((pairToPlane (b - a) (c - a)) '' stdSimplex)) =
      volume ((pairToPlane (b - a) (c - a)) '' stdSimplex) := by
    simp_rw [add_comm _ a]
    exact measure_vadd volume a _
  rw [htrans, volume_image_pairToPlane, volume_stdSimplex]

private lemma range_fin3 (v : Fin 3 → Plane) : range v = {v 0, v 1, v 2} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma det2_eq_two_of_unit_area {T : Set Plane} (hT : IsUnitAreaTriangle T) :
    ∃ a b c : Plane, T = convexHull ℝ (range ![a, b, c]) ∧ det2 (b - a) (c - a) = 2 := by
  obtain ⟨⟨v, hv⟩, hvol⟩ := hT
  have hrange : range v = range ![v 0, v 1, v 2] := by
    rw [range_fin3, range_fin3]; rfl
  rw [hrange] at hv
  have hv2 := volume_convexHull_three (v 0) (v 1) (v 2)
  rw [← hv, hvol] at hv2
  have habs : |det2 (v 1 - v 0) (v 2 - v 0)| = 2 := by
    have hmul : ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| = 2 := by
      have h1 : (2 : ℝ≥0∞) * (ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| * (1 / 2)) = 2 * 1 :=
        congrArg (2 * ·) hv2.symm
      have h2 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      calc
        ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)|
            = ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| * 1 := (mul_one _).symm
        _ = ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| * (2 * (1 / 2)) := by rw [h2]
        _ = 2 * (ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| * (1 / 2)) := by ring
        _ = 2 * 1 := h1
        _ = 2 := mul_one 2
    have hmul' : ENNReal.ofReal |det2 (v 1 - v 0) (v 2 - v 0)| = ENNReal.ofReal 2 :=
      hmul.trans (by norm_num)
    exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by norm_num)).mp hmul'
  rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
  · exact ⟨v 0, v 1, v 2, hv, hpos⟩
  · refine ⟨v 0, v 2, v 1, ?_, ?_⟩
    · rw [hv, range_fin3, range_fin3]; congr 1; ext x; simp; tauto
    · rw [det2_antisymm, hneg]; ring

/-! 三角形的内外判定与闭包内部引理 -/

private lemma mem_tri_iff_det2 {a b c x : Plane} (hd : det2 (b - a) (c - a) = 2) :
    x ∈ convexHull ℝ (range ![a, b, c]) ↔
      det2 (x - a) (b - a) ≤ 0 ∧ det2 (x - b) (c - b) ≤ 0 ∧ det2 (x - c) (a - c) ≤ 0 := by
  rw [convexHull_three_eq_image]
  have hne : det2 (b - a) (c - a) ≠ 0 := by linarith
  have hsum : ∀ y : Plane,
      det2 (y - a) (b - a) + det2 (y - b) (c - b) + det2 (y - c) (a - c) = -2 := by
    intro y
    have h1 : det2 (y - a) (b - a) + det2 (y - b) (c - b) + det2 (y - c) (a - c) =
        -det2 (b - a) (c - a) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [h1, hd]
  have hcoord : ∀ y : Plane,
      y = a + (-det2 (y - c) (a - c) / 2) • (b - a) + (-det2 (y - a) (b - a) / 2) • (c - a) := by
    intro y
    have h := plane_ext_of_det2 (u := b - a) (v := c - a) (x := y - a) hne
    have h1 : det2 (y - a) (c - a) = -det2 (y - c) (a - c) := by
      simp only [det2, PiLp.sub_apply]; ring
    have h2 : det2 (b - a) (y - a) = -det2 (y - a) (b - a) := by
      rw [det2_antisymm]
    rw [hd, h1, h2] at h
    calc
      y = (y - a) + a := by abel
      _ = (-det2 (y - c) (a - c) / 2) • (b - a) + (-det2 (y - a) (b - a) / 2) • (c - a) + a := by
        nth_rw 1 [h]
      _ = a + (-det2 (y - c) (a - c) / 2) • (b - a) + (-det2 (y - a) (b - a) / 2) • (c - a) := by
        abel
  constructor
  · rintro ⟨_, ⟨p, ⟨h0, h1, hs⟩, rfl⟩, rfl⟩
    dsimp [pairToPlane]
    have e1 : det2 (p 0 • (b - a) + p 1 • (c - a) + a - a) (b - a) = -2 * p 1 := by
      have hid : det2 (p 0 • (b - a) + p 1 • (c - a) + a - a) (b - a) = -p 1 * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid, hd]; ring
    have e2 : det2 (p 0 • (b - a) + p 1 • (c - a) + a - b) (c - b) = -2 * (1 - p 0 - p 1) := by
      have hid : det2 (p 0 • (b - a) + p 1 • (c - a) + a - b) (c - b) =
          -(1 - p 0 - p 1) * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid, hd]; ring
    have e3 : det2 (p 0 • (b - a) + p 1 • (c - a) + a - c) (a - c) = -2 * p 0 := by
      have hid : det2 (p 0 • (b - a) + p 1 • (c - a) + a - c) (a - c) = -p 0 * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid, hd]; ring
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hs := hsum x
    let p : Fin 2 → ℝ := ![-det2 (x - c) (a - c) / 2, -det2 (x - a) (b - a) / 2]
    refine ⟨pairToPlane (b - a) (c - a) p, ⟨p, ?_, rfl⟩, ?_⟩
    · refine ⟨by dsimp [p]; linarith, by dsimp [p]; linarith, by dsimp [p]; linarith⟩
    · dsimp [pairToPlane, p]
      calc
        (-det2 (x - c) (a - c) / 2) • (b - a) + (-det2 (x - a) (b - a) / 2) • (c - a) + a
            = a + (-det2 (x - c) (a - c) / 2) • (b - a) + (-det2 (x - a) (b - a) / 2) • (c - a) := by abel
        _ = x := (hcoord x).symm

private lemma mem_interior_tri_of_lt {a b c x : Plane} (hd : det2 (b - a) (c - a) = 2)
    (h1 : det2 (x - a) (b - a) < 0)
    (h2 : det2 (x - b) (c - b) < 0)
    (h3 : det2 (x - c) (a - c) < 0) :
    x ∈ interior (convexHull ℝ (range ![a, b, c])) := by
  let U : Set Plane :=
    {y | det2 (y - a) (b - a) < 0} ∩ {y | det2 (y - b) (c - b) < 0} ∩ {y | det2 (y - c) (a - c) < 0}
  have hcont : ∀ p v : Plane, Continuous (fun y : Plane => det2 (y - p) v) := fun p v => by
    unfold det2
    have c0 : Continuous (fun y : Plane => (y - p) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have c1 : Continuous (fun y : Plane => (y - p) 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact (c0.mul continuous_const).sub (c1.mul continuous_const)
  have hopen : IsOpen U :=
    ((isOpen_lt (hcont a (b - a)) continuous_const).inter
      (isOpen_lt (hcont b (c - b)) continuous_const)).inter
      (isOpen_lt (hcont c (a - c)) continuous_const)
  have hsub : U ⊆ convexHull ℝ (range ![a, b, c]) := by
    intro y ⟨⟨hy1, hy2⟩, hy3⟩
    exact (mem_tri_iff_det2 hd).mpr ⟨le_of_lt hy1, le_of_lt hy2, le_of_lt hy3⟩
  exact mem_interior.mpr ⟨U, hsub, hopen, ⟨⟨h1, h2⟩, h3⟩⟩

private lemma vertex_mem_closure_interior_tri {a b c : Plane} (hd : det2 (b - a) (c - a) = 2) :
    a ∈ closure (interior (convexHull ℝ (range ![a, b, c]))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let g : Plane := (1 / 3 : ℝ) • (b - a) + (1 / 3 : ℝ) • (c - a)
  let t : ℝ := min (1 / 2) (ε / (2 * (‖g‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let y : Plane := a + t • g
  refine ⟨y, ?_, ?_⟩
  · apply mem_interior_tri_of_lt hd
    · have : det2 (y - a) (b - a) = -(2 / 3) * t := by
        have hid : det2 (y - a) (b - a) = -(t / 3) * det2 (b - a) (c - a) := by
          dsimp [y, g]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hid, hd]; ring
      linarith
    · have : det2 (y - b) (c - b) = -2 + (4 / 3) * t := by
        have hid : det2 (y - b) (c - b) = (-1 + (2 / 3) * t) * det2 (b - a) (c - a) := by
          dsimp [y, g]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hid, hd]; ring
      linarith
    · have : det2 (y - c) (a - c) = -(2 / 3) * t := by
        have hid : det2 (y - c) (a - c) = -(t / 3) * det2 (b - a) (c - a) := by
          dsimp [y, g]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hid, hd]; ring
      linarith
  · rw [dist_eq_norm]
    have hya : a - y = -(t • g) := by dsimp [y]; abel
    rw [hya, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have htg : t ≤ ε / (2 * (‖g‖ + 1)) := min_le_right _ _
    have hpos : 0 < ‖g‖ + 1 := by positivity
    have h1 : t * (‖g‖ + 1) ≤ ε / 2 := by
      calc
        t * (‖g‖ + 1) ≤ (ε / (2 * (‖g‖ + 1))) * (‖g‖ + 1) :=
          mul_le_mul_of_nonneg_right htg hpos.le
        _ = ε / 2 := by field_simp [hpos.ne']
    nlinarith [norm_nonneg g]

/-! 三角形上任意线性泛函的极值在顶点处取得 -/

private lemma tri_linear_le_of_vertices {a b c x : Plane} (hd : det2 (b - a) (c - a) = 2)
    (hx : x ∈ convexHull ℝ (range ![a, b, c]))
    (v : Plane) (p : Plane) (M : ℝ)
    (ha : det2 (a - p) v ≤ M) (hb : det2 (b - p) v ≤ M) (hc : det2 (c - p) v ≤ M) :
    det2 (x - p) v ≤ M := by
  rw [convexHull_three_eq_image] at hx
  rcases hx with ⟨_, ⟨q, ⟨hq0, hq1, hqs⟩, rfl⟩, rfl⟩
  dsimp [pairToPlane]
  have heq : q 0 • (b - a) + q 1 • (c - a) + a - p =
      (1 - q 0 - q 1) • (a - p) + q 0 • (b - p) + q 1 • (c - p) := by
    rw [sub_smul, sub_smul, one_smul]; simp only [smul_sub]; abel
  rw [heq, det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left]
  nlinarith

private lemma tri_linear_ge_of_vertices {a b c x : Plane} (hd : det2 (b - a) (c - a) = 2)
    (hx : x ∈ convexHull ℝ (range ![a, b, c]))
    (v : Plane) (p : Plane) (M : ℝ)
    (ha : M ≤ det2 (a - p) v) (hb : M ≤ det2 (b - p) v) (hc : M ≤ det2 (c - p) v) :
    M ≤ det2 (x - p) v := by
  have h := tri_linear_le_of_vertices hd hx (-v) p (-M)
    (by rw [det2_neg_right]; linarith) (by rw [det2_neg_right]; linarith)
    (by rw [det2_neg_right]; linarith)
  rw [det2_neg_right] at h
  linarith

private lemma tri_vertex_unique_of_lt {a b c x : Plane} (hd : det2 (b - a) (c - a) = 2)
    (hx : x ∈ convexHull ℝ (range ![a, b, c]))
    (v : Plane) (p : Plane)
    (ha : det2 (a - p) v = 0) (hb : 0 < det2 (b - p) v) (hc : 0 < det2 (c - p) v)
    (h0 : det2 (x - p) v ≤ 0) : x = a := by
  rw [convexHull_three_eq_image] at hx
  rcases hx with ⟨_, ⟨q, ⟨hq0, hq1, hqs⟩, rfl⟩, rfl⟩
  dsimp [pairToPlane] at *
  have heq : q 0 • (b - a) + q 1 • (c - a) + a - p =
      (1 - q 0 - q 1) • (a - p) + q 0 • (b - p) + q 1 • (c - p) := by
    rw [sub_smul, sub_smul, one_smul]; simp only [smul_sub]; abel
  rw [heq, det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left, ha] at h0
  have hq0_zero : q 0 = 0 := by nlinarith
  have hq1_zero : q 1 = 0 := by nlinarith
  simp [hq0_zero, hq1_zero]

/-! 格与基本区域的离散性、有界性与覆盖性 -/

private def lattice (w1 w2 : Plane) : AddSubgroup Plane :=
  AddSubgroup.closure ({w1, w2} : Set Plane)

private lemma mem_lattice_iff (w1 w2 u : Plane) :
    u ∈ lattice w1 w2 ↔ ∃ m n : ℤ, u = m • w1 + n • w2 := by
  let S : AddSubgroup Plane :=
    { carrier := {u | ∃ m n : ℤ, u = m • w1 + n • w2}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m1, n1, rfl⟩ ⟨m2, n2, rfl⟩
        exact ⟨m1 + m2, n1 + n2, by simp [add_zsmul]; abel⟩
      neg_mem' := by
        rintro _ ⟨m, n, rfl⟩
        exact ⟨-m, -n, by simp [neg_zsmul]; abel⟩ }
  have hEq : lattice w1 w2 = S := by
    apply le_antisymm
    · rw [lattice, AddSubgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rintro _ ⟨m, n, rfl⟩
      exact (lattice w1 w2).add_mem
        ((lattice w1 w2).zsmul_mem (AddSubgroup.subset_closure (by simp)) m)
        ((lattice w1 w2).zsmul_mem (AddSubgroup.subset_closure (by simp)) n)
  rw [hEq]
  rfl

private lemma det2_le_norm_mul (u v : Plane) : |det2 u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have hu1 : |u 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc
    |det2 u v| = |u 0 * v 1 - u 1 * v 0| := rfl
    _ ≤ |u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
    _ = |u 0| * |v 1| + |u 1| * |v 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
      gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma lattice_finite_ball {w1 w2 : Plane} (hd : det2 w1 w2 ≠ 0) (r : ℝ) :
    {u : Plane | u ∈ lattice w1 w2 ∧ ‖u‖ ≤ r}.Finite := by
  let M : ℤ := ⌈2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2|⌉ + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  refine (box.finite_toSet.image (fun p : ℤ × ℤ => p.1 • w1 + p.2 • w2)).subset ?_
  rintro u ⟨huL, hur⟩
  rw [mem_lattice_iff] at huL
  obtain ⟨m, n, rfl⟩ := huL
  have hdp : 0 < |det2 w1 w2| := abs_pos.mpr hd
  have hm_det : |(m : ℝ)| * |det2 w1 w2| ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ := by
    have h1 : det2 (m • w1 + n • w2) w2 = (m : ℝ) * det2 w1 w2 := by
      rw [det2_add_left, zsmul_plane, zsmul_plane, det2_smul_left,
        det2_smul_left, det2_self]; ring
    rw [← abs_mul, ← h1]
    calc
      |det2 (m • w1 + n • w2) w2| ≤ 2 * ‖m • w1 + n • w2‖ * ‖w2‖ := det2_le_norm_mul _ _
      _ ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ := by
        have hnr : ‖m • w1 + n • w2‖ ≤ max r 0 := hur.trans (le_max_left _ _)
        have hnm : ‖w2‖ ≤ max ‖w1‖ ‖w2‖ := le_max_right _ _
        have h0 : 0 ≤ 2 * max r 0 := by positivity
        nlinarith [norm_nonneg (m • w1 + n • w2), norm_nonneg w2]
  have hn_det : |(n : ℝ)| * |det2 w1 w2| ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ := by
    have h1 : det2 w1 (m • w1 + n • w2) = (n : ℝ) * det2 w1 w2 := by
      rw [det2_add_right, zsmul_plane, zsmul_plane, det2_smul_right,
        det2_smul_right, det2_self]; ring
    rw [← abs_mul, ← h1]
    calc
      |det2 w1 (m • w1 + n • w2)| ≤ 2 * ‖w1‖ * ‖m • w1 + n • w2‖ := det2_le_norm_mul _ _
      _ ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ := by
        have hnr : ‖m • w1 + n • w2‖ ≤ max r 0 := hur.trans (le_max_left _ _)
        have hnm : ‖w1‖ ≤ max ‖w1‖ ‖w2‖ := le_max_left _ _
        nlinarith [norm_nonneg (m • w1 + n • w2), norm_nonneg w1]
  have hm_le : (|m| : ℝ) ≤ (M : ℝ) := by
    have hdiv : |(m : ℝ)| ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2| :=
      (le_div_iff₀ hdp).mpr hm_det
    have hceil : 2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2| ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Int.le_ceil (2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2|)]
    simpa [Int.cast_abs] using hdiv.trans hceil
  have hn_le : (|n| : ℝ) ≤ (M : ℝ) := by
    have hdiv : |(n : ℝ)| ≤ 2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2| :=
      (le_div_iff₀ hdp).mpr hn_det
    have hceil : 2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2| ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Int.le_ceil (2 * max r 0 * max ‖w1‖ ‖w2‖ / |det2 w1 w2|)]
    simpa [Int.cast_abs] using hdiv.trans hceil
  have hmZ : -M ≤ m ∧ m ≤ M := abs_le.mp (by exact_mod_cast hm_le)
  have hnZ : -M ≤ n ∧ n ≤ M := abs_le.mp (by exact_mod_cast hn_le)
  exact ⟨(m, n), by simp [box, hmZ, hnZ], rfl⟩

private lemma fundCell_bounded (w1 w2 : Plane) :
    Bornology.IsBounded ((pairToPlane w1 w2) '' stdBox) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖w1‖ + ‖w2‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simp only [stdBox, Set.mem_pi, mem_univ, mem_Ico, true_implies, Fin.forall_fin_two] at hp
  simp only [Metric.mem_closedBall, dist_zero_right, pairToPlane, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    ‖p 0 • w1 + p 1 • w2‖ ≤ ‖p 0 • w1‖ + ‖p 1 • w2‖ := norm_add_le _ _
    _ = |p 0| * ‖w1‖ + |p 1| * ‖w2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖w1‖ + 1 * ‖w2‖ := by
      rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1]
      gcongr
      · exact hp.1.2.le
      · exact hp.2.2.le
    _ = ‖w1‖ + ‖w2‖ := by ring

private lemma fundCell_covers {w1 w2 : Plane} (hd : det2 w1 w2 ≠ 0) (x : Plane) :
    ∃ u ∈ lattice w1 w2, x ∈ (fun y => y + u) '' ((pairToPlane w1 w2) '' stdBox) := by
  let α : ℝ := det2 x w2 / det2 w1 w2
  let β : ℝ := det2 w1 x / det2 w1 w2
  let m : ℤ := ⌊α⌋
  let n : ℤ := ⌊β⌋
  refine ⟨m • w1 + n • w2, (mem_lattice_iff w1 w2 _).mpr ⟨m, n, rfl⟩, ?_⟩
  let p : Fin 2 → ℝ := ![α - (m : ℝ), β - (n : ℝ)]
  refine ⟨pairToPlane w1 w2 p, ⟨p, ?_, rfl⟩, ?_⟩
  · simp only [stdBox, Set.mem_pi, mem_univ, mem_Ico, true_implies, Fin.forall_fin_two, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact ⟨⟨sub_nonneg.mpr (Int.floor_le α), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)⟩,
      ⟨sub_nonneg.mpr (Int.floor_le β), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one β)⟩⟩
  · dsimp [pairToPlane, p]
    rw [zsmul_plane, zsmul_plane, sub_smul, sub_smul]
    have hx := plane_ext_of_det2 hd (x := x)
    calc
      α • w1 - (m : ℝ) • w1 + (β • w2 - (n : ℝ) • w2) + ((m : ℝ) • w1 + (n : ℝ) • w2)
          = α • w1 + β • w2 := by abel
      _ = x := hx.symm

/-! 主定理：按旋转角 θ > 0 与平移量 s = θ^2 显式构造刚性高密度格装填 -/

private lemma exists_small_theta {P : ℝ → Prop}
    (hP : ∀ᶠ θ in 𝓝[>] (0 : ℝ), P θ) : ∃ θ : ℝ, 0 < θ ∧ P θ := by
  have hpos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (0 : ℝ) < θ := self_mem_nhdsWithin
  exact (hpos.and hP).exists

private lemma eventually_pos_of_cont {f : ℝ → ℝ} (hc : Continuous f) (h0 : 0 < f 0) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < f θ :=
  nhdsWithin_le_nhds ((hc.continuousAt.eventually (Ioi_mem_nhds h0)))

private lemma eventually_lt_of_cont {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (h0 : f 0 < c) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), f θ < c :=
  nhdsWithin_le_nhds ((hc.continuousAt.eventually (Iio_mem_nhds h0)))

private lemma eventually_sq_lt_mul_sin {C : ℝ} (hC : 0 < C) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ^ 2 < C * Real.sin θ := by
  have hlim : Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at hd
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ _
      simp [slope_def_field, Real.sin_zero]
    have h2 : Tendsto (fun θ : ℝ => (Real.sin θ / θ)⁻¹) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
      simpa using h1.inv₀ one_ne_zero
    have h3 : Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[≠] 0) (𝓝 1) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ _
      simp [inv_div]
    exact h3.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have hprod : Tendsto (fun θ : ℝ => θ * (θ / Real.sin θ)) (𝓝[>] 0) (𝓝 (0 * 1)) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  rw [zero_mul] at hprod
  have hlt : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ * (θ / Real.sin θ) < C := hprod.eventually (Iio_mem_nhds hC)
  have hsin : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.sin θ := by
    have hpi : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < Real.pi :=
      eventually_lt_of_cont continuous_id Real.pi_pos
    filter_upwards [self_mem_nhdsWithin, hpi] with θ h0 hltp
    exact Real.sin_pos_of_pos_of_lt_pi h0 hltp
  filter_upwards [hlt, hsin] with θ h1 h2
  have h3 : θ ^ 2 / Real.sin θ < C := by
    simpa [pow_two, mul_div_assoc] using h1
  exact (div_lt_iff₀ h2).mp h3

private lemma int_max_ge_two (m n : ℤ)
    (hmn : m ≠ 0 ∨ n ≠ 0)
    (h1 : ¬((m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0)))
    (h2 : ¬((m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1)))
    (h3 : ¬((m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1))) :
    (2 ≤ |m| ∧ |m| + |n| ≤ 2 * |m|) ∨
    (2 ≤ |m - n| ∧ |m| + |n| ≤ 2 * |m - n|) ∨
    (2 ≤ |n| ∧ |m| + |n| ≤ 2 * |n|) := by
  rcases le_or_gt m 0 with hm | hm <;>
  rcases le_or_gt n 0 with hn | hn <;>
  rcases le_or_gt (m - n) 0 with hmn' | hmn' <;>
  simp only [abs_of_nonpos, abs_of_pos, hm, hn, hmn'] <;>
  omega

private lemma int_abs_gap_bound (m n : ℤ)
    (hnot : (m, n) ≠ (0, 0) ∧ (m, n) ≠ (1, 0) ∧ (m, n) ≠ (1, 1) ∧
      (m, n) ≠ (0, -1) ∧ (m, n) ≠ (0, 1) ∧ (m, n) ≠ (2, 1)) :
    (2 ≤ -2 * m ∧ |m| + |n| ≤ 3 * (-2 * m)) ∨
    (2 ≤ 2 * m - 4 ∧ |m| + |n| ≤ 3 * (2 * m - 4)) ∨
    (2 ≤ 2 * (m - n) - 2 ∧ |m| + |n| ≤ 3 * (2 * (m - n) - 2)) ∨
    (2 ≤ -2 * (m - n) - 2 ∧ |m| + |n| ≤ 3 * (-2 * (m - n) - 2)) ∨
    (2 ≤ 2 * n - 2 ∧ |m| + |n| ≤ 3 * (2 * n - 2)) ∨
    (2 ≤ -2 * n - 2 ∧ |m| + |n| ≤ 3 * (-2 * n - 2)) := by
  rcases hnot with ⟨h00, h10, h11, h0m1, h01, h21⟩
  have c00 : ¬(m = 0 ∧ n = 0) := fun h => h00 (Prod.ext h.1 h.2)
  have c10 : ¬(m = 1 ∧ n = 0) := fun h => h10 (Prod.ext h.1 h.2)
  have c11 : ¬(m = 1 ∧ n = 1) := fun h => h11 (Prod.ext h.1 h.2)
  have c0m1 : ¬(m = 0 ∧ n = -1) := fun h => h0m1 (Prod.ext h.1 h.2)
  have c01 : ¬(m = 0 ∧ n = 1) := fun h => h01 (Prod.ext h.1 h.2)
  have c21 : ¬(m = 2 ∧ n = 1) := fun h => h21 (Prod.ext h.1 h.2)
  by_cases hm_neg : m ≤ -1
  · have habsm : |m| = -m := abs_of_neg (by omega)
    by_cases hn_hi : -5 * m < n
    · right; right; right; right; left
      have habsn : |n| = n := abs_of_pos (by omega)
      rw [habsm, habsn]; omega
    · by_cases hn_lo : n < 5 * m
      · right; right; right; right; right
        have habsn : |n| = -n := abs_of_neg (by omega)
        rw [habsm, habsn]; omega
      · left
        rcases le_or_gt n 0 with hn0 | hn0
        · rw [habsm, abs_of_nonpos hn0]; omega
        · rw [habsm, abs_of_pos hn0]; omega
  · by_cases hm_big : 3 ≤ m
    · have habsm : |m| = m := abs_of_pos (by omega)
      by_cases hn_hi : 5 * m - 12 < n
      · right; right; right; right; left
        have habsn : |n| = n := abs_of_pos (by omega)
        rw [habsm, habsn]; omega
      · by_cases hn_lo : n < -(5 * m - 12)
        · right; right; right; right; right
          have habsn : |n| = -n := abs_of_neg (by omega)
          rw [habsm, habsn]; omega
        · right; left
          rcases le_or_gt n 0 with hn0 | hn0
          · rw [habsm, abs_of_nonpos hn0]; omega
          · rw [habsm, abs_of_pos hn0]; omega
    · have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl
      · by_cases hn2 : 2 ≤ n
        · right; right; right; right; left
          rw [abs_zero, abs_of_pos (by omega)]; omega
        · right; right; right; right; right
          rw [abs_zero, abs_of_neg (by omega)]; omega
      · by_cases hn2 : 2 ≤ n
        · right; right; right; right; left
          rw [abs_of_pos (by omega : (0 : ℤ) < 1), abs_of_pos (by omega)]; omega
        · right; right; left
          rw [abs_of_pos (by omega : (0 : ℤ) < 1), abs_of_neg (by omega)]; omega
      · by_cases hn2 : 2 ≤ n
        · right; right; right; right; left
          rw [abs_of_pos (by omega : (0 : ℤ) < 2), abs_of_pos (by omega)]; omega
        · right; right; left
          rw [abs_of_pos (by omega : (0 : ℤ) < 2), abs_of_nonpos (by omega)]; omega

private lemma linear_dev_bound {w1 w2 v : Plane} {c1 c2 : ℝ} (m n : ℤ)
    (hc1 : |det2 w1 v - c1| < 1 / 12) (hc2 : |det2 w2 v - c2| < 1 / 12) :
    |det2 (m • w1 + n • w2) v - ((m : ℝ) * c1 + (n : ℝ) * c2)| ≤
      (1 / 12 : ℝ) * (|(m : ℝ)| + |(n : ℝ)|) := by
  rw [det2_add_left, zsmul_plane, zsmul_plane, det2_smul_left, det2_smul_left]
  have hrew : (m : ℝ) * det2 w1 v + (n : ℝ) * det2 w2 v - ((m : ℝ) * c1 + (n : ℝ) * c2) =
      (m : ℝ) * (det2 w1 v - c1) + (n : ℝ) * (det2 w2 v - c2) := by ring
  rw [hrew]
  calc
    |(m : ℝ) * (det2 w1 v - c1) + (n : ℝ) * (det2 w2 v - c2)|
        ≤ |(m : ℝ) * (det2 w1 v - c1)| + |(n : ℝ) * (det2 w2 v - c2)| := abs_add_le _ _
    _ = |(m : ℝ)| * |det2 w1 v - c1| + |(n : ℝ)| * |det2 w2 v - c2| := by
        rw [abs_mul, abs_mul]
    _ ≤ |(m : ℝ)| * (1 / 12) + |(n : ℝ)| * (1 / 12) := by gcongr
    _ = (1 / 12 : ℝ) * (|(m : ℝ)| + |(n : ℝ)|) := by ring

private lemma sep_of_dev {w1 w2 v1 v2 v3 : Plane} {m n : ℤ}
    (hmn : m ≠ 0 ∨ n ≠ 0)
    (hn1 : 2 < |det2 w1 v1| ∨ 2 < |det2 w1 v2| ∨ 2 < |det2 w1 v3|)
    (hn2 : 2 < |det2 w2 v1| ∨ 2 < |det2 w2 v2| ∨ 2 < |det2 w2 v3|)
    (hn3 : 2 < |det2 (w1 + w2) v1| ∨ 2 < |det2 (w1 + w2) v2| ∨ 2 < |det2 (w1 + w2) v3|)
    (hd11 : |det2 w1 v1 - (-2)| < 1 / 12) (hd21 : |det2 w2 v1 - 0| < 1 / 12)
    (hd12 : |det2 w1 v2 - 2| < 1 / 12) (hd22 : |det2 w2 v2 - (-2)| < 1 / 12)
    (hd13 : |det2 w1 v3 - 0| < 1 / 12) (hd23 : |det2 w2 v3 - 2| < 1 / 12) :
    2 < |det2 (m • w1 + n • w2) v1| ∨
    2 < |det2 (m • w1 + n • w2) v2| ∨
    2 < |det2 (m • w1 + n • w2) v3| := by
  by_cases h1 : (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [one_zsmul, zero_zsmul, add_zero] using hn1
    · simpa only [neg_smul, one_zsmul, zero_zsmul, add_zero, det2_neg_left, abs_neg] using hn1
  by_cases h2 : (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1)
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [zero_zsmul, one_zsmul, zero_add] using hn2
    · simpa only [zero_zsmul, neg_smul, one_zsmul, zero_add, det2_neg_left, abs_neg] using hn2
  by_cases h3 : (m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [one_zsmul] using hn3
    · have hneg : (-1 : ℤ) • w1 + (-1 : ℤ) • w2 = -(w1 + w2) := by
        simp only [neg_smul, one_zsmul]; abel
      rw [hneg]
      simpa only [det2_neg_left, abs_neg] using hn3
  have hmax := int_max_ge_two m n hmn h1 h2 h3
  rcases hmax with ⟨hm2, hmn2⟩ | ⟨hmn2, hsum2⟩ | ⟨hn2', hmn2⟩
  · left
    have he := linear_dev_bound m n hd11 hd21
    have hlin : |(m : ℝ) * (-2) + (n : ℝ) * 0| = 2 * |(m : ℝ)| := by
      rw [mul_zero, add_zero, abs_mul]; norm_num; ring
    have hm2R : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm2
    have hmn2R : |(m : ℝ)| + |(n : ℝ)| ≤ 2 * |(m : ℝ)| := by exact_mod_cast hmn2
    have hrev := abs_sub_abs_le_abs_sub ((m : ℝ) * (-2) + (n : ℝ) * 0) (det2 (m • w1 + n • w2) v1)
    rw [abs_sub_comm, hlin] at hrev
    linarith
  · right; left
    have he := linear_dev_bound m n hd12 hd22
    have hlin : |(m : ℝ) * 2 + (n : ℝ) * (-2)| = 2 * |((m - n : ℤ) : ℝ)| := by
      push_cast; rw [show (m : ℝ) * 2 + (n : ℝ) * (-2) = 2 * ((m : ℝ) - n) by ring, abs_mul]
      norm_num
    have h2R : (2 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast hmn2
    have hsR : |(m : ℝ)| + |(n : ℝ)| ≤ 2 * |((m - n : ℤ) : ℝ)| := by exact_mod_cast hsum2
    have hrev := abs_sub_abs_le_abs_sub ((m : ℝ) * 2 + (n : ℝ) * (-2)) (det2 (m • w1 + n • w2) v2)
    rw [abs_sub_comm, hlin] at hrev
    linarith
  · right; right
    have he := linear_dev_bound m n hd13 hd23
    have hlin : |(m : ℝ) * 0 + (n : ℝ) * 2| = 2 * |(n : ℝ)| := by
      rw [mul_zero, zero_add, abs_mul]; norm_num; ring
    have hn2R : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn2'
    have hmn2R : |(m : ℝ)| + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by exact_mod_cast hmn2
    have hrev := abs_sub_abs_le_abs_sub ((m : ℝ) * 0 + (n : ℝ) * 2) (det2 (m • w1 + n • w2) v3)
    rw [abs_sub_comm, hlin] at hrev
    linarith

private lemma disjoint_of_sep_bounds {S : Set Plane} {p1 p2 p3 v1 v2 v3 u : Plane} {lo1 lo2 lo3 : ℝ}
    (hS : ∀ x ∈ S,
      (lo1 ≤ det2 (x - p1) v1 ∧ det2 (x - p1) v1 ≤ lo1 + 2) ∧
      (lo2 ≤ det2 (x - p2) v2 ∧ det2 (x - p2) v2 ≤ lo2 + 2) ∧
      (lo3 ≤ det2 (x - p3) v3 ∧ det2 (x - p3) v3 ≤ lo3 + 2))
    (hsep : 2 < |det2 u v1| ∨ 2 < |det2 u v2| ∨ 2 < |det2 u v3|) :
    Disjoint S ((fun y => y + u) '' S) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  have hxb := hS (y + u) hx
  have hyb := hS y hy
  rcases hsep with h1 | h2 | h3
  · have hd1 : det2 (y + u - p1) v1 = det2 (y - p1) v1 + det2 u v1 := by
      rw [show y + u - p1 = (y - p1) + u by abel, det2_add_left]
    rw [hd1] at hxb
    rcases lt_or_ge (det2 u v1) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at h1; linarith [hxb.1.1, hyb.1.2]
    · rw [abs_of_nonneg hpos] at h1; linarith [hxb.1.2, hyb.1.1]
  · have hd2 : det2 (y + u - p2) v2 = det2 (y - p2) v2 + det2 u v2 := by
      rw [show y + u - p2 = (y - p2) + u by abel, det2_add_left]
    rw [hd2] at hxb
    rcases lt_or_ge (det2 u v2) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at h2; linarith [hxb.2.1.1, hyb.2.1.2]
    · rw [abs_of_nonneg hpos] at h2; linarith [hxb.2.1.2, hyb.2.1.1]
  · have hd3 : det2 (y + u - p3) v3 = det2 (y - p3) v3 + det2 u v3 := by
      rw [show y + u - p3 = (y - p3) + u by abel, det2_add_left]
    rw [hd3] at hxb
    rcases lt_or_ge (det2 u v3) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at h3; linarith [hxb.2.2.1, hyb.2.2.2]
    · rw [abs_of_nonneg hpos] at h3; linarith [hxb.2.2.2, hyb.2.2.1]

private lemma far_TB_contra {a b c e1 e2 e3 w1 w2 y : Plane} {m n : ℤ}
    (hnot : (m, n) ≠ (0, 0) ∧ (m, n) ≠ (1, 0) ∧ (m, n) ≠ (1, 1) ∧
      (m, n) ≠ (0, -1) ∧ (m, n) ≠ (0, 1) ∧ (m, n) ≠ (2, 1))
    (hd11 : |det2 w1 e1 - (-2)| < 1 / 12) (hd21 : |det2 w2 e1 - 0| < 1 / 12)
    (hd12 : |det2 w1 e2 - 2| < 1 / 12) (hd22 : |det2 w2 e2 - (-2)| < 1 / 12)
    (hd13 : |det2 w1 e3 - 0| < 1 / 12) (hd23 : |det2 w2 e3 - 2| < 1 / 12)
    (hy1_lo : -(1 / 4 : ℝ) ≤ det2 (y - a) e1) (hy1_hi : det2 (y - a) e1 ≤ 2 + 1 / 4)
    (hy2_lo : -2 - (1 / 4 : ℝ) ≤ det2 (y - b) e2) (hy2_hi : det2 (y - b) e2 ≤ 1 / 4)
    (hy3_lo : -2 - (1 / 4 : ℝ) ≤ det2 (y - c) e3) (hy3_hi : det2 (y - c) e3 ≤ 1 / 4)
    (hxb : (-2 ≤ det2 (y + (m • w1 + n • w2) - a) e1 ∧ det2 (y + (m • w1 + n • w2) - a) e1 ≤ 0) ∧
      (-2 ≤ det2 (y + (m • w1 + n • w2) - b) e2 ∧ det2 (y + (m • w1 + n • w2) - b) e2 ≤ 0) ∧
      (-2 ≤ det2 (y + (m • w1 + n • w2) - c) e3 ∧ det2 (y + (m • w1 + n • w2) - c) e3 ≤ 0)) :
    False := by
  have hgap := int_abs_gap_bound m n hnot
  rcases hgap with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
  · have hd1 := linear_dev_bound m n hd11 hd21
    rw [abs_le] at hd1
    have h1R : (2 : ℝ) ≤ -2 * (m : ℝ) := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (-2 * (m : ℝ)) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - a) e1 =
        det2 (y - a) e1 + det2 (m • w1 + n • w2) e1 := by
      rw [show y + (m • w1 + n • w2) - a = (y - a) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.1.2, hy1_lo, hd1.1]
  · have hd1 := linear_dev_bound m n hd11 hd21
    rw [abs_le] at hd1
    have h1R : (2 : ℝ) ≤ 2 * (m : ℝ) - 4 := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (2 * (m : ℝ) - 4) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - a) e1 =
        det2 (y - a) e1 + det2 (m • w1 + n • w2) e1 := by
      rw [show y + (m • w1 + n • w2) - a = (y - a) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.1.1, hy1_hi, hd1.2]
  · have hd2 := linear_dev_bound m n hd12 hd22
    rw [abs_le] at hd2
    have h1R : (2 : ℝ) ≤ 2 * ((m : ℝ) - n) - 2 := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (2 * ((m : ℝ) - n) - 2) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - b) e2 =
        det2 (y - b) e2 + det2 (m • w1 + n • w2) e2 := by
      rw [show y + (m • w1 + n • w2) - b = (y - b) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.2.1.2, hy2_lo, hd2.1]
  · have hd2 := linear_dev_bound m n hd12 hd22
    rw [abs_le] at hd2
    have h1R : (2 : ℝ) ≤ -2 * ((m : ℝ) - n) - 2 := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (-2 * ((m : ℝ) - n) - 2) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - b) e2 =
        det2 (y - b) e2 + det2 (m • w1 + n • w2) e2 := by
      rw [show y + (m • w1 + n • w2) - b = (y - b) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.2.1.1, hy2_hi, hd2.2]
  · have hd3 := linear_dev_bound m n hd13 hd23
    rw [abs_le] at hd3
    have h1R : (2 : ℝ) ≤ 2 * (n : ℝ) - 2 := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (2 * (n : ℝ) - 2) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - c) e3 =
        det2 (y - c) e3 + det2 (m • w1 + n • w2) e3 := by
      rw [show y + (m • w1 + n • w2) - c = (y - c) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.2.2.2, hy3_lo, hd3.1]
  · have hd3 := linear_dev_bound m n hd13 hd23
    rw [abs_le] at hd3
    have h1R : (2 : ℝ) ≤ -2 * (n : ℝ) - 2 := by exact_mod_cast hg1
    have h2R : |(m : ℝ)| + |(n : ℝ)| ≤ 3 * (-2 * (n : ℝ) - 2) := by exact_mod_cast hg2
    have hsh : det2 (y + (m • w1 + n • w2) - c) e3 =
        det2 (y - c) e3 + det2 (m • w1 + n • w2) e3 := by
      rw [show y + (m • w1 + n • w2) - c = (y - c) + (m • w1 + n • w2) by abel, det2_add_left]
    rw [hsh] at hxb; linarith [hxb.2.2.1, hy3_hi, hd3.2]

private def dabV (a b : Plane) (θ : ℝ) : Plane := b + rotFun θ a - (θ ^ 2) • (b - a)
private def dbcV (b c : Plane) (θ : ℝ) : Plane := c + rotFun θ b - (θ ^ 2) • (c - b)
private def dcaV (c a : Plane) (θ : ℝ) : Plane := a + rotFun θ c - (θ ^ 2) • (a - c)
private def w1V (a b c : Plane) (θ : ℝ) : Plane := dbcV b c θ - dabV a b θ
private def w2V (a b c : Plane) (θ : ℝ) : Plane := dcaV c a θ - dbcV b c θ
private def w3V (a b c : Plane) (θ : ℝ) : Plane := dabV a b θ - dcaV c a θ

private lemma cont_rot (v : Plane) : Continuous (fun θ => rotFun θ v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)

private lemma cont_det2 {f g : ℝ → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun θ => det2 (f θ) (g θ)) := by
  unfold det2
  have f0 := (PiLp.continuous_apply 2 _ 0).comp hf
  have f1 := (PiLp.continuous_apply 2 _ 1).comp hf
  have g0 := (PiLp.continuous_apply 2 _ 0).comp hg
  have g1 := (PiLp.continuous_apply 2 _ 1).comp hg
  exact (f0.mul g1).sub (f1.mul g0)

private lemma exists_good_theta {a b c : Plane} (hd : det2 (b - a) (c - a) = 2)
    {σr : ℝ} (hσr : σr < 1) :
    let e1 : Plane := b - a
    let e2 : Plane := c - b
    let e3 : Plane := a - c
    ∃ θ : ℝ, 0 < θ ∧
      (0 < det2 (w1V a b c θ) (w2V a b c θ) ∧ σr * det2 (w1V a b c θ) (w2V a b c θ) ≤ 2) ∧
      (θ ^ 2 < 1 / 2 ∧ 0 < Real.sin θ) ∧
      (θ ^ 2 < dot2 e1 e1 / 2 * Real.sin θ ∧ θ ^ 2 < dot2 e2 e2 / 2 * Real.sin θ ∧
        θ ^ 2 < dot2 e3 e3 / 2 * Real.sin θ) ∧
      (2 < det2 (w1V a b c θ) (rotFun θ e2) ∧ 2 < det2 (w2V a b c θ) (rotFun θ e3) ∧
        2 < det2 (w3V a b c θ) (rotFun θ e1)) ∧
      (0 < det2 (dabV a b θ - rotFun θ c - a) e1 ∧ 0 < det2 (dbcV b c θ - rotFun θ a - b) e2 ∧
        0 < det2 (dcaV c a θ - rotFun θ b - c) e3) ∧
      (det2 (dabV a b θ - rotFun θ b - b) e2 ≤ -2 * θ ^ 2 ∧
        det2 (dabV a b θ - rotFun θ c - b) e2 ≤ -2 * θ ^ 2 ∧
        det2 (dbcV b c θ - rotFun θ c - c) e3 ≤ -2 * θ ^ 2 ∧
        det2 (dbcV b c θ - rotFun θ a - c) e3 ≤ -2 * θ ^ 2 ∧
        det2 (dcaV c a θ - rotFun θ a - a) e1 ≤ -2 * θ ^ 2 ∧
        det2 (dcaV c a θ - rotFun θ b - a) e1 ≤ -2 * θ ^ 2) ∧
      (|det2 (w1V a b c θ) e1 - (-2)| < 1 / 12 ∧ |det2 (w2V a b c θ) e1 - 0| < 1 / 12 ∧
        |det2 (w1V a b c θ) e2 - 2| < 1 / 12 ∧ |det2 (w2V a b c θ) e2 - (-2)| < 1 / 12 ∧
        |det2 (w1V a b c θ) e3 - 0| < 1 / 12 ∧ |det2 (w2V a b c θ) e3 - 2| < 1 / 12) ∧
      (|det2 (w1V a b c θ) (rotFun θ e1) - (-2)| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e1) - 0| < 1 / 12 ∧
        |det2 (w1V a b c θ) (rotFun θ e2) - 2| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e2) - (-2)| < 1 / 12 ∧
        |det2 (w1V a b c θ) (rotFun θ e3) - 0| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e3) - 2| < 1 / 12) ∧
      (∀ p ∈ ({dabV a b θ - rotFun θ a, dabV a b θ - rotFun θ b, dabV a b θ - rotFun θ c} : Finset Plane),
        -(1 / 4 : ℝ) < det2 (p - a) e1 ∧ det2 (p - a) e1 < 2 + 1 / 4 ∧
        -2 - (1 / 4 : ℝ) < det2 (p - b) e2 ∧ det2 (p - b) e2 < 1 / 4 ∧
        -2 - (1 / 4 : ℝ) < det2 (p - c) e3 ∧ det2 (p - c) e3 < 1 / 4) := by
  dsimp only
  let e1 : Plane := b - a
  let e2 : Plane := c - b
  let e3 : Plane := a - c
  have hd12 : det2 e1 e2 = 2 := by
    have : det2 e1 e2 = det2 (b - a) (c - a) := by dsimp [e1, e2]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd23 : det2 e2 e3 = 2 := by
    have : det2 e2 e3 = det2 (b - a) (c - a) := by dsimp [e2, e3]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd31 : det2 e3 e1 = 2 := by
    have : det2 e3 e1 = det2 (b - a) (c - a) := by dsimp [e3, e1]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have he1_ne : e1 ≠ 0 := by intro h; rw [h] at hd12; simp [det2] at hd12
  have he2_ne : e2 ≠ 0 := by intro h; rw [h] at hd23; simp [det2] at hd23
  have he3_ne : e3 ≠ 0 := by intro h; rw [h] at hd31; simp [det2] at hd31
  have hdot1 : 0 < dot2 e1 e1 := dot2_self_pos he1_ne
  have hdot2 : 0 < dot2 e2 e2 := dot2_self_pos he2_ne
  have hdot3 : 0 < dot2 e3 e3 := dot2_self_pos he3_ne
  have hw1_eq : ∀ θ, w1V a b c θ = e2 + rotFun θ e1 - (θ ^ 2) • (e2 - e1) := fun θ => by
    simp only [w1V, dbcV, dabV, e1, e2, rotFun_sub, smul_sub]; abel
  have hw2_eq : ∀ θ, w2V a b c θ = e3 + rotFun θ e2 - (θ ^ 2) • (e3 - e2) := fun θ => by
    simp only [w2V, dcaV, dbcV, e2, e3, rotFun_sub, smul_sub]; abel
  have hw3_eq : ∀ θ, w3V a b c θ = e1 + rotFun θ e3 - (θ ^ 2) • (e1 - e3) := fun θ => by
    simp only [w3V, dabV, dcaV, e3, e1, rotFun_sub, smul_sub]; abel
  have hw1_0 : w1V a b c 0 = -e3 := by
    rw [hw1_eq, rotFun_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, sub_zero]; dsimp [e1, e2, e3]; abel
  have hw2_0 : w2V a b c 0 = -e1 := by
    rw [hw2_eq, rotFun_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, sub_zero]; dsimp [e1, e2, e3]; abel
  have hw3_0 : w3V a b c 0 = -e2 := by
    rw [hw3_eq, rotFun_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, sub_zero]; dsimp [e1, e2, e3]; abel
  have hcont_dab : Continuous (dabV a b) :=
    (continuous_const.add (cont_rot a)).sub ((continuous_pow 2).smul continuous_const)
  have hcont_dbc : Continuous (dbcV b c) :=
    (continuous_const.add (cont_rot b)).sub ((continuous_pow 2).smul continuous_const)
  have hcont_dca : Continuous (dcaV c a) :=
    (continuous_const.add (cont_rot c)).sub ((continuous_pow 2).smul continuous_const)
  have hcont_w1 : Continuous (w1V a b c) := hcont_dbc.sub hcont_dab
  have hcont_w2 : Continuous (w2V a b c) := hcont_dca.sub hcont_dbc
  have hcont_w3 : Continuous (w3V a b c) := hcont_dab.sub hcont_dca
  have hdetW_0 : det2 (w1V a b c 0) (w2V a b c 0) = 2 := by
    rw [hw1_0, hw2_0, det2_neg_left, det2_neg_right, neg_neg, hd31]
  have hdens_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      0 < det2 (w1V a b c θ) (w2V a b c θ) ∧ σr * det2 (w1V a b c θ) (w2V a b c θ) ≤ 2 := by
    have h1 := eventually_pos_of_cont (cont_det2 hcont_w1 hcont_w2) (by rw [hdetW_0]; norm_num)
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), σr * det2 (w1V a b c θ) (w2V a b c θ) < 2 := by
      refine eventually_lt_of_cont (continuous_const.mul (cont_det2 hcont_w1 hcont_w2)) ?_
      rw [hdetW_0]; linarith
    filter_upwards [h1, h2] with θ h1' h2'
    exact ⟨h1', h2'.le⟩
  have hθ_small : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ^ 2 < 1 / 2 ∧ 0 < Real.sin θ := by
    have h1 := eventually_lt_of_cont (continuous_pow 2) (by norm_num : (0 : ℝ) ^ 2 < 1 / 2)
    have h2 := eventually_lt_of_cont continuous_id Real.pi_pos
    filter_upwards [self_mem_nhdsWithin, h1, h2] with θ h0 hsq hpi
    exact ⟨hsq, Real.sin_pos_of_pos_of_lt_pi h0 hpi⟩
  have hsep_T1 := eventually_sq_lt_mul_sin (C := dot2 e1 e1 / 2) (by positivity)
  have hsep_T2 := eventually_sq_lt_mul_sin (C := dot2 e2 e2 / 2) (by positivity)
  have hsep_T3 := eventually_sq_lt_mul_sin (C := dot2 e3 e3 / 2) (by positivity)
  have hsep_B1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 2 < det2 (w1V a b c θ) (rotFun θ e2) := by
    have hbdd : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (e2 - e1) (rotFun θ e2) < 3 := by
      refine eventually_lt_of_cont (cont_det2 continuous_const (cont_rot e2)) ?_
      rw [rotFun_zero, det2_sub_left, det2_self, hd12]; norm_num
    have hsq := eventually_sq_lt_mul_sin (C := dot2 e2 e2 / 3) (by positivity)
    filter_upwards [hbdd, hsq] with θ hb hs
    have hid : det2 (w1V a b c θ) (rotFun θ e2) =
        2 + dot2 e2 e2 * Real.sin θ - θ ^ 2 * det2 (e2 - e1) (rotFun θ e2) := by
      rw [hw1_eq, det2_sub_left, det2_add_left, det2_rot_right, det2_self, zero_mul, zero_add,
        det2_rot_both, hd12, det2_smul_left]; ring
    rw [hid]; nlinarith [sq_nonneg θ]
  have hsep_B2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 2 < det2 (w2V a b c θ) (rotFun θ e3) := by
    have hbdd : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (e3 - e2) (rotFun θ e3) < 3 := by
      refine eventually_lt_of_cont (cont_det2 continuous_const (cont_rot e3)) ?_
      rw [rotFun_zero, det2_sub_left, det2_self, hd23]; norm_num
    have hsq := eventually_sq_lt_mul_sin (C := dot2 e3 e3 / 3) (by positivity)
    filter_upwards [hbdd, hsq] with θ hb hs
    have hid : det2 (w2V a b c θ) (rotFun θ e3) =
        2 + dot2 e3 e3 * Real.sin θ - θ ^ 2 * det2 (e3 - e2) (rotFun θ e3) := by
      rw [hw2_eq, det2_sub_left, det2_add_left, det2_rot_right, det2_self, zero_mul, zero_add,
        det2_rot_both, hd23, det2_smul_left]; ring
    rw [hid]; nlinarith [sq_nonneg θ]
  have hsep_B3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 2 < det2 (w3V a b c θ) (rotFun θ e1) := by
    have hbdd : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (e1 - e3) (rotFun θ e1) < 3 := by
      refine eventually_lt_of_cont (cont_det2 continuous_const (cont_rot e1)) ?_
      rw [rotFun_zero, det2_sub_left, det2_self, hd31]; norm_num
    have hsq := eventually_sq_lt_mul_sin (C := dot2 e1 e1 / 3) (by positivity)
    filter_upwards [hbdd, hsq] with θ hb hs
    have hid : det2 (w3V a b c θ) (rotFun θ e1) =
        2 + dot2 e1 e1 * Real.sin θ - θ ^ 2 * det2 (e1 - e3) (rotFun θ e1) := by
      rw [hw3_eq, det2_sub_left, det2_add_left, det2_rot_right, det2_self, zero_mul, zero_add,
        det2_rot_both, hd31, det2_smul_left]; ring
    rw [hid]; nlinarith [sq_nonneg θ]
  have hc1_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < det2 (dabV a b θ - rotFun θ c - a) e1 := by
    refine eventually_pos_of_cont
      (cont_det2 ((hcont_dab.sub (cont_rot c)).sub continuous_const) continuous_const) ?_
    have h0 : det2 (dabV a b 0 - rotFun 0 c - a) e1 = 2 := by
      simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_smul, sub_zero]
      have : b + a - c - a = -e2 := by dsimp [e2]; abel
      rw [this, det2_neg_left, det2_antisymm e2 e1, hd12]; ring
    rw [h0]; norm_num
  have ha2_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < det2 (dbcV b c θ - rotFun θ a - b) e2 := by
    refine eventually_pos_of_cont
      (cont_det2 ((hcont_dbc.sub (cont_rot a)).sub continuous_const) continuous_const) ?_
    have h0 : det2 (dbcV b c 0 - rotFun 0 a - b) e2 = 2 := by
      simp only [dbcV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_smul, sub_zero]
      have : c + b - a - b = -e3 := by dsimp [e3]; abel
      rw [this, det2_neg_left, det2_antisymm e3 e2, hd23]; ring
    rw [h0]; norm_num
  have hb3_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < det2 (dcaV c a θ - rotFun θ b - c) e3 := by
    refine eventually_pos_of_cont
      (cont_det2 ((hcont_dca.sub (cont_rot b)).sub continuous_const) continuous_const) ?_
    have h0 : det2 (dcaV c a 0 - rotFun 0 b - c) e3 = 2 := by
      simp only [dcaV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_smul, sub_zero]
      have : a + c - b - c = -e1 := by dsimp [e1]; abel
      rw [this, det2_neg_left, det2_antisymm e1 e3, hd31]; ring
    rw [h0]; norm_num
  have hlt_sq_of_val_neg2 : ∀ (f : ℝ → ℝ), Continuous f → f 0 = -2 →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), f θ ≤ -2 * θ ^ 2 := by
    intro f hfc hf0
    have h1 := eventually_lt_of_cont (hfc.add (continuous_const.mul (continuous_pow 2)))
      (by simp [hf0] : f 0 + 2 * (0 : ℝ) ^ 2 < 0)
    filter_upwards [h1] with θ hθ
    change f θ + 2 * θ ^ 2 < 0 at hθ
    linarith
  have hB1_L2_b : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dabV a b θ - rotFun θ b - b) e2 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dab.sub (cont_rot b)).sub continuous_const) continuous_const) ?_
    simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : b + a - b - b = -e1 := by dsimp [e1]; abel
    rw [this, det2_neg_left, hd12]
  have hB1_L2_c : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dabV a b θ - rotFun θ c - b) e2 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dab.sub (cont_rot c)).sub continuous_const) continuous_const) ?_
    simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : b + a - c - b = e3 := by dsimp [e3]; abel
    rw [this, det2_antisymm e3 e2, hd23]
  have hB2_L3_c : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dbcV b c θ - rotFun θ c - c) e3 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dbc.sub (cont_rot c)).sub continuous_const) continuous_const) ?_
    simp only [dbcV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : c + b - c - c = -e2 := by dsimp [e2]; abel
    rw [this, det2_neg_left, hd23]
  have hB2_L3_a : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dbcV b c θ - rotFun θ a - c) e3 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dbc.sub (cont_rot a)).sub continuous_const) continuous_const) ?_
    simp only [dbcV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : c + b - a - c = e1 := by dsimp [e1]; abel
    rw [this, det2_antisymm e1 e3, hd31]
  have hB3_L1_a : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dcaV c a θ - rotFun θ a - a) e1 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dca.sub (cont_rot a)).sub continuous_const) continuous_const) ?_
    simp only [dcaV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : a + c - a - a = -e3 := by dsimp [e3]; abel
    rw [this, det2_neg_left, hd31]
  have hB3_L1_b : ∀ᶠ θ in 𝓝[>] (0 : ℝ), det2 (dcaV c a θ - rotFun θ b - a) e1 ≤ -2 * θ ^ 2 := by
    refine hlt_sq_of_val_neg2 _ (cont_det2 ((hcont_dca.sub (cont_rot b)).sub continuous_const) continuous_const) ?_
    simp only [dcaV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    have : a + c - b - a = e2 := by dsimp [e2]; abel
    rw [this, det2_antisymm e2 e1, hd12]
  have habs_lt : ∀ (f : ℝ → ℝ) (v0 ε : ℝ), Continuous f → f 0 = v0 → 0 < ε →
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), |f θ - v0| < ε := by
    intro f v0 ε hfc hf0 hε
    exact eventually_lt_of_cont (continuous_abs.comp (hfc.sub continuous_const))
      (by simpa [hf0] using hε)
  have hw_dev_T : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      |det2 (w1V a b c θ) e1 - (-2)| < 1 / 12 ∧ |det2 (w2V a b c θ) e1 - 0| < 1 / 12 ∧
      |det2 (w1V a b c θ) e2 - 2| < 1 / 12 ∧ |det2 (w2V a b c θ) e2 - (-2)| < 1 / 12 ∧
      |det2 (w1V a b c θ) e3 - 0| < 1 / 12 ∧ |det2 (w2V a b c θ) e3 - 2| < 1 / 12 := by
    have e11 : det2 (w1V a b c 0) e1 = -2 := by rw [hw1_0, det2_neg_left, hd31]
    have e21 : det2 (w2V a b c 0) e1 = 0 := by rw [hw2_0, det2_neg_left, det2_self, neg_zero]
    have e12 : det2 (w1V a b c 0) e2 = 2 := by rw [hw1_0, det2_neg_left, det2_antisymm e3 e2, hd23]; ring
    have e22 : det2 (w2V a b c 0) e2 = -2 := by rw [hw2_0, det2_neg_left, hd12]
    have e13 : det2 (w1V a b c 0) e3 = 0 := by rw [hw1_0, det2_neg_left, det2_self, neg_zero]
    have e23 : det2 (w2V a b c 0) e3 = 2 := by rw [hw2_0, det2_neg_left, det2_antisymm e1 e3, hd31]; ring
    have h11 := habs_lt _ (-2) (1 / 12) (cont_det2 hcont_w1 continuous_const) e11 (by norm_num)
    have h21 := habs_lt _ 0 (1 / 12) (cont_det2 hcont_w2 continuous_const) e21 (by norm_num)
    have h12 := habs_lt _ 2 (1 / 12) (cont_det2 hcont_w1 continuous_const) e12 (by norm_num)
    have h22 := habs_lt _ (-2) (1 / 12) (cont_det2 hcont_w2 continuous_const) e22 (by norm_num)
    have h13 := habs_lt _ 0 (1 / 12) (cont_det2 hcont_w1 continuous_const) e13 (by norm_num)
    have h23 := habs_lt _ 2 (1 / 12) (cont_det2 hcont_w2 continuous_const) e23 (by norm_num)
    filter_upwards [h11, h21, h12, h22, h13, h23] with θ a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hw_dev_B : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      |det2 (w1V a b c θ) (rotFun θ e1) - (-2)| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e1) - 0| < 1 / 12 ∧
      |det2 (w1V a b c θ) (rotFun θ e2) - 2| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e2) - (-2)| < 1 / 12 ∧
      |det2 (w1V a b c θ) (rotFun θ e3) - 0| < 1 / 12 ∧ |det2 (w2V a b c θ) (rotFun θ e3) - 2| < 1 / 12 := by
    have e11 : det2 (w1V a b c 0) (rotFun 0 e1) = -2 := by rw [hw1_0, rotFun_zero, det2_neg_left, hd31]
    have e21 : det2 (w2V a b c 0) (rotFun 0 e1) = 0 := by rw [hw2_0, rotFun_zero, det2_neg_left, det2_self, neg_zero]
    have e12 : det2 (w1V a b c 0) (rotFun 0 e2) = 2 := by rw [hw1_0, rotFun_zero, det2_neg_left, det2_antisymm e3 e2, hd23]; ring
    have e22 : det2 (w2V a b c 0) (rotFun 0 e2) = -2 := by rw [hw2_0, rotFun_zero, det2_neg_left, hd12]
    have e13 : det2 (w1V a b c 0) (rotFun 0 e3) = 0 := by rw [hw1_0, rotFun_zero, det2_neg_left, det2_self, neg_zero]
    have e23 : det2 (w2V a b c 0) (rotFun 0 e3) = 2 := by rw [hw2_0, rotFun_zero, det2_neg_left, det2_antisymm e1 e3, hd31]; ring
    have h11 := habs_lt _ (-2) (1 / 12) (cont_det2 hcont_w1 (cont_rot e1)) e11 (by norm_num)
    have h21 := habs_lt _ 0 (1 / 12) (cont_det2 hcont_w2 (cont_rot e1)) e21 (by norm_num)
    have h12 := habs_lt _ 2 (1 / 12) (cont_det2 hcont_w1 (cont_rot e2)) e12 (by norm_num)
    have h22 := habs_lt _ (-2) (1 / 12) (cont_det2 hcont_w2 (cont_rot e2)) e22 (by norm_num)
    have h13 := habs_lt _ 0 (1 / 12) (cont_det2 hcont_w1 (cont_rot e3)) e13 (by norm_num)
    have h23 := habs_lt _ 2 (1 / 12) (cont_det2 hcont_w2 (cont_rot e3)) e23 (by norm_num)
    filter_upwards [h11, h21, h12, h22, h13, h23] with θ a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hB1_range : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (∀ p ∈ ({dabV a b θ - rotFun θ a, dabV a b θ - rotFun θ b, dabV a b θ - rotFun θ c} : Finset Plane),
        -(1 / 4 : ℝ) < det2 (p - a) e1 ∧ det2 (p - a) e1 < 2 + 1 / 4 ∧
        -2 - (1 / 4 : ℝ) < det2 (p - b) e2 ∧ det2 (p - b) e2 < 1 / 4 ∧
        -2 - (1 / 4 : ℝ) < det2 (p - c) e3 ∧ det2 (p - c) e3 < 1 / 4) := by
    have chk_v : ∀ (v : Plane) (l1 l2 l3 : ℝ),
        det2 (dabV a b 0 - rotFun 0 v - a) e1 = l1 →
        det2 (dabV a b 0 - rotFun 0 v - b) e2 = l2 →
        det2 (dabV a b 0 - rotFun 0 v - c) e3 = l3 →
        0 ≤ l1 → l1 ≤ 2 → -2 ≤ l2 → l2 ≤ 0 → -2 ≤ l3 → l3 ≤ 0 →
        ∀ᶠ θ in 𝓝[>] (0 : ℝ),
          -(1 / 4 : ℝ) < det2 (dabV a b θ - rotFun θ v - a) e1 ∧
          det2 (dabV a b θ - rotFun θ v - a) e1 < 2 + 1 / 4 ∧
          -2 - (1 / 4 : ℝ) < det2 (dabV a b θ - rotFun θ v - b) e2 ∧
          det2 (dabV a b θ - rotFun θ v - b) e2 < 1 / 4 ∧
          -2 - (1 / 4 : ℝ) < det2 (dabV a b θ - rotFun θ v - c) e3 ∧
          det2 (dabV a b θ - rotFun θ v - c) e3 < 1 / 4 := by
      intro v l1 l2 l3 h1 h2 h3 hl1a hl1b hl2a hl2b hl3a hl3b
      have c1 := habs_lt _ l1 (1 / 4)
        (cont_det2 ((hcont_dab.sub (cont_rot v)).sub continuous_const) continuous_const) h1 (by norm_num)
      have c2 := habs_lt _ l2 (1 / 4)
        (cont_det2 ((hcont_dab.sub (cont_rot v)).sub continuous_const) continuous_const) h2 (by norm_num)
      have c3 := habs_lt _ l3 (1 / 4)
        (cont_det2 ((hcont_dab.sub (cont_rot v)).sub continuous_const) continuous_const) h3 (by norm_num)
      filter_upwards [c1, c2, c3] with θ q1 q2 q3
      have q1' := abs_lt.mp q1
      have q2' := abs_lt.mp q2
      have q3' := abs_lt.mp q3
      simp only [Pi.sub_apply] at q1' q2' q3'
      exact ⟨by linarith [q1'.1], by linarith [q1'.2], by linarith [q2'.1],
        by linarith [q2'.2], by linarith [q3'.1], by linarith [q3'.2]⟩
    have va := chk_v a 0 0 (-2)
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - a - a = e1 := by dsimp [e1]; abel
        rw [h, det2_self])
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - a - b = 0 := by abel
        rw [h]; simp [det2])
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - a - c = -e2 := by dsimp [e2]; abel
        rw [h, det2_neg_left, hd23])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have vb := chk_v b 0 (-2) 0
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - b - a = 0 := by abel
        rw [h]; simp [det2])
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - b - b = -e1 := by dsimp [e1]; abel
        rw [h, det2_neg_left, hd12])
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - b - c = e3 := by dsimp [e3]; abel
        rw [h, det2_self])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have vc := chk_v c 2 (-2) (-2)
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - c - a = -e2 := by dsimp [e2]; abel
        rw [h, det2_neg_left, det2_antisymm e2 e1, hd12]; ring)
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - c - b = e3 := by dsimp [e3]; abel
        rw [h, det2_antisymm e3 e2, hd23])
      (by
        simp only [dabV, rotFun_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero]
        have h : b + a - c - c = e3 - e2 := by dsimp [e2, e3]; abel
        rw [h, det2_sub_left, det2_self, hd23]; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [va, vb, vc] with θ qa qb qc p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact qa
    · exact qb
    · exact qc
  apply exists_small_theta
  filter_upwards [hdens_ev, hθ_small, hsep_T1, hsep_T2, hsep_T3, hsep_B1, hsep_B2, hsep_B3,
    hc1_pos, ha2_pos, hb3_pos, hB1_L2_b, hB1_L2_c, hB2_L3_c, hB2_L3_a, hB3_L1_a, hB3_L1_b,
    hw_dev_T, hw_dev_B, hB1_range] with θ
    p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
  exact ⟨p1, p2, ⟨p3, p4, p5⟩, ⟨p6, p7, p8⟩, ⟨p9, p10, p11⟩,
    ⟨p12, p13, p14, p15, p16, p17⟩, p18, p19, p20⟩

private lemma local_rigid_aux {a b c : Plane} {θ : ℝ}
    (hd : det2 (b - a) (c - a) = 2) (hθ_pos : 0 < θ) (hθsq_half : θ ^ 2 < 1 / 2)
    (hB_shift_tri : ∀ d : Plane,
      (fun y => y + (d - dabV a b θ)) '' (negRotIso θ (dabV a b θ) '' convexHull ℝ (range ![a, b, c])) =
        convexHull ℝ (range ![d - rotFun θ a, d - rotFun θ b, d - rotFun θ c]))
    (hB_det : ∀ d : Plane,
      det2 ((d - rotFun θ b) - (d - rotFun θ a)) ((d - rotFun θ c) - (d - rotFun θ a)) = 2) :
    let B : Set Plane := negRotIso θ (dabV a b θ) '' convexHull ℝ (range ![a, b, c])
    let L : AddSubgroup Plane := lattice (w1V a b c θ) (w2V a b c θ)
    ∃ δ > 0, ∀ z : Plane, z ≠ 0 → ‖z‖ < δ →
      ∃ v ∈ L, ∃ x ∈ interior (convexHull ℝ (range ![a, b, c])),
        x + z ∈ closure (interior ((fun y => y + v) '' B)) := by
  dsimp only
  let e1 : Plane := b - a
  let e2 : Plane := c - b
  let e3 : Plane := a - c
  let B : Set Plane := negRotIso θ (dabV a b θ) '' convexHull ℝ (range ![a, b, c])
  let L : AddSubgroup Plane := lattice (w1V a b c θ) (w2V a b c θ)
  have he_sum : e1 + e2 + e3 = 0 := by dsimp [e1, e2, e3]; abel
  have hd12 : det2 e1 e2 = 2 := by
    have : det2 e1 e2 = det2 (b - a) (c - a) := by dsimp [e1, e2]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd23 : det2 e2 e3 = 2 := by
    have : det2 e2 e3 = det2 (b - a) (c - a) := by dsimp [e2, e3]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd31 : det2 e3 e1 = 2 := by
    have : det2 e3 e1 = det2 (b - a) (c - a) := by dsimp [e3, e1]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hB_tri : B = convexHull ℝ (range ![dabV a b θ - rotFun θ a, dabV a b θ - rotFun θ b, dabV a b θ - rotFun θ c]) := by
    have h := hB_shift_tri (dabV a b θ)
    simpa [sub_self, B] using h
  have hθsq_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
  let E : ℝ := max (max ‖e1‖ ‖e2‖) ‖e3‖ + 1
  let δ : ℝ := θ ^ 2 / (2 * E)
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hδ_pos : 0 < δ := div_pos hθsq_pos (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  intro z hz0 hznorm
  have hdet_z_bound : ∀ e ∈ ({e1, e2, e3} : Finset Plane), |det2 z e| < θ ^ 2 := by
    intro e he
    have heE : ‖e‖ < E := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> dsimp [E]
      · linarith [le_max_left ‖e1‖ ‖e2‖, le_max_left (max ‖e1‖ ‖e2‖) ‖e3‖]
      · linarith [le_max_right ‖e1‖ ‖e2‖, le_max_left (max ‖e1‖ ‖e2‖) ‖e3‖]
      · linarith [le_max_right (max ‖e1‖ ‖e2‖) ‖e3‖]
    calc
      |det2 z e| ≤ 2 * ‖z‖ * ‖e‖ := det2_le_norm_mul z e
      _ ≤ 2 * ‖z‖ * E := by gcongr
      _ < 2 * δ * E := by
        have : 0 < 2 * E := by positivity
        nlinarith
      _ = θ ^ 2 := by dsimp [δ]; field_simp [hE_pos.ne']
  have hsum_z : det2 z e1 + det2 z e2 + det2 z e3 = 0 := by
    rw [← det2_add_right, ← det2_add_right, he_sum]; simp [det2]
  have hpos_one : 0 < det2 z e1 ∨ 0 < det2 z e2 ∨ 0 < det2 z e3 := by
    by_contra h
    push Not at h
    have h10 : det2 z e1 = 0 := by linarith
    have h20 : det2 z e2 = 0 := by linarith
    have hz_eq := plane_ext_of_det2 (u := e1) (v := e2) (x := z) (by linarith [hd12])
    have hdet1 : det2 e1 z = 0 := by rw [det2_antisymm, h10, neg_zero]
    rw [h20, hdet1] at hz_eq
    simp at hz_eq
    exact hz0 hz_eq
  rcases hpos_one with hz1 | hz2 | hz3
  · let p1 : Plane := dabV a b θ - rotFun θ a
    refine ⟨0, L.zero_mem, p1 - z, ?_, ?_⟩
    · apply mem_interior_tri_of_lt hd
      · have hs : p1 - z - a = (1 - θ ^ 2) • e1 - z := by
          dsimp [p1, dabV, e1]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub]; linarith
      · have hs : p1 - z - b = -((θ ^ 2) • e1) - z := by dsimp [p1, dabV, e1]; abel
        rw [hs, det2_sub_left, det2_neg_left, det2_smul_left, hd12]
        have hbz := (abs_lt.mp (hdet_z_bound e2 (by simp))).1
        linarith
      · have hs : p1 - z - c = (1 - θ ^ 2) • (-e2) + (θ ^ 2) • e3 - z := by
          dsimp [p1, dabV, e1, e2, e3]; rw [sub_smul, one_smul]; simp only [smul_neg, smul_sub]; abel
        rw [hs, det2_sub_left, det2_add_left, det2_smul_left, det2_neg_left, hd23,
          det2_smul_left, det2_self, mul_zero, add_zero]
        have hbz := (abs_lt.mp (hdet_z_bound e3 (by simp))).1
        linarith
    · rw [sub_add_cancel]
      have hB0 : (fun y => y + (0 : Plane)) '' B =
          convexHull ℝ (range ![p1, dabV a b θ - rotFun θ b, dabV a b θ - rotFun θ c]) := by
        simpa [p1] using hB_tri
      rw [hB0]
      exact vertex_mem_closure_interior_tri (hB_det (dabV a b θ))
  · let p2 : Plane := dbcV b c θ - rotFun θ b
    refine ⟨w1V a b c θ, (mem_lattice_iff _ _ _).mpr ⟨1, 0, by simp⟩, p2 - z, ?_, ?_⟩
    · apply mem_interior_tri_of_lt hd
      · have hs : p2 - z - a = (1 - θ ^ 2) • (-e3) + (θ ^ 2) • e1 - z := by
          dsimp [p2, dbcV, e1, e2, e3]; rw [sub_smul, one_smul]; simp only [smul_neg, smul_sub]; abel
        rw [hs, det2_sub_left, det2_add_left, det2_smul_left, det2_neg_left, hd31,
          det2_smul_left, det2_self, mul_zero, add_zero]
        have hbz := (abs_lt.mp (hdet_z_bound e1 (by simp))).1
        linarith
      · have hs : p2 - z - b = (1 - θ ^ 2) • e2 - z := by
          dsimp [p2, dbcV, e2]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub]; linarith
      · have hs : p2 - z - c = -((θ ^ 2) • e2) - z := by dsimp [p2, dbcV, e2]; abel
        rw [hs, det2_sub_left, det2_neg_left, det2_smul_left, hd23]
        have hbz := (abs_lt.mp (hdet_z_bound e3 (by simp))).1
        linarith
    · rw [sub_add_cancel]
      have hB2 : (fun y => y + w1V a b c θ) '' B =
          convexHull ℝ (range ![p2, dbcV b c θ - rotFun θ c, dbcV b c θ - rotFun θ a]) := by
        have h := hB_shift_tri (dbcV b c θ)
        change (fun y => y + (dbcV b c θ - dabV a b θ)) '' B = _
        rw [h, range_fin3, range_fin3]
        congr 1; ext q; simp [p2]; tauto
      have hdB2 : det2 ((dbcV b c θ - rotFun θ c) - p2) ((dbcV b c θ - rotFun θ a) - p2) = 2 := by
        have s1 : (dbcV b c θ - rotFun θ c) - p2 = -rotFun θ e2 := by
          dsimp [p2, e2]; rw [rotFun_sub]; abel
        have s2 : (dbcV b c θ - rotFun θ a) - p2 = rotFun θ e1 := by
          dsimp [p2, e1]; rw [rotFun_sub]; abel
        rw [s1, s2, det2_neg_left, det2_rot_both, det2_antisymm e2 e1, hd12]; ring
      rw [hB2]
      exact vertex_mem_closure_interior_tri hdB2
  · let p3 : Plane := dcaV c a θ - rotFun θ c
    refine ⟨w1V a b c θ + w2V a b c θ, (mem_lattice_iff _ _ _).mpr ⟨1, 1, by simp⟩, p3 - z, ?_, ?_⟩
    · apply mem_interior_tri_of_lt hd
      · have hs : p3 - z - a = -((θ ^ 2) • e3) - z := by dsimp [p3, dcaV, e3]; abel
        rw [hs, det2_sub_left, det2_neg_left, det2_smul_left, hd31]
        have hbz := (abs_lt.mp (hdet_z_bound e1 (by simp))).1
        linarith
      · have hs : p3 - z - b = (1 - θ ^ 2) • (-e1) + (θ ^ 2) • e2 - z := by
          dsimp [p3, dcaV, e1, e2, e3]; rw [sub_smul, one_smul]; simp only [smul_neg, smul_sub]; abel
        rw [hs, det2_sub_left, det2_add_left, det2_smul_left, det2_neg_left, hd12,
          det2_smul_left, det2_self, mul_zero, add_zero]
        have hbz := (abs_lt.mp (hdet_z_bound e2 (by simp))).1
        linarith
      · have hs : p3 - z - c = (1 - θ ^ 2) • e3 - z := by
          dsimp [p3, dcaV, e3]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub]; linarith
    · rw [sub_add_cancel]
      have hB3 : (fun y => y + (w1V a b c θ + w2V a b c θ)) '' B =
          convexHull ℝ (range ![p3, dcaV c a θ - rotFun θ a, dcaV c a θ - rotFun θ b]) := by
        have h := hB_shift_tri (dcaV c a θ)
        have hw : w1V a b c θ + w2V a b c θ = dcaV c a θ - dabV a b θ := by dsimp [w1V, w2V]; abel
        rw [hw, h, range_fin3, range_fin3]
        congr 1; ext q; simp [p3]; tauto
      have hdB3 : det2 ((dcaV c a θ - rotFun θ a) - p3) ((dcaV c a θ - rotFun θ b) - p3) = 2 := by
        have s1 : (dcaV c a θ - rotFun θ a) - p3 = -rotFun θ e3 := by
          dsimp [p3, e3]; rw [rotFun_sub]; abel
        have s2 : (dcaV c a θ - rotFun θ b) - p3 = rotFun θ e2 := by
          dsimp [p3, e2]; rw [rotFun_sub]; abel
        rw [s1, s2, det2_neg_left, det2_rot_both, det2_antisymm e3 e2, hd23]; ring
      rw [hB3]
      exact vertex_mem_closure_interior_tri hdB3

theorem proof_H1 : OMA.R_mo_421333_R1.H1 := by
  intro T hT σ hσ
  obtain ⟨a, b, c, rfl, hd⟩ := det2_eq_two_of_unit_area hT
  let e1 : Plane := b - a
  let e2 : Plane := c - b
  let e3 : Plane := a - c
  have hd12 : det2 e1 e2 = 2 := by
    have : det2 e1 e2 = det2 (b - a) (c - a) := by dsimp [e1, e2]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd23 : det2 e2 e3 = 2 := by
    have : det2 e2 e3 = det2 (b - a) (c - a) := by dsimp [e2, e3]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hd31 : det2 e3 e1 = 2 := by
    have : det2 e3 e1 = det2 (b - a) (c - a) := by dsimp [e3, e1]; simp only [det2, PiLp.sub_apply]; ring
    rw [this, hd]
  have hdot1 : 0 < dot2 e1 e1 := dot2_self_pos (by intro h; rw [h] at hd12; simp [det2] at hd12)
  have hdot2 : 0 < dot2 e2 e2 := dot2_self_pos (by intro h; rw [h] at hd23; simp [det2] at hd23)
  have hdot3 : 0 < dot2 e3 e3 := dot2_self_pos (by intro h; rw [h] at hd31; simp [det2] at hd31)
  have hσ_top : σ ≠ ⊤ := ne_top_of_lt hσ
  have hσ_toReal : σ.toReal < 1 := (ENNReal.toReal_lt_toReal hσ_top ENNReal.one_ne_top).mpr hσ
  have hσ_nonneg : 0 ≤ σ.toReal := ENNReal.toReal_nonneg
  obtain ⟨θ, hθ_pos, ⟨hdetW_pos, hdens_real⟩, ⟨hθsq_half, hsin_pos⟩,
    ⟨hsep1, hsep2, hsep3⟩, ⟨hsepB1, hsepB2, hsepB3⟩, ⟨hc1p, ha2p, hb3p⟩,
    ⟨hB1L2b, hB1L2c, hB2L3c, hB2L3a, hB3L1a, hB3L1b⟩,
    ⟨hdT11, hdT21, hdT12, hdT22, hdT13, hdT23⟩,
    ⟨hdB11, hdB21, hdB12, hdB22, hdB13, hdB23⟩, hB1r⟩ := exists_good_theta hd hσ_toReal
  let dab : Plane := dabV a b θ
  let dbc : Plane := dbcV b c θ
  let dca : Plane := dcaV c a θ
  let w1 : Plane := w1V a b c θ
  let w2 : Plane := w2V a b c θ
  let w3 : Plane := w3V a b c θ
  have hw_sum : w1 + w2 + w3 = 0 := by dsimp [w1, w2, w3, w1V, w2V, w3V]; abel
  have hw1_eq : w1 = e2 + rotFun θ e1 - (θ ^ 2) • (e2 - e1) := by
    simp only [w1, w1V, dbcV, dabV, e1, e2, rotFun_sub, smul_sub]; abel
  have hw2_eq : w2 = e3 + rotFun θ e2 - (θ ^ 2) • (e3 - e2) := by
    simp only [w2, w2V, dcaV, dbcV, e2, e3, rotFun_sub, smul_sub]; abel
  have hw3_eq : w3 = e1 + rotFun θ e3 - (θ ^ 2) • (e1 - e3) := by
    simp only [w3, w3V, dabV, dcaV, e3, e1, rotFun_sub, smul_sub]; abel
  let eIso : Plane ≃ᵢ Plane := negRotIso θ dab
  let B : Set Plane := eIso '' convexHull ℝ (range ![a, b, c])
  let L : AddSubgroup Plane := lattice w1 w2
  let W : Set Plane := (pairToPlane w1 w2) '' stdBox
  have hdetW_ne : det2 w1 w2 ≠ 0 := hdetW_pos.ne'
  have hB_shift_tri : ∀ d : Plane,
      (fun y => y + (d - dab)) '' B =
        convexHull ℝ (range ![d - rotFun θ a, d - rotFun θ b, d - rotFun θ c]) := by
    intro d
    let aff : Plane →ᵃ[ℝ] Plane :=
      { toFun := fun x => d - rotFun θ x
        linear :=
          { toFun := fun x => -rotFun θ x
            map_add' := fun x y => by rw [rotFun_add, neg_add]
            map_smul' := fun r x => by simp [rotFun_smul] }
        map_vadd' := fun p v => by simp [rotFun_add]; abel }
    have hcomp : (fun y => y + (d - dab)) '' B = aff '' convexHull ℝ (range ![a, b, c]) := by
      dsimp [B]
      rw [← image_comp]
      congr 1
      ext x
      simp only [Function.comp_apply, eIso, negRotIso_apply, aff, AffineMap.coe_mk]
      abel
    rw [hcomp, AffineMap.image_convexHull, ← range_comp, range_fin3, range_fin3]
    congr 1
  have hB_tri : B = convexHull ℝ (range ![dab - rotFun θ a, dab - rotFun θ b, dab - rotFun θ c]) := by
    simpa [sub_self] using hB_shift_tri dab
  have hB_det : ∀ d : Plane,
      det2 ((d - rotFun θ b) - (d - rotFun θ a)) ((d - rotFun θ c) - (d - rotFun θ a)) = 2 := by
    intro d
    have h1 : (d - rotFun θ b) - (d - rotFun θ a) = -rotFun θ e1 := by
      dsimp [e1]; rw [rotFun_sub]; abel
    have h2 : (d - rotFun θ c) - (d - rotFun θ a) = -rotFun θ (c - a) := by
      rw [rotFun_sub]; abel
    rw [h1, h2, det2_neg_left, det2_neg_right, neg_neg, det2_rot_both, hd]
  have hw1_e1 : det2 w1 e1 = -2 + 2 * θ ^ 2 - dot2 e1 e1 * Real.sin θ := by
    rw [hw1_eq, det2_sub_left, det2_add_left, det2_antisymm e2 e1, hd12, det2_rot_left, det2_self,
      zero_mul, zero_sub, det2_smul_left, det2_sub_left, det2_antisymm e2 e1, hd12, det2_self]; ring
  have hw2_e2 : det2 w2 e2 = -2 + 2 * θ ^ 2 - dot2 e2 e2 * Real.sin θ := by
    rw [hw2_eq, det2_sub_left, det2_add_left, det2_antisymm e3 e2, hd23, det2_rot_left, det2_self,
      zero_mul, zero_sub, det2_smul_left, det2_sub_left, det2_antisymm e3 e2, hd23, det2_self]; ring
  have hw3_e3 : det2 w3 e3 = -2 + 2 * θ ^ 2 - dot2 e3 e3 * Real.sin θ := by
    rw [hw3_eq, det2_sub_left, det2_add_left, det2_antisymm e1 e3, hd31, det2_rot_left, det2_self,
      zero_mul, zero_sub, det2_smul_left, det2_sub_left, det2_antisymm e1 e3, hd31, det2_self]; ring
  have hw12 : w1 + w2 = -w3 := eq_neg_of_add_eq_zero_left hw_sum
  have hT_bounds : ∀ x ∈ convexHull ℝ (range ![a, b, c]),
      (-2 ≤ det2 (x - a) e1 ∧ det2 (x - a) e1 ≤ -2 + 2) ∧
      (-2 ≤ det2 (x - b) e2 ∧ det2 (x - b) e2 ≤ -2 + 2) ∧
      (-2 ≤ det2 (x - c) e3 ∧ det2 (x - c) e3 ≤ -2 + 2) := by
    intro x hx
    have hm := (mem_tri_iff_det2 hd).mp hx
    have hsum : det2 (x - a) e1 + det2 (x - b) e2 + det2 (x - c) e3 = -2 := by
      have h1 : det2 (x - a) e1 + det2 (x - b) e2 + det2 (x - c) e3 = -det2 (b - a) (c - a) := by
        dsimp [e1, e2, e3]; simp only [det2, PiLp.sub_apply]; ring
      rw [h1, hd]
    exact ⟨⟨by linarith, by linarith [hm.1]⟩, ⟨by linarith, by linarith [hm.2.1]⟩,
      ⟨by linarith, by linarith [hm.2.2]⟩⟩
  have hB_rot_bounds : ∀ x ∈ B,
      (0 ≤ det2 (x - (dab - rotFun θ a)) (rotFun θ e1) ∧
        det2 (x - (dab - rotFun θ a)) (rotFun θ e1) ≤ 0 + 2) ∧
      (0 ≤ det2 (x - (dab - rotFun θ b)) (rotFun θ e2) ∧
        det2 (x - (dab - rotFun θ b)) (rotFun θ e2) ≤ 0 + 2) ∧
      (0 ≤ det2 (x - (dab - rotFun θ c)) (rotFun θ e3) ∧
        det2 (x - (dab - rotFun θ c)) (rotFun θ e3) ≤ 0 + 2) := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyb := hT_bounds y hy
    have h1 : det2 (eIso y - (dab - rotFun θ a)) (rotFun θ e1) = -det2 (y - a) e1 := by
      have hs : eIso y - (dab - rotFun θ a) = -rotFun θ (y - a) := by
        simp only [eIso, negRotIso_apply, rotFun_sub]; abel
      rw [hs, det2_neg_left, det2_rot_both]
    have h2 : det2 (eIso y - (dab - rotFun θ b)) (rotFun θ e2) = -det2 (y - b) e2 := by
      have hs : eIso y - (dab - rotFun θ b) = -rotFun θ (y - b) := by
        simp only [eIso, negRotIso_apply, rotFun_sub]; abel
      rw [hs, det2_neg_left, det2_rot_both]
    have h3 : det2 (eIso y - (dab - rotFun θ c)) (rotFun θ e3) = -det2 (y - c) e3 := by
      have hs : eIso y - (dab - rotFun θ c) = -rotFun θ (y - c) := by
        simp only [eIso, negRotIso_apply, rotFun_sub]; abel
      rw [hs, det2_neg_left, det2_rot_both]
    rw [h1, h2, h3]
    exact ⟨⟨by linarith [hyb.1.2], by linarith [hyb.1.1]⟩,
      ⟨by linarith [hyb.2.1.2], by linarith [hyb.2.1.1]⟩,
      ⟨by linarith [hyb.2.2.2], by linarith [hyb.2.2.1]⟩⟩
  have hTT_disj : ∀ u ∈ L, u ≠ 0 →
      Disjoint (convexHull ℝ (range ![a, b, c])) ((fun y => y + u) '' convexHull ℝ (range ![a, b, c])) := by
    intro u huL hu0
    rw [mem_lattice_iff] at huL
    obtain ⟨m, n, rfl⟩ := huL
    have hmn : m ≠ 0 ∨ n ≠ 0 := by by_contra h; push Not at h; apply hu0; simp [h]
    have hsep : 2 < |det2 (m • w1 + n • w2) e1| ∨
        2 < |det2 (m • w1 + n • w2) e2| ∨ 2 < |det2 (m • w1 + n • w2) e3| :=
      sep_of_dev hmn
        (Or.inl (by rw [hw1_e1, abs_of_neg (by linarith)]; linarith))
        (Or.inr (Or.inl (by rw [hw2_e2, abs_of_neg (by linarith)]; linarith)))
        (Or.inr (Or.inr (by rw [hw12, det2_neg_left, hw3_e3, abs_of_pos (by linarith)]; linarith)))
        hdT11 hdT21 hdT12 hdT22 hdT13 hdT23
    exact disjoint_of_sep_bounds hT_bounds hsep
  have hBB_disj : ∀ u ∈ L, u ≠ 0 → Disjoint B ((fun y => y + u) '' B) := by
    intro u huL hu0
    rw [mem_lattice_iff] at huL
    obtain ⟨m, n, rfl⟩ := huL
    have hmn : m ≠ 0 ∨ n ≠ 0 := by by_contra h; push Not at h; apply hu0; simp [h]
    have hsep : 2 < |det2 (m • w1 + n • w2) (rotFun θ e1)| ∨
        2 < |det2 (m • w1 + n • w2) (rotFun θ e2)| ∨
        2 < |det2 (m • w1 + n • w2) (rotFun θ e3)| :=
      sep_of_dev hmn
        (Or.inr (Or.inl (by rw [abs_of_pos (by linarith)]; exact hsepB1)))
        (Or.inr (Or.inr (by rw [abs_of_pos (by linarith)]; exact hsepB2)))
        (Or.inl (by rw [hw12, det2_neg_left, abs_of_neg (by linarith)]; linarith))
        hdB11 hdB21 hdB12 hdB22 hdB13 hdB23
    exact disjoint_of_sep_bounds hB_rot_bounds hsep
  have hTB_sub : ∀ u ∈ L,
      (convexHull ℝ (range ![a, b, c]) ∩ ((fun y => y + u) '' B)).Subsingleton := by
    intro u huL
    rw [mem_lattice_iff] at huL
    obtain ⟨m, n, rfl⟩ := huL
    by_cases h00 : (m, n) = (0, 0)
    · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
      intro x1 ⟨hx1T, hx1B⟩ x2 ⟨hx2T, hx2B⟩
      have hB0 : (fun y => y + ((0 : ℤ) • w1 + (0 : ℤ) • w2)) '' B =
          convexHull ℝ (range ![dab - rotFun θ a, dab - rotFun θ b, dab - rotFun θ c]) := by
        simpa using hB_tri
      rw [hB0] at hx1B hx2B
      have ha_eq : det2 ((dab - rotFun θ a) - a) e1 = 0 := by
        have hs : dab - rotFun θ a - a = (1 - θ ^ 2) • e1 := by
          dsimp [dab, dabV, e1]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_smul_left, det2_self, mul_zero]
      have hb_pos : 0 < det2 ((dab - rotFun θ b) - a) e1 := by
        have hs : dab - rotFun θ b - a = (1 - θ ^ 2) • e1 - rotFun θ e1 := by
          dsimp [dab, dabV, e1]; rw [rotFun_sub, sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub, det2_rot_left,
          det2_self, zero_mul, zero_sub, neg_neg]
        exact mul_pos hdot1 hsin_pos
      have e1x := tri_vertex_unique_of_lt (hB_det dab) hx1B e1 a ha_eq hb_pos hc1p
        (by linarith [(hT_bounds x1 hx1T).1.2])
      have e2x := tri_vertex_unique_of_lt (hB_det dab) hx2B e1 a ha_eq hb_pos hc1p
        (by linarith [(hT_bounds x2 hx2T).1.2])
      exact e1x.trans e2x.symm
    by_cases h10 : (m, n) = (1, 0)
    · rcases Prod.mk.inj h10 with ⟨rfl, rfl⟩
      intro x1 ⟨hx1T, hx1B⟩ x2 ⟨hx2T, hx2B⟩
      have hB2 : (fun y => y + ((1 : ℤ) • w1 + (0 : ℤ) • w2)) '' B =
          convexHull ℝ (range ![dbc - rotFun θ b, dbc - rotFun θ c, dbc - rotFun θ a]) := by
        have h := hB_shift_tri dbc
        have hw : (1 : ℤ) • w1 + (0 : ℤ) • w2 = dbc - dab := by simp [w1, w1V, dbc, dab]
        rw [hw, h, range_fin3, range_fin3]
        congr 1; ext z; simp; tauto
      have hdB2 : det2 ((dbc - rotFun θ c) - (dbc - rotFun θ b))
          ((dbc - rotFun θ a) - (dbc - rotFun θ b)) = 2 := by
        have s1 : (dbc - rotFun θ c) - (dbc - rotFun θ b) = -rotFun θ e2 := by
          dsimp [e2]; rw [rotFun_sub]; abel
        have s2 : (dbc - rotFun θ a) - (dbc - rotFun θ b) = rotFun θ e1 := by
          dsimp [e1]; rw [rotFun_sub]; abel
        rw [s1, s2, det2_neg_left, det2_rot_both, det2_antisymm e2 e1, hd12]; ring
      rw [hB2] at hx1B hx2B
      have hb_eq : det2 ((dbc - rotFun θ b) - b) e2 = 0 := by
        have hs : dbc - rotFun θ b - b = (1 - θ ^ 2) • e2 := by
          dsimp [dbc, dbcV, e2]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_smul_left, det2_self, mul_zero]
      have hc_pos : 0 < det2 ((dbc - rotFun θ c) - b) e2 := by
        have hs : dbc - rotFun θ c - b = (1 - θ ^ 2) • e2 - rotFun θ e2 := by
          dsimp [dbc, dbcV, e2]; rw [rotFun_sub, sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub, det2_rot_left,
          det2_self, zero_mul, zero_sub, neg_neg]
        exact mul_pos hdot2 hsin_pos
      have e1x := tri_vertex_unique_of_lt hdB2 hx1B e2 b hb_eq hc_pos ha2p
        (by linarith [(hT_bounds x1 hx1T).2.1.2])
      have e2x := tri_vertex_unique_of_lt hdB2 hx2B e2 b hb_eq hc_pos ha2p
        (by linarith [(hT_bounds x2 hx2T).2.1.2])
      exact e1x.trans e2x.symm
    by_cases h11 : (m, n) = (1, 1)
    · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      intro x1 ⟨hx1T, hx1B⟩ x2 ⟨hx2T, hx2B⟩
      have hB3 : (fun y => y + ((1 : ℤ) • w1 + (1 : ℤ) • w2)) '' B =
          convexHull ℝ (range ![dca - rotFun θ c, dca - rotFun θ a, dca - rotFun θ b]) := by
        have h := hB_shift_tri dca
        have hw : (1 : ℤ) • w1 + (1 : ℤ) • w2 = dca - dab := by
          simp only [one_zsmul]; dsimp [w1, w2, w1V, w2V, dca, dab]; abel
        rw [hw, h, range_fin3, range_fin3]
        congr 1; ext z; simp; tauto
      have hdB3 : det2 ((dca - rotFun θ a) - (dca - rotFun θ c))
          ((dca - rotFun θ b) - (dca - rotFun θ c)) = 2 := by
        have s1 : (dca - rotFun θ a) - (dca - rotFun θ c) = -rotFun θ e3 := by
          dsimp [e3]; rw [rotFun_sub]; abel
        have s2 : (dca - rotFun θ b) - (dca - rotFun θ c) = rotFun θ e2 := by
          dsimp [e2]; rw [rotFun_sub]; abel
        rw [s1, s2, det2_neg_left, det2_rot_both, det2_antisymm e3 e2, hd23]; ring
      rw [hB3] at hx1B hx2B
      have hc_eq : det2 ((dca - rotFun θ c) - c) e3 = 0 := by
        have hs : dca - rotFun θ c - c = (1 - θ ^ 2) • e3 := by
          dsimp [dca, dcaV, e3]; rw [sub_smul, one_smul]; abel
        rw [hs, det2_smul_left, det2_self, mul_zero]
      have ha_pos : 0 < det2 ((dca - rotFun θ a) - c) e3 := by
        have hs : dca - rotFun θ a - c = (1 - θ ^ 2) • e3 - rotFun θ e3 := by
          dsimp [dca, dcaV, e3]; rw [rotFun_sub, sub_smul, one_smul]; abel
        rw [hs, det2_sub_left, det2_smul_left, det2_self, mul_zero, zero_sub, det2_rot_left,
          det2_self, zero_mul, zero_sub, neg_neg]
        exact mul_pos hdot3 hsin_pos
      have e1x := tri_vertex_unique_of_lt hdB3 hx1B e3 c hc_eq ha_pos hb3p
        (by linarith [(hT_bounds x1 hx1T).2.2.2])
      have e2x := tri_vertex_unique_of_lt hdB3 hx2B e3 c hc_eq ha_pos hb3p
        (by linarith [(hT_bounds x2 hx2T).2.2.2])
      exact e1x.trans e2x.symm
    suffices hdisj : Disjoint (convexHull ℝ (range ![a, b, c]))
        ((fun y => y + (m • w1 + n • w2)) '' B) by
      rw [hdisj.inter_eq]; exact subsingleton_empty
    rw [Set.disjoint_left]
    rintro x hxT ⟨y, hyB, rfl⟩
    by_cases h01 : (m, n) = (0, 1)
    · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩
      have hy_le : det2 (y - b) e2 ≤ -2 * θ ^ 2 := by
        rw [hB_tri] at hyB
        apply tri_linear_le_of_vertices (hB_det dab) hyB e2 b (-2 * θ ^ 2) _ hB1L2b hB1L2c
        have hs : dab - rotFun θ a - b = -((θ ^ 2) • e1) := by dsimp [dab, dabV, e1]; abel
        rw [hs, det2_neg_left, det2_smul_left, hd12]; ring_nf; exact le_rfl
      have hshift : det2 (y + ((0 : ℤ) • w1 + (1 : ℤ) • w2) - b) e2 =
          det2 (y - b) e2 + det2 w2 e2 := by
        rw [show y + ((0 : ℤ) • w1 + (1 : ℤ) • w2) - b = (y - b) + w2 by simp; abel, det2_add_left]
      have hx_ge := (hT_bounds _ hxT).2.1.1
      rw [hshift, hw2_e2] at hx_ge
      have hpos := mul_pos hdot2 hsin_pos
      linarith
    by_cases h0m1 : (m, n) = (0, -1)
    · rcases Prod.mk.inj h0m1 with ⟨rfl, rfl⟩
      let y2 : Plane := y + w1
      have hy2B2 : y2 ∈ convexHull ℝ (range ![dbc - rotFun θ a, dbc - rotFun θ b, dbc - rotFun θ c]) := by
        have h := hB_shift_tri dbc
        rw [← h]
        exact ⟨y, hyB, by dsimp [y2, w1, w1V, dbc, dab]⟩
      have hy2_le : det2 (y2 - c) e3 ≤ -2 * θ ^ 2 := by
        apply tri_linear_le_of_vertices (hB_det dbc) hy2B2 e3 c (-2 * θ ^ 2) hB2L3a _ hB2L3c
        have hs : dbc - rotFun θ b - c = -((θ ^ 2) • e2) := by dsimp [dbc, dbcV, e2]; abel
        rw [hs, det2_neg_left, det2_smul_left, hd23]; ring_nf; exact le_rfl
      have hshift : det2 (y + ((0 : ℤ) • w1 + (-1 : ℤ) • w2) - c) e3 =
          det2 (y2 - c) e3 + det2 w3 e3 := by
        have hw : (0 : ℤ) • w1 + (-1 : ℤ) • w2 = w1 + w3 := by
          simp only [zero_zsmul, neg_smul, one_zsmul, zero_add]
          have h2 : w1 + w3 = -w2 := by
            apply eq_neg_of_add_eq_zero_left
            simpa [add_comm, add_left_comm, add_assoc] using hw_sum
          exact h2.symm
        rw [hw, show y + (w1 + w3) - c = (y2 - c) + w3 by dsimp [y2]; abel, det2_add_left]
      have hx_ge := (hT_bounds _ hxT).2.2.1
      rw [hshift, hw3_e3] at hx_ge
      have hpos := mul_pos hdot3 hsin_pos
      linarith
    by_cases h21 : (m, n) = (2, 1)
    · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
      let y3 : Plane := y + (w1 + w2)
      have hy3B3 : y3 ∈ convexHull ℝ (range ![dca - rotFun θ a, dca - rotFun θ b, dca - rotFun θ c]) := by
        have h := hB_shift_tri dca
        rw [← h]
        refine ⟨y, hyB, ?_⟩
        dsimp [y3, w1, w2, w1V, w2V, dca, dab]; abel
      have hy3_le : det2 (y3 - a) e1 ≤ -2 * θ ^ 2 := by
        apply tri_linear_le_of_vertices (hB_det dca) hy3B3 e1 a (-2 * θ ^ 2) hB3L1a hB3L1b _
        have hs : dca - rotFun θ c - a = -((θ ^ 2) • e3) := by dsimp [dca, dcaV, e3]; abel
        rw [hs, det2_neg_left, det2_smul_left, hd31]; ring_nf; exact le_rfl
      have hshift : det2 (y + ((2 : ℤ) • w1 + (1 : ℤ) • w2) - a) e1 =
          det2 (y3 - a) e1 + det2 w1 e1 := by
        have hw : (2 : ℤ) • w1 + (1 : ℤ) • w2 = (w1 + w2) + w1 := by
          rw [show (2 : ℤ) = 1 + 1 by decide, add_zsmul, one_zsmul]; abel
        rw [hw, show y + ((w1 + w2) + w1) - a = (y3 - a) + w1 by dsimp [y3]; abel, det2_add_left]
      have hx_ge := (hT_bounds _ hxT).1.1
      rw [hshift, hw1_e1] at hx_ge
      have hpos := mul_pos hdot1 hsin_pos
      linarith
    rw [hB_tri] at hyB
    have hxb := hT_bounds _ hxT
    exact far_TB_contra ⟨h00, h10, h11, h0m1, h01, h21⟩
      hdT11 hdT21 hdT12 hdT22 hdT13 hdT23
      (tri_linear_ge_of_vertices (hB_det dab) hyB e1 a (-(1 / 4 : ℝ))
        (hB1r _ (by simp [dab])).1.le (hB1r _ (by simp [dab])).1.le (hB1r _ (by simp [dab])).1.le)
      (tri_linear_le_of_vertices (hB_det dab) hyB e1 a (2 + 1 / 4)
        (hB1r _ (by simp [dab])).2.1.le (hB1r _ (by simp [dab])).2.1.le (hB1r _ (by simp [dab])).2.1.le)
      (tri_linear_ge_of_vertices (hB_det dab) hyB e2 b (-2 - (1 / 4 : ℝ))
        (hB1r _ (by simp [dab])).2.2.1.le (hB1r _ (by simp [dab])).2.2.1.le (hB1r _ (by simp [dab])).2.2.1.le)
      (tri_linear_le_of_vertices (hB_det dab) hyB e2 b (1 / 4)
        (hB1r _ (by simp [dab])).2.2.2.1.le (hB1r _ (by simp [dab])).2.2.2.1.le (hB1r _ (by simp [dab])).2.2.2.1.le)
      (tri_linear_ge_of_vertices (hB_det dab) hyB e3 c (-2 - (1 / 4 : ℝ))
        (hB1r _ (by simp [dab])).2.2.2.2.1.le (hB1r _ (by simp [dab])).2.2.2.2.1.le (hB1r _ (by simp [dab])).2.2.2.2.1.le)
      (tri_linear_le_of_vertices (hB_det dab) hyB e3 c (1 / 4)
        (hB1r _ (by simp [dab])).2.2.2.2.2.le (hB1r _ (by simp [dab])).2.2.2.2.2.le (hB1r _ (by simp [dab])).2.2.2.2.2.le)
      ⟨⟨hxb.1.1, by linarith [hxb.1.2]⟩, ⟨hxb.2.1.1, by linarith [hxb.2.1.2]⟩,
        ⟨hxb.2.2.1, by linarith [hxb.2.2.2]⟩⟩
  refine ⟨L, B, W, ⟨eIso, rfl⟩, ?_, lattice_finite_ball hdetW_ne, fundCell_bounded _ _, ?_,
    fundCell_covers hdetW_ne, ?_, ?_, local_rigid_aux hd hθ_pos hθsq_half hB_shift_tri hB_det⟩
  · rw [hB_tri, volume_convexHull_three, hB_det dab]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · have hvolW : volume W = ENNReal.ofReal (det2 w1 w2) := by
      dsimp [W]
      rw [volume_image_pairToPlane, volume_stdBox, mul_one, abs_of_pos hdetW_pos]
    rw [hvolW, ← ENNReal.ofReal_toReal hσ_top, ← ENNReal.ofReal_mul hσ_nonneg]
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2eq]
    exact ENNReal.ofReal_le_ofReal hdens_real
  · intro u hu v hv huv
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hmem : v - u ∈ L := L.sub_mem hv hu
    have hshift_sub : ∀ (A : Set Plane), Disjoint A ((fun y => y + (v - u)) '' A) →
        (((fun y => y + u) '' A) ∩ ((fun y => y + v) '' A)).Subsingleton := by
      intro A hdisj
      have h0 : Disjoint ((fun y => y + u) '' A) ((fun y => y + v) '' A) := by
        rw [Set.disjoint_left] at hdisj ⊢
        rintro _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, hEq⟩
        exact hdisj hx1 ⟨x2, hx2, by
          have h1 : x1 = x2 + (v - u) := by
            have := congrArg (· - u) hEq
            dsimp only at this
            rw [add_sub_cancel_right] at this
            rw [← this]; abel
          exact h1.symm⟩
      rw [h0.inter_eq]
      exact subsingleton_empty
    exact ⟨hshift_sub _ (hTT_disj _ hmem hne), hshift_sub _ (hBB_disj _ hmem hne)⟩
  · intro u hu v hv
    have hsub := hTB_sub (v - u) (L.sub_mem hv hu)
    intro x1 ⟨⟨y1, hy1T, hy1eq⟩, ⟨z1, hz1B, hz1eq⟩⟩ x2 ⟨⟨y2, hy2T, hy2eq⟩, ⟨z2, hz2B, hz2eq⟩⟩
    dsimp only at hy1eq hz1eq hy2eq hz2eq
    have hp1 : y1 ∈ convexHull ℝ (range ![a, b, c]) ∩ ((fun y => y + (v - u)) '' B) :=
      ⟨hy1T, ⟨z1, hz1B, by
        have hEq := hy1eq.trans hz1eq.symm
        calc z1 + (v - u) = (z1 + v) - u := by abel
          _ = (y1 + u) - u := by rw [← hEq]
          _ = y1 := by abel⟩⟩
    have hp2 : y2 ∈ convexHull ℝ (range ![a, b, c]) ∩ ((fun y => y + (v - u)) '' B) :=
      ⟨hy2T, ⟨z2, hz2B, by
        have hEq := hy2eq.trans hz2eq.symm
        calc z2 + (v - u) = (z2 + v) - u := by abel
          _ = (y2 + u) - u := by rw [← hEq]
          _ = y2 := by abel⟩⟩
    have hy12 : y1 = y2 := hsub hp1 hp2
    rw [← hy1eq, ← hy2eq, hy12]

end

end OMA.Proof_mo_421333_R1_H1

theorem OMA.solution : OMA.R_mo_421333_R1.H1 :=
  OMA.Proof_mo_421333_R1_H1.proof_H1

