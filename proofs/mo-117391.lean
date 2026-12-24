import OMAStatements.S_mo_117391

open Filter Set OMA.S_mo_117391
open scoped RealInnerProductSpace Topology

namespace OMA.P_mo_117391

noncomputable def flatMetric (n : ℕ) (a : ℝ) (ha : 0 < a) : Metric n where
  form := fun _ => a • innerSL ℝ
  smooth := contDiff_const
  symmetric := by
    intro x u v
    change a * ⟪u, v⟫ = a * ⟪v, u⟫
    rw [real_inner_comm u v]
  positive := by
    intro x u hu
    change 0 < a * ⟪u, u⟫
    exact mul_pos ha (real_inner_self_pos.mpr hu)

lemma flatMetric_form {n : ℕ} {a : ℝ} (ha : 0 < a) (x u v : E n) :
    (flatMetric n a ha).form x u v = a * ⟪u, v⟫ := rfl

noncomputable def flatConnection {n : ℕ} {a : ℝ} (ha : 0 < a) : Connection (flatMetric n a ha) where
  gamma := fun _ => 0
  smooth := contDiff_const
  torsionFree := fun _ _ _ => rfl
  compatible := by
    intro x u v w
    simp [flatMetric_form]

lemma curvatureDeriv_flat {n : ℕ} {a : ℝ} (ha : 0 < a) (j : ℕ) :
    curvatureDeriv (flatConnection (n := n) ha) j = 0 := by
  induction j with
  | zero =>
    funext x v
    simp [curvatureDeriv, curvature, flatConnection]
  | succ j ih =>
    funext x v
    rw [curvatureDeriv, covDeriv, ih]
    simp [flatConnection]

lemma line_deriv {n : ℕ} (x v : E n) :
    deriv (fun t : ℝ => x + t • v) = fun _ => v := by
  funext t
  rw [deriv_const_add, deriv_smul_const differentiableAt_fun_id, deriv_id'', one_smul]

lemma line_geodesic {n : ℕ} {a : ℝ} (ha : 0 < a) (x v : E n) :
    Geodesic (flatConnection ha) (fun t : ℝ => x + t • v) := by
  refine ⟨contDiff_const.add (contDiff_smul_const v), fun t => ?_⟩
  rw [line_deriv]
  simp [flatConnection]

lemma flat_complete {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Complete (flatConnection (n := n) ha) := by
  intro x v
  exact ⟨fun t => x + t • v, line_geodesic ha x v, by simp, by rw [line_deriv]⟩

lemma flat_injectivity {n : ℕ} {a : ℝ} (ha : 0 < a) (r : ℝ) :
    InjectivityAtLeast (flatConnection (n := n) ha) r := by
  let B : Set (E n) := {v | a * ⟪v, v⟫ < r ^ 2}
  change ∃ exp : E n → E n, DiffeoOn B exp ∧
    ∀ v ∈ B, ∃ c : ℝ → E n,
      Geodesic (flatConnection ha) c ∧ c 0 = 0 ∧ deriv c 0 = v ∧ c 1 = exp v
  have hB : IsOpen B := by
    apply isOpen_lt _ continuous_const
    exact continuous_const.mul (continuous_id.inner continuous_id)
  refine ⟨id, ⟨hB, by simpa using hB, contDiff_id.contDiffOn,
    id, contDiff_id.contDiffOn, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro v _
  exact ⟨fun t => (0 : E n) + t • v, line_geodesic ha 0 v, by simp,
    by rw [line_deriv], by simp⟩

lemma flat_rotational {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Rotational (flatMetric n a ha) := by
  intro A _ x u v
  simp only [flatMetric_form, A.inner_map_map]

noncomputable def scale (k : ℕ) : ℝ := ↑(k + 1 : ℕ)

lemma scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

noncomputable def weight (k : ℕ) : ℝ := (scale k)⁻¹ ^ 2

lemma weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  exact pow_pos (inv_pos.mpr (scale_pos k)) _

lemma weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  have hsucc : StrictMono (fun k : ℕ => k + 1) := fun _ _ h => Nat.succ_lt_succ h
  have hs : Tendsto scale atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsucc.tendsto_atTop
  have hinv := tendsto_inv_atTop_zero.comp hs
  change Tendsto (fun k => (scale k)⁻¹ ^ 2) atTop (𝓝 0)
  simpa only [Function.comp_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hinv.pow 2

noncomputable def dilation (n : ℕ) (a : ℝ) : E n →L[ℝ] E n :=
  a • ContinuousLinearMap.id ℝ (E n)

lemma dilation_apply {n : ℕ} (a : ℝ) (x : E n) : dilation n a x = a • x := rfl

lemma dilation_inverse {n : ℕ} {a : ℝ} (ha : a ≠ 0) (x : E n) :
    dilation n a⁻¹ (dilation n a x) = x := by
  simp [dilation_apply, smul_smul, ha]

lemma dilation_rightInverse {n : ℕ} {a : ℝ} (ha : a ≠ 0) (x : E n) :
    dilation n a (dilation n a⁻¹ x) = x := by
  simp [dilation_apply, smul_smul, ha]

lemma dilation_diffeo {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    DiffeoOn (univ : Set (E n)) (dilation n a) := by
  have hsurj : Function.Surjective (dilation n a) :=
    fun x => ⟨dilation n a⁻¹ x, dilation_rightInverse ha x⟩
  refine ⟨isOpen_univ, ?_, (dilation n a).contDiff.contDiffOn,
    dilation n a⁻¹, (dilation n a⁻¹).contDiff.contDiffOn,
    fun x _ => dilation_inverse ha x, fun x _ => dilation_rightInverse ha x⟩
  rw [image_univ, hsurj.range_eq]
  exact isOpen_univ

lemma dilation_pullback {n : ℕ} (k : ℕ) (u v : E n) :
    pullback (flatMetric n (weight k) (weight_pos k)) (dilation n (scale k)) u v =
      fun _ => ⟪u, v⟫ := by
  funext x
  rw [pullback, (dilation n (scale k)).fderiv, flatMetric_form, dilation_apply, dilation_apply,
    real_inner_smul_left, real_inner_smul_right]
  unfold weight
  field_simp [(scale_pos k).ne']

lemma flat_smoothLimit (n : ℕ) :
    SmoothLimit (fun k => flatMetric n (weight k) (weight_pos k))
      (flatMetric n 1 zero_lt_one) := by
  refine ⟨fun _ => univ, fun k => dilation n (scale k), monotone_const, iUnion_const _,
    fun k => ⟨mem_univ _, map_zero _, dilation_diffeo (scale_pos k).ne'⟩, ?_⟩
  intro m u v K _
  simp only [dilation_pullback, flatMetric_form, one_mul]
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε

lemma rotation_pullback {n : ℕ} {a : ℝ} (ha : 0 < a)
    (A : E n ≃ₗᵢ[ℝ] E n) (u v x : E n) :
    pullback (flatMetric n a ha) A u v x = a * ⟪u, v⟫ := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : (L : E n → E n) = A := rfl
  rw [pullback, ← hL, L.fderiv, flatMetric_form]
  change a * ⟪A u, A v⟫ = _
  rw [A.inner_map_map]

end OMA.P_mo_117391

open OMA.P_mo_117391 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117391.main) := by
  intro h
  let g := fun k => flatMetric 2 (weight k) (weight_pos k)
  let gLim := flatMetric 2 1 zero_lt_one
  let D : ∀ k, Connection (g k) := fun k => flatConnection (weight_pos k)
  have hbounds : UniformCurvatureBounds D := by
    intro j
    refine ⟨0, le_rfl, fun k x v _ => ?_⟩
    change (g k).form x (curvatureDeriv (flatConnection (weight_pos k)) j x v)
      (curvatureDeriv (flatConnection (weight_pos k)) j x v) ≤ 0
    simp [curvatureDeriv_flat]
  obtain ⟨σ, A, hσ, _, hconv⟩ :=
    h 2 g gLim D (flatConnection zero_lt_one) (fun k => flat_complete (weight_pos k))
      (flat_complete zero_lt_one) (fun k => flat_rotational (weight_pos k))
      (flat_rotational zero_lt_one) hbounds
      ⟨1, zero_lt_one, fun k => flat_injectivity (weight_pos k) 1⟩ (flat_smoothLimit 2)
  let e : E 2 := EuclideanSpace.single 0 1
  have he : ⟪e, e⟫ = 1 := by
    simp [e]
  have hpoint := (hconv 0 e e {0} isCompact_singleton).tendsto_at (mem_singleton (0 : E 2))
  have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E 2) ℝ
    (fun _ : Fin 0 => (0 : E 2))).continuous.continuousAt.tendsto.comp hpoint
  have h1 : Tendsto (weight ∘ σ) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply, g, gLim, rotation_pullback, flatMetric_form, he, mul_one] using heval
  have h0 : Tendsto (weight ∘ σ) atTop (𝓝 0) := weight_tendsto.comp hσ.tendsto_atTop
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
