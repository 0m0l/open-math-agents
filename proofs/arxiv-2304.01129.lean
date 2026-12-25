import OMAStatements.S_arxiv_2304_01129
import Mathlib

section
open MeasureTheory Real Set Metric OMA.S_arxiv_2304_01129
open scoped RealInnerProductSpace

lemma omaRad (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : -3 < s) :
    Integrable fun w : Vel => ‖w‖ ^ s * exp (-b * ‖w‖ ^ 2) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => r ^ s * exp (-b * r ^ 2))]
  refine (integrable_rpow_mul_exp_neg_mul_sq hb (s := s + 2) (by linarith)).integrableOn.congr_fun
    (fun x (h : 0 < x) => ?_) measurableSet_Ioi
  simp [rpow_add h]
  ring

lemma omaPolarKey (F : ℝ → ℝ) (Φ : Vel → ℝ) (h : ∀ r : ℝ, 0 < r → ∀ w, Φ (r • w) = Φ w) :
    ∫ w : Vel, F ‖w‖ * Φ w = (∫ s : sphere (0:Vel) 1, Φ s ∂volume.toSphere) *
      ∫ r : Ioi (0:ℝ), F r ∂.volumeIoiPow (Module.finrank ℝ Vel - 1) := by
  conv_lhs => rw [← restrict_compl_singleton (μ := volume) (0:Vel),
    ← integral_subtype_comap (measurableSet_singleton _).compl]
  rw [← integral_prod_mul, ← (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)]
  congr 1
  ext x
  simp [h _ (inv_pos.2 (norm_pos_iff.2 x.2)), mul_comm]

lemma omaPolar (F G : ℝ → ℝ) (Φ : Vel → ℝ) (h : ∀ r : ℝ, 0 < r → ∀ w, Φ (r • w) = Φ w) :
    (∫ w : Vel, F ‖w‖ * Φ w) * ∫ w : Vel, G ‖w‖ = (∫ w : Vel, G ‖w‖ * Φ w) * ∫ w : Vel, F ‖w‖ := by
  have e := fun F => omaPolarKey F 1 fun _ _ _ => rfl
  simp only [Pi.one_apply, mul_one] at e
  rw [omaPolarKey _ Φ h, omaPolarKey _ Φ h, e, e]
  ring

lemma omaExB (v : Vel) : ∃ b : OrthonormalBasis (Fin 3) ℝ Vel, v = ‖v‖ • b 0 := by
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.basisFun _ _, by simp [hv]⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (by simp)
    (v := fun _ : Fin 3 => ‖v‖⁻¹ • v) (s := {0})
    ⟨fun _ => by simp [Set.domRestrict, norm_smul, hv], Subsingleton.pairwise⟩
  exact ⟨b, by simp [hb 0 rfl, smul_smul, hv]⟩

lemma omaGauss (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ v : Vel,
    Integrable (fun w : Vel => exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2))) ∧
    ∫ w : Vel, exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2)) ≤ K / (1 + ‖v‖) := by
  refine ⟨√(2 * π * (1 + c) / c) * √π * √π, by positivity, fun v => ?_⟩
  obtain ⟨b, hb⟩ := omaExB v
  set V := ‖v‖
  let β : Fin 3 → ℝ := ![1 + c * V ^ 2, 1, 1]
  have hβ : ∀ i, 0 < β i := by simp [β, Fin.forall_fin_succ]; positivity
  let g : (Fin 3 → ℝ) → ℝ := fun z => ∏ i, exp (-β i * z i ^ 2)
  have mp := (PiLp.volume_preserving_ofLp (Fin 3)).comp b.repr.measurePreserving
  have me := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding.comp
    b.repr.toHomeomorph.measurableEmbedding
  have he : (fun w : Vel => exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2))) =
      fun w => g (WithLp.ofLp (b.repr w)) := by
    ext w
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq, hb, real_inner_smul_left, ← b.repr_apply_apply]
    simp [g, β, Fin.sum_univ_three, Fin.prod_univ_three, ← exp_add]
    ring
  rw [he]
  refine ⟨(mp.integrable_comp_emb me).2 (Integrable.fintype_prod (f := fun i (x : ℝ) => exp (-β i * x ^ 2))
    fun i => integrable_exp_neg_mul_sq (hβ i)), ?_⟩
  erw [mp.integral_comp me g]
  simp only [g, integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => exp (-β i * x ^ 2)),
    integral_gaussian]
  simp only [Fin.prod_univ_three, β, Matrix.cons_val, div_one]
  rw [mul_div_right_comm, mul_div_right_comm]
  gcongr
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity), div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le hc.le) (sq_nonneg (1 - V)),
    mul_nonneg pi_pos.le (sq_nonneg (c * V)), pi_pos]

noncomputable def omaH (b : ℝ) (v w : Vel) : ℝ :=
  (‖w‖ + ‖w‖⁻¹) * exp (-b * ‖w‖ ^ 2) * exp (-(b * (⟪v, w⟫ ^ 2 / ‖w‖ ^ 2)))

lemma omaMainI (b : ℝ) (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vel,
    Integrable (omaH b v) ∧ ∫ w, omaH b v w ≤ C / (1 + ‖v‖) := by
  obtain ⟨K, hK, hKv⟩ := omaGauss b hb
  let F : ℝ → ℝ := fun r => (r + r⁻¹) * exp (-b * r ^ 2)
  let G : ℝ → ℝ := fun r => if r < 1 then 1 else 0
  have hF : Integrable fun w : Vel => F ‖w‖ :=
    ((omaRad b hb 1 (by norm_num)).add (omaRad b hb (-1) (by norm_num))).congr
      (.of_forall fun w => by simp [F, add_mul, rpow_neg_one])
  have hIF : 0 ≤ ∫ w : Vel, F ‖w‖ := integral_nonneg fun w => by simp only [F]; positivity
  have hIG : 0 < ∫ w : Vel, G ‖w‖ := by
    have : (fun w : Vel => G ‖w‖) = (ball 0 1).indicator 1 := by ext; simp [G, indicator]
    rw [this, integral_indicator_one measurableSet_ball]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨exp 1 * K * (∫ w : Vel, F ‖w‖) / (∫ w : Vel, G ‖w‖) + 1, by positivity, fun v => ?_⟩
  let Φ : Vel → ℝ := fun w => exp (-(b * (⟪v, w⟫ ^ 2 / ‖w‖ ^ 2)))
  have hp := omaPolar F G Φ fun r hr w => by
    simp only [Φ]
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow,
      mul_div_mul_left _ _ (by positivity)]
  have hGΦ : ∫ w : Vel, G ‖w‖ * Φ w ≤ exp 1 * (K / (1 + ‖v‖)) := by
    grw [← (hKv v).2, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun w => ?_) ((hKv v).1.const_mul _)
      (.of_forall fun w => ?_) <;> simp only [Pi.zero_apply, G, Φ, ite_mul, one_mul, zero_mul] <;>
      split_ifs with hw <;> try positivity
    rcases eq_or_ne w 0 with rfl | h0
    · simp
    rw [← exp_add, ← exp_add, exp_le_exp]
    have hn : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    linarith [mul_le_mul_of_nonneg_left (le_div_self (sq_nonneg ⟪v, w⟫)
      (pow_pos (norm_pos_iff.2 h0) 2) hn) hb.le]
  set IF := ∫ w : Vel, F ‖w‖
  set IG := ∫ w : Vel, G ‖w‖
  refine ⟨hF.mul_bdd (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun w => by simp; positivity), (eq_div_of_mul_eq hIG.ne' hp).trans_le ?_⟩
  calc _ ≤ exp 1 * (K / (1 + ‖v‖)) * IF / IG := by gcongr
    _ = exp 1 * K * IF / IG / (1 + ‖v‖) := by ring
    _ ≤ _ := by gcongr; linarith

lemma omaQuad (ϱ δ κ r p U W : ℝ) (hr : 0 < r) (hU : U = W + 2 * p + r ^ 2)
    (hδ : δ = (1 - ϱ ^ 2 - 32 * κ) / 4) (k0 : 0 < κ) (h0 : 0 < δ) :
    δ * r ^ 2 + (-(r ^ 2) / 4 - (U - W) ^ 2 / (4 * r ^ 2)) + κ * r ^ 2 + (ϱ * W / 2 - ϱ * U / 2) ≤
      -κ * r ^ 2 + -(κ * (p ^ 2 / r ^ 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t * r := ⟨p / r, (div_mul_cancel₀ _ hr.ne').symm⟩
  subst hU hδ
  rw [show (W + 2 * (t * r) + r ^ 2 - W) ^ 2 / (4 * r ^ 2) = (2 * t + r) ^ 2 / 4 by field_simp; ring,
    show (t * r) ^ 2 / r ^ 2 = t ^ 2 by field_simp]
  nlinarith [mul_nonneg (by nlinarith [sq_nonneg ϱ] : (0:ℝ) ≤ 1 - 2 * κ) (sq_nonneg (t + (1 + ϱ) * r / 2)),
    mul_nonneg k0.le (sq_nonneg (t + (1 + ϱ) * r)), mul_nonneg (mul_nonneg k0.le
      (by nlinarith [sq_nonneg (ϱ - 1)] : (0:ℝ) ≤ 6 - (1 + ϱ) ^ 2 / 2)) (sq_nonneg r)]

lemma omaWeight (θ ε : ℝ) (hθ : 0 ≤ θ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ u v : Vel,
    jpBr v ^ θ / jpBr u ^ θ ≤ K * exp (ε * ‖u - v‖ ^ 2) := by
  obtain ⟨η, hη0, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ η * (θ / 2) ≤ ε :=
    ⟨2 * ε / (θ + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩
  refine ⟨(2 / η) ^ (θ / 2) * exp ε, by positivity, fun u v => ?_⟩
  unfold jpBr
  rw [← div_rpow (by positivity) (by positivity), ← Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow,
    ← rpow_mul (by positivity)]
  calc _ = ((1 + ‖v‖ ^ 2) / (1 + ‖u‖ ^ 2)) ^ (θ / 2) := by ring_nf
    _ ≤ (2 / η * exp (η * (1 + ‖u - v‖ ^ 2))) ^ (θ / 2) := by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 * (1 + ‖u - v‖ ^ 2) ≤ 2 / η * exp (η * (1 + ‖u - v‖ ^ 2)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη0]
        linarith [add_one_le_exp (η * (1 + ‖u - v‖ ^ 2))]
      have t := norm_le_norm_add_norm_sub u v
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 1 + ‖u‖ ^ 2),
        mul_le_mul t t (norm_nonneg _) (by positivity), sq_nonneg (‖u‖ - ‖u - v‖),
        mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖u - v‖)]
    _ ≤ _ := by
      rw [mul_rpow (by positivity) (by positivity), ← exp_mul, mul_assoc ((2 / η) ^ (θ / 2)), ← exp_add]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hηθ (by positivity : (0:ℝ) ≤ 1 + ‖u - v‖ ^ 2)]

lemma omaPart2 (q₀ : ℝ) (hq : 0 < q₀) : ∃ Cν : ℝ, 0 < Cν ∧ ∀ v : Vel,
    0 < hardSphereNu q₀ v ∧ hardSphereNu q₀ v ≤ Cν * (1 + ‖v‖) := by
  have mpos : ∀ u, 0 < maxwellian u := fun u => by unfold maxwellian; positivity
  have hi : Integrable fun u : Vel => (1 + ‖u‖) * maxwellian u :=
    (((omaRad (1/2) (by norm_num) 0 (by norm_num)).add (omaRad (1/2) (by norm_num) 1
      (by norm_num))).const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).congr
      (.of_forall fun w => by simp [maxwellian]; ring_nf)
  have hi0 : 0 ≤ ∫ u : Vel, (1 + ‖u‖) * maxwellian u :=
    integral_nonneg fun u => mul_nonneg (by positivity) (mpos u).le
  refine ⟨2 * π * q₀ * (∫ u : Vel, (1 + ‖u‖) * maxwellian u) + 1, by positivity, fun v => ?_⟩
  have hd := hi.const_mul (2 * π * q₀ * (1 + ‖v‖))
  have hle : ∀ u : Vel, 2 * π * q₀ * ‖v - u‖ * maxwellian u ≤
      2 * π * q₀ * (1 + ‖v‖) * ((1 + ‖u‖) * maxwellian u) := fun u => by
    have : 0 ≤ 2 * π * q₀ * maxwellian u := (mul_pos (by positivity) (mpos u)).le
    nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le v u) this,
      mul_nonneg this (by positivity : (0:ℝ) ≤ ‖v‖ * ‖u‖ + 1)]
  have hc : Continuous fun u : Vel => 2 * π * q₀ * ‖v - u‖ * maxwellian u := by
    unfold maxwellian; fun_prop
  have hnn : ∀ u : Vel, 0 ≤ 2 * π * q₀ * ‖v - u‖ * maxwellian u := fun u =>
    mul_nonneg (by positivity) (mpos u).le
  have hint := hd.mono' hc.aestronglyMeasurable
    (.of_forall fun u => (Real.norm_of_nonneg (hnn u)).le.trans (hle u))
  obtain ⟨x, hx⟩ := exists_ne v
  exact ⟨integral_pos_of_integrable_nonneg_nonzero hc hint hnn (x := x)
    (by have := mpos x; have := norm_pos_iff.2 (sub_ne_zero.2 hx.symm); positivity),
    (integral_mono hint hd hle).trans (by rw [integral_const_mul]; nlinarith [norm_nonneg v])⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_01129.main := by
  intro k C₀ ϱ θ δ q₀ hC₀ _ _ hθ hδ0 hδ1 hq hmeas hgrad
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - 4 * δ - ϱ ^ 2) / 32 := ⟨_, rfl⟩
  have k0 : 0 < κ := by linarith
  obtain ⟨K, hK, hw⟩ := omaWeight θ κ hθ k0
  obtain ⟨C, hC, hI⟩ := omaMainI κ k0
  obtain ⟨D, hD, g⟩ := omaPart2 q₀ hq
  have pt : ∀ v u : Vel, u ≠ v → weightedIntegrand k δ ϱ θ v u ≤ C₀ * K * omaH κ v (u - v) := by
    intro v u huv
    have e := exp_le_exp.2 (omaQuad ϱ δ κ _ ⟪v, u - v⟫ (‖u‖ ^ 2) (‖v‖ ^ 2)
      (norm_pos_iff.2 (sub_ne_zero.2 huv)) (by rw [← norm_add_sq_real]; simp) (by linarith) k0 hδ0)
    simp only [exp_add] at e
    unfold weightedIntegrand omaH
    rw [mul_div_mul_comm, ← exp_sub]
    grw [hw u v, hgrad u v huv]
    linarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C₀ * K * (‖u - v‖ + ‖u - v‖⁻¹))]
  have key : ∀ v, Integrable (weightedIntegrand k δ ϱ θ v) ∧
      ∫ u, weightedIntegrand k δ ϱ θ v u ≤ C₀ * K * C / (1 + ‖v‖) := fun v => by
    have hae : ∀ᵐ u : Vel, u ≠ v := compl_mem_ae_iff.2 (measure_singleton v)
    have hdom := ((hI v).1.comp_sub_right v).const_mul (C₀ * K)
    have hint : Integrable (weightedIntegrand k δ ϱ θ v) := hdom.mono'
      (((by fun_prop : Measurable fun u : Vel => exp (δ * ‖u - v‖ ^ 2)).aestronglyMeasurable.mul
        (hmeas v).norm).mul (by unfold jpBr; fun_prop : Measurable _).aestronglyMeasurable)
      (by filter_upwards [hae] with u hu using
        (Real.norm_of_nonneg (by unfold weightedIntegrand jpBr; positivity)).le.trans (pt v u hu))
    refine ⟨hint, (integral_mono_ae hint hdom (by filter_upwards [hae] with u hu using pt v u hu)).trans ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self (omaH κ v) v, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hI v).2 (by positivity)
  refine ⟨⟨_, by positivity, key⟩, ⟨D, hD, g⟩, C₀ * K * C * D, by positivity,
    fun v => ⟨(key v).1, (key v).2.trans ?_⟩⟩
  rw [div_le_div_iff₀ (by positivity) (g v).1]
  nlinarith [(g v).2, mul_pos (mul_pos hC₀ hK) hC]

end
