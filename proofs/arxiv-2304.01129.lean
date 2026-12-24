import OMAStatements.S_arxiv_2304_01129
import Mathlib

namespace OMA_H_O
open MeasureTheory Real Set OMA.S_arxiv_2304_01129
open scoped RealInnerProductSpace

lemma rad (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : -3 < s) :
    Integrable (fun w : Vel => ‖w‖ ^ s * exp (-b * ‖w‖ ^ 2)) volume := by
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := fun r : ℝ => r ^ s * exp (-b * r ^ 2))]
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := s + 2) (by linarith)).integrableOn (s := Ioi 0)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx' : (0:ℝ) < x := hx
  have e : x ^ (s + 2) = x ^ s * x ^ 2 := by
    rw [rpow_add hx']; norm_num
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, e]
  norm_num
  ring

lemma polar_key (F : ℝ → ℝ) (Φ : Vel → ℝ) (h : ∀ r : ℝ, 0 < r → ∀ w, Φ (r • w) = Φ w) :
    ∫ w : Vel, F ‖w‖ * Φ w = (∫ s, Φ (s : Metric.sphere (0:Vel) 1) ∂(volume : Measure Vel).toSphere) *
      ∫ r : Ioi (0:ℝ), F r ∂(Measure.volumeIoiPow (Module.finrank ℝ Vel - 1)) := by
  calc
    ∫ w : Vel, F ‖w‖ * Φ w = ∫ x : ({(0 : Vel)}ᶜ : Set Vel), F ‖x.1‖ * Φ x.1 ∂((volume : Measure Vel).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : Vel ↦ F ‖x‖ * Φ x,
        MeasureTheory.restrict_compl_singleton]
    _ = ∫ x, Φ (x.1 : Vel) * F x.2 ∂(volume : Measure Vel).toSphere.prod
          (.volumeIoiPow (Module.finrank ℝ Vel - 1)) := by
      rw [← (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx : 0 < ‖(x : Vel)‖ := norm_pos_iff.2 x.2
      have := h _ (inv_pos.2 hx) x.1
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, this]
      ring
    _ = _ := integral_prod_mul (fun s : Metric.sphere (0:Vel) 1 => Φ s) (fun r : Ioi (0:ℝ) => F r)

lemma polar (F G : ℝ → ℝ) (Φ : Vel → ℝ) (h : ∀ r : ℝ, 0 < r → ∀ w, Φ (r • w) = Φ w) :
    (∫ w : Vel, F ‖w‖ * Φ w) * (∫ w : Vel, G ‖w‖) = (∫ w : Vel, G ‖w‖ * Φ w) * (∫ w : Vel, F ‖w‖) := by
  have h1 := polar_key F (fun _ => 1) (fun _ _ _ => rfl)
  have h2 := polar_key G (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h1 h2
  rw [h1, h2, polar_key F Φ h, polar_key G Φ h]
  ring

lemma exB (v : Vel) : ∃ b : OrthonormalBasis (Fin 3) ℝ Vel, v = ‖v‖ • b 0 := by
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.basisFun _ _, by simp [hv]⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Vel)
      (ι := Fin 3) (by simp) (v := fun _ => ‖v‖⁻¹ • v) (s := {0}) (by
        constructor
        · intro i
          simp [Set.domRestrict, norm_smul, hn]
        · intro i j hij
          exact absurd (Subsingleton.elim i j) hij)
    refine ⟨b, ?_⟩
    rw [hb 0 rfl, smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma gauss (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ v : Vel,
    Integrable (fun w : Vel => exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2))) volume ∧
    ∫ w : Vel, exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2)) ≤ K / (1 + ‖v‖) := by
  refine ⟨√(2 * π * (1 + 1 / c)) * (√π * √π), by positivity, fun v => ?_⟩
  obtain ⟨b, hb⟩ := exB v
  set V := ‖v‖ with hV
  have hV0 : 0 ≤ V := norm_nonneg v
  let β : Fin 3 → ℝ := ![1 + c * V ^ 2, 1, 1]
  have hβ : ∀ i, 0 < β i := by
    intro i
    fin_cases i
    · show 0 < 1 + c * V ^ 2
      positivity
    · exact one_pos
    · exact one_pos
  let g : (Fin 3 → ℝ) → ℝ := fun z => ∏ i, exp (-β i * z i ^ 2)
  have hg : Integrable g volume :=
    Integrable.fintype_prod (f := fun i (x : ℝ) => exp (-β i * x ^ 2))
      (fun i => integrable_exp_neg_mul_sq (hβ i))
  have mp : MeasurePreserving (fun w : Vel => WithLp.ofLp (b.repr w)) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp b.repr.measurePreserving
  have me : MeasurableEmbedding (fun w : Vel => WithLp.ofLp (b.repr w)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding.comp
      b.repr.toHomeomorph.measurableEmbedding
  have he : (fun w : Vel => exp (-‖w‖ ^ 2) * exp (-(c * ⟪v, w⟫ ^ 2))) =
      fun w => g (WithLp.ofLp (b.repr w)) := by
    funext w
    have h1 : ‖w‖ ^ 2 = ∑ i, (b.repr w i) ^ 2 := by
      rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
      simp
    have h2 : ⟪v, w⟫ = V * b.repr w 0 := by
      rw [b.repr_apply_apply]
      conv_lhs => rw [hb]
      rw [real_inner_smul_left]
    simp only [g]
    rw [← exp_sum, ← exp_add, h1, h2]
    congr 1
    simp [Fin.sum_univ_three, β]
    ring
  rw [he]
  refine ⟨(mp.integrable_comp_emb me).2 hg, ?_⟩
  rw [mp.integral_comp me g]
  have hi : ∫ z, g z = √(π / (1 + c * V ^ 2)) * (√π * √π) := by
    simp only [g]
    rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => exp (-β i * x ^ 2))]
    simp only [integral_gaussian, Fin.prod_univ_three]
    simp [β, mul_assoc]
  rw [hi, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (1 + V) ^ 2 ≤ 2 * ((1 + 1 / c) * (1 + c * V ^ 2)) := by
    have : (1 + 1 / c) * (1 + c * V ^ 2) = 1 + c * V ^ 2 + 1 / c + V ^ 2 := by
      field_simp
      ring
    rw [this]
    have h4 : 0 < 1 / c := by positivity
    have h5 : 0 ≤ c * V ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - V)]
  nlinarith [mul_le_mul_of_nonneg_left h3 pi_pos.le]

noncomputable def H (b c : ℝ) (v w : Vel) : ℝ :=
  ((‖w‖ + ‖w‖⁻¹) * exp (-b * ‖w‖ ^ 2)) * exp (-(c * (⟪v, w⟫ ^ 2 / ‖w‖ ^ 2)))

lemma mainI (b c : ℝ) (hb : 0 < b) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vel,
    Integrable (H b c v) volume ∧ ∫ w, H b c v w ≤ C / (1 + ‖v‖) := by
  obtain ⟨K, hK, hKv⟩ := gauss c hc
  let F : ℝ → ℝ := fun r => (r + r⁻¹) * exp (-b * r ^ 2)
  let G : ℝ → ℝ := fun r => if r < 1 then 1 else 0
  have hF : Integrable (fun w : Vel => F ‖w‖) volume := by
    refine ((rad b hb 1 (by norm_num)).add (rad b hb (-1) (by norm_num))).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, F, rpow_one, rpow_neg_one]
    ring
  have hIF : 0 ≤ ∫ w : Vel, F ‖w‖ := integral_nonneg fun w => by
    simp only [F]; positivity
  have hIG : 0 < ∫ w : Vel, G ‖w‖ := by
    have : (fun w : Vel => G ‖w‖) = (Metric.ball (0:Vel) 1).indicator (fun _ => (1:ℝ)) := by
      funext w
      simp [G, Set.indicator]
    rw [this, integral_indicator Metric.isOpen_ball.measurableSet]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set IF := ∫ w : Vel, F ‖w‖
  set IG := ∫ w : Vel, G ‖w‖
  refine ⟨exp 1 * K * IF / IG + 1, by positivity, fun v => ?_⟩
  let Φ : Vel → ℝ := fun w => exp (-(c * (⟪v, w⟫ ^ 2 / ‖w‖ ^ 2)))
  have hΦm : Measurable Φ := by
    simp only [Φ]
    have h1 : Measurable fun w : Vel => ⟪v, w⟫ := (continuous_const.inner continuous_id).measurable
    have h2 : Measurable fun w : Vel => ‖w‖ := measurable_norm
    exact (((h1.pow_const 2).div (h2.pow_const 2)).const_mul c).neg.exp
  have hΦ1 : ∀ w, Φ w ≤ 1 := fun w => by
    simp only [Φ]
    rw [exp_le_one_iff]
    have : 0 ≤ c * (⟪v, w⟫ ^ 2 / ‖w‖ ^ 2) := by positivity
    linarith
  have hΦ0 : ∀ w, 0 < Φ w := fun w => exp_pos _
  have hhom : ∀ r : ℝ, 0 < r → ∀ w, Φ (r • w) = Φ w := by
    intro r hr w
    simp only [Φ]
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow,
      mul_div_mul_left _ _ (by positivity)]
  have hHe : H b c v = fun w => F ‖w‖ * Φ w := rfl
  have hint : Integrable (H b c v) volume := by
    rw [hHe]
    refine hF.mono (hF.aestronglyMeasurable.mul hΦm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hΦ0 w).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (hΦ1 w)
  refine ⟨hint, ?_⟩
  have hp := polar F G Φ hhom
  have hGΦ : ∫ w : Vel, G ‖w‖ * Φ w ≤ exp 1 * (K / (1 + ‖v‖)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hKv v).2 (exp_pos 1).le)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => ?_)
      ((hKv v).1.const_mul _) (Filter.Eventually.of_forall fun w => ?_)
    · simp only [G, Pi.zero_apply]
      split_ifs
      · simpa using (hΦ0 w).le
      · simp
    · simp only [G]
      split_ifs with hw
      · rw [one_mul, ← mul_assoc, ← exp_add]
        have hn : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        have h1 : 1 ≤ exp (1 + -‖w‖ ^ 2) := one_le_exp (by linarith)
        have h2 : Φ w ≤ exp (-(c * ⟪v, w⟫ ^ 2)) := by
          simp only [Φ]
          rw [exp_le_exp, neg_le_neg_iff]
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          by_cases h0 : w = 0
          · simp [h0]
          · have : 0 < ‖w‖ := norm_pos_iff.2 h0
            rw [le_div_iff₀ (by positivity)]
            exact mul_le_of_le_one_right (sq_nonneg _) hn
        exact h2.trans (le_mul_of_one_le_left (exp_pos _).le h1)
      · rw [zero_mul]; positivity
  have h1 : ∫ w, H b c v w = (∫ w : Vel, G ‖w‖ * Φ w) * IF / IG := by
    rw [eq_div_iff hIG.ne', hHe]
    exact hp
  have hv : 0 < 1 + ‖v‖ := by positivity
  rw [h1]
  calc (∫ w : Vel, G ‖w‖ * Φ w) * IF / IG ≤ exp 1 * (K / (1 + ‖v‖)) * IF / IG := by gcongr
    _ = (exp 1 * K * IF / IG) / (1 + ‖v‖) := by ring
    _ ≤ _ := by gcongr; linarith

lemma quad (ϱ δ a r : ℝ) (h1 : δ < (1 - ϱ ^ 2) / 4) (h0 : 0 < δ) :
    δ * r ^ 2 - r ^ 2 / 4 - a ^ 2 / 4 - ϱ * (a * r) / 2 ≤
      -((1 - 4 * δ - ϱ ^ 2) / 2 / 8) * r ^ 2 - (1 - 4 * δ - ϱ ^ 2) / 2 / 16 * (a - r) ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - 4 * δ - ϱ ^ 2) / 2 := ⟨_, rfl⟩
  rw [← hκ]
  have k0 : 0 < κ := by linarith
  have k1 : 0 < 1 - κ := by nlinarith [sq_nonneg ϱ]
  have e : (1 - κ) * (1 - 4 * δ - κ) - ϱ ^ 2 = κ ^ 2 + 4 * δ * κ := by
    have : ϱ ^ 2 = 1 - 4 * δ - 2 * κ := by linarith
    rw [this]; ring
  have X : 0 ≤ (1 - κ) * a ^ 2 + 2 * ϱ * (a * r) + (1 - 4 * δ - κ) * r ^ 2 := by
    refine nonneg_of_mul_nonneg_right (a := 1 - κ) ?_ k1
    have : (1 - κ) * ((1 - κ) * a ^ 2 + 2 * ϱ * (a * r) + (1 - 4 * δ - κ) * r ^ 2) =
        ((1 - κ) * a + ϱ * r) ^ 2 + ((1 - κ) * (1 - 4 * δ - κ) - ϱ ^ 2) * r ^ 2 := by ring
    rw [this, e]
    positivity
  nlinarith [mul_nonneg k0.le (sq_nonneg (a + r))]

lemma weight (θ ε : ℝ) (hθ : 0 ≤ θ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ u v : Vel,
    (jpBr v) ^ θ / (jpBr u) ^ θ ≤ K * exp (ε * ‖u - v‖ ^ 2) := by
  obtain ⟨η, hη⟩ : ∃ η, η = 2 * ε / (θ + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηθ : η * (θ / 2) ≤ ε := by
    have : η * (θ + 1) = 2 * ε := by rw [hη]; field_simp
    nlinarith
  refine ⟨(2 / η) ^ (θ / 2) * exp ε, by positivity, fun u v => ?_⟩
  have hu : 0 < jpBr u := Real.sqrt_pos.2 (by positivity)
  have hv : 0 < jpBr v := Real.sqrt_pos.2 (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + ‖u - v‖ ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  rw [← div_rpow hv.le hu.le]
  have h1 : jpBr v / jpBr u ≤ √(2 * y) := by
    rw [jpBr, jpBr, ← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity), hy]
    have t : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
      have := norm_sub_le u (u - v)
      simpa using this
    have t2 : ‖v‖ ^ 2 ≤ (‖u‖ + ‖u - v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith [sq_nonneg (‖u‖ - ‖u - v‖), mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖u - v‖)]
  have h2 : 2 * y ≤ (2 / η) * exp (η * y) := by
    have : η * y ≤ exp (η * y) := by linarith [add_one_le_exp (η * y)]
    calc 2 * y = (2 / η) * (η * y) := by field_simp
      _ ≤ _ := by gcongr
  calc (jpBr v / jpBr u) ^ θ ≤ (√(2 * y)) ^ θ := rpow_le_rpow (by positivity) h1 hθ
    _ = (2 * y) ^ (θ / 2) := by
      rw [Real.sqrt_eq_rpow, ← rpow_mul (by positivity)]; congr 1; ring
    _ ≤ ((2 / η) * exp (η * y)) ^ (θ / 2) := rpow_le_rpow (by positivity) h2 (by positivity)
    _ = (2 / η) ^ (θ / 2) * exp (η * (θ / 2) * y) := by
      rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]; congr 2; ring
    _ ≤ (2 / η) ^ (θ / 2) * exp (ε * y) := by gcongr
    _ = _ := by rw [hy, mul_assoc, ← exp_add]; congr 2; ring

lemma part1 (k : Vel → Vel → ℝ) (C₀ ϱ θ δ : ℝ) (hC₀ : 0 < C₀) (hθ : 0 ≤ θ)
    (hδ0 : 0 < δ) (hδ1 : δ < (1 - ϱ ^ 2) / 4)
    (hmeas : ∀ v : Vel, AEStronglyMeasurable (fun u : Vel => k u v) volume)
    (hgrad : ∀ u v : Vel, u ≠ v →
        |k u v| ≤ C₀ * (‖u - v‖ + ‖u - v‖⁻¹) *
          exp (-(‖u - v‖ ^ 2) / 4 - (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 / (4 * ‖u - v‖ ^ 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vel,
        Integrable (weightedIntegrand k δ ϱ θ v) volume ∧
        ∫ u : Vel, weightedIntegrand k δ ϱ θ v u ≤ C / (1 + ‖v‖) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - 4 * δ - ϱ ^ 2) / 2 := ⟨_, rfl⟩
  have k0 : 0 < κ := by linarith
  obtain ⟨K, hK, hw⟩ := weight θ (κ / 16) hθ (by positivity)
  obtain ⟨C, hC, hI⟩ := mainI (κ / 16) (κ / 4) (by positivity) (by positivity)
  have jpos : ∀ u, 0 < jpBr u := fun u => Real.sqrt_pos.2 (by positivity)
  have pt : ∀ v u : Vel, u ≠ v →
      weightedIntegrand k δ ϱ θ v u ≤ (C₀ * K) * H (κ / 16) (κ / 4) v (u - v) := by
    intro v u huv
    have hr : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
    have hu : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u - v⟫ + ‖u - v‖ ^ 2 := by
      rw [← norm_add_sq_real]; simp
    have g := hgrad u v huv
    have w := hw u v
    unfold weightedIntegrand H
    obtain ⟨r, hrr⟩ : ∃ r, r = ‖u - v‖ := ⟨_, rfl⟩
    obtain ⟨p, hpp⟩ : ∃ p, p = ⟪v, u - v⟫ := ⟨_, rfl⟩
    rw [← hrr] at hr g w hu ⊢
    rw [← hpp] at hu ⊢
    have q := quad ϱ δ (r + 2 * p / r) r hδ1 hδ0
    rw [← hκ] at q
    have a1 : (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 / (4 * r ^ 2) = (r + 2 * p / r) ^ 2 / 4 := by
      rw [hu]; field_simp; ring
    have a2 : (r + 2 * p / r) * r = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
      rw [hu]; field_simp; ring
    have a3 : (r + 2 * p / r - r) ^ 2 = 4 * (p ^ 2 / r ^ 2) := by
      field_simp; ring
    rw [a2, a3] at q
    rw [a1] at g
    have hE : exp (δ * r ^ 2) * exp (-(r ^ 2) / 4 - (r + 2 * p / r) ^ 2 / 4) *
        (exp (ϱ * ‖v‖ ^ 2 / 2) / exp (ϱ * ‖u‖ ^ 2 / 2)) * exp (κ / 16 * r ^ 2) ≤
        exp (-(κ / 16) * r ^ 2) * exp (-(κ / 4 * (p ^ 2 / r ^ 2))) := by
      rw [← exp_sub, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith
    calc exp (δ * r ^ 2) * |k u v| *
          (jpBr v ^ θ * exp (ϱ * ‖v‖ ^ 2 / 2) / (jpBr u ^ θ * exp (ϱ * ‖u‖ ^ 2 / 2)))
        = exp (δ * r ^ 2) * |k u v| * ((jpBr v ^ θ / jpBr u ^ θ) *
          (exp (ϱ * ‖v‖ ^ 2 / 2) / exp (ϱ * ‖u‖ ^ 2 / 2))) := by rw [mul_div_mul_comm]
      _ ≤ exp (δ * r ^ 2) * (C₀ * (r + r⁻¹) * exp (-(r ^ 2) / 4 - (r + 2 * p / r) ^ 2 / 4)) *
          ((K * exp (κ / 16 * r ^ 2)) * (exp (ϱ * ‖v‖ ^ 2 / 2) / exp (ϱ * ‖u‖ ^ 2 / 2))) := by
        have := jpos u
        have := jpos v
        gcongr
      _ = (C₀ * K * (r + r⁻¹)) * (exp (δ * r ^ 2) * exp (-(r ^ 2) / 4 - (r + 2 * p / r) ^ 2 / 4) *
        (exp (ϱ * ‖v‖ ^ 2 / 2) / exp (ϱ * ‖u‖ ^ 2 / 2)) * exp (κ / 16 * r ^ 2)) := by ring
      _ ≤ (C₀ * K * (r + r⁻¹)) * (exp (-(κ / 16) * r ^ 2) * exp (-(κ / 4 * (p ^ 2 / r ^ 2)))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  refine ⟨C₀ * K * C, by positivity, fun v => ?_⟩
  have hae : ∀ᵐ u : Vel, u ≠ v := compl_mem_ae_iff.2 (measure_singleton v)
  have hdom : Integrable (fun u => (C₀ * K) * H (κ / 16) (κ / 4) v (u - v)) volume :=
    ((hI v).1.comp_sub_right v).const_mul _
  have jc : Continuous jpBr := by unfold jpBr; fun_prop
  have hwm : Continuous fun u : Vel =>
      ((jpBr v) ^ θ * exp (ϱ * ‖v‖ ^ 2 / 2)) / ((jpBr u) ^ θ * exp (ϱ * ‖u‖ ^ 2 / 2)) := by
    refine continuous_const.div ((jc.rpow_const fun _ => Or.inr hθ).mul (by fun_prop)) fun u => ?_
    have := jpos u
    positivity
  have hm : AEStronglyMeasurable (weightedIntegrand k δ ϱ θ v) volume := by
    have h1 : Continuous fun u : Vel => exp (δ * ‖u - v‖ ^ 2) := by fun_prop
    exact (h1.aestronglyMeasurable.mul (hmeas v).norm).mul hwm.aestronglyMeasurable
  have hint : Integrable (weightedIntegrand k δ ϱ θ v) volume := by
    refine hdom.mono' hm ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_of_nonneg]
    · exact pt v u hu
    · unfold weightedIntegrand
      have := jpos u
      have := jpos v
      positivity
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ u, (C₀ * K) * H (κ / 16) (κ / 4) v (u - v) :=
        integral_mono_ae hint hdom (by filter_upwards [hae] with u hu using pt v u hu)
    _ = (C₀ * K) * ∫ u, H (κ / 16) (κ / 4) v u := by
        rw [integral_const_mul, integral_sub_right_eq_self (H (κ / 16) (κ / 4) v) v]
    _ ≤ (C₀ * K) * (C / (1 + ‖v‖)) := mul_le_mul_of_nonneg_left (hI v).2 (by positivity)
    _ = _ := by ring

lemma part2 (q₀ : ℝ) (hq : 0 < q₀) : ∃ Cν : ℝ, 0 < Cν ∧ ∀ v : Vel,
        0 < hardSphereNu q₀ v ∧ hardSphereNu q₀ v ≤ Cν * (1 + ‖v‖) := by
  have mpos : ∀ u, 0 < maxwellian u := fun u => by unfold maxwellian; positivity
  have mc : Continuous maxwellian := by unfold maxwellian; fun_prop
  have hi : Integrable (fun u : Vel => (1 + ‖u‖) * maxwellian u) volume := by
    refine (((rad (1/2) (by norm_num) 0 (by norm_num)).add
      (rad (1/2) (by norm_num) 1 (by norm_num))).const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).congr
      (Filter.Eventually.of_forall fun w => ?_)
    have : -(‖w‖ ^ 2) / 2 = -(1/2) * ‖w‖ ^ 2 := by ring
    simp only [Pi.add_apply, rpow_one, rpow_zero, maxwellian, this]
    ring
  have hi0 : 0 ≤ ∫ u : Vel, (1 + ‖u‖) * maxwellian u :=
    integral_nonneg fun u => mul_nonneg (by positivity) (mpos u).le
  refine ⟨2 * π * q₀ * (∫ u : Vel, (1 + ‖u‖) * maxwellian u) + 1, by positivity, fun v => ?_⟩
  have hd := hi.const_mul (2 * π * q₀ * (1 + ‖v‖))
  have hle : ∀ u : Vel, (2 * π * q₀ * ‖v - u‖) * maxwellian u ≤
      2 * π * q₀ * (1 + ‖v‖) * ((1 + ‖u‖) * maxwellian u) := by
    intro u
    have h1 : ‖v - u‖ ≤ (1 + ‖v‖) * (1 + ‖u‖) := by
      nlinarith [norm_sub_le v u, mul_nonneg (norm_nonneg v) (norm_nonneg u)]
    have := mpos u
    calc _ ≤ (2 * π * q₀ * ((1 + ‖v‖) * (1 + ‖u‖))) * maxwellian u := by gcongr
      _ = _ := by ring
  have hc : Continuous fun u : Vel => (2 * π * q₀ * ‖v - u‖) * maxwellian u := by fun_prop
  have hnn : ∀ u : Vel, 0 ≤ (2 * π * q₀ * ‖v - u‖) * maxwellian u := fun u =>
    mul_nonneg (by positivity) (mpos u).le
  have hint : Integrable (fun u : Vel => (2 * π * q₀ * ‖v - u‖) * maxwellian u) volume :=
    hd.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (hnn u)]; exact hle u)
  constructor
  · obtain ⟨x, hx⟩ := exists_ne v
    refine integral_pos_of_integrable_nonneg_nonzero (x := x) hc hint hnn ?_
    have h1 : 0 < ‖v - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.symm)
    have := mpos x
    positivity
  · have h := integral_mono hint hd hle
    rw [integral_const_mul] at h
    unfold hardSphereNu
    nlinarith [norm_nonneg v]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_01129.main := by
  intro k C₀ ϱ θ δ q₀ hC₀ _ _ hθ hδ0 hδ1 hq hmeas hgrad
  have h1 := OMA_H_O.part1 k C₀ ϱ θ δ hC₀ hθ hδ0 hδ1 hmeas hgrad
  have h2 := OMA_H_O.part2 q₀ hq
  refine ⟨h1, h2, ?_⟩
  obtain ⟨C, hC, h⟩ := h1
  obtain ⟨D, hD, g⟩ := h2
  refine ⟨C * D, by positivity, fun v => ⟨(h v).1, (h v).2.trans ?_⟩⟩
  rw [div_le_div_iff₀ (by positivity) (g v).1]
  have := mul_le_mul_of_nonneg_left (g v).2 hC.le
  linarith
