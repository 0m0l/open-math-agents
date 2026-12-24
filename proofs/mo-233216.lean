import OMAStatements.S_mo_233216
import Mathlib

-- Problem: mo-233216
-- Upstream: https://mathoverflow.net/questions/233216
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_233216
open MeasureTheory Set OMA.S_mo_233216 MvPolynomial

abbrev E := ℝ × (ℝ × ℝ)

noncomputable def equiv : E ≃L[ℝ] (Fin 3 → ℝ) :=
  (show E ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun x => ![x.1, x.2.1, x.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := by intro x; rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro c x; funext i; fin_cases i <;> rfl }).toContinuousLinearEquiv

noncomputable def form (t : ℝ) : Form 3 2 :=
  ⟨X 0 ^ 2 + X 1 ^ 2 + C t * X 2 ^ 2, by
    exact ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add
      ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2) |>.add
      ((isHomogeneous_C (Fin 3) t).mul ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2))⟩

def q (t : ℝ) (x : E) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 + t * x.2.2 ^ 2

lemma eval_form (t : ℝ) (x : E) :
    MvPolynomial.eval (equiv x) (form t).val = q t x := by
  simp [form, q, equiv]
  rfl

lemma continuous_form : @Continuous ℝ (Form 3 2) _ (coeffTopology 3 2) form := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous (fun t : ℝ => MvPolynomial.coeff d
    (X 0 ^ 2 + X 1 ^ 2 + C t * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ))
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  fun_prop

lemma q_nonneg {t : ℝ} (ht : 0 ≤ t) (x : E) : 0 ≤ q t x := by
  unfold q
  positivity

lemma measurable_q (t : ℝ) : Measurable (q t) := by
  unfold q
  fun_prop

lemma measurable_inv (t s : ℝ) : Measurable (fun x : E => |q t x| ^ (-s)) :=
  by unfold q; fun_prop

lemma ae_coords : ∀ᵐ x : E ∂volume, x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 := by
  have h₁ : (volume : Measure E) ({0} ×ˢ (univ : Set (ℝ × ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have h₂ : (volume : Measure E) (univ ×ˢ ({0} ×ˢ (univ : Set ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  have h₃ : (volume : Measure E) (univ ×ˢ ((univ : Set ℝ) ×ˢ {0})) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  have a₁ : ∀ᵐ x : E ∂volume, x.1 ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ h₁
    intro x hx
    have h : x.1 = 0 := by simpa using hx
    simp [h]
  have a₂ : ∀ᵐ x : E ∂volume, x.2.1 ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ h₂
    intro x hx
    have h : x.2.1 = 0 := by simpa using hx
    simp [h]
  have a₃ : ∀ᵐ x : E ∂volume, x.2.2 ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ h₃
    intro x hx
    have h : x.2.2 = 0 := by simpa using hx
    simp [h]
  filter_upwards [a₁, a₂, a₃] with x hx hy hz
  exact ⟨hx, hy, hz⟩

lemma null_zero {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    (volume : Measure E) (Metric.ball 0 r ∩ q t ⁻¹' {0}) = 0 := by
  apply measure_mono_null (t := {0} ×ˢ univ)
  · intro x hx
    have hz : q t x = 0 := hx.2
    have h : x.1 = 0 := by
      unfold q at hz
      nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, mul_nonneg ht (sq_nonneg x.2.2)]
    simpa using h
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp

lemma abs_integrable (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => |x| ^ a) (Icc (-1) 1) volume := by
  have h : IntervalIntegrable (fun x : ℝ => |x| ^ a) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have h0 : IntegrableOn (fun x : ℝ => x ^ a) (Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)
    refine h0.congr_fun (fun x hx => ?_) measurableSet_Icc
    simp [abs_of_nonneg hx.1]
  have h' : IntervalIntegrable (fun x : ℝ => |x| ^ a) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa using h.symm
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact h'.trans h

def cube : Set E := Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)

lemma ball_subset_cube : Metric.ball (0 : E) 1 ⊆ cube := by
  intro x hx
  have h : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at h
  simp only [Real.norm_eq_abs, abs_lt] at h
  exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.1.le, h.2.1.2.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩

lemma prod_integrable (a b c : ℝ) (ha : -1 < a) (hb : -1 < b) (hc : -1 < c) :
    IntegrableOn (fun x : E => |x.1| ^ a * (|x.2.1| ^ b * |x.2.2| ^ c)) cube volume := by
  have h := (abs_integrable a ha).integrable.mul_prod
    ((abs_integrable b hb).integrable.mul_prod (abs_integrable c hc).integrable)
  simpa only [IntegrableOn, cube, Measure.volume_eq_prod, Measure.prod_restrict] using h

lemma bound_sq {x Q a : ℝ} (hx : x ≠ 0) (hQ : x ^ 2 ≤ Q) (ha : 0 ≤ a) :
    Q ^ (-a) ≤ |x| ^ (-2*a) := by
  have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  calc
    Q ^ (-a) ≤ (x ^ 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos hpos hQ (neg_nonpos.mpr ha)
    _ = |x| ^ (-2*a) := by
      rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1
      norm_num

lemma base_integrable {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    admissible volume (q 0) s := by
  refine ⟨hs, 1, zero_lt_one, null_zero (by norm_num) 1, ?_⟩
  apply IntegrableOn.mono_set _ ball_subset_cube
  apply (prod_integrable (-s) (-s) 0 (by linarith) (by linarith) (by norm_num)).mono'
    (measurable_inv 0 s).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ae_coords] with x hx
  have h₁ : x.1 ^ 2 ≤ q 0 x := by unfold q; nlinarith [sq_nonneg x.2.1]
  have h₂ : x.2.1 ^ 2 ≤ q 0 x := by unfold q; nlinarith [sq_nonneg x.1]
  have hq : 0 < q 0 x := (sq_pos_of_ne_zero hx.1).trans_le h₁
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_pos hq]
  nth_rw 1 [← show -(s/2) + -(s/2) = -s by ring, Real.rpow_add hq]
  rw [Real.rpow_zero, mul_one]
  have hA := bound_sq hx.1 h₁ (show 0 ≤ s/2 by positivity)
  have hB := bound_sq hx.2.1 h₂ (show 0 ≤ s/2 by positivity)
  rw [show -2 * (s/2) = -s by ring] at hA hB
  exact mul_le_mul hA hB (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma perturbed_integrable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    admissible volume (q t) (6/5) := by
  refine ⟨by norm_num, 1, zero_lt_one, null_zero ht.le 1, ?_⟩
  apply IntegrableOn.mono_set _ ball_subset_cube
  apply ((prod_integrable (-4/5) (-4/5) (-4/5)
    (by norm_num) (by norm_num) (by norm_num)).const_mul (t ^ (-(6/5 : ℝ)))).mono'
    (measurable_inv t (6/5)).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ae_coords] with x hx
  have h₁ : x.1 ^ 2 ≤ q t x / t := by
    apply (le_div_iff₀ ht).2
    unfold q
    nlinarith [sq_nonneg x.2.1, mul_nonneg ht.le (sq_nonneg x.2.2),
      mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg x.1)]
  have h₂ : x.2.1 ^ 2 ≤ q t x / t := by
    apply (le_div_iff₀ ht).2
    unfold q
    nlinarith [sq_nonneg x.1, mul_nonneg ht.le (sq_nonneg x.2.2),
      mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg x.2.1)]
  have h₃ : x.2.2 ^ 2 ≤ q t x / t := by
    apply (le_div_iff₀ ht).2
    unfold q
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
  have hpos : 0 < q t x / t := (sq_pos_of_ne_zero hx.1).trans_le h₁
  have hq : 0 < q t x := (div_pos_iff_of_pos_right ht).mp hpos
  have ha := bound_sq hx.1 h₁ (show 0 ≤ (2/5 : ℝ) by norm_num)
  have hb := bound_sq hx.2.1 h₂ (show 0 ≤ (2/5 : ℝ) by norm_num)
  have hc := bound_sq hx.2.2 h₃ (show 0 ≤ (2/5 : ℝ) by norm_num)
  rw [show -2 * (2/5 : ℝ) = -4/5 by ring] at ha hb hc
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hq,
    show q t x = t * (q t x / t) by field_simp, Real.mul_rpow ht.le hpos.le]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  rw [show -(6/5 : ℝ) = -(2/5) + (-(2/5) + -(2/5)) by ring,
    Real.rpow_add hpos, Real.rpow_add hpos]
  exact mul_le_mul ha (mul_le_mul hb hc (Real.rpow_nonneg hpos.le _)
    (Real.rpow_nonneg (abs_nonneg _) _)) (mul_nonneg (Real.rpow_nonneg hpos.le _)
    (Real.rpow_nonneg hpos.le _)) (Real.rpow_nonneg (abs_nonneg _) _)

noncomputable abbrev nu (R : ℝ) : Measure ℝ := volume.restrict (Ioo 0 R)

noncomputable def lower (x : E) : ℝ :=
  if x.2.1 ∈ Ioo 0 x.1 then (2 * x.1 ^ 2)⁻¹ else 0

lemma lower_measurable : Measurable lower := by
  unfold lower
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
  · fun_prop
  · fun_prop

lemma lower_integral {R x : ℝ} (hx : x ∈ Ioo 0 R) :
    (∫ z : ℝ × ℝ, lower (x,z) ∂(nu R).prod (nu R)) = (R/2) * x⁻¹ := by
  have h : (fun z : ℝ × ℝ => lower (x,z)) =
      fun z => (Ioo 0 x).indicator (fun _ => (2 * x ^ 2)⁻¹) z.1 := by
    funext z
    simp [lower, Set.indicator]
  rw [h, integral_fun_fst, integral_indicator measurableSet_Ioo]
  unfold nu
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hx.2.le),
    setIntegral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (hx.1.trans hx.2).le, ENNReal.toReal_ofReal hx.1.le, smul_eq_mul]
  field_simp

lemma no_large {s : ℝ} (hs : 1 ≤ s) : ¬ admissible volume (q 0) s := by
  rintro ⟨_, r, hr, _, hi⟩
  let R := min r (1/2)
  have hR : 0 < R := lt_min hr (by norm_num)
  have hRr : R ≤ r := min_le_left _ _
  have hR1 : R ≤ 1/2 := min_le_right _ _
  let S : Set E := Ioo 0 R ×ˢ (Ioo 0 R ×ˢ Ioo 0 R)
  have hsub : S ⊆ Metric.ball (0 : E) r := by
    intro x hx
    have h1 : x.1 ∈ Ioo 0 R := hx.1
    have h2 : x.2.1 ∈ Ioo 0 R := hx.2.1
    have h3 : x.2.2 ∈ Ioo 0 R := hx.2.2
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      abs_of_pos h1.1, abs_of_pos h2.1, abs_of_pos h3.1]
    exact ⟨h1.2.trans_le hRr, h2.2.trans_le hRr, h3.2.trans_le hRr⟩
  have hL : IntegrableOn lower S volume := by
    apply (hi.mono_set hsub).mono' lower_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo) :
      MeasurableSet S)] with x hx
    have h1 : x.1 ∈ Ioo 0 R := hx.1
    have h2 : x.2.1 ∈ Ioo 0 R := hx.2.1
    have hq : 0 < q 0 x := by
      unfold q
      have := sq_pos_of_pos h1.1
      nlinarith [sq_nonneg x.2.1]
    have hq1 : q 0 x ≤ 1 := by
      unfold q
      have h11 : x.1 ≤ 1/2 := h1.2.le.trans hR1
      have h22 : x.2.1 ≤ 1/2 := h2.2.le.trans hR1
      nlinarith [mul_nonneg h1.1.le (sub_nonneg.mpr h11),
        mul_nonneg h2.1.le (sub_nonneg.mpr h22)]
    rw [abs_of_pos hq]
    unfold lower
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * x.1 ^ 2)⁻¹)]
      calc
        (2 * x.1 ^ 2)⁻¹ ≤ (q 0 x)⁻¹ := by
          apply inv_anti₀ hq
          unfold q
          nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (add_nonneg h1.1.le h.1.le)]
        _ = q 0 x ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ q 0 x ^ (-s) := Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
    · simp [Real.rpow_nonneg hq.le]
  have hL' : Integrable lower ((nu R).prod ((nu R).prod (nu R))) := by
    simpa only [IntegrableOn, S, nu, Measure.volume_eq_prod, Measure.prod_restrict] using hL
  have hInt := hL'.integral_prod_left
  have hInt' := hInt.const_mul ((R/2)⁻¹)
  have hbad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 R) volume := by
    apply (integrable_congr (μ := nu R) (f := fun x => (R/2)⁻¹ *
      ∫ z : ℝ × ℝ, lower (x,z) ∂(nu R).prod (nu R)) (g := fun x => x ^ (-1 : ℝ)) ?_).mp hInt'
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 R) measurableSet_Ioo] with x hx
    rw [lower_integral hx, ← mul_assoc, inv_mul_cancel₀ (by positivity : R/2 ≠ 0),
      one_mul, Real.rpow_neg_one]
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hbad
  linarith

lemma base_lub : IsLUB {s | admissible volume (q 0) s} 1 := by
  constructor
  · intro s hs
    by_contra! hh
    exact no_large hh.le hs
  · intro b hb
    by_contra! hh
    let s : ℝ := (max 0 b + 1)/2
    have hmax : max 0 b < 1 := max_lt zero_lt_one hh
    have hs : 0 < s := by dsimp [s]; linarith [le_max_left (0 : ℝ) b]
    have hs' : s < 1 := by dsimp [s]; linarith
    have hsb : s ≤ b := hb (base_integrable hs hs')
    dsimp [s] at hsb
    linarith [le_max_right (0 : ℝ) b]

end OMA.Aux_mo_233216

open MeasureTheory OMA.S_mo_233216 OMA.Aux_mo_233216 Set in
theorem OMA.solution : type_of% @OMA.S_mo_233216.main := by
  intro h
  let S : Set (Form 3 2) := {p | IsLUB {s |
    admissible (volume : Measure E) (fun x => MvPolynomial.eval (equiv x) p.val) s} 1}
  have : (volume : Measure E).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have ho : @IsOpen (Form 3 2) (coeffTopology 3 2) S :=
    h 3 2 E equiv (volume : Measure E)
  let : TopologicalSpace (Form 3 2) := coeffTopology 3 2
  have ho' : IsOpen (form ⁻¹' S) := ho.preimage continuous_form
  have heval (t : ℝ) : (fun x : E => MvPolynomial.eval (equiv x) (form t).val) = q t :=
    funext (eval_form t)
  have h0 : (0 : ℝ) ∈ form ⁻¹' S := by
    change IsLUB {s | admissible volume (fun x : E =>
      MvPolynomial.eval (equiv x) (form 0).val) s} 1
    rw [heval]
    exact base_lub
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho' 0 h0
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hte : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have hm : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using hte
  have hgood := hsub hm
  change IsLUB {s | admissible volume (fun x : E =>
    MvPolynomial.eval (equiv x) (form t).val) s} 1 at hgood
  rw [heval] at hgood
  have hle : (6/5 : ℝ) ≤ 1 := hgood.1 (perturbed_integrable ht ht1)
  norm_num at hle

