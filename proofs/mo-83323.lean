import OMAStatements.S_mo_83323


open MeasureTheory ProbabilityTheory Matrix

private lemma dotProduct_self_eq_sum_sq {d : ℕ} (x : Fin d → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin d, (x i) ^ 2 := by
  simp [dotProduct, sq]

private lemma integrable_sq_gaussianReal :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

private lemma integral_sq_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  have hm := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hv
  simpa [hm] using hv

private lemma integrable_coord_sq {d : ℕ} (k : Fin d) :
    Integrable (fun x : Fin d → ℝ => (x k) ^ 2)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  have hmp : MeasurePreserving (Function.eval k)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k
  exact hmp.integrable_comp_of_integrable integrable_sq_gaussianReal

private lemma integral_coord_sq {d : ℕ} (k : Fin d) :
    ∫ x : Fin d → ℝ, (x k) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 1 := by
  have hmp : MeasurePreserving (Function.eval k)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k
  have h1 : ∫ t : ℝ, t ^ 2 ∂(Measure.map (Function.eval k)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1)) =
      ∫ x : Fin d → ℝ, (x k) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    integral_map hmp.measurable.aemeasurable (by fun_prop)
  rw [hmp.map_eq] at h1
  rw [← h1]
  exact integral_sq_gaussianReal

private lemma sq_le_dotProduct_self {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (x i) ^ 2 ≤ x ⬝ᵥ x := by
  rw [dotProduct_self_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma abs_mul_le_dotProduct_self {d : ℕ} (x : Fin d → ℝ) (i j : Fin d) :
    |x i * x j| ≤ x ⬝ᵥ x := by
  have hi := sq_le_dotProduct_self x i
  have hj := sq_le_dotProduct_self x j
  have h1 : |x i * x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  linarith

private lemma integrable_term {d : ℕ} (i j k l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x i * x j * x k * x l / (x ⬝ᵥ x))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  have hdom : Integrable (fun x : Fin d → ℝ => (x k) ^ 2 + (x l) ^ 2)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    (integrable_coord_sq k).add (integrable_coord_sq l)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun x : Fin d → ℝ => x i * x j * x k * x l) := by fun_prop
    have h2 : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) := by
      simp_rw [dotProduct_self_eq_sum_sq]; fun_prop
    exact h1.div h2
  · rw [Real.norm_eq_abs, abs_div]
    have hnn : 0 ≤ x ⬝ᵥ x := by
      rw [dotProduct_self_eq_sum_sq]
      exact Finset.sum_nonneg fun m _ => sq_nonneg (x m)
    rw [abs_of_nonneg hnn]
    by_cases h0 : x ⬝ᵥ x = 0
    · simp only [h0, div_zero]
      positivity
    · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hnn (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      have h1 : |x i * x j * x k * x l| = |x i * x j| * |x k * x l| := by
        rw [mul_assoc (x i * x j), abs_mul]
      rw [h1]
      have h2 : |x i * x j| ≤ x ⬝ᵥ x := abs_mul_le_dotProduct_self x i j
      have h3 : |x k * x l| ≤ (x k) ^ 2 + (x l) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x k| - |x l|), sq_abs (x k), sq_abs (x l)]
      nlinarith [abs_nonneg (x k * x l)]

private lemma lintegral_pi_prod_fin : ∀ (d : ℕ) (g : Fin d → ℝ → ENNReal),
    (∀ i, Measurable (g i)) →
    ∫⁻ x : Fin d → ℝ, (∏ i : Fin d, g i (x i))
      ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
    ∏ i : Fin d, ∫⁻ t : ℝ, g i t ∂volume
  | 0, g, _ => by
      simp
  | d + 1, g, hg => by
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
      rw [Fin.prod_univ_succ]
      rw [← lintegral_pi_prod_fin d (fun j => g j.succ) (fun j => hg j.succ)]
      rw [← lintegral_prod_mul (hg 0).aemeasurable
        (Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)).aemeasurable]
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding]
      congr 1; ext x
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]

private lemma measure_pi_gaussianReal_eq_withDensity (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
    volume.withDensity (fun x : Fin d → ℝ => ∏ i : Fin d, gaussianPDF 0 1 (x i)) := by
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∫⁻ x in Set.univ.pi s, (∏ i : Fin d, gaussianPDF 0 1 (x i)) ∂volume =
      ∏ i : Fin d, ∫⁻ t in s i, gaussianPDF 0 1 t ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.univ.pi s).indicator (fun x : Fin d → ℝ => ∏ i : Fin d, gaussianPDF 0 1 (x i)) =
        fun x : Fin d → ℝ => ∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i) := by
      ext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        rcases hx with ⟨i, hi⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [hind]
    change ∫⁻ x : Fin d → ℝ, (∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i))
        ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) = _
    rw [lintegral_pi_prod_fin d (fun i => (s i).indicator (gaussianPDF 0 1))
      (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i)]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i)]

private lemma prod_gaussianPDF_eq_of_dotProduct_eq {d : ℕ} {x y : Fin d → ℝ}
    (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    (∏ i : Fin d, gaussianPDF 0 1 (x i)) = (∏ i : Fin d, gaussianPDF 0 1 (y i)) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (y i))]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  rw [← Real.exp_sum, ← Real.exp_sum]
  congr 1
  have hsum : ∀ z : Fin d → ℝ, ∑ i : Fin d, -(z i) ^ 2 / 2 = -(z ⬝ᵥ z) / 2 := by
    intro z
    rw [dotProduct_self_eq_sum_sq, ← Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hsum x, hsum y, h]

private lemma measurePreserving_linear_involution {d : ℕ}
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (he_inv : ∀ x, e (e x) = x)
    (he_dot : ∀ x, e x ⬝ᵥ e x = x ⬝ᵥ x) :
    MeasurePreserving e
      (Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  have he_meas : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hdet : |LinearMap.det e.toLinearMap| = 1 := by
    have hsq : (LinearMap.det e.toLinearMap) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      have hcomp : e.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => he_inv x
      rw [hcomp, LinearMap.det_id]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (LinearMap.det e.toLinearMap)]
  have hvol : Measure.map e volume = volume := by
    change Measure.map e.toLinearMap volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by
      intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet)]
    simp [hdet]
  refine ⟨he_meas, ?_⟩
  rw [measure_pi_gaussianReal_eq_withDensity]
  ext s hs
  rw [Measure.map_apply he_meas hs, withDensity_apply _ (he_meas hs), withDensity_apply _ hs]
  have hpre : e ⁻¹' s = e '' s := by
    ext x; constructor
    · intro hx; exact ⟨e x, hx, he_inv x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [he_inv] using hy
  have hlint : ∫⁻ x in e ⁻¹' s, (∏ i : Fin d, gaussianPDF 0 1 (x i)) ∂volume =
      ∫⁻ y in s, (∏ i : Fin d, gaussianPDF 0 1 (e y i)) ∂(Measure.map e volume) := by
    rw [setLIntegral_map hs (by
      exact Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDF 0 1).comp ((measurable_pi_apply i).comp he_meas)) he_meas]
    congr 1; ext x
    exact prod_gaussianPDF_eq_of_dotProduct_eq (by rw [he_inv])
  rw [hlint, hvol]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  exact prod_gaussianPDF_eq_of_dotProduct_eq (he_dot y)

private lemma integral_term_eq_zero_of_odd {d : ℕ} (i j k l m : Fin d)
    (hodd : ((if i = m then 1 else 0) + (if j = m then 1 else 0) +
             (if k = m then 1 else 0) + (if l = m then 1 else 0)) % 2 = 1) :
    ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 0 := by
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x r => if r = m then -x r else x r
      invFun := fun x r => if r = m then -x r else x r
      map_add' := fun x y => by ext r; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      left_inv := fun x => by ext r; dsimp; split_ifs <;> simp
      right_inv := fun x => by ext r; dsimp; split_ifs <;> simp }
  have hmp : MeasurePreserving e μ μ :=
    measurePreserving_linear_involution e
      (fun x => by ext r; simp [e]; split_ifs <;> simp)
      (fun x => by
        simp only [dotProduct_self_eq_sum_sq]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [e])
  have hcomp := (hmp.integral_comp' (f := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
    (g := fun x : Fin d → ℝ => x i * x j * x k * x l / (x ⬝ᵥ x)))
  have hneg : ∀ x : Fin d → ℝ,
      (e x) i * (e x) j * (e x) k * (e x) l / (e x ⬝ᵥ e x) =
      -(x i * x j * x k * x l / (x ⬝ᵥ x)) := by
    intro x
    have hdot : e x ⬝ᵥ e x = x ⬝ᵥ x := by
      simp only [dotProduct_self_eq_sum_sq]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [e]
    rw [hdot, ← neg_div]
    congr 1
    have hval : ∀ r : Fin d, (e x) r = (if r = m then -1 else 1) * x r := by
      intro r; simp [e]
    rw [hval i, hval j, hval k, hval l]
    split_ifs at hodd ⊢ <;> norm_num at hodd <;> ring
  change ∫ x : Fin d → ℝ, (e x) i * (e x) j * (e x) k * (e x) l / (e x ⬝ᵥ e x) ∂μ =
    ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x) ∂μ at hcomp
  simp_rw [hneg, integral_neg] at hcomp
  linarith

private lemma integral_term_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (i j k l : Fin d) :
    ∫ x : Fin d → ℝ, x (σ i) * x (σ j) * x (σ k) * x (σ l) / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
    ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ
  have hmp : MeasurePreserving e μ μ := by
    refine ⟨e.measurable, ?_⟩
    exact Measure.pi_map_piCongrLeft σ (fun _ : Fin d => gaussianReal 0 1)
  have hcomp := hmp.integral_comp' (g := fun x : Fin d → ℝ => x (σ i) * x (σ j) * x (σ k) * x (σ l) / (x ⬝ᵥ x))
  rw [← hcomp]
  congr 1; ext x
  have he : ∀ r : Fin d, e x (σ r) = x r := fun r => by
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hdot : e x ⬝ᵥ e x = x ⬝ᵥ x := by
    simp only [dotProduct_self_eq_sum_sq]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [he r]
  rw [he i, he j, he k, he l, hdot]

private lemma integral_four_eq_three_mul_two_two {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∫ x : Fin d → ℝ, x i * x i * x i * x i / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
    3 * ∫ x : Fin d → ℝ, x i * x i * x j * x j / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    simp [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun x r =>
    if r = i then c * (x i + x j)
    else if r = j then c * (x i - x j)
    else x r
  have hf_inv : ∀ x, f (f x) = x := by
    intro x; ext r
    by_cases hri : r = i
    · subst hri; simp only [f, ite_true, if_neg hij.symm]
      have : c * (c * (x r + x j) + c * (x r - x j)) = 2 * c ^ 2 * x r := by ring
      rw [this, hc2]; ring
    · by_cases hrj : r = j
      · subst hrj; simp only [f, if_neg hri, ite_true, if_neg hij.symm]
        have : c * (c * (x i + x r) - c * (x i - x r)) = 2 * c ^ 2 * x r := by ring
        rw [this, hc2]; ring
      · simp [f, hri, hrj]
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := f
      invFun := f
      map_add' := fun x y => by ext r; simp only [f, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x => by ext r; simp only [f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      left_inv := hf_inv
      right_inv := hf_inv }
  have he_dot : ∀ x, e x ⬝ᵥ e x = x ⬝ᵥ x := by
    intro x
    simp only [dotProduct_self_eq_sum_sq]
    have hsplit : ∀ g : Fin d → ℝ,
        ∑ r : Fin d, g r = g i + g j + ∑ r ∈ (Finset.univ.erase i).erase j, g r := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      ring
    rw [hsplit (fun r => (e x r) ^ 2), hsplit (fun r => (x r) ^ 2)]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (e x r) ^ 2 =
        ∑ r ∈ (Finset.univ.erase i).erase j, (x r) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [e, f, hri, hrj]
    rw [hrest]
    simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, f, ite_true, if_neg hij.symm]
    have : (c * (x i + x j)) ^ 2 + (c * (x i - x j)) ^ 2 = 2 * c ^ 2 * ((x i) ^ 2 + (x j) ^ 2) := by ring
    rw [this, hc2]; ring
  have hmp : MeasurePreserving e μ μ := measurePreserving_linear_involution e hf_inv he_dot
  have hcomp := hmp.integral_comp' (f := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
    (g := fun x : Fin d → ℝ => x i * x i * x i * x i / (x ⬝ᵥ x))
  change ∫ x : Fin d → ℝ, e x i * e x i * e x i * e x i / (e x ⬝ᵥ e x) ∂μ =
    ∫ x : Fin d → ℝ, x i * x i * x i * x i / (x ⬝ᵥ x) ∂μ at hcomp
  have hexp : ∀ x : Fin d → ℝ,
      e x i * e x i * e x i * e x i / (e x ⬝ᵥ e x) =
      (1 / 4 : ℝ) * (x i * x i * x i * x i / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x i * x i * x j / (x ⬝ᵥ x)) +
      (3 / 2 : ℝ) * (x i * x i * x j * x j / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x j * x j * x j / (x ⬝ᵥ x)) +
      (1 / 4 : ℝ) * (x j * x j * x j * x j / (x ⬝ᵥ x)) := by
    intro x
    rw [he_dot x]
    simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, f, ite_true]
    have hc4 : c ^ 4 = 1 / 4 := by
      have : c ^ 4 = (c ^ 2) ^ 2 := by ring
      rw [this, hc2]; norm_num
    have hnum : (c * (x i + x j)) * (c * (x i + x j)) * (c * (x i + x j)) * (c * (x i + x j)) =
        c ^ 4 * ((x i + x j) ^ 4) := by ring
    rw [hnum, hc4]
    ring
  simp_rw [hexp] at hcomp
  have h01 : ∫ x : Fin d → ℝ, x i * x i * x i * x j / (x ⬝ᵥ x) ∂μ = 0 :=
    integral_term_eq_zero_of_odd i i i j j (by simp [hij])
  have h02 : ∫ x : Fin d → ℝ, x i * x j * x j * x j / (x ⬝ᵥ x) ∂μ = 0 :=
    integral_term_eq_zero_of_odd i j j j i (by simp [hij.symm])
  have hjj : ∫ x : Fin d → ℝ, x j * x j * x j * x j / (x ⬝ᵥ x) ∂μ =
      ∫ x : Fin d → ℝ, x i * x i * x i * x i / (x ⬝ᵥ x) ∂μ := by
    have := integral_term_perm (Equiv.swap i j) i i i i
    simpa [Equiv.swap_apply_left] using this
  have hint : ∀ a b c d' : Fin d, Integrable (fun x : Fin d → ℝ => x a * x b * x c * x d' / (x ⬝ᵥ x)) μ :=
    integrable_term
  have hg1 : Integrable (fun x : Fin d → ℝ => (1 / 4 : ℝ) * (x i * x i * x i * x i / (x ⬝ᵥ x))) μ :=
    (hint i i i i).const_mul _
  have hg2 : Integrable (fun x : Fin d → ℝ => (1 : ℝ) * (x i * x i * x i * x j / (x ⬝ᵥ x))) μ :=
    (hint i i i j).const_mul _
  have hg3 : Integrable (fun x : Fin d → ℝ => (3 / 2 : ℝ) * (x i * x i * x j * x j / (x ⬝ᵥ x))) μ :=
    (hint i i j j).const_mul _
  have hg4 : Integrable (fun x : Fin d → ℝ => (1 : ℝ) * (x i * x j * x j * x j / (x ⬝ᵥ x))) μ :=
    (hint i j j j).const_mul _
  have hg5 : Integrable (fun x : Fin d → ℝ => (1 / 4 : ℝ) * (x j * x j * x j * x j / (x ⬝ᵥ x))) μ :=
    (hint j j j j).const_mul _
  have hg12 : Integrable (fun x : Fin d → ℝ =>
      (1 / 4 : ℝ) * (x i * x i * x i * x i / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x i * x i * x j / (x ⬝ᵥ x))) μ := hg1.add hg2
  have hg123 : Integrable (fun x : Fin d → ℝ =>
      (1 / 4 : ℝ) * (x i * x i * x i * x i / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x i * x i * x j / (x ⬝ᵥ x)) +
      (3 / 2 : ℝ) * (x i * x i * x j * x j / (x ⬝ᵥ x))) μ := hg12.add hg3
  have hg1234 : Integrable (fun x : Fin d → ℝ =>
      (1 / 4 : ℝ) * (x i * x i * x i * x i / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x i * x i * x j / (x ⬝ᵥ x)) +
      (3 / 2 : ℝ) * (x i * x i * x j * x j / (x ⬝ᵥ x)) +
      (1 : ℝ) * (x i * x j * x j * x j / (x ⬝ᵥ x))) μ := hg123.add hg4
  rw [integral_add hg1234 hg5, integral_add hg123 hg4, integral_add hg12 hg3, integral_add hg1 hg2] at hcomp
  simp only [integral_const_mul, h01, h02, hjj] at hcomp
  linarith

private lemma integral_four_val {d : ℕ} (i : Fin d) :
    ∫ x : Fin d → ℝ, x i * x i * x i * x i / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 3 / ((d : ℝ) + 2) := by
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  have hsum_pt : ∀ x : Fin d → ℝ,
      ∑ j : Fin d, (x i * x i * x j * x j / (x ⬝ᵥ x)) = (x i) ^ 2 := by
    intro x
    rw [← Finset.sum_div]
    have hfac : ∑ j : Fin d, x i * x i * x j * x j = (x i) ^ 2 * (x ⬝ᵥ x) := by
      rw [dotProduct_self_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    by_cases h0 : x ⬝ᵥ x = 0
    · have hi0 : (x i) ^ 2 = 0 := le_antisymm (h0 ▸ sq_le_dotProduct_self x i) (sq_nonneg _)
      simp [h0, hi0]
    · exact mul_div_cancel_right₀ _ h0
  have hint_sum : ∑ j : Fin d, ∫ x : Fin d → ℝ, x i * x i * x j * x j / (x ⬝ᵥ x) ∂μ = 1 := by
    rw [← integral_finsetSum _ (fun j _ => integrable_term i i j j)]
    simp_rw [hsum_pt]
    exact integral_coord_sq i
  have hterm : ∀ j : Fin d,
      ∫ x : Fin d → ℝ, x i * x i * x j * x j / (x ⬝ᵥ x) ∂μ =
      (if j = i then (1 : ℝ) else 1 / 3) *
        ∫ x : Fin d → ℝ, x i * x i * x i * x i / (x ⬝ᵥ x) ∂μ := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [if_neg hji]
      have h3 := integral_four_eq_three_mul_two_two i j (Ne.symm hji)
      linarith
  rw [Finset.sum_congr rfl fun j _ => hterm j] at hint_sum
  rw [← Finset.sum_mul] at hint_sum
  have hcoeff : ∑ j : Fin d, (if j = i then (1 : ℝ) else 1 / 3) = ((d : ℝ) + 2) / 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then (1 : ℝ) else 1 / 3) =
        ((d : ℝ) - 1) / 3 := by
      rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd : 1 ≤ d := Fin.pos i
      rw [Nat.cast_sub hd, Nat.cast_one]
      ring
    rw [hrest]; ring
  rw [hcoeff] at hint_sum
  have hdpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  field_simp at hint_sum ⊢
  linarith

private lemma integral_two_two_val {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∫ x : Fin d → ℝ, x i * x i * x j * x j / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 1 / ((d : ℝ) + 2) := by
  have h3 := integral_four_eq_three_mul_two_two i j hij
  have h4 := integral_four_val i
  have h5 : (3 : ℝ) / ((d : ℝ) + 2) = 3 * (1 / ((d : ℝ) + 2)) := by ring
  linarith

private lemma integral_term_val {d : ℕ} (i j k l : Fin d) :
    ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x)
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
    ((if i = j ∧ k = l then (1 : ℝ) else 0) +
     (if i = k ∧ j = l then (1 : ℝ) else 0) +
     (if i = l ∧ j = k then (1 : ℝ) else 0)) / ((d : ℝ) + 2) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        simp only [and_self, ite_true]
        norm_num
        exact integral_four_val i
      · simp only [true_and, ite_true, hik, false_and, ite_false, add_zero]
        exact integral_two_two_val i k hik
    · have h0 : ∫ x : Fin d → ℝ, x i * x i * x k * x l / (x ⬝ᵥ x)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 0 := by
        by_cases hik : i = k
        · subst hik; exact integral_term_eq_zero_of_odd i i i l l (by simp [hkl])
        · exact integral_term_eq_zero_of_odd i i k l k (by simp [hik, Ne.symm hkl])
      rw [h0]
      simp only [hkl, and_false, ite_false, zero_add]
      have h1 : ¬ (i = k ∧ i = l) := fun ⟨h1, h2⟩ => hkl (h1.symm.trans h2)
      have h2 : ¬ (i = l ∧ i = k) := fun ⟨h1, h2⟩ => hkl (h2.symm.trans h1)
      simp [h1, h2]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have hcomm : (fun x : Fin d → ℝ => x i * x j * x i * x j / (x ⬝ᵥ x)) =
            (fun x : Fin d → ℝ => x i * x i * x j * x j / (x ⬝ᵥ x)) := by
          ext x; ring
        rw [hcomm, integral_two_two_val i j hij]
        simp [hij, Ne.symm hij]
      · have h0 : ∫ x : Fin d → ℝ, x i * x j * x i * x l / (x ⬝ᵥ x)
            ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 0 :=
          integral_term_eq_zero_of_odd i j i l j (by simp [hij, Ne.symm hjl])
        rw [h0]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hcomm : (fun x : Fin d → ℝ => x i * x j * x j * x i / (x ⬝ᵥ x)) =
              (fun x : Fin d → ℝ => x i * x i * x j * x j / (x ⬝ᵥ x)) := by
            ext x; ring
          rw [hcomm, integral_two_two_val i j hij]
          simp [hij, hik]
        · have h0 : ∫ x : Fin d → ℝ, x i * x j * x k * x i / (x ⬝ᵥ x)
              ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 0 :=
            integral_term_eq_zero_of_odd i j k i j (by simp [hij, Ne.symm hjk])
          rw [h0]
          simp [hij, hik, hjk]
      · have h0 : ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x)
            ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = 0 :=
          integral_term_eq_zero_of_odd i j k l i (by simp [Ne.symm hij, Ne.symm hik, Ne.symm hil])
        rw [h0]
        simp [hij, hik, hil]

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := by
  intro d A B hA hB
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  have hexp : ∀ x : Fin d → ℝ,
      (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * (x i * x j * x k * x l / (x ⬝ᵥ x)) := by
    intro x
    have hAx : x ⬝ᵥ A *ᵥ x = ∑ i : Fin d, ∑ j : Fin d, A i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hBx : x ⬝ᵥ B *ᵥ x = ∑ k : Fin d, ∑ l : Fin d, B k l * (x k * x l) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hAx, hBx]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  have hint1 : ∀ i j k : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ l : Fin d, (A i j * B k l) * (x i * x j * x k * x l / (x ⬝ᵥ x))) μ :=
    fun i j k => integrable_finsetSum _ fun l _ => (integrable_term i j k l).const_mul _
  have hint2 : ∀ i j : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ k : Fin d, ∑ l : Fin d, (A i j * B k l) * (x i * x j * x k * x l / (x ⬝ᵥ x))) μ :=
    fun i j => integrable_finsetSum _ fun k _ => hint1 i j k
  have hint3 : ∀ i : Fin d,
      Integrable (fun x : Fin d → ℝ => ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (A i j * B k l) * (x i * x j * x k * x l / (x ⬝ᵥ x))) μ :=
    fun i => integrable_finsetSum _ fun j _ => hint2 i j
  rw [integral_finsetSum _ fun i _ => hint3 i]
  have hstep : ∀ i : Fin d,
      ∫ x : Fin d → ℝ, (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * (x i * x j * x k * x l / (x ⬝ᵥ x))) ∂μ =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (A i j * B k l) * ∫ x : Fin d → ℝ, x i * x j * x k * x l / (x ⬝ᵥ x) ∂μ := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint2 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint1 i j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (integrable_term i j k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [integral_term_val]]
  have hdiv : ∀ (f : Fin d → Fin d → Fin d → Fin d → ℝ),
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l / ((d : ℝ) + 2) =
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) / ((d : ℝ) + 2) := by
    intro f; simp_rw [← Finset.sum_div]
  have hmuldiv : ∀ i j k l : Fin d,
      A i j * B k l * (((if i = j ∧ k = l then (1 : ℝ) else 0) +
        (if i = k ∧ j = l then (1 : ℝ) else 0) +
        (if i = l ∧ j = k then (1 : ℝ) else 0)) / ((d : ℝ) + 2)) =
      (A i j * B k l * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
        (if i = k ∧ j = l then (1 : ℝ) else 0) +
        (if i = l ∧ j = k then (1 : ℝ) else 0))) / ((d : ℝ) + 2) :=
    fun i j k l => (mul_div_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hmuldiv i j k l]
  rw [hdiv]
  congr 1
  have hadd3 : ∀ i j k l : Fin d,
      A i j * B k l * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
        (if i = k ∧ j = l then (1 : ℝ) else 0) +
        (if i = l ∧ j = k then (1 : ℝ) else 0)) =
      A i j * B k l * (if i = j ∧ k = l then (1 : ℝ) else 0) +
      A i j * B k l * (if i = k ∧ j = l then (1 : ℝ) else 0) +
      A i j * B k l * (if i = l ∧ j = k then (1 : ℝ) else 0) :=
    fun i j k l => by ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hadd3 i j k l]
  have hsum4_add : ∀ (f1 f2 : Fin d → Fin d → Fin d → Fin d → ℝ),
      ∑ i, ∑ j, ∑ k, ∑ l, (f1 i j k l + f2 i j k l) =
      (∑ i, ∑ j, ∑ k, ∑ l, f1 i j k l) + (∑ i, ∑ j, ∑ k, ∑ l, f2 i j k l) := by
    intro f1 f2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hsum4_add, hsum4_add]
  have hS1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      A i j * B k l * (if i = j ∧ k = l then (1 : ℝ) else 0) = A.trace * B.trace := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hS2 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      A i j * B k l * (if i = k ∧ j = l then (1 : ℝ) else 0) = (A * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hB.apply j i]
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hki]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hS3 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      A i j * B k l * (if i = l ∧ j = k then (1 : ℝ) else 0) = (A * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hS1, hS2, hS3]
  ring

