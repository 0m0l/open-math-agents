import OMAStatements.S_mo_481920

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal

namespace Mo481920Proof

private noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => γ1)

private lemma integral_sq_γ1 : ∫ z : ℝ, z ^ 2 ∂γ1 = 1 := by
  have hvar : Var[id; γ1] = 1 := by
    simp [γ1]
  have hmean : ∫ z : ℝ, z ∂γ1 = 0 := by
    simp [γ1]
  have hmem : MemLp (id : ℝ → ℝ) 2 γ1 := memLp_id_gaussianReal 2
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [hmean] using hvar

private lemma integrable_sq_γ1 : Integrable (fun z : ℝ => z ^ 2) γ1 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 γ1 := memLp_id_gaussianReal 2
  simpa using hmem.integrable_sq

private lemma lintegral_pi_prod_fin :
    ∀ {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ g : Fin n → ℝ, ∏ i, f i (g i) ∂(volume : Measure (Fin n → ℝ)) =
        ∏ i, ∫⁻ x : ℝ, f i x ∂volume
  | 0, f, _ => by
    simp [volume_pi]
  | n + 1, f, hf => by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have h1 : ∫⁻ g : Fin (n + 1) → ℝ, ∏ i, f i (g i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
          ∂(volume : Measure (ℝ × (Fin n → ℝ))) := by
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableEmbedding
        (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))]
      refine lintegral_congr fun g => ?_
      rw [Fin.prod_univ_succ]
      rfl
    have h2 : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [h1, Measure.volume_eq_prod, lintegral_prod_mul (hf 0).aemeasurable h2.aemeasurable]
    rw [lintegral_pi_prod_fin (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma γn_eq_withDensity (n : ℕ) :
    γn n = (volume : Measure (Fin n → ℝ)).withDensity (fun g => ∏ i, gaussianPDF 0 1 (g i)) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => γ1) fun s hs => ?_
  have hmeas_dens : Measurable (fun g : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (g i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ g : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun g => ∏ i, gaussianPDF 0 1 (g i)) g =
        ∏ i, (s i).indicator (gaussianPDF 0 1) (g i) := fun g => by
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hg i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_univ_pi, not_forall] at hg
      obtain ⟨i, hi⟩ := hg
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [lintegral_pi_prod_fin (fun i => (s i).indicator (gaussianPDF 0 1))
    fun i => ((measurable_gaussianPDFReal 0 1).ennreal_ofReal).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]
  congr 1
  exact (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm

private lemma measurePreserving_ortho {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.transpose * Q = 1) :
    MeasurePreserving (fun g : Fin n → ℝ => Q.mulVec g) (γn n) (γn n) := by
  have hQ_mul : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hdet : |Q.det| = 1 := by
    have h1 : Q.det ^ 2 = 1 := by
      calc Q.det ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
        _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQ, Matrix.det_one]
    exact sq_eq_one_iff.mp (by rw [sq_abs]; exact h1) |>.elim id (fun h => by linarith [abs_nonneg Q.det])
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := Q.mulVec
      invFun := Q.transpose.mulVec
      map_add' := fun x y => Matrix.mulVec_add Q x y
      map_smul' := fun c x => Matrix.mulVec_smul Q c x
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hQ_mul, Matrix.one_mulVec] }
  have he_symm_det : |LinearMap.det e.symm.toLinearMap| = 1 := by
    have hlin : e.symm.toLinearMap = Matrix.toLin' Q.transpose := rfl
    rw [hlin, LinearMap.det_toLin', Matrix.det_transpose]
    exact hdet
  have he_meas : Measurable (fun g : Fin n → ℝ => Q.mulVec g) :=
    e.toContinuousLinearEquiv.continuous.measurable
  have hvol : MeasurePreserving e volume volume := by
    refine ⟨he_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply (f := e) he_meas hs]
    have hpre := Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin n → ℝ)) e s
    rw [he_symm_det, ENNReal.ofReal_one, one_mul] at hpre
    exact hpre
  have hdot : ∀ g : Fin n → ℝ, Q.mulVec g ⬝ᵥ Q.mulVec g = g ⬝ᵥ g := fun g => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hdens_eq : ∀ g : Fin n → ℝ,
      (∏ i : Fin n, gaussianPDF 0 1 (Q.mulVec g i)) = ∏ i : Fin n, gaussianPDF 0 1 (g i) := fun g => by
    have hprod : ∀ x : Fin n → ℝ,
        (∏ i : Fin n, gaussianPDF 0 1 (x i)) =
          ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (-(x ⬝ᵥ x) / 2)) := fun x => by
      simp only [gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
      congr 2
      simp only [dotProduct, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hprod (Q.mulVec g), hprod g, hdot g]
  refine ⟨he_meas, ?_⟩
  rw [γn_eq_withDensity]
  ext s hs
  rw [Measure.map_apply he_meas hs,
      withDensity_apply _ (he_meas hs),
      withDensity_apply _ hs]
  have h1 : ∫⁻ g in (fun g => Q.mulVec g) ⁻¹' s, ∏ i, gaussianPDF 0 1 (g i) ∂volume =
      ∫⁻ g in e ⁻¹' s, ∏ i, gaussianPDF 0 1 (e g i) ∂volume :=
    setLIntegral_congr_fun (he_meas hs) fun g _ => (hdens_eq g).symm
  rw [h1]
  exact hvol.setLIntegral_comp_preimage_emb
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun g => ∏ i, gaussianPDF 0 1 (g i)) s

private lemma measurePreserving_flip {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun g : Fin n → ℝ => Function.update g i (-g i)) (γn n) (γn n) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => if j = i then -1 else 1)
  have hQ : Q.transpose * Q = 1 := by
    ext j k
    simp only [Q, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; split_ifs <;> norm_num
    · simp [hjk]
  have heq : (fun g : Fin n → ℝ => Q.mulVec g) = fun g => Function.update g i (-g i) := by
    ext g j
    simp only [Q, Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst hj; simp [Function.update_self]
    · simp [hj, Function.update_of_ne]
  rw [← heq]
  exact measurePreserving_ortho Q hQ

private lemma tangent_ineq {a s s0 : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hs0 : 0 ≤ s0) :
    (1 + s) / (1 + a + s) ≤ (1 + s0) / (1 + a + s0) + a / (1 + a + s0) ^ 2 * (s - s0) := by
  have d1 : 0 < 1 + a + s := by linarith
  have d2 : 0 < 1 + a + s0 := by linarith
  have hdiff : ((1 + s0) / (1 + a + s0) + a / (1 + a + s0) ^ 2 * (s - s0)) - (1 + s) / (1 + a + s) =
      a * (s - s0) ^ 2 / ((1 + a + s0) ^ 2 * (1 + a + s)) := by
    field_simp [d1.ne', d2.ne']
    ring
  have hnn : 0 ≤ a * (s - s0) ^ 2 / ((1 + a + s0) ^ 2 * (1 + a + s)) := by positivity
  linarith

private lemma pointwise_1d_ineq {lam z : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    lam * (2 - lam) / (2 - lam + lam * z ^ 2) - 1 / (1 + z ^ 2) ≤
      -(lam * (1 - lam) / (4 * (2 - lam))) * (2 - lam - lam * z ^ 2) := by
  have hd1 : 0 < 1 + z ^ 2 := by positivity
  have hd2 : 0 < 2 - lam + lam * z ^ 2 := by nlinarith [sq_nonneg z]
  have hd3 : 0 < 4 * (2 - lam) := by linarith
  have h2ml : (2 - lam) ≠ 0 := by linarith
  have hsub : -(lam * (1 - lam) / (4 * (2 - lam))) * (2 - lam - lam * z ^ 2) -
      (lam * (2 - lam) / (2 - lam + lam * z ^ 2) - 1 / (1 + z ^ 2)) =
      (1 - lam) * (2 - lam - lam * z ^ 2) ^ 2 * (4 - lam + lam * z ^ 2) /
        (4 * (2 - lam) * (1 + z ^ 2) * (2 - lam + lam * z ^ 2)) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne', h2ml]
    ring
  have hnn : 0 ≤ (1 - lam) * (2 - lam - lam * z ^ 2) ^ 2 * (4 - lam + lam * z ^ 2) /
      (4 * (2 - lam) * (1 + z ^ 2) * (2 - lam + lam * z ^ 2)) := by
    have h1 : 0 ≤ 1 - lam := by linarith
    have h2 : 0 ≤ 4 - lam + lam * z ^ 2 := by nlinarith [sq_nonneg z]
    positivity
  linarith

private lemma integral_1d_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∫ z : ℝ, lam * (2 - lam) / (2 - lam + lam * z ^ 2) ∂γ1 ≤
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 := by
  have hden2_pos : ∀ z : ℝ, 0 < 2 - lam + lam * z ^ 2 := fun z => by nlinarith [sq_nonneg z]
  have hint_lhs : Integrable (fun z : ℝ => lam * (2 - lam) / (2 - lam + lam * z ^ 2)) γ1 := by
    refine Integrable.mono' (integrable_const (lam : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
        (fun z => (hden2_pos z).ne')).aestronglyMeasurable
    · have h2ml : 0 < 2 - lam := by linarith
      have hlz : 0 ≤ lam * z ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hden2_pos z).le),
          div_le_iff₀ (hden2_pos z)]
      nlinarith
  have hint_rhs : Integrable (fun z : ℝ => 1 / (1 + z ^ 2)) γ1 := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun z => (by positivity : (0 : ℝ) < 1 + z ^ 2).ne')).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg z]) (by positivity)
  have hint_lin : Integrable (fun z : ℝ => -(lam * (1 - lam) / (4 * (2 - lam))) * (2 - lam - lam * z ^ 2)) γ1 :=
    ((integrable_const (2 - lam)).sub (integrable_sq_γ1.const_mul lam)).const_mul _
  have hle := integral_mono (hint_lhs.sub hint_rhs) hint_lin (fun z => pointwise_1d_ineq hlam0 hlam1)
  dsimp only [Pi.sub_apply] at hle
  have hsub_eq := integral_sub hint_lhs hint_rhs
  rw [hsub_eq, integral_const_mul,
      integral_sub (integrable_const (2 - lam)) (integrable_sq_γ1.const_mul lam),
      integral_const, integral_const_mul, integral_sq_γ1] at hle
  simp only [probReal_univ, one_smul] at hle
  have hnonpos : -(lam * (1 - lam) / (4 * (2 - lam))) * (2 - lam - lam * 1) ≤ 0 := by
    have h1 : 0 ≤ lam * (1 - lam) / (4 * (2 - lam)) := by
      have : 0 ≤ 1 - lam := by linarith
      have : 0 < 4 * (2 - lam) := by linarith
      positivity
    have h2 : 0 ≤ 2 - lam - lam * 1 := by linarith
    nlinarith
  linarith

private lemma single_coord_bound {n : ℕ} (lam : Fin n → ℝ)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_sum : ∑ k, lam k = 1) (i : Fin n) :
    lam i * ∫ g : Fin n → ℝ,
        (1 + ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2) /
          (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) ≤
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 := by
  have hlam_le1 : lam i ≤ 1 := by
    have h1 : lam i ≤ ∑ k, lam k :=
      Finset.single_le_sum (fun k _ => (hlam_pos k).le) (Finset.mem_univ i)
    linarith
  let s0 : ℝ := 1 - lam i
  have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; linarith
  have hs0_eq : ∑ k ∈ Finset.univ.erase i, lam k = s0 := by
    have hadd := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
    dsimp only [s0]; linarith
  let S : (Fin n → ℝ) → ℝ := fun g => ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2
  have hS_nn : ∀ g, 0 ≤ S g := fun g =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
  have hden_eq : ∀ g, 1 + ∑ k, lam k * (g k) ^ 2 = 1 + lam i * (g i) ^ 2 + S g := fun g => by
    dsimp only [S]
    have := Finset.add_sum_erase Finset.univ (fun k => lam k * (g k) ^ 2) (Finset.mem_univ i)
    linarith
  let φ : ℝ → ℝ := fun z => (1 + s0) / (1 + lam i * z ^ 2 + s0)
  let ψ : ℝ → ℝ := fun z => lam i * z ^ 2 / (1 + lam i * z ^ 2 + s0) ^ 2
  have hpt : ∀ g : Fin n → ℝ,
      (1 + S g) / (1 + ∑ k, lam k * (g k) ^ 2) ≤ φ (g i) + ψ (g i) * (S g - s0) := fun g => by
    rw [hden_eq g]
    exact tangent_ineq (mul_nonneg (hlam_pos i).le (sq_nonneg _)) (hS_nn g) hs0_nn
  have hφ_den_pos : ∀ z : ℝ, 0 < 1 + lam i * z ^ 2 + s0 := fun z => by
    nlinarith [sq_nonneg z, hlam_pos i]
  have hψ_bdd : ∀ z : ℝ, |ψ z| ≤ 1 := fun z => by
    dsimp only [ψ]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hlam_pos i).le (sq_nonneg z)) (sq_nonneg _))]
    have h1 : lam i * z ^ 2 ≤ 1 + lam i * z ^ 2 + s0 := by linarith
    have h2 : 1 ≤ 1 + lam i * z ^ 2 + s0 := by nlinarith [sq_nonneg z, hlam_pos i]
    rw [div_le_one (sq_pos_of_pos (hφ_den_pos z))]
    nlinarith
  have hφ_cont : Continuous φ :=
    continuous_const.div
      ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add continuous_const)
      (fun z => (hφ_den_pos z).ne')
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (continuous_id.pow 2)).div
      (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add continuous_const).pow 2)
      (fun z => (sq_pos_of_pos (hφ_den_pos z)).ne')
  have hφ_int : Integrable (fun g : Fin n → ℝ => φ (g i)) (γn n) := by
    refine Integrable.mono' (integrable_const (1 + s0)) ?_ (Filter.Eventually.of_forall fun g => ?_)
    · exact (hφ_cont.comp (continuous_apply i)).aestronglyMeasurable
    · dsimp only [φ]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (hφ_den_pos (g i)).le)]
      exact div_le_self (by linarith) (by nlinarith [sq_nonneg (g i), hlam_pos i])
  have hterm_int : ∀ k ∈ Finset.univ.erase i,
      Integrable (fun g : Fin n → ℝ => ψ (g i) * (lam k * ((g k) ^ 2 - 1))) (γn n) := by
    intro k _
    have hsq_k : Integrable (fun g : Fin n → ℝ => (g k) ^ 2) (γn n) :=
      (measurePreserving_eval (fun _ : Fin n => γ1) k).integrable_comp_of_integrable integrable_sq_γ1
    have hbound : Integrable (fun g : Fin n → ℝ => lam k * ((g k) ^ 2 + 1)) (γn n) :=
      (hsq_k.add (integrable_const 1)).const_mul (lam k)
    refine Integrable.mono' hbound ?_ (Filter.Eventually.of_forall fun g => ?_)
    · have hc : Continuous (fun g : Fin n → ℝ => ψ (g i) * (lam k * ((g k) ^ 2 - 1))) :=
        (hψ_cont.comp (continuous_apply i)).mul
          (continuous_const.mul (((continuous_apply k).pow 2).sub continuous_const))
      exact hc.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hlam_pos k)]
      have h1 : |ψ (g i)| ≤ 1 := hψ_bdd (g i)
      have h2 : |(g k) ^ 2 - 1| ≤ (g k) ^ 2 + 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g k)]
      have h3 : |ψ (g i)| * |(g k) ^ 2 - 1| ≤ 1 * ((g k) ^ 2 + 1) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      nlinarith [hlam_pos k]
  have hS_sub_eq : ∀ g : Fin n → ℝ,
      ψ (g i) * (S g - s0) = ∑ k ∈ Finset.univ.erase i, ψ (g i) * (lam k * ((g k) ^ 2 - 1)) := fun g => by
    dsimp only [S]
    rw [← hs0_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hrhs_int : Integrable (fun g : Fin n → ℝ => φ (g i) + ψ (g i) * (S g - s0)) (γn n) := by
    simp_rw [hS_sub_eq]
    exact hφ_int.add (integrable_finsetSum _ hterm_int)
  have hlhs_int : Integrable (fun g : Fin n → ℝ => (1 + S g) / (1 + ∑ k, lam k * (g k) ^ 2)) (γn n) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun g => ?_)
    · have hden_ne : ∀ g : Fin n → ℝ, 1 + ∑ k, lam k * (g k) ^ 2 ≠ 0 := fun g => by
        have : 0 ≤ ∑ k, lam k * (g k) ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
        linarith
      have hc : Continuous (fun g : Fin n → ℝ => (1 + S g) / (1 + ∑ k, lam k * (g k) ^ 2)) := by
        dsimp only [S]
        exact (continuous_const.add (continuous_finsetSum _ fun k _ =>
          continuous_const.mul ((continuous_apply k).pow 2))).div
          (continuous_const.add (continuous_finsetSum _ fun k _ =>
            continuous_const.mul ((continuous_apply k).pow 2))) hden_ne
      exact hc.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hS_nn g]) (by linarith [hden_eq g, hS_nn g, mul_nonneg (hlam_pos i).le (sq_nonneg (g i))]))]
      rw [hden_eq g, div_le_one (by linarith [hS_nn g, mul_nonneg (hlam_pos i).le (sq_nonneg (g i))])]
      nlinarith [hlam_pos i, sq_nonneg (g i)]
  have hint_le := integral_mono hlhs_int hrhs_int hpt
  have hzero_term : ∀ k ∈ Finset.univ.erase i,
      ∫ g : Fin n → ℝ, ψ (g i) * (lam k * ((g k) ^ 2 - 1)) ∂(γn n) = 0 := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    let F : Fin n → ℝ → ℝ := fun j x =>
      if j = i then ψ x else if j = k then lam k * (x ^ 2 - 1) else 1
    have hprod_eq : (fun g : Fin n → ℝ => ψ (g i) * (lam k * ((g k) ^ 2 - 1))) =
        fun g => ∏ j : Fin n, F j (g j) := by
      ext g
      rw [← Finset.mul_prod_erase Finset.univ (fun j => F j (g j)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => F j (g j)) hk]
      have hrest : ∏ j ∈ (Finset.univ.erase i).erase k, F j (g j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hj1 : j ≠ k := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [F, hj1, hj2]
      simp [F, hki, hrest]
    rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [F, hki, ↓reduceIte]
    rw [integral_const_mul, integral_sub integrable_sq_γ1 (integrable_const 1),
        integral_sq_γ1, integral_const]
    simp
  have hrhs_eval : ∫ g : Fin n → ℝ, (φ (g i) + ψ (g i) * (S g - s0)) ∂(γn n) =
      ∫ z : ℝ, φ z ∂γ1 := by
    simp_rw [hS_sub_eq]
    rw [integral_add hφ_int (integrable_finsetSum _ hterm_int),
        integral_finsetSum _ hterm_int,
        Finset.sum_eq_zero hzero_term, add_zero]
    have hmp := measurePreserving_eval (fun _ : Fin n => γ1) i
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hφ_cont.aestronglyMeasurable]
  rw [hrhs_eval] at hint_le
  have hmul : lam i * ∫ g : Fin n → ℝ, (1 + S g) / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) ≤
      ∫ z : ℝ, lam i * φ z ∂γ1 := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hint_le (hlam_pos i).le
  have hφ_eq : (fun z : ℝ => lam i * φ z) =
      fun z : ℝ => lam i * (2 - lam i) / (2 - lam i + lam i * z ^ 2) := by
    ext z; dsimp only [φ, s0]; ring
  rw [hφ_eq] at hmul
  exact le_trans hmul (integral_1d_bound (hlam_pos i) hlam_le1)

private lemma dot_mulVec_ortho {n : ℕ} (X Q : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    X.mulVec (Q.mulVec a) ⬝ᵥ Q.mulVec b = (Q.transpose * X * Q).mulVec a ⬝ᵥ b := by
  rw [dotProduct_comm (X.mulVec _), ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma upper_bound {n : ℕ} (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef) (htr : X.trace = 1) :
    OMA.S_mo_481920.objective u X ≤ ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (hX.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hX.1.eigenvalues
  have hlam_pos : ∀ k, 0 < lam k := hX.eigenvalues_pos
  have hQ_orth : Q.transpose * Q = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp hX.1.eigenvectorUnitary.prop)
    simpa [Q, Matrix.star_eq_conjTranspose] using this
  have hQ_orth' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ_orth
  have hdiag : Q.transpose * X * Q = Matrix.diagonal lam := by
    have hspec := hX.1.spectral_theorem
    have h1 : X = Q * Matrix.diagonal lam * Q.transpose := by
      simpa [Q, lam, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec
    calc Q.transpose * X * Q = Q.transpose * (Q * Matrix.diagonal lam * Q.transpose) * Q := by rw [h1]
      _ = (Q.transpose * Q) * Matrix.diagonal lam * (Q.transpose * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hQ_orth, Matrix.one_mul, Matrix.mul_one]
  have hlam_sum : ∑ k, lam k = 1 := by
    have h1 : (Matrix.diagonal lam).trace = X.trace := by
      rw [← hdiag, Matrix.trace_mul_cycle, hQ_orth', Matrix.one_mul]
    rw [Matrix.trace_diagonal] at h1
    linarith
  let v : Fin n → ℝ := Q.transpose.mulVec u
  have hv_norm : ∑ i, v i ^ 2 = 1 := by
    have h1 : v ⬝ᵥ v = u ⬝ᵥ u := by
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          Matrix.transpose_transpose, hQ_orth', Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1.trans hu
  have hobj_diag : OMA.S_mo_481920.objective u X =
      ∑ i, lam i * v i ^ 2 -
        ∫ g : Fin n → ℝ, (∑ i, lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) := by
    dsimp only [OMA.S_mo_481920.objective]
    have hquad_u : X.mulVec u ⬝ᵥ u = ∑ i, lam i * v i ^ 2 := by
      have hu_eq : u = Q.mulVec v := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hQ_orth', Matrix.one_mulVec]
      conv_lhs => rw [hu_eq]
      rw [dot_mulVec_ortho, hdiag]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]
    rw [hquad_u]
    congr 1
    have hmp := measurePreserving_ortho Q hQ_orth
    have hf_cont : Continuous (fun g : Fin n → ℝ => (X.mulVec u ⬝ᵥ g) ^ 2 / (1 + X.mulVec g ⬝ᵥ g)) := by
      have hden_ne : ∀ g : Fin n → ℝ, 1 + X.mulVec g ⬝ᵥ g ≠ 0 := fun g => by
        have hnn : 0 ≤ X.mulVec g ⬝ᵥ g := by
          have hg_eq : X.mulVec g ⬝ᵥ g = ∑ k, lam k * (Q.transpose.mulVec g k) ^ 2 := by
            have h1 : g = Q.mulVec (Q.transpose.mulVec g) := by
              rw [Matrix.mulVec_mulVec, hQ_orth', Matrix.one_mulVec]
            conv_lhs => rw [h1]
            rw [dot_mulVec_ortho, hdiag]
            simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]
          rw [hg_eq]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
        linarith
      have hc_lin : Continuous (fun g : Fin n → ℝ => X.mulVec g) :=
        LinearMap.continuous_of_finiteDimensional (Matrix.toLin' X)
      have hc_dot1 : Continuous (fun g : Fin n → ℝ => X.mulVec u ⬝ᵥ g) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      have hc_dot2 : Continuous (fun g : Fin n → ℝ => X.mulVec g ⬝ᵥ g) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hc_lin).mul (continuous_apply i)
      exact (hc_dot1.pow 2).div (continuous_const.add hc_dot2) hden_ne
    change ∫ g : Fin n → ℝ, (X.mulVec u ⬝ᵥ g) ^ 2 / (1 + X.mulVec g ⬝ᵥ g) ∂(γn n) = _
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have hnum : X.mulVec u ⬝ᵥ Q.mulVec g = ∑ i, lam i * v i * g i := by
      have hu_eq : u = Q.mulVec v := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hQ_orth', Matrix.one_mulVec]
      rw [hu_eq, dot_mulVec_ortho, hdiag]
      simp [dotProduct, Matrix.mulVec_diagonal, mul_comm]
    have hden : X.mulVec (Q.mulVec g) ⬝ᵥ Q.mulVec g = ∑ k, lam k * (g k) ^ 2 := by
      rw [dot_mulVec_ortho, hdiag]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ => by ring
    dsimp only
    rw [hnum, hden]
  rw [hobj_diag]
  have hden_pos : ∀ g : Fin n → ℝ, 0 < 1 + ∑ k, lam k * (g k) ^ 2 := fun g => by
    have : 0 ≤ ∑ k, lam k * (g k) ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)
    linarith
  have hexpand : ∀ g : Fin n → ℝ,
      (∑ i, lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) =
        ∑ i, ∑ j, (lam i * v i * g i) * (lam j * v j * g j) / (1 + ∑ k, lam k * (g k) ^ 2) := fun g => by
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun g : Fin n → ℝ =>
        (lam i * v i * g i) * (lam j * v j * g j) / (1 + ∑ k, lam k * (g k) ^ 2)) (γn n) := by
    intro i j
    refine Integrable.mono' (integrable_const (|v i * v j| * Real.sqrt (lam i * lam j))) ?_
      (Filter.Eventually.of_forall fun g => ?_)
    · have hcont : Continuous (fun g : Fin n → ℝ =>
          (lam i * v i * g i) * (lam j * v j * g j) / (1 + ∑ k, lam k * (g k) ^ 2)) :=
        ((continuous_const.mul (continuous_apply i)).mul
          (continuous_const.mul (continuous_apply j))).div
          (continuous_const.add (continuous_finsetSum _ fun k _ =>
            continuous_const.mul ((continuous_apply k).pow 2))) (fun g => (hden_pos g).ne')
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos g)]
      have hsi : lam i * (g i) ^ 2 ≤ 1 + ∑ k, lam k * (g k) ^ 2 := by
        have := Finset.single_le_sum (f := fun k => lam k * (g k) ^ 2)
          (fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)) (Finset.mem_univ i)
        linarith
      have hsj : lam j * (g j) ^ 2 ≤ 1 + ∑ k, lam k * (g k) ^ 2 := by
        have := Finset.single_le_sum (f := fun k => lam k * (g k) ^ 2)
          (fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)) (Finset.mem_univ j)
        linarith
      have hgm : Real.sqrt (lam i) * |g i| * (Real.sqrt (lam j) * |g j|) ≤
          1 + ∑ k, lam k * (g k) ^ 2 := by
        have h1 : (Real.sqrt (lam i) * |g i|) ^ 2 = lam i * (g i) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hlam_pos i).le, sq_abs]
        have h2 : (Real.sqrt (lam j) * |g j|) ^ 2 = lam j * (g j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hlam_pos j).le, sq_abs]
        nlinarith [sq_nonneg (Real.sqrt (lam i) * |g i| - Real.sqrt (lam j) * |g j|)]
      have hnum_eq : |(lam i * v i * g i) * (lam j * v j * g j)| =
          |v i * v j| * Real.sqrt (lam i * lam j) *
            (Real.sqrt (lam i) * |g i| * (Real.sqrt (lam j) * |g j|)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (hlam_pos i), abs_of_pos (hlam_pos j),
            Real.sqrt_mul (hlam_pos i).le]
        have hri : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam_pos i).le
        have hrj : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j := Real.mul_self_sqrt (hlam_pos j).le
        calc lam i * |v i| * |g i| * (lam j * |v j| * |g j|)
            = |v i| * |v j| * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
              (Real.sqrt (lam j) * Real.sqrt (lam j)) * |g i| * |g j| := by rw [hri, hrj]; ring
          _ = |v i| * |v j| * (Real.sqrt (lam i) * Real.sqrt (lam j)) *
              (Real.sqrt (lam i) * |g i| * (Real.sqrt (lam j) * |g j|)) := by ring
      rw [hnum_eq, div_le_iff₀ (hden_pos g)]
      exact mul_le_mul_of_nonneg_left hgm (by positivity)
  have hcross_zero : ∀ i j : Fin n, i ≠ j →
      ∫ g : Fin n → ℝ,
        (lam i * v i * g i) * (lam j * v j * g j) / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) = 0 := by
    intro i j hij
    let F : (Fin n → ℝ) → ℝ := fun g =>
      (lam i * v i * g i) * (lam j * v j * g j) / (1 + ∑ k, lam k * (g k) ^ 2)
    have hmp := measurePreserving_flip i
    have hF_cont : Continuous F :=
      ((continuous_const.mul (continuous_apply i)).mul
        (continuous_const.mul (continuous_apply j))).div
        (continuous_const.add (continuous_finsetSum _ fun k _ =>
          continuous_const.mul ((continuous_apply k).pow 2))) (fun g => (hden_pos g).ne')
    have hflip : ∫ g, F (Function.update g i (-g i)) ∂(γn n) = ∫ g, F g ∂(γn n) := by
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable hF_cont.aestronglyMeasurable]
    have hneg : ∀ g : Fin n → ℝ, F (Function.update g i (-g i)) = -F g := fun g => by
      dsimp only [F]
      have hden_eq : ∑ k, lam k * (Function.update g i (-g i) k) ^ 2 = ∑ k, lam k * (g k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst hk; simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      rw [hden_eq, Function.update_self, Function.update_of_ne hij.symm]
      ring
    have h1 : ∫ g, F g ∂(γn n) = -∫ g, F g ∂(γn n) := by
      calc ∫ g, F g ∂(γn n) = ∫ g, F (Function.update g i (-g i)) ∂(γn n) := hflip.symm
        _ = ∫ g, -F g ∂(γn n) := integral_congr_ae (Filter.Eventually.of_forall hneg)
        _ = -∫ g, F g ∂(γn n) := integral_neg _
    linarith
  have hsum_int : ∫ g : Fin n → ℝ, (∑ i, lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) =
      ∑ i, ∫ g : Fin n → ℝ, (lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_ij i j,
        Finset.sum_eq_single i (fun j _ hji => hcross_zero i j hji.symm) (by simp)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => by ring)
  rw [hsum_int, ← Finset.sum_sub_distrib]
  have hrewrite : ∀ i : Fin n,
      lam i * v i ^ 2 - ∫ g : Fin n → ℝ, (lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) =
        v i ^ 2 * (lam i * ∫ g : Fin n → ℝ,
          (1 + ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2) /
            (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n)) := fun i => by
    have hfactor : ∀ g : Fin n → ℝ,
        (lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) =
          v i ^ 2 * lam i * (lam i * (g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2)) := fun g => by ring
    simp_rw [hfactor]
    rw [integral_const_mul]
    have hconst : (1 : ℝ) = ∫ _ : Fin n → ℝ, (1 : ℝ) ∂(γn n) := by simp
    have h1sub : 1 - ∫ g : Fin n → ℝ, lam i * (g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) =
        ∫ g : Fin n → ℝ, (1 + ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2) /
          (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n) := by
      have hint_term : Integrable (fun g : Fin n → ℝ => lam i * (g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2)) (γn n) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun g => ?_)
        · have hc : Continuous (fun g : Fin n → ℝ => lam i * (g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2)) :=
            (continuous_const.mul ((continuous_apply i).pow 2)).div
              (continuous_const.add (continuous_finsetSum _ fun k _ =>
                continuous_const.mul ((continuous_apply k).pow 2))) (fun g => (hden_pos g).ne')
          exact hc.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hlam_pos i).le (sq_nonneg _)) (hden_pos g).le)]
          rw [div_le_one (hden_pos g)]
          have := Finset.single_le_sum (f := fun k => lam k * (g k) ^ 2)
            (fun k _ => mul_nonneg (hlam_pos k).le (sq_nonneg _)) (Finset.mem_univ i)
          linarith
      have hsub_int := integral_sub (integrable_const (1 : ℝ)) hint_term
      have hconst1 : ∫ _ : Fin n → ℝ, (1 : ℝ) ∂(γn n) = 1 := by simp
      rw [hconst1] at hsub_int
      rw [← hsub_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have hsum_er := Finset.add_sum_erase Finset.univ (fun k => lam k * (g k) ^ 2) (Finset.mem_univ i)
      have h1 : 1 - lam i * (g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) =
          (1 + ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2) / (1 + ∑ k, lam k * (g k) ^ 2) := by
        field_simp [(hden_pos g).ne']
        linarith
      exact h1
    rw [← h1sub]; ring
  calc ∑ i, (lam i * v i ^ 2 - ∫ g : Fin n → ℝ, (lam i * v i * g i) ^ 2 / (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n))
      = ∑ i, v i ^ 2 * (lam i * ∫ g : Fin n → ℝ,
          (1 + ∑ k ∈ Finset.univ.erase i, lam k * (g k) ^ 2) /
            (1 + ∑ k, lam k * (g k) ^ 2) ∂(γn n)) := Finset.sum_congr rfl fun i _ => hrewrite i
    _ ≤ ∑ i, v i ^ 2 * (∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (single_coord_bound lam hlam_pos hlam_sum i) (sq_nonneg _)
    _ = ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 := by rw [← Finset.sum_mul, hv_norm, one_mul]

private lemma exists_ortho_mapping_e0 {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.transpose * Q = 1 ∧ Q.mulVec (Pi.single ⟨0, hn⟩ 1) = u := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
  by_cases h : u = e0
  · refine ⟨1, by simp, by rw [Matrix.one_mulVec, h]⟩
  · let w : Fin n → ℝ := u - e0
    have hw_ne : w ⬝ᵥ w ≠ 0 := by
      intro hz
      apply h
      ext i
      have hsq : ∑ j, (w j) ^ 2 = 0 := by simpa [dotProduct, sq] using hz
      have hwi : (w i) ^ 2 = 0 :=
        le_antisymm (le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)) hsq.le) (sq_nonneg _)
      have : w i = 0 := sq_eq_zero_iff.mp hwi
      dsimp only [w] at this
      simp only [Pi.sub_apply] at this
      linarith
    let c : ℝ := 2 / (w ⬝ᵥ w)
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec w w
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - c • M
    have hQt : Q.transpose = Q := by
      ext i j; simp [Q, M, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    have hM2 : M * M = (w ⬝ᵥ w) • M := by
      ext i j
      simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ2 : Q * Q = 1 := by
      have h1 : Q * Q = 1 - (2 * c) • M + (c ^ 2 * (w ⬝ᵥ w)) • M := by
        dsimp only [Q]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, hM2]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hcoeff : c ^ 2 * (w ⬝ᵥ w) = 2 * c := by
        dsimp only [c]; field_simp [hw_ne]
      rw [h1, hcoeff]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    refine ⟨Q, by rw [hQt, hQ2], ?_⟩
    ext i
    have hwe0 : w ⬝ᵥ e0 = u ⟨0, hn⟩ - 1 := by
      dsimp only [w]
      rw [sub_dotProduct, he0]
      simp [e0, dotProduct, Pi.single_apply]
    have hww : w ⬝ᵥ w = 2 - 2 * u ⟨0, hn⟩ := by
      dsimp only [w]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, he0, dotProduct_comm u e0]
      have : e0 ⬝ᵥ u = u ⟨0, hn⟩ := by simp [e0, dotProduct, Pi.single_apply]
      linarith
    have hMe0 : M.mulVec e0 i = (w ⬝ᵥ e0) * w i := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) = e0 from rfl, hMe0, hwe0]
    dsimp only [c]
    have h1 : 2 / (w ⬝ᵥ w) * (u ⟨0, hn⟩ - 1) = -1 := by
      rw [hww] at hw_ne ⊢
      have hne1 : 1 - u ⟨0, hn⟩ ≠ 0 := fun h0 => hw_ne (by linarith)
      field_simp [hw_ne, hne1]; ring
    have : 2 / (w ⬝ᵥ w) * ((u ⟨0, hn⟩ - 1) * w i) = -w i := by
      calc 2 / (w ⬝ᵥ w) * ((u ⟨0, hn⟩ - 1) * w i)
          = (2 / (w ⬝ᵥ w) * (u ⟨0, hn⟩ - 1)) * w i := by ring
        _ = -w i := by rw [h1]; ring
    dsimp only [w] at this ⊢
    simp only [Pi.sub_apply] at this ⊢
    linarith

private lemma objective_diag_e0 {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.transpose * Q = 1) (e0 : Fin n) (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1)
    (hQe0 : Q.mulVec (Pi.single e0 1) = u) (lam : Fin n → ℝ) (hlam_pos : ∀ j, 0 < lam j) :
    OMA.S_mo_481920.objective u (Q * Matrix.diagonal lam * Q.transpose) =
      lam e0 - ∫ g : Fin n → ℝ, (lam e0 * g e0) ^ 2 / (1 + ∑ j, lam j * (g j) ^ 2) ∂(γn n) := by
  have hQtu : Q.transpose.mulVec u = Pi.single e0 1 := by
    rw [← hQe0, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  dsimp only [OMA.S_mo_481920.objective]
  have hXu : (Q * Matrix.diagonal lam * Q.transpose).mulVec u = lam e0 • u := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtu]
    have h1 : (Matrix.diagonal lam).mulVec (Pi.single e0 1) = lam e0 • Pi.single e0 1 := by
      ext j; by_cases hj : j = e0 <;> simp [hj, Matrix.mulVec_diagonal]
    rw [h1, Matrix.mulVec_smul, hQe0]
  rw [hXu, smul_dotProduct, hu, smul_eq_mul, mul_one]
  congr 1
  have hmp := measurePreserving_ortho Q hQ
  have hf_cont : Continuous (fun g : Fin n → ℝ =>
      ((lam e0 • u) ⬝ᵥ g) ^ 2 / (1 + (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g)) := by
    have hden_ne : ∀ g : Fin n → ℝ,
        1 + (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g ≠ 0 := fun g => by
      have hnn : 0 ≤ (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g := by
        have h1 : (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g =
            ∑ j, lam j * (Q.transpose.mulVec g j) ^ 2 := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
        rw [h1]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hlam_pos j).le (sq_nonneg _)
      linarith
    have hc_lin : Continuous (fun g : Fin n → ℝ => (Q * Matrix.diagonal lam * Q.transpose).mulVec g) :=
      LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (Q * Matrix.diagonal lam * Q.transpose))
    have hc1 : Continuous (fun g : Fin n → ℝ => (lam e0 • u) ⬝ᵥ g) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have hc2 : Continuous (fun g : Fin n → ℝ => (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hc_lin).mul (continuous_apply i)
    exact (hc1.pow 2).div (continuous_const.add hc2) hden_ne
  change ∫ g : Fin n → ℝ, ((lam e0 • u) ⬝ᵥ g) ^ 2 /
      (1 + (Q * Matrix.diagonal lam * Q.transpose).mulVec g ⬝ᵥ g) ∂(γn n) = _
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hnum : (lam e0 • u) ⬝ᵥ Q.mulVec g = lam e0 * g e0 := by
    rw [smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← dotProduct_comm, hQtu]
    simp [dotProduct, Pi.single_apply]
  have hden : (Q * Matrix.diagonal lam * Q.transpose).mulVec (Q.mulVec g) ⬝ᵥ Q.mulVec g =
      ∑ j, lam j * (g j) ^ 2 := by
    have hM : Q.transpose * (Q * Matrix.diagonal lam * Q.transpose) * Q = Matrix.diagonal lam := by
      calc Q.transpose * (Q * Matrix.diagonal lam * Q.transpose) * Q
          = (Q.transpose * Q) * Matrix.diagonal lam * (Q.transpose * Q) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
    rw [dot_mulVec_ortho, hM]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [hnum, hden]

private lemma lower_bound_tendsto {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∀ ε > 0, ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X.trace = 1 ∧
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 - ε < OMA.S_mo_481920.objective u X := by
  obtain ⟨Q, hQ, hQe0⟩ := exists_ortho_mapping_e0 hn u hu
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hQtu : Q.transpose.mulVec u = Pi.single ⟨0, hn⟩ 1 := by
    rw [← hQe0, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  let e0 : Fin n := ⟨0, hn⟩
  -- Define sequence X_k with eigenvalues (1 - (n-1)/(n*(k+2))) at e0 and 1/(n*(k+2)) elsewhere
  let δ : ℕ → ℝ := fun k => 1 / ((n : ℝ) * ((k : ℝ) + 2))
  have hδ_pos : ∀ k, 0 < δ k := fun k => by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hδ_lt : ∀ k, (n : ℝ) * δ k < 1 := fun k => by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    nlinarith
  let lam : ℕ → Fin n → ℝ := fun k j => if j = e0 then 1 - ((n : ℝ) - 1) * δ k else δ k
  have hlam_pos : ∀ k j, 0 < lam k j := fun k j => by
    dsimp only [lam]
    split_ifs
    · linarith [hδ_lt k, hδ_pos k]
    · exact hδ_pos k
  have hlam_sum : ∀ k, ∑ j, lam k j = 1 := fun k => by
    dsimp only [lam]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase e0, (if j = e0 then 1 - ((n : ℝ) - 1) * δ k else δ k) =
        ((n : ℝ) - 1) * δ k := by
      rw [Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    linarith
  let X : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => Q * Matrix.diagonal (lam k) * Q.transpose
  have hX_pd : ∀ k, (X k).PosDef := fun k => by
    have hdiag_pd : (Matrix.diagonal (lam k)).PosDef := Matrix.posDef_diagonal_iff.mpr (hlam_pos k)
    have hQ_inj : Function.Injective Q.transpose.mulVec := fun x y hxy => by
      have : Q.mulVec (Q.transpose.mulVec x) = Q.mulVec (Q.transpose.mulVec y) := congr_arg Q.mulVec hxy
      simpa [Matrix.mulVec_mulVec, hQ'] using this
    simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_pd.mul_mul_conjTranspose_same (B := Q) (by
        intro v w hvw
        have hvw' : Q.transpose.mulVec v = Q.transpose.mulVec w := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_transpose] using hvw
        exact hQ_inj hvw')
  have hX_tr : ∀ k, (X k).trace = 1 := fun k => by
    dsimp only [X]
    rw [Matrix.trace_mul_cycle, hQ, Matrix.one_mul, Matrix.trace_diagonal, hlam_sum k]
  have hobj_k : ∀ k, OMA.S_mo_481920.objective u (X k) =
      lam k e0 - ∫ g : Fin n → ℝ,
        (lam k e0 * g e0) ^ 2 / (1 + ∑ j, lam k j * (g j) ^ 2) ∂(γn n) := fun k =>
    objective_diag_e0 Q hQ e0 u hu hQe0 (lam k) (hlam_pos k)
  -- Show objective u (X k) → ∫ 1 / (1 + z^2) dγ1 by DCT
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ]
    have h1 : Tendsto (fun k : ℕ => (n : ℝ) * ((k : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (Nat.cast_pos.mpr hn)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop h1
  have hlam0_tend : Tendsto (fun k => lam k e0) atTop (𝓝 1) := by
    have : (fun k => lam k e0) = fun k => 1 - ((n : ℝ) - 1) * δ k := by ext k; simp [lam]
    rw [this]
    simpa using tendsto_const_nhds.sub (hδ_tend.const_mul ((n : ℝ) - 1))
  have hint_tend : Tendsto
      (fun k => ∫ g : Fin n → ℝ, (lam k e0 * g e0) ^ 2 / (1 + ∑ j, lam k j * (g j) ^ 2) ∂(γn n))
      atTop (𝓝 (∫ g : Fin n → ℝ, (g e0) ^ 2 / (1 + (g e0) ^ 2) ∂(γn n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro k
      have hden_ne : ∀ g : Fin n → ℝ, 1 + ∑ j, lam k j * (g j) ^ 2 ≠ 0 := fun g => by
        have : 0 ≤ ∑ j, lam k j * (g j) ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hlam_pos k j).le (sq_nonneg _)
        linarith
      have hc : Continuous (fun g : Fin n → ℝ => (lam k e0 * g e0) ^ 2 / (1 + ∑ j, lam k j * (g j) ^ 2)) :=
        ((continuous_const.mul (continuous_apply e0)).pow 2).div
          (continuous_const.add (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).pow 2))) hden_ne
      exact hc.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun g => ?_
      have hden_pos : 0 < 1 + ∑ j, lam k j * (g j) ^ 2 := by
        have : 0 ≤ ∑ j, lam k j * (g j) ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hlam_pos k j).le (sq_nonneg _)
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), div_le_one hden_pos]
      have hle1 : lam k e0 ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => (hlam_pos k j).le) (Finset.mem_univ e0)
        linarith [hlam_sum k]
      have hle_sum : lam k e0 * (g e0) ^ 2 ≤ ∑ j, lam k j * (g j) ^ 2 :=
        Finset.single_le_sum (f := fun j => lam k j * (g j) ^ 2)
          (fun j _ => mul_nonneg (hlam_pos k j).le (sq_nonneg _)) (Finset.mem_univ e0)
      nlinarith [sq_nonneg (g e0), hlam_pos k e0]
    · refine Filter.Eventually.of_forall fun g => ?_
      have hnum : Tendsto (fun k => (lam k e0 * g e0) ^ 2) atTop (𝓝 ((g e0) ^ 2)) := by
        simpa using (hlam0_tend.mul_const (g e0)).pow 2
      have hsum_tend : Tendsto (fun k => ∑ j, lam k j * (g j) ^ 2) atTop (𝓝 ((g e0) ^ 2)) := by
        have h1 : ∀ k, ∑ j, lam k j * (g j) ^ 2 =
            lam k e0 * (g e0) ^ 2 + (∑ j ∈ Finset.univ.erase e0, (g j) ^ 2) * δ k := fun k => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [lam, (Finset.mem_erase.mp hj).1, mul_comm]
        simp_rw [h1]
        simpa using (hlam0_tend.mul_const ((g e0) ^ 2)).add
          (hδ_tend.const_mul (∑ j ∈ Finset.univ.erase e0, (g j) ^ 2))
      exact hnum.div (tendsto_const_nhds.add hsum_tend) (by positivity)
  have hlim_eq : 1 - ∫ g : Fin n → ℝ, (g e0) ^ 2 / (1 + (g e0) ^ 2) ∂(γn n) =
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1 := by
    have hmp := measurePreserving_eval (fun _ : Fin n => γ1) e0
    have hc1 : Continuous (fun z : ℝ => z ^ 2 / (1 + z ^ 2)) :=
      (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
        (fun z => (by positivity : (0 : ℝ) < 1 + z ^ 2).ne')
    have heval : ∫ g : Fin n → ℝ, (g e0) ^ 2 / (1 + (g e0) ^ 2) ∂(γn n) =
        ∫ z : ℝ, z ^ 2 / (1 + z ^ 2) ∂γ1 := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc1.aestronglyMeasurable]
    rw [heval]
    have hconst : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂γ1 := by simp
    have hint : Integrable (fun z : ℝ => z ^ 2 / (1 + z ^ 2)) γ1 := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hc1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    have hsub_int := integral_sub (integrable_const (1 : ℝ)) hint
    rw [← hconst] at hsub_int
    rw [← hsub_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    field_simp [(by positivity : (0 : ℝ) < 1 + z ^ 2).ne']
    ring
  have hobj_tend : Tendsto (fun k => OMA.S_mo_481920.objective u (X k)) atTop
      (𝓝 (∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1)) := by
    simp_rw [hobj_k]
    rw [← hlim_eq]
    exact hlam0_tend.sub hint_tend
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hobj_tend ε hε
  refine ⟨X k, hX_pd k, hX_tr k, ?_⟩
  have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hk k le_rfl)
  linarith

end Mo481920Proof

open Mo481920Proof in
theorem OMA.solution : type_of% @OMA.S_mo_481920.main := by
  intro n u hu
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp [dotProduct] at hu
  let S : Set ℝ := {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
    X.PosDef ∧ X.trace = 1 ∧ v = OMA.S_mo_481920.objective u X}
  obtain ⟨X0, hX0_pd, hX0_tr, _⟩ := lower_bound_tendsto hn u hu 1 zero_lt_one
  have hne : S.Nonempty := ⟨OMA.S_mo_481920.objective u X0, X0, hX0_pd, hX0_tr, rfl⟩
  have hbdd : BddAbove S := ⟨∫ z : ℝ, 1 / (1 + z ^ 2) ∂γ1, by
    rintro v ⟨X, hX_pd, hX_tr, rfl⟩
    exact upper_bound u hu X hX_pd hX_tr⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le hne fun v ⟨X, hX_pd, hX_tr, hv⟩ => hv ▸ upper_bound u hu X hX_pd hX_tr
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨X, hX_pd, hX_tr, hlt⟩ := lower_bound_tendsto hn u hu ε hε
    have hmem : OMA.S_mo_481920.objective u X ≤ sSup S := le_csSup hbdd ⟨X, hX_pd, hX_tr, rfl⟩
    linarith
