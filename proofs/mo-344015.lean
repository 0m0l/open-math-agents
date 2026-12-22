-- Credit: @longvvy
import OMAStatements.S_mo_344015

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.Proof_mo_344015

open OMA.S_mo_344015

private noncomputable def gaussPi (d : ℕ) : Measure (Point d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

private instance instIsProbGaussPi (d : ℕ) : IsProbabilityMeasure (gaussPi d) := by
  unfold gaussPi
  infer_instance

private noncomputable def normMap {d : ℕ} (z : Point d) : Point d :=
  fun i => z i / Real.sqrt (∑ j, (z j) ^ 2)

private lemma sphereLaw_eq (d : ℕ) : sphereLaw d = (gaussPi d).map normMap := rfl

private lemma measurable_normMap (d : ℕ) : Measurable (normMap (d := d)) := by
  unfold normMap
  refine measurable_pi_lambda _ fun i => ?_
  refine (measurable_pi_apply i).div ?_
  refine Measurable.sqrt ?_
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).pow_const 2

private lemma isProb_sphereLaw (d : ℕ) : IsProbabilityMeasure (sphereLaw d) := by
  rw [sphereLaw_eq]
  exact Measure.isProbabilityMeasure_map (measurable_normMap d).aemeasurable

private lemma normMap_sq_le_one {d : ℕ} (z : Point d) :
    ∑ i, (normMap z i) ^ 2 ≤ 1 := by
  unfold normMap
  by_cases h0 : ∑ j, (z j) ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < ∑ j, (z j) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have hsq : Real.sqrt (∑ j, (z j) ^ 2) ^ 2 = ∑ j, (z j) ^ 2 := Real.sq_sqrt hpos.le
    have heq : ∑ i, (z i / Real.sqrt (∑ j, (z j) ^ 2)) ^ 2 = 1 := by
      calc
        ∑ i, (z i / Real.sqrt (∑ j, (z j) ^ 2)) ^ 2
            = ∑ i, (z i) ^ 2 / Real.sqrt (∑ j, (z j) ^ 2) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
        _ = (∑ i, (z i) ^ 2) / Real.sqrt (∑ j, (z j) ^ 2) ^ 2 := by
              rw [← Finset.sum_div]
        _ = 1 := by rw [hsq, div_self h0]
    exact heq.le

private lemma normMap_abs_le_one {d : ℕ} (z : Point d) (i : Fin d) :
    |normMap z i| ≤ 1 := by
  have h1 : (normMap z i) ^ 2 ≤ ∑ j, (normMap z j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (normMap z j)) (Finset.mem_univ i)
  have h2 : (normMap z i) ^ 2 ≤ 1 := h1.trans (normMap_sq_le_one z)
  nlinarith [sq_abs (normMap z i)]

private lemma sphereLaw_ae_ball (d : ℕ) :
    ∀ᵐ u ∂(sphereLaw d), u ∈ Metric.closedBall (0 : Point d) 1 := by
  rw [sphereLaw_eq, ae_iff]
  change (Measure.map normMap (gaussPi d)) (Metric.closedBall (0 : Point d) 1)ᶜ = 0
  rw [Measure.map_apply (measurable_normMap d) measurableSet_closedBall.compl]
  have hpre : normMap ⁻¹' (Metric.closedBall (0 : Point d) 1)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_not, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simpa [Real.norm_eq_abs] using normMap_abs_le_one z i
  rw [hpre, measure_empty]

private lemma normMap_sq_ae_eq_one {d : ℕ} (hd : 0 < d) :
    ∀ᵐ u ∂(sphereLaw d), ∑ i, (u i) ^ 2 = 1 := by
  let S : Set (Point d) := {u | ∑ i, (u i) ^ 2 = 1}
  have hm : MeasurableSet S :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
      measurable_const
  rw [sphereLaw_eq, ae_iff]
  change (Measure.map normMap (gaussPi d)) Sᶜ = 0
  rw [Measure.map_apply (measurable_normMap d) hm.compl]
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (gaussPi d) {z : Point d | z i₀ = 0} = 0 := by
    have hmp : MeasurePreserving (fun z : Point d => z i₀) (gaussPi d) (gaussianReal 0 1) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i₀
    have hpre : {z : Point d | z i₀ = 0} = (fun z : Point d => z i₀) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have hsub : normMap ⁻¹' Sᶜ ⊆ {z : Point d | z i₀ = 0} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff, S] at hz
    change ¬∑ i, (normMap z i) ^ 2 = 1 at hz
    by_contra hnz
    apply hz
    have hpos : 0 < ∑ j, (z j) ^ 2 := by
      have h1 : 0 < (z i₀) ^ 2 := sq_pos_of_ne_zero hnz
      have h2 : (z i₀) ^ 2 ≤ ∑ j, (z j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i₀)
      linarith
    unfold normMap
    have hsq : Real.sqrt (∑ j, (z j) ^ 2) ^ 2 = ∑ j, (z j) ^ 2 := Real.sq_sqrt hpos.le
    calc
      ∑ i, (z i / Real.sqrt (∑ j, (z j) ^ 2)) ^ 2
          = (∑ i, (z i) ^ 2) / Real.sqrt (∑ j, (z j) ^ 2) ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => div_pow _ _ _
      _ = 1 := by rw [hsq, div_self hpos.ne']
  exact measure_mono_null hsub hne

private lemma gaussian_neg_mp :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_neg, ?_⟩
  rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]

private lemma flip_mp {d : ℕ} (i : Fin d) :
    MeasurePreserving (fun z : Point d => Function.update z i (-z i)) (gaussPi d) (gaussPi d) := by
  let f : Fin d → ℝ → ℝ := fun k => if k = i then (fun x => -x) else id
  have hmp : ∀ k, MeasurePreserving (f k) (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro k
    by_cases hk : k = i
    · simp only [f, hk, ↓reduceIte]; exact gaussian_neg_mp
    · simp only [f, hk, ↓reduceIte]; exact MeasurePreserving.id _
  have heq : (fun z : Point d => Function.update z i (-z i)) = (fun z k => f k (z k)) := by
    ext z k
    by_cases hk : k = i <;> simp [f, Function.update, hk]
  rw [heq]
  exact MeasureTheory.measurePreserving_pi _ _ hmp

private lemma sphereLaw_integrable_mul {d : ℕ} (i j : Fin d) :
    Integrable (fun u : Point d => u i * u j) (sphereLaw d) := by
  have := isProb_sphereLaw d
  refine Integrable.of_bound ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable 1 ?_
  filter_upwards [sphereLaw_ae_ball d] with u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hu
  have hi : |u i| ≤ 1 := by simpa [Real.norm_eq_abs] using hu i
  have hj : |u j| ≤ 1 := by simpa [Real.norm_eq_abs] using hu j
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul hi hj (abs_nonneg _) zero_le_one

private lemma sphereLaw_integral_mul_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (∫ u, u i * u j ∂(sphereLaw d)) = 0 := by
  have hmul_meas : AEStronglyMeasurable (fun u : Point d => u i * u j) (Measure.map normMap (gaussPi d)) :=
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
  rw [sphereLaw_eq, MeasureTheory.integral_map (measurable_normMap d).aemeasurable hmul_meas]
  let flip := fun z : Point d => Function.update z i (-z i)
  have hnorm_sum : ∀ z : Point d, ∑ k, (flip z k) ^ 2 = ∑ k, (z k) ^ 2 := by
    intro z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun k => (z k) ^ 2) (Finset.mem_univ i)]
    have h1 : (flip z i) ^ 2 = (z i) ^ 2 := by simp [flip]
    have h2 : ∑ k ∈ Finset.univ.erase i, (flip z k) ^ 2 =
        ∑ k ∈ Finset.univ.erase i, (z k) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [flip, hki]
    rw [h1, h2]
  have hflip_val : ∀ z : Point d, normMap (flip z) i * normMap (flip z) j =
      -(normMap z i * normMap z j) := by
    intro z
    unfold normMap
    rw [hnorm_sum z]
    have hfi : flip z i = -z i := by simp [flip]
    have hfj : flip z j = z j := by simp [flip, hij.symm]
    rw [hfi, hfj]
    ring
  have hmp : MeasurePreserving flip (gaussPi d) (gaussPi d) := flip_mp i
  have hprod_meas : AEStronglyMeasurable (fun z : Point d => normMap z i * normMap z j) (gaussPi d) :=
    (show Measurable (fun z : Point d => normMap z i * normMap z j) from
      ((measurable_pi_apply i).comp (measurable_normMap d)).mul
        ((measurable_pi_apply j).comp (measurable_normMap d))).aestronglyMeasurable
  have heq : (∫ z, normMap z i * normMap z j ∂(gaussPi d)) =
      -(∫ z, normMap z i * normMap z j ∂(gaussPi d)) := by
    calc
      (∫ z, normMap z i * normMap z j ∂(gaussPi d))
          = ∫ z, normMap z i * normMap z j ∂(Measure.map flip (gaussPi d)) := by rw [hmp.map_eq]
      _ = ∫ z, normMap (flip z) i * normMap (flip z) j ∂(gaussPi d) :=
            MeasureTheory.integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hprod_meas)
      _ = ∫ z, -(normMap z i * normMap z j) ∂(gaussPi d) :=
            integral_congr_ae (Eventually.of_forall hflip_val)
      _ = -(∫ z, normMap z i * normMap z j ∂(gaussPi d)) := integral_neg _
  linarith

private lemma sphereLaw_integral_sq {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (∫ u, (u i) ^ 2 ∂(sphereLaw d)) = 1 / (d : ℝ) := by
  have := isProb_sphereLaw d
  have hconst : ∀ j : Fin d, (∫ u, (u j) ^ 2 ∂(sphereLaw d)) = (∫ u, (u i) ^ 2 ∂(sphereLaw d)) := by
    intro j
    let σ := Equiv.swap i j
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ
    have hmp : MeasurePreserving e (gaussPi d) (gaussPi d) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin d => gaussianReal 0 1) σ
    have he_apply : ∀ z k, e z (σ k) = z k := fun z k => by
      change Equiv.piCongrLeft (fun _ : Fin d => ℝ) σ z (σ k) = z k
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin d => ℝ) σ z k
    have hsum : ∀ z : Point d, ∑ k, (e z k) ^ 2 = ∑ k, (z k) ^ 2 := fun z => by
      rw [← Equiv.sum_comp σ (fun k => (e z k) ^ 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he_apply z k]
    have hnorm : ∀ z : Point d, normMap (e z) i = normMap z j := fun z => by
      unfold normMap
      rw [hsum z]
      have hσ : σ j = i := Equiv.swap_apply_right i j
      rw [← hσ, he_apply z j]
    rw [sphereLaw_eq,
        MeasureTheory.integral_map (measurable_normMap d).aemeasurable
          ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable,
        MeasureTheory.integral_map (measurable_normMap d).aemeasurable
          ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable]
    calc
      (∫ z, (normMap z j) ^ 2 ∂(gaussPi d))
          = ∫ z, (normMap (e z) i) ^ 2 ∂(gaussPi d) := by
            refine integral_congr_ae (Eventually.of_forall fun z => congrArg (· ^ 2) (hnorm z).symm)
      _ = ∫ z, (normMap z i) ^ 2 ∂(gaussPi d) :=
            hmp.integral_comp' (fun z => (normMap z i) ^ 2)
  have hint : ∀ j : Fin d, Integrable (fun u : Point d => (u j) ^ 2) (sphereLaw d) := by
    intro j
    simpa only [sq] using sphereLaw_integrable_mul j j
  have hsum1 : ∑ j : Fin d, (∫ u, (u j) ^ 2 ∂(sphereLaw d)) = 1 := by
    rw [← integral_finsetSum Finset.univ fun j _ => hint j]
    have h_ae : (fun u : Point d => ∑ j : Fin d, (u j) ^ 2) =ᵐ[sphereLaw d] (fun _ => (1 : ℝ)) :=
      normMap_sq_ae_eq_one hd
    rw [integral_congr_ae h_ae]
    simp
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  exact eq_div_of_mul_eq hd_pos.ne' (by linarith)

lemma quadratic_integral {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u, quadratic A u ∂(sphereLaw d)) = A.trace / (d : ℝ) := by
  have hint : ∀ i j : Fin d, Integrable (fun u : Point d => u i * A i j * u j) (sphereLaw d) := by
    intro i j
    have h : (fun u : Point d => u i * A i j * u j) = fun u => A i j * (u i * u j) := by
      ext u; ring
    rw [h]
    exact (sphereLaw_integrable_mul i j).const_mul _
  have hint_row : ∀ i : Fin d, Integrable (fun u : Point d => ∑ j : Fin d, u i * A i j * u j) (sphereLaw d) :=
    fun i => integrable_finsetSum _ fun j _ => hint i j
  unfold quadratic
  rw [integral_finsetSum _ fun i _ => hint_row i]
  have hdiag : ∀ i : Fin d, (∫ u, ∑ j : Fin d, u i * A i j * u j ∂(sphereLaw d)) = A i i * (1 / (d : ℝ)) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint i j]
    have hterm : ∀ j : Fin d, (∫ u, u i * A i j * u j ∂(sphereLaw d)) =
        if j = i then A i i * (1 / (d : ℝ)) else 0 := by
      intro j
      have h : (fun u : Point d => u i * A i j * u j) = fun u => A i j * (u i * u j) := by
        ext u; ring
      rw [h, integral_const_mul]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hsq : (fun u : Point d => u j * u j) = fun u => (u j) ^ 2 := by ext u; ring
        rw [hsq, sphereLaw_integral_sq hd j]
      · simp only [hji, ↓reduceIte, sphereLaw_integral_mul_ne (Ne.symm hji), mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hdiag, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
  ring

lemma fisher_trace {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d) :
    (fisher p θ₀).trace = ∑ x, p θ₀ x * ∑ i, (logScore p θ₀ x i) ^ 2 := by
  unfold fisher Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def γ {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (x : Fin m) (u : Point d) (r : ℝ) : ℝ :=
  p (θ₀ + r • u) x

private noncomputable def γ' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (x : Fin m) (u : Point d) (r : ℝ) : ℝ :=
  fderiv ℝ (fun θ => p θ x) (θ₀ + r • u) u

private noncomputable def γ'' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (x : Fin m) (u : Point d) (r : ℝ) : ℝ :=
  (fderiv ℝ (fun θ => fderiv ℝ (fun θ' => p θ' x) θ) (θ₀ + r • u) u) u

private noncomputable def φ {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (u : Point d) (r : ℝ) : ℝ :=
  divergence p (θ₀ + r • u) θ₀

private noncomputable def φ' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (u : Point d) (r : ℝ) : ℝ :=
  ∑ x, γ' p θ₀ x u r * (Real.log (γ p θ₀ x u r / p θ₀ x) + 1)

private noncomputable def φ'' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (u : Point d) (r : ℝ) : ℝ :=
  ∑ x, (γ'' p θ₀ x u r * (Real.log (γ p θ₀ x u r / p θ₀ x) + 1) +
    (γ' p θ₀ x u r) ^ 2 / γ p θ₀ x u r)

private lemma hasDeriv_γ {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) (x : Fin m) (u : Point d) (r : ℝ) :
    HasDerivAt (γ p θ₀ x u) (γ' p θ₀ x u r) r := by
  have h1 := ((hsmooth x).differentiable (by decide) (θ₀ + r • u)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => θ₀ + t • u) u r := by
    simpa using (hasDerivAt_id r).smul_const u |>.const_add θ₀
  exact h1.comp_hasDerivAt r h2

private lemma hasDeriv_γ' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) (x : Fin m) (u : Point d) (r : ℝ) :
    HasDerivAt (γ' p θ₀ x u) (γ'' p θ₀ x u r) r := by
  have hc1 : ContDiff ℝ 1 (fun θ => fderiv ℝ (fun θ' => p θ' x) θ) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hsmooth x)).2.2
  have h1 : HasFDerivAt (fun θ => fderiv ℝ (fun θ' => p θ' x) θ)
      (fderiv ℝ (fun θ => fderiv ℝ (fun θ' => p θ' x) θ) (θ₀ + r • u)) (θ₀ + r • u) :=
    (hc1.differentiable (by decide) (θ₀ + r • u)).hasFDerivAt
  have h1u : HasFDerivAt (fun θ => fderiv ℝ (fun θ' => p θ' x) θ u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp
        (fderiv ℝ (fun θ => fderiv ℝ (fun θ' => p θ' x) θ) (θ₀ + r • u))) (θ₀ + r • u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (θ₀ + r • u) h1
  have h2 : HasDerivAt (fun t : ℝ => θ₀ + t • u) u r := by
    simpa using (hasDerivAt_id r).smul_const u |>.const_add θ₀
  exact h1u.comp_hasDerivAt r h2

private lemma sum_γ'_eq_zero {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hsum : ∀ θ, ∑ x, p θ x = 1) (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x))
    (u : Point d) (r : ℝ) :
    ∑ x, γ' p θ₀ x u r = 0 := by
  have hsum_d : HasDerivAt (fun t => ∑ x, γ p θ₀ x u t) (∑ x, γ' p θ₀ x u r) r :=
    HasDerivAt.fun_sum fun x _ => hasDeriv_γ p θ₀ hsmooth x u r
  have hconst : (fun t => ∑ x, γ p θ₀ x u t) = fun _ => (1 : ℝ) := by
    ext t; exact hsum (θ₀ + t • u)
  rw [hconst] at hsum_d
  exact hsum_d.unique (hasDerivAt_const r (1 : ℝ))

private lemma sum_γ''_eq_zero {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hsum : ∀ θ, ∑ x, p θ x = 1) (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x))
    (u : Point d) (r : ℝ) :
    ∑ x, γ'' p θ₀ x u r = 0 := by
  have hsum_d : HasDerivAt (fun t => ∑ x, γ' p θ₀ x u t) (∑ x, γ'' p θ₀ x u r) r :=
    HasDerivAt.fun_sum fun x _ => hasDeriv_γ' p θ₀ hsmooth x u r
  have hconst : (fun t => ∑ x, γ' p θ₀ x u t) = fun _ => (0 : ℝ) := by
    ext t; exact sum_γ'_eq_zero p θ₀ hsum hsmooth u t
  rw [hconst] at hsum_d
  exact hsum_d.unique (hasDerivAt_const r (0 : ℝ))

private lemma hasDeriv_φ {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x))
    (u : Point d) (r : ℝ) :
    HasDerivAt (φ p θ₀ u) (φ' p θ₀ u r) r := by
  unfold φ φ' divergence
  refine HasDerivAt.fun_sum fun x _ => ?_
  have hdiv' : HasDerivAt (fun t => Real.log (γ p θ₀ x u t / p θ₀ x))
      ((γ' p θ₀ x u r / p θ₀ x) / (γ p θ₀ x u r / p θ₀ x)) r :=
    (((hasDeriv_γ p θ₀ hsmooth x u r).div_const (p θ₀ x)).log
      (ne_of_gt (div_pos (hpos _ x) (hpos θ₀ x))))
  refine ((hasDeriv_γ p θ₀ hsmooth x u r).mul hdiv').congr_deriv ?_
  have hp0 : p θ₀ x ≠ 0 := ne_of_gt (hpos θ₀ x)
  have hpr : γ p θ₀ x u r ≠ 0 := ne_of_gt (hpos _ x)
  have hdiv_simpl : (γ' p θ₀ x u r / p θ₀ x) / (γ p θ₀ x u r / p θ₀ x) = γ' p θ₀ x u r / γ p θ₀ x u r := by
    field_simp [hp0, hpr]
  rw [hdiv_simpl, mul_div_cancel₀ _ hpr]
  ring

private lemma hasDeriv_φ' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x))
    (u : Point d) (r : ℝ) :
    HasDerivAt (φ' p θ₀ u) (φ'' p θ₀ u r) r := by
  unfold φ' φ''
  refine HasDerivAt.fun_sum fun x _ => ?_
  have hlog : HasDerivAt (fun t => Real.log (γ p θ₀ x u t / p θ₀ x) + 1)
      ((γ' p θ₀ x u r / p θ₀ x) / (γ p θ₀ x u r / p θ₀ x)) r :=
    (((hasDeriv_γ p θ₀ hsmooth x u r).div_const (p θ₀ x)).log
      (ne_of_gt (div_pos (hpos _ x) (hpos θ₀ x)))).add_const 1
  refine ((hasDeriv_γ' p θ₀ hsmooth x u r).mul hlog).congr_deriv ?_
  have hp0 : p θ₀ x ≠ 0 := ne_of_gt (hpos θ₀ x)
  have hpr : γ p θ₀ x u r ≠ 0 := ne_of_gt (hpos _ x)
  have hdiv_simpl : (γ' p θ₀ x u r / p θ₀ x) / (γ p θ₀ x u r / p θ₀ x) = γ' p θ₀ x u r / γ p θ₀ x u r := by
    field_simp [hp0, hpr]
  rw [hdiv_simpl, mul_div_assoc', ← sq]

private lemma φ''_zero_eq {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsum : ∀ θ, ∑ x, p θ x = 1)
    (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) (u : Point d) :
    φ'' p θ₀ u 0 = quadratic (fisher p θ₀) u := by
  have hp_diff : ∀ x, Differentiable ℝ (fun θ => p θ x) :=
    fun x => (hsmooth x).differentiable (by decide)
  have hlogScore_eq : ∀ x i,
      logScore p θ₀ x i = fderiv ℝ (fun θ => p θ x) θ₀ (Pi.single i 1) / p θ₀ x := by
    intro x i
    unfold logScore
    let c : ℝ → ℝ := fun t => p (θ₀ + t • Pi.single i 1) x
    have hc_has : HasDerivAt c (fderiv ℝ (fun θ => p θ x) θ₀ (Pi.single i 1)) 0 := by
      have h1 : HasFDerivAt (fun θ => p θ x) (fderiv ℝ (fun θ => p θ x) θ₀) (θ₀ + (0 : ℝ) • Pi.single i 1) := by
        simpa using (hp_diff x θ₀).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => θ₀ + t • Pi.single i 1) (Pi.single i 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)) |>.const_add θ₀
      exact h1.comp_hasDerivAt 0 h2
    have hc0 : c 0 = p θ₀ x := by simp [c]
    have hlog : HasDerivAt (fun t => Real.log (c t))
        (fderiv ℝ (fun θ => p θ x) θ₀ (Pi.single i 1) / p θ₀ x) 0 := by
      rw [← hc0]
      exact hc_has.log (by rw [hc0]; exact ne_of_gt (hpos θ₀ x))
    exact hlog.deriv
  have h0 : φ'' p θ₀ u 0 = ∑ x, (γ' p θ₀ x u 0) ^ 2 / p θ₀ x := by
    simp only [φ'', γ, zero_smul, add_zero]
    have hdiv1 : ∀ x : Fin m, Real.log (p θ₀ x / p θ₀ x) + 1 = 1 := fun x => by
      rw [div_self (ne_of_gt (hpos θ₀ x)), Real.log_one, zero_add]
    simp_rw [hdiv1, mul_one, Finset.sum_add_distrib, sum_γ''_eq_zero p θ₀ hsum hsmooth u 0, zero_add]
  have hlin : ∀ x, γ' p θ₀ x u 0 = p θ₀ x * ∑ i, u i * logScore p θ₀ x i := by
    intro x
    dsimp only [γ']
    rw [zero_smul, add_zero]
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hlogScore_eq x i]
    have hp0 : p θ₀ x ≠ 0 := ne_of_gt (hpos θ₀ x)
    field_simp [hp0]
  rw [h0]
  calc
    ∑ x, (γ' p θ₀ x u 0) ^ 2 / p θ₀ x
        = ∑ x, p θ₀ x * (∑ i, u i * logScore p θ₀ x i) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlin x]
          have hp0 : p θ₀ x ≠ 0 := ne_of_gt (hpos θ₀ x)
          field_simp [hp0]
    _ = ∑ x, ∑ i, ∑ j, u i * (p θ₀ x * logScore p θ₀ x i * logScore p θ₀ x j) * u j := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, u i * (∑ x, p θ₀ x * logScore p θ₀ x i * logScore p θ₀ x j) * u j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = quadratic (fisher p θ₀) u := rfl

private lemma continuous_φ'' {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hpos : ∀ θ x, 0 < p θ x) (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) :
    Continuous (fun q : ℝ × Point d => φ'' p θ₀ q.2 q.1) := by
  unfold φ''
  refine continuous_finsetSum _ fun x _ => ?_
  have hc1_map : ContDiff ℝ 1 (fun θ => fderiv ℝ (fun θ' => p θ' x) θ) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hsmooth x)).2.2
  have hγ_cont : Continuous (fun q : ℝ × Point d => γ p θ₀ x q.2 q.1) :=
    ((hsmooth x).continuous).comp (continuous_const.add (continuous_fst.smul continuous_snd))
  have hγ'_cont : Continuous (fun q : ℝ × Point d => γ' p θ₀ x q.2 q.1) :=
    (hc1_map.continuous.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply
      continuous_snd
  have hγ''_cont : Continuous (fun q : ℝ × Point d => γ'' p θ₀ x q.2 q.1) := by
    have hc2 : Continuous (fun θ => fderiv ℝ (fun θ' => fderiv ℝ (fun θ'' => p θ'' x) θ') θ) :=
      ((contDiff_succ_iff_fderiv (n := 0)).mp hc1_map).2.2.continuous
    exact ((hc2.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply
      continuous_snd).clm_apply continuous_snd
  refine (hγ''_cont.mul ((hγ_cont.div_const _).log ?_ |>.add continuous_const)).add
    ((hγ'_cont.pow 2).div hγ_cont ?_)
  · intro q; exact ne_of_gt (div_pos (hpos _ x) (hpos θ₀ x))
  · intro q; exact ne_of_gt (hpos _ x)

private lemma compact_abs_bound {d : ℕ} (F : ℝ × Point d → ℝ) (hF : Continuous F) :
    ∃ C ≥ 0, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Metric.closedBall (0 : Point d) 1,
      |F (s, u)| ≤ C := by
  let K : Set (ℝ × Point d) := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Point d) 1
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨⟨s₀, u₀⟩, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hF.abs.continuousOn
  refine ⟨max |F (s₀, u₀)| 0, le_max_right _ _, fun s hs u hu => ?_⟩
  exact (hmax ⟨hs, hu⟩).trans (le_max_left _ _)

lemma kl_curvature_limit {d m : ℕ} (p : Point d → Fin m → ℝ) (θ₀ : Point d)
    (hd : 0 < d) (hpos : ∀ θ x, 0 < p θ x) (hsum : ∀ θ, ∑ x, p θ x = 1)
    (hsmooth : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) :
    Tendsto (fun r : ℝ =>
      (∫ u, divergence p (θ₀ + r • u) θ₀ ∂(sphereLaw d)) / r ^ 2)
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (𝓝 ((fisher p θ₀).trace / (2 * (d : ℝ)))) := by
  have := isProb_sphereLaw d
  have hφ_zero : ∀ u, φ p θ₀ u 0 = 0 := fun u => by simp [φ, divergence]
  have hφ'_zero : ∀ u, φ' p θ₀ u 0 = 0 := fun u => by
    simp [φ', γ, sum_γ'_eq_zero p θ₀ hsum hsmooth u 0]
  obtain ⟨C, _, hC_bound⟩ := compact_abs_bound (fun q => φ'' p θ₀ q.2 q.1)
    (continuous_φ'' p θ₀ hpos hsmooth)
  have hcauchy : ∀ u r, r ≠ 0 → ∃ c, 0 < |c| ∧ |c| < |r| ∧
      φ p θ₀ u r / r ^ 2 = φ' p θ₀ u c / (2 * c) := by
    intro u r hr0
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (φ p θ₀ u) (φ' p θ₀ u) hr_neg
        (fun x _ => (hasDeriv_φ p θ₀ hpos hsmooth u x).continuousAt.continuousWithinAt)
        (fun x _ => hasDeriv_φ p θ₀ hpos hsmooth u x)
        (fun x => x ^ 2) (fun x => 2 * x)
        (fun x _ => (hasDerivAt_pow 2 x).continuousAt.continuousWithinAt)
        (fun x _ => by simpa using hasDerivAt_pow 2 x)
      have hc0 : c ≠ 0 := hc.2.ne
      rw [hφ_zero u] at heq
      refine ⟨c, abs_pos.mpr hc0, ?_, ?_⟩
      · exact abs_lt.mpr ⟨by linarith [hc.1, abs_of_neg hr_neg], by linarith [hc.2, abs_of_neg hr_neg]⟩
      · have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
        have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc0
        field_simp [hr2, h2c]
        linarith [heq]
    · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (φ p θ₀ u) (φ' p θ₀ u) hr_pos
        (fun x _ => (hasDeriv_φ p θ₀ hpos hsmooth u x).continuousAt.continuousWithinAt)
        (fun x _ => hasDeriv_φ p θ₀ hpos hsmooth u x)
        (fun x => x ^ 2) (fun x => 2 * x)
        (fun x _ => (hasDerivAt_pow 2 x).continuousAt.continuousWithinAt)
        (fun x _ => by simpa using hasDerivAt_pow 2 x)
      have hc0 : c ≠ 0 := hc.1.ne'
      rw [hφ_zero u] at heq
      refine ⟨c, abs_pos.mpr hc0, ?_, ?_⟩
      · exact abs_lt.mpr ⟨by linarith [hc.1, abs_of_pos hr_pos], by linarith [hc.2, abs_of_pos hr_pos]⟩
      · have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
        have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc0
        field_simp [hr2, h2c]
        linarith [heq]
  have hmvt_deriv : ∀ u ∈ Metric.closedBall (0 : Point d) 1,
      ∀ c, 0 < |c| → |c| < 1 → |φ' p θ₀ u c / (2 * c)| ≤ C / 2 := by
    intro u hu c hc0 hc1
    rcases lt_or_gt_of_ne (abs_pos.mp hc0) with hc_neg | hc_pos
    · obtain ⟨c', hc', heq⟩ := exists_hasDerivAt_eq_slope (φ' p θ₀ u) (φ'' p θ₀ u) hc_neg
        (fun x _ => (hasDeriv_φ' p θ₀ hpos hsmooth u x).continuousAt.continuousWithinAt)
        (fun x _ => hasDeriv_φ' p θ₀ hpos hsmooth u x)
      have hc'I : c' ∈ Set.Icc (-1 : ℝ) 1 := by
        have := abs_lt.mp hc1
        exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
      have hbd := hC_bound c' hc'I u hu
      have hdiv : φ' p θ₀ u c / c = φ'' p θ₀ u c' := by
        rw [heq, hφ'_zero u, zero_sub, zero_sub, neg_div_neg_eq]
      rw [show φ' p θ₀ u c / (2 * c) = (φ' p θ₀ u c / c) / 2 by ring, hdiv, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    · obtain ⟨c', hc', heq⟩ := exists_hasDerivAt_eq_slope (φ' p θ₀ u) (φ'' p θ₀ u) hc_pos
        (fun x _ => (hasDeriv_φ' p θ₀ hpos hsmooth u x).continuousAt.continuousWithinAt)
        (fun x _ => hasDeriv_φ' p θ₀ hpos hsmooth u x)
      have hc'I : c' ∈ Set.Icc (-1 : ℝ) 1 := by
        have := abs_lt.mp hc1
        exact ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
      have hbd := hC_bound c' hc'I u hu
      have hdiv : φ' p θ₀ u c / c = φ'' p θ₀ u c' := by
        rw [heq, hφ'_zero u, sub_zero, sub_zero]
      rw [show φ' p θ₀ u c / (2 * c) = (φ' p θ₀ u c / c) / 2 by ring, hdiv, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (fun u : Point d => φ p θ₀ u r / r ^ 2) (sphereLaw d) := by
    intro r
    have hcont : Continuous (fun u : Point d => φ p θ₀ u r / r ^ 2) := by
      unfold φ divergence
      refine (continuous_finsetSum _ fun x _ => ?_).div_const _
      have hp_cont : Continuous (fun u : Point d => p (θ₀ + r • u) x) :=
        (hsmooth x).continuous.comp (continuous_const.add (continuous_const_smul r))
      exact hp_cont.mul ((hp_cont.div_const _).log fun u => ne_of_gt (div_pos (hpos _ x) (hpos θ₀ x)))
    exact hcont.aestronglyMeasurable
  have hdom : ∀ᶠ r in nhdsWithin (0 : ℝ) ({0}ᶜ),
      ∀ᵐ u ∂(sphereLaw d), ‖φ p θ₀ u r / r ^ 2‖ ≤ C / 2 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with r hr1 hr0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr1
    have hr0' : r ≠ 0 := by simpa using hr0
    filter_upwards [sphereLaw_ae_ball d] with u hu
    obtain ⟨c, hc0, hcr, hceq⟩ := hcauchy u r hr0'
    rw [Real.norm_eq_abs, hceq]
    exact hmvt_deriv u hu c hc0 (hcr.trans hr1)
  have hlim : ∀ᵐ u ∂(sphereLaw d),
      Tendsto (fun r : ℝ => φ p θ₀ u r / r ^ 2) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (𝓝 (φ'' p θ₀ u 0 / 2)) := by
    refine Eventually.of_forall fun u => ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hslope0 := (hasDeriv_φ' p θ₀ hpos hsmooth u 0).tendsto_slope_zero
    have hslope : Tendsto (fun c : ℝ => (φ' p θ₀ u c - φ' p θ₀ u 0) / (c - 0))
        (nhdsWithin (0 : ℝ) ({0}ᶜ)) (𝓝 (φ'' p θ₀ u 0)) := by
      refine hslope0.congr' ?_
      filter_upwards with t
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ, hslope_bd⟩ := hslope (2 * ε) (by linarith)
    refine ⟨δ, hδ, fun {r} hr_ne hr_dist => ?_⟩
    have hr0 : r ≠ 0 := by simpa using hr_ne
    rw [dist_zero_right, Real.norm_eq_abs] at hr_dist
    obtain ⟨c, hc0, hcr, hceq⟩ := hcauchy u r hr0
    have hc_ne : c ∈ ({0}ᶜ : Set ℝ) := by simpa using abs_pos.mp hc0
    have hc_dist : dist c 0 < δ := by simpa [dist_zero_right, Real.norm_eq_abs] using hcr.trans hr_dist
    have hbd := hslope_bd hc_ne hc_dist
    rw [hφ'_zero u, sub_zero, sub_zero, Real.dist_eq] at hbd
    rw [Real.dist_eq, hceq, show φ' p θ₀ u c / (2 * c) - φ'' p θ₀ u 0 / 2 =
        (φ' p θ₀ u c / c - φ'' p θ₀ u 0) / 2 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  have hten := tendsto_integral_filter_of_dominated_convergence (fun _ => C / 2)
    (Eventually.of_forall hmeas) hdom (integrable_const _) hlim
  have hquad_int : (∫ u, φ'' p θ₀ u 0 / 2 ∂(sphereLaw d)) = (fisher p θ₀).trace / (2 * (d : ℝ)) := by
    have heq_fn : (fun u => φ'' p θ₀ u 0 / 2) = fun u => (1 / 2 : ℝ) * quadratic (fisher p θ₀) u := by
      ext u; rw [φ''_zero_eq p θ₀ hpos hsum hsmooth u]; ring
    rw [heq_fn, integral_const_mul, quadratic_integral hd (fisher p θ₀)]
    ring
  have hdiv_eq : (fun r : ℝ => (∫ u, divergence p (θ₀ + r • u) θ₀ ∂(sphereLaw d)) / r ^ 2) =
      fun r : ℝ => ∫ u, φ p θ₀ u r / r ^ 2 ∂(sphereLaw d) := by
    ext r
    exact (integral_div (r ^ 2) (fun u => φ p θ₀ u r)).symm
  rw [hdiv_eq, ← hquad_int]
  exact hten

end OMA.Proof_mo_344015

theorem OMA.solution : type_of% @OMA.S_mo_344015.main := by
  refine ⟨fun d A hd => OMA.Proof_mo_344015.quadratic_integral hd A, ?_⟩
  intro d m p θ₀ hd hpos hsum hsmooth
  exact ⟨OMA.Proof_mo_344015.fisher_trace p θ₀,
    OMA.Proof_mo_344015.kl_curvature_limit p θ₀ hd hpos hsum hsmooth⟩
