import OMAStatements.S_mo_144585

/-!
For standard Brownian motion, evaluating a path at the square of its position at
a fixed time gives an integrable, symmetric random variable. The mean-zero
argument is due to Nate Eldredge, https://mathoverflow.net/a/144595.
We prove integrability using Gaussian regression on finitely many time cells
and a uniform bound on the first absolute moments.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace BrownianSquareTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {W : ℝ≥0 → Ω → ℝ}

private theorem countable_law {ι : Type*} [Countable ι] (s : ι → ℝ≥0)
    (h : IsBrownianReal W P) :
    IdentDistrib (fun ω i => W (s i) ω) (fun ω i => -(W (s i) ω)) P P := by
  classical
  have hm (i : ι) := (h.hasLaw_eval (s i)).aemeasurable
  apply (identDistrib_iff_forall_finset_identDistrib
    (aemeasurable_pi_lambda _ hm) (aemeasurable_pi_lambda _ fun i => (hm i).neg)).mpr
  intro J
  let U := J.image s
  let extract (z : U → ℝ) (i : J) := z ⟨s i, Finset.mem_image_of_mem s i.property⟩
  have hmext : Measurable extract := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ((h.hasLaw U).identDistrib (h.neg.hasLaw U)).comp hmext

-- The first coordinate records the fixed evaluation, the remaining ones a rational grid.
private abbrev Index := Option (ℕ × ℕ)

private noncomputable def grid (t : ℝ≥0) : Index → ℝ≥0
  | none => t
  | some (n,m) => (m : ℝ≥0) / (n : ℝ≥0)

private noncomputable def approximant (n : ℕ) (z : Index → ℝ) : ℝ :=
  z (some (n, ⌊(z none)^2 * (n : ℝ)⌋₊))

private theorem approximant_meas (n : ℕ) : Measurable (approximant n) := by
  let ev (q : (Index → ℝ) × ℕ) := q.1 (some (n,q.2))
  have he : Measurable ev := measurable_from_prod_countable_left (fun k => (measurable_pi_apply (some (n,k) : Index) : Measurable (fun z : Index → ℝ => z (some (n,k)))))
  exact he.comp (measurable_id.prodMk
    (Nat.measurable_floor.comp (((measurable_pi_apply none).pow_const 2).mul measurable_const)))

private noncomputable def value (z : Index → ℝ) := limsup (fun n => approximant n z) atTop

private lemma value_meas : Measurable value := Measurable.limsup approximant_meas

private lemma value_on_path (t : ℝ≥0) {p : ℝ≥0 → ℝ} (hp : Continuous p) :
    value (fun i => p (grid t i)) = p ⟨(p t)^2, sq_nonneg _⟩ := by
  let y : ℝ≥0 := ⟨(p t)^2, sq_nonneg _⟩
  have hg : Tendsto (fun n : ℕ => (⌊(p t)^2 * (n : ℝ)⌋₊ : ℝ≥0) / n) atTop (𝓝 y) := by
    apply NNReal.tendsto_coe.mp
    have H := (tendsto_nat_floor_mul_div_atTop (sq_nonneg (p t))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    convert H using 1 <;> rfl
  exact (hp.continuousAt.tendsto.comp hg).limsup_eq

set_option maxHeartbeats 900000 in
private lemma symmetry (h : IsBrownianReal W P) (t : ℝ≥0) :
    IdentDistrib (fun ω => W ⟨(W t ω)^2, sq_nonneg _⟩ ω)
      (fun ω => -(W ⟨(W t ω)^2, sq_nonneg _⟩ ω)) P P := by
  have hv (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
      (fun ω => value (fun i => B (grid t i) ω)) =ᵐ[P]
        (fun ω => B ⟨(B t ω)^2, sq_nonneg _⟩ ω) :=
    hB.cont.mono fun ω hc => value_on_path (p := fun u => B u ω) t hc
  have hl := (countable_law (grid t) h).comp value_meas
  have h₁ := IdentDistrib.of_ae_eq (f := fun ω => value (fun i => W (grid t i) ω)) hl.aemeasurable_fst (hv W h)
  have h₂ := IdentDistrib.of_ae_eq (f := fun ω => value (fun i => (-W) (grid t i) ω)) hl.aemeasurable_snd (hv (-W) h.neg)
  simpa only [Pi.neg_def, neg_sq] using h₁.symm.trans (hl.trans h₂)

private lemma mean_zero (h : IsBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, W ⟨(W t ω)^2, sq_nonneg _⟩ ω ∂P = 0 := by
  have hz := (symmetry h t).integral_eq
  rw [integral_neg] at hz
  linarith

open scoped ProbabilityTheory

private noncomputable def coef (t s : ℝ≥0) : ℝ := min (t : ℝ) s / t

private lemma coef_nonneg (t s : ℝ≥0) : 0 ≤ coef t s :=
  div_nonneg (le_min t.2 s.2) t.2

private lemma coef_le_one (t s : ℝ≥0) : coef t s ≤ 1 := by
  by_cases h : (t : ℝ) = 0
  · simp [coef, h]
  · exact (div_le_one (lt_of_le_of_ne t.2 (Ne.symm h))).mpr (min_le_left _ _)

-- Subtract the regression on W(t) so that the residual is independent of the cell selector.
private lemma regression_indep (h : IsBrownianReal W P) (t s : ℝ≥0) :
    IndepFun (W t) (fun ω => W s ω - coef t s * W t ω) P := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero
  · have hg := (h.isGaussianProcess.hasGaussianLaw_prodMk (s := t) (t := s)).map_fun
      (F.prod (S - coef t s • F))
    simpa [F, S] using hg
  · have ht := (h.hasLaw_eval t).hasGaussianLaw.memLp_two
    have hs := (h.hasLaw_eval s).hasGaussianLaw.memLp_two
    rw [covariance_fun_sub_right ht hs (ht.const_mul _), covariance_const_mul_right,
      h.covariance_eval, h.covariance_eval, min_self]
    change min (t : ℝ) s - (min (t : ℝ) s / t) * t = 0
    by_cases hz : (t : ℝ) = 0
    · simp [hz]
    · field_simp; ring

private lemma second_moment (h : IsBrownianReal W P) (s : ℝ≥0) :
    (∫ ω, (W s ω)^2 ∂P) = s := by
  have hm := (h.hasLaw_eval s).hasGaussianLaw.memLp_two
  have hv := h.covariance_eval s s
  rw [covariance_eq_sub hm hm, h.integral_eval] at hv
  simpa [pow_two, Pi.mul_def] using hv

private lemma point_weight (h : IsBrownianReal W P) (t s : ℝ≥0) {w : ℝ → ℝ}
    (hw : Measurable w) (hw₀ : ∀ v, 0 ≤ w v) (hw₁ : ∀ v, w v ≤ 1)
    (hsize : ∀ v, w v ≠ 0 → (s : ℝ) ≤ v^2) :
    (∫ ω, w (W t ω) * |W s ω| ∂P) ≤
      ∫ ω, w (W t ω) * (|W t ω| + (1 + (W t ω)^2 + ∫ u, |W t u| ∂P)) ∂P := by
  let R (ω : Ω) := W s ω - coef t s * W t ω
  let T (ω : Ω) := w (W t ω)
  let K := ∫ u, |W t u| ∂P
  have Xt := h.integrable_eval t
  have Xs := h.integrable_eval s
  have Rint : Integrable R P := Xs.sub (Xt.const_mul _)
  have Tm : AEStronglyMeasurable T P := (hw.comp_aemeasurable Xt.aemeasurable).aestronglyMeasurable
  have Tb : ∀ᵐ ω ∂P, ‖T ω‖ ≤ 1 :=
    .of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]; exact hw₁ _
  have Tw (f : Ω → ℝ) (hf : Integrable f P) : Integrable (fun ω => T ω * f ω) P :=
    hf.bdd_mul Tm Tb
  have Ti : Integrable T P := by simpa using Tw _ (integrable_const (1 : ℝ))
  have Tpos : 0 ≤ ∫ ω, T ω ∂P := integral_nonneg fun ω => hw₀ _
  have hcoef (x : ℝ) : |coef t s * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (coef_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (coef_le_one _ _)
  have sqi (u : ℝ≥0) : Integrable (fun ω => (W u ω)^2) P :=
    (memLp_two_iff_integrable_sq (h.integrable_eval u).aestronglyMeasurable).mp
      (h.hasLaw_eval u).hasGaussianLaw.memLp_two
  have hmoment : (∫ ω, |W s ω| ∂P) ≤ 1 + s := by
    calc
      _ ≤ ∫ ω, 1 + (W s ω)^2 ∂P := integral_mono Xs.abs ((integrable_const _).add (sqi s))
        (fun ω => abs_le.mpr ⟨by nlinarith [sq_nonneg (W s ω + 1)], by nlinarith [sq_nonneg (W s ω - 1)]⟩)
      _ = _ := by rw [integral_add (integrable_const _) (sqi s), second_moment h]; simp
  have hR : (∫ ω, |R ω| ∂P) ≤ 1 + s + K := by
    have hbound := integral_mono Rint.abs (Xs.abs.add Xt.abs) (fun ω =>
      (abs_sub (W s ω) (coef t s * W t ω)).trans (add_le_add le_rfl (hcoef _)))
    simp only [Pi.add_apply] at hbound
    rw [integral_add Xs.abs Xt.abs] at hbound
    exact hbound.trans (add_le_add hmoment le_rfl)
  have hI : IndepFun T (fun ω => |R ω|) P :=
    (regression_indep h t s).comp hw measurable_abs
  have hsub (ω : Ω) : |W s ω| ≤ |W t ω| + |R ω| := by
    have htr := norm_add_le (coef t s * W t ω) (R ω)
    simp only [Real.norm_eq_abs] at htr
    have eq : coef t s * W t ω + R ω = W s ω := by dsimp [R]; ring
    rw [eq] at htr
    exact htr.trans (add_le_add (hcoef _) le_rfl)
  change (∫ ω, T ω * |W s ω| ∂P) ≤ _
  calc
    _ ≤ ∫ ω, T ω * |W t ω| + T ω * |R ω| ∂P := integral_mono (Tw _ Xs.abs)
      ((Tw _ Xt.abs).add (Tw _ Rint.abs)) (fun ω => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hsub ω) (hw₀ _))
    _ = (∫ ω, T ω * |W t ω| ∂P) + (∫ ω, T ω ∂P) * (∫ ω, |R ω| ∂P) := by
      rw [integral_add (Tw _ Xt.abs) (Tw _ Rint.abs), hI.integral_fun_mul_eq_mul_integral Tm Rint.abs.1]
    _ ≤ (∫ ω, T ω * |W t ω| ∂P) + (∫ ω, T ω ∂P) * (1 + s + K) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hR Tpos)
    _ = ∫ ω, T ω * (|W t ω| + (1+s+K)) ∂P := by
      let c : ℝ := 1+s+K
      change (∫ ω, T ω * |W t ω| ∂P) + (∫ ω, T ω ∂P)*c = ∫ ω, T ω*(|W t ω|+c) ∂P
      simp_rw [mul_add]
      rw [integral_add (Tw _ Xt.abs) (Ti.mul_const c), integral_mul_const]
    _ ≤ _ := by
      apply integral_mono (Tw _ (Xt.abs.add (integrable_const _)))
        (Tw _ (Xt.abs.add (((integrable_const _).add (sqi t)).add (integrable_const _))))
      intro ω
      by_cases hz : w (W t ω) = 0
      · simp [T,hz]
      · exact mul_le_mul_of_nonneg_left (by dsimp [K]; linarith [hsize (W t ω) hz]) (hw₀ _)

-- Use a finite grid up to n at stage n. The cutoff disappears for each fixed path.
private noncomputable def cell (n : ℕ) (v : ℝ) : Fin (n*n+1) :=
  ⟨min ⌊v^2*n⌋₊ (n*n), Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def place {n : ℕ} (i : Fin (n*n+1)) : ℝ≥0 := (i.val : ℝ≥0) / n

private noncomputable def weight {n : ℕ} (i : Fin (n*n+1)) (v : ℝ) : ℝ :=
  if cell n v = i then 1 else 0

private lemma weight_meas {n : ℕ} (i : Fin (n*n+1)) : Measurable (weight i) := by
  have hm : Measurable (fun v : ℝ => min ⌊v^2*n⌋₊ (n*n)) := by fun_prop
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {v | cell n v = i}
  simpa only [Fin.ext_iff, cell] using (measurableSet_eq_fun hm (measurable_const (a := i.val)))

private lemma weight_range {n : ℕ} (i : Fin (n*n+1)) (v : ℝ) :
    0 ≤ weight i v ∧ weight i v ≤ 1 := by
  simp only [weight]; split <;> norm_num

private lemma weight_support {n : ℕ} (i : Fin (n*n+1)) (v : ℝ) (hi : weight i v ≠ 0) :
    (place i : ℝ) ≤ v^2 := by
  have h : cell n v = i := by
    by_contra hn
    simp [weight, hn] at hi
  subst i
  by_cases hn : n = 0
  · subst n; simpa [place] using sq_nonneg v
  · simp only [place, NNReal.coe_div, NNReal.coe_natCast, cell]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℝ) < n)).mpr
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))

private lemma weighted_sum {n : ℕ} (v : ℝ) (F : Fin (n*n+1) → ℝ) :
    (∑ i, weight i v * F i) = F (cell n v) := by
  classical
  simp [weight, ite_mul]

private noncomputable def sample (t : ℝ≥0) (n : ℕ) (ω : Ω) := W (place (cell n (W t ω))) ω

omit [IsProbabilityMeasure P] in
private lemma weight_int (h : IsBrownianReal W P) (t : ℝ≥0) {n : ℕ} (i : Fin (n*n+1))
    {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω => weight i (W t ω) * f ω) P :=
  hf.bdd_mul ((weight_meas i).comp_aemeasurable (h.integrable_eval t).aemeasurable).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (weight_range _ _).1]; exact (weight_range _ _).2)

omit [IsProbabilityMeasure P] in
private lemma sample_integrable (h : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    Integrable (sample (W := W) t n) P := by
  apply (integrable_finsetSum Finset.univ fun i _ =>
    weight_int h t i (h.integrable_eval (place i))).congr
  exact .of_forall fun ω => weighted_sum (W t ω) fun i => W (place i) ω

private noncomputable def major (t : ℝ≥0) (P : Measure Ω) (ω : Ω) : ℝ :=
  |W t ω| + (1 + (W t ω)^2 + ∫ u, |W t u| ∂P)

private lemma major_integrable (h : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (major (W := W) t P) P := by
  have hm := h.integrable_eval t
  have hs := (memLp_two_iff_integrable_sq hm.1).mp (h.hasLaw_eval t).hasGaussianLaw.memLp_two
  exact hm.abs.add (((integrable_const _).add hs).add (integrable_const _))

private lemma sample_bound (h : IsBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    (∫ ω, |sample (W := W) t n ω| ∂P) ≤ ∫ ω, major (W := W) t P ω ∂P := by
  classical
  calc
    _ = ∫ ω, ∑ i : Fin (n*n+1), weight i (W t ω) * |W (place i) ω| ∂P :=
      integral_congr_ae (.of_forall fun ω => (weighted_sum (W t ω) (fun i => |W (place i) ω|)).symm)
    _ = _ := integral_finsetSum Finset.univ fun i _ => weight_int h t i (h.integrable_eval (place i)).abs
    _ ≤ ∑ i : Fin (n*n+1), ∫ ω, weight i (W t ω) * major (W := W) t P ω ∂P := by
      apply Finset.sum_le_sum
      intro i _
      exact point_weight h t (place i) (weight_meas i) (fun v => (weight_range i v).1)
        (fun v => (weight_range i v).2) (weight_support i)
    _ = _ := by
      rw [← integral_finsetSum Finset.univ fun i _ => weight_int h t i (major_integrable h t)]
      exact integral_congr_ae (.of_forall fun ω => weighted_sum (W t ω) (fun _ => major (W := W) t P ω))

private lemma times_converge (v : ℝ) :
    Tendsto (fun n : ℕ => place (cell n v)) atTop (𝓝 (⟨v^2, sq_nonneg _⟩ : ℝ≥0)) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_nat_floor_mul_div_atTop (sq_nonneg v)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v^2)] with n hn
  have hle : ⌊v^2*(n:ℝ)⌋₊ ≤ n*n := by
    calc
      _ ≤ ⌊((n*n : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor (by push_cast; gcongr)
      _ = _ := Nat.floor_natCast _
  simp [place, cell, min_eq_left hle]

-- The approximate observations have uniformly bounded first moments and converge along
-- almost every continuous Brownian path. Fatou then gives the required integrability.
private lemma integrable_square_time (h : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (fun ω => W ⟨(W t ω)^2, sq_nonneg _⟩ ω) P := by
  let C := ∫ ω, major (W := W) t P ω ∂P
  have hb (n : ℕ) : eLpNorm (sample (W := W) t n) 1 P ≤ ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (sample_integrable h t n)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using sample_bound h t n
  have hc : ∀ᵐ ω ∂P, Tendsto (fun n => sample (W := W) t n ω) atTop
      (𝓝 (W ⟨(W t ω)^2, sq_nonneg _⟩ ω)) :=
    h.cont.mono fun ω hω => hω.continuousAt.tendsto.comp (times_converge (W t ω))
  apply memLp_one_iff_integrable.mp
  exact ⟨(symmetry h t).aemeasurable_fst.aestronglyMeasurable,
    (Lp.eLpNorm_le_of_ae_tendsto (.of_forall hb)
      (fun n => (sample_integrable h t n).1) hc).trans_lt ENNReal.ofReal_lt_top⟩

end BrownianSquareTime

open BrownianSquareTime in
theorem OMA.solution : type_of% @OMA.S_mo_144585.main := by
  intro Ω _ P _ W h t
  exact ⟨integrable_square_time h t, mean_zero h t⟩
