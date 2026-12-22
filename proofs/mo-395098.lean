import OMAStatements.S_mo_395098
import Mathlib

/-!
# mo-395098: dimension-free bound for the Gaussian sample covariance

Proof of `OMA.S_mo_395098.main`: for `m` iid samples `B x_t` (standard Gaussian `x_t`),
`E ‖Σ̂ - Σ‖ ≤ 12 ‖Σ‖ max (√(r/m), r/m)` with `r = tr Σ / ‖Σ‖` (Koltchinskii–Lounici, 2017).

Route (all finite-dimensional, no generic chaining):
1. Stein identity on the product Gaussian (`stein_pi`; 1D part copied from proofs/mo-277020.lean).
2. Sudakov–Fernique for linear Gaussian processes on a finite index set, by softmax
   interpolation (`sudakov_fernique`).
3. Chevet's inequality for an `m × d` Gaussian matrix on finite index sets (`chevet`).
4. Decoupling of the quadratic forms `Q_u` by the Gaussian rotation (`decouple`; the 2D
   rotation invariance is copied from proofs/mo-445133.lean).
5. Conditional Chevet + a self-bounding inequality: `E max_k |Q_k| ≤ 8 √(λ m tr) + 4 tr`
   for every finite family of unit vectors (`finite_bound`).
6. The operator norm is a monotone limit over a dense sequence of the unit ball; monotone
   convergence gives integrability and the bound (`main_bound`).

Credit: `stein_1d` and its two helper lemmas from proofs/mo-277020.lean (OMA.MO277020Proof);
`prod_gaussianReal_withDensity`, `map_linearEquiv_withDensity` and the rotation part of
`rot2_map` from proofs/mo-445133.lean (OMA.P_mo_445133).
-/

namespace WCQ395098

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

-- Credit: abs_sub_le_of_deriv_le, tendsto_linear_mul_gaussianPDFReal and stein_1d are copied from
-- proofs/mo-277020.lean (OMA.MO277020Proof, accepted proof on Left to Solve).
lemma abs_sub_le_of_deriv_le {g g' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hB : ∀ t, |g' t| ≤ B) (t : ℝ) :
    |g t - g 0| ≤ B * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hcont : ContinuousOn g (Set.Icc t 0) :=
      fun x _ => (hg x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' ht hcont (fun x _ => hg x)
    have hslope : g t - g 0 = g' c * (t - 0) := by
      have hne : (0 : ℝ) - t ≠ 0 := by linarith
      have h0 : g 0 - g t = g' c * (0 - t) := by rw [hc, div_mul_cancel₀ _ hne]
      linarith
    rw [hslope, abs_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (hB c) (abs_nonneg t)
  · simp
  · have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun x _ => (hg x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' ht hcont (fun x _ => hg x)
    have hslope : g t - g 0 = g' c * (t - 0) := by
      have hne : t - (0 : ℝ) ≠ 0 := by linarith
      rw [hc, div_mul_cancel₀ _ hne]
    rw [hslope, abs_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (hB c) (abs_nonneg t)

lemma tendsto_linear_mul_gaussianPDFReal (C B : ℝ) :
    Tendsto (fun t : ℝ => (C + B * |t|) * gaussianPDFReal 0 1 t) atTop (nhds 0) := by
  have hdef : (fun t : ℝ => (C + B * |t|) * gaussianPDFReal 0 1 t) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ *
        (C * Real.exp (-(t ^ 2 / 2)) + B * (|t| * Real.exp (-(t ^ 2 / 2)))) := by
    ext t
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [hdef]
  have hhalf : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0 |>.comp hhalf).congr (fun t => by simp)
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
    have hbd : ∀ᶠ t : ℝ in atTop,
        |t * Real.exp (-(t ^ 2 / 2))| ≤ 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hpos : 0 ≤ Real.exp (-(t ^ 2 / 2)) := (Real.exp_pos _).le
      have hsq : t ≤ t ^ 2 := by nlinarith
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hpos]
      linarith [mul_le_mul_of_nonneg_right hsq hpos]
    have ht1 : Tendsto (fun t : ℝ => 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)))) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp hhalf).const_mul 2
    have h1abs0 : Tendsto (fun t : ℝ => |t * Real.exp (-(t ^ 2 / 2))|) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
        (Eventually.of_forall fun _ => abs_nonneg _) hbd
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h1abs0)
  have h1abs : Tendsto (fun t : ℝ => |t| * Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abs_of_nonneg ht]
  have hsum : Tendsto (fun t : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (C * Real.exp (-(t ^ 2 / 2)) + B * (|t| * Real.exp (-(t ^ 2 / 2))))) atTop
      (nhds ((Real.sqrt (2 * Real.pi))⁻¹ * (C * 0 + B * 0))) :=
    ((hexp0.const_mul C).add (h1abs.const_mul B)).const_mul _
  simpa using hsum

lemma stein_1d {g g' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg'_cont : Continuous g')
    (hB : ∀ t, |g' t| ≤ B) :
    ∫ t, g t * t ∂(gaussianReal 0 1) = ∫ t, g' t ∂(gaussianReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  let phi : ℝ → ℝ := gaussianPDFReal 0 1
  have hphi_deriv : ∀ t, HasDerivAt phi (-t * phi t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2))
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * (-t))) t :=
      (h1.exp).const_mul _
    convert h2 using 1
    · ext s; simp only [phi, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]
    · simp only [phi, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]; ring
  have hprod_deriv : ∀ t, HasDerivAt (fun s => g s * phi s)
      (phi t * g' t - phi t * (g t * t)) t := fun t =>
    ((hg t).mul (hphi_deriv t)).congr_deriv (by ring)
  have hgrowth : ∀ t, |g t| ≤ |g 0| + B * |t| := fun t => by
    have := abs_sub_le_of_deriv_le hg hB t
    have htr := abs_add_le (g t - g 0) (g 0)
    rw [sub_add_cancel] at htr
    linarith
  have hint_g' : Integrable (fun t => phi t * g' t) volume := by
    refine Integrable.mono' ((integrable_gaussianPDFReal 0 1).const_mul B)
      (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t) (gaussianPDFReal_nonneg 0 1 t)
  have hint_gt : Integrable (fun t => phi t * (g t * t)) volume := by
    have hmem2 : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by norm_num)
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := hmem2.integrable_sq
    have hid : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) :=
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
    have hint_g : Integrable (fun t : ℝ => |g 0| * |t| + B * t ^ 2) (gaussianReal 0 1) :=
      (hid.const_mul _).add (hsq.const_mul _)
    have hint_vol : Integrable (fun t : ℝ => phi t * (|g 0| * |t| + B * t ^ 2)) volume := by
      have h := (integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp
        (by rwa [← gaussianReal_of_var_ne_zero 0 hv])
      simpa [phi, toReal_gaussianPDF, smul_eq_mul] using h
    refine Integrable.mono' hint_vol ?_ (ae_of_all _ fun t => ?_)
    · have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 t)
      calc |g t| * |t| ≤ (|g 0| + B * |t|) * |t| :=
            mul_le_mul_of_nonneg_right (hgrowth t) (abs_nonneg t)
        _ = |g 0| * |t| + B * t ^ 2 := by rw [add_mul, mul_assoc, ← sq, sq_abs]
  have hint_diff : Integrable (fun t => phi t * g' t - phi t * (g t * t)) volume :=
    hint_g'.sub hint_gt
  have hftc : ∀ R : ℕ,
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t)) =
        g R * phi R - g (-R) * phi (-R) := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod_deriv t) ?_
    exact hint_diff.intervalIntegrable
  have htend_lhs : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t))) atTop
      (nhds (∫ t, (phi t * g' t - phi t * (g t * t)))) :=
    intervalIntegral_tendsto_integral hint_diff
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_pos : Tendsto (fun R : ℕ => g R * phi R) atTop (nhds 0) := by
    have h0 := (tendsto_linear_mul_gaussianPDFReal |g 0| B).comp tendsto_natCast_atTop_atTop
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun R => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 R)]
    exact mul_le_mul_of_nonneg_right (hgrowth R) (gaussianPDFReal_nonneg 0 1 R)
  have hlim_neg : Tendsto (fun R : ℕ => g (-R) * phi (-R)) atTop (nhds 0) := by
    have h0 := (tendsto_linear_mul_gaussianPDFReal |g 0| B).comp tendsto_natCast_atTop_atTop
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun R => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (-R))]
    have hphi_even : phi (-R) = phi R := by
      simp [phi, gaussianPDFReal]
    change |g (-R)| * phi (-R) ≤ (|g 0| + B * |(R : ℝ)|) * phi R
    rw [hphi_even]
    have hg_bd := hgrowth (-R)
    rw [abs_neg] at hg_bd
    have hR : |(R : ℝ)| = R := abs_of_nonneg (Nat.cast_nonneg R)
    rw [hR] at hg_bd ⊢
    exact mul_le_mul_of_nonneg_right hg_bd (gaussianPDFReal_nonneg 0 1 R)
  have htend_rhs : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t))) atTop (nhds 0) := by
    simp_rw [hftc]
    simpa using hlim_pos.sub hlim_neg
  have hzero : ∫ t, (phi t * g' t - phi t * (g t * t)) = 0 :=
    tendsto_nhds_unique htend_lhs htend_rhs
  rw [integral_sub hint_g' hint_gt, sub_eq_zero] at hzero
  simpa [phi, smul_eq_mul] using hzero.symm


/-- Standard Gaussian product measure on `ι → ℝ`. -/
noncomputable abbrev gam (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

lemma integrable_coord {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun x : ι → ℝ => x i) (gam ι) :=
  integrable_comp_eval (f := id) (IsGaussian.integrable_id (μ := gaussianReal 0 1))

lemma integrable_bdd_mul_coord {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ) (i : ι) (C : ℝ)
    (hg : Continuous g) (hgb : ∀ x, |g x| ≤ C) :
    Integrable (fun x : ι → ℝ => g x * x i) (gam ι) := by
  refine Integrable.mono' ((integrable_coord i).norm.const_mul C)
    (hg.mul (continuous_apply i)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hgb x) (abs_nonneg _)

lemma integral_pi_unique {α : Type*} {inst : Fintype α} (a : α) (F : ℝ → ℝ)
    (hF : AEStronglyMeasurable F (gaussianReal 0 1)) :
    ∫ u, F (u a) ∂(@Measure.pi α (fun _ => ℝ) inst (fun _ => inferInstance)
      (fun _ => gaussianReal 0 1)) = ∫ t, F t ∂(gaussianReal 0 1) := by
  letI := inst
  exact integral_comp_eval hF

/-- Gaussian integration by parts in one coordinate of the standard Gaussian on `ι → ℝ`. -/
theorem stein_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (g D : (ι → ℝ) → ℝ) (i : ι)
    (B C : ℝ) (hg : Continuous g) (hD : Continuous D) (hDb : ∀ x, |D x| ≤ B)
    (hgb : ∀ x, |g x| ≤ C)
    (hder : ∀ x t, HasDerivAt (fun s => g (Function.update x i s)) (D (Function.update x i t)) t) :
    ∫ x, g x * x i ∂(gam ι) = ∫ x, D x ∂(gam ι) := by
  let p : ι → Prop := fun j => j = i
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p with he
  let s0 : ℝ → (Subtype p → ℝ) := fun t _ => t
  have happ : ∀ (u : Subtype p → ℝ) (v : {j // ¬ p j} → ℝ) (j : ι),
      e.symm (u, v) j = if h : p j then u ⟨j, h⟩ else v ⟨j, h⟩ := by
    intro u v j
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have hupd : ∀ (t : ℝ) (v : {j // ¬ p j} → ℝ) (s : ℝ),
      Function.update (e.symm (s0 t, v)) i s = e.symm (s0 s, v) := by
    intro t v s
    funext j
    simp only [Function.update_apply, happ]
    by_cases hj : j = i
    · have hp : p j := hj
      rw [if_pos hj, dif_pos hp]
    · have hp : ¬ p j := hj
      rw [if_neg hj, dif_neg hp, dif_neg hp]
  have hcoord : ∀ (u : Subtype p → ℝ) (v : {j // ¬ p j} → ℝ), e.symm (u, v) i = u ⟨i, rfl⟩ := by
    intro u v; rw [happ]; simp [p]
  have hfu : ∀ u : Subtype p → ℝ, u = s0 (u ⟨i, rfl⟩) := by
    intro u; funext j; obtain ⟨j, hj⟩ := j
    exact congrArg u (Subtype.ext hj)
  have hF : Integrable (fun x : ι → ℝ => g x * x i) (gam ι) := integrable_bdd_mul_coord g i C hg hgb
  have hDint : Integrable D (gam ι) :=
    Integrable.mono' (integrable_const B) hD.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hDb x)
  have hF2 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hD2 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hDint
  have hL := hmp.symm.integral_comp' (fun x => g x * x i)
  have hR := hmp.symm.integral_comp' D
  refine Eq.trans hL.symm (Eq.trans ?_ hR)
  simp only [Function.comp_def] at hF2 hD2 ⊢
  rw [integral_prod_symm _ hF2, integral_prod_symm _ hD2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have hcs : Continuous (fun t : ℝ => e.symm (s0 t, v)) := by
    refine continuous_pi fun j => ?_
    simp only [happ]
    by_cases hj : p j
    · simp only [hj, dif_pos]; exact continuous_id
    · simp only [hj, dif_neg, not_false_eq_true]; exact continuous_const
  have h1 : ∀ u : Subtype p → ℝ, g (e.symm (u, v)) * e.symm (u, v) i =
      g (e.symm (s0 (u ⟨i, rfl⟩), v)) * u ⟨i, rfl⟩ := by
    intro u
    conv_lhs => rw [hfu u]
    rw [hcoord]
  have h2 : ∀ u : Subtype p → ℝ, D (e.symm (u, v)) = D (e.symm (s0 (u ⟨i, rfl⟩), v)) := by
    intro u
    conv_lhs => rw [hfu u]
  rw [integral_congr_ae (ae_of_all _ h1), integral_congr_ae (ae_of_all _ h2)]
  refine Eq.trans (integral_pi_unique (⟨i, rfl⟩ : Subtype p) (fun t => g (e.symm (s0 t, v)) * t)
    ((hg.comp hcs).mul continuous_id).aestronglyMeasurable)
    (Eq.trans ?_ (integral_pi_unique (⟨i, rfl⟩ : Subtype p) (fun t => D (e.symm (s0 t, v)))
      (hD.comp hcs).aestronglyMeasurable).symm)
  refine stein_1d (B := B) (fun t => ?_) (hD.comp hcs) (fun t => hDb _)
  have := hder (e.symm (s0 t, v)) t
  simp only [hupd] at this
  exact this


section LSE
variable {K : Type*} [Fintype K] [Nonempty K]

/-- log-sum-exp (soft maximum) with inverse temperature `β`. -/
noncomputable def lse (β : ℝ) (z : K → ℝ) : ℝ := β⁻¹ * Real.log (∑ k, Real.exp (β * z k))

/-- softmax weights. -/
noncomputable def wt (β : ℝ) (z : K → ℝ) (k : K) : ℝ :=
  Real.exp (β * z k) / ∑ l, Real.exp (β * z l)

lemma sumexp_pos (β : ℝ) (z : K → ℝ) : 0 < ∑ l, Real.exp (β * z l) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma wt_nonneg (β : ℝ) (z : K → ℝ) (k : K) : 0 ≤ wt β z k :=
  div_nonneg (Real.exp_pos _).le (sumexp_pos β z).le

lemma wt_sum (β : ℝ) (z : K → ℝ) : ∑ k, wt β z k = 1 := by
  unfold wt; rw [← Finset.sum_div]; exact div_self (sumexp_pos β z).ne'

lemma wt_le_one (β : ℝ) (z : K → ℝ) (k : K) : wt β z k ≤ 1 := by
  rw [← wt_sum β z]
  exact Finset.single_le_sum (f := fun l => wt β z l) (fun l _ => wt_nonneg β z l)
    (Finset.mem_univ k)

lemma continuous_wt (β : ℝ) (k : K) : Continuous (fun z : K → ℝ => wt β z k) := by
  unfold wt
  exact Continuous.div (Real.continuous_exp.comp (continuous_const.mul (continuous_apply k)))
    (continuous_finsetSum _ fun l _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply l)))
    (fun z => (sumexp_pos β z).ne')

lemma continuous_lse (β : ℝ) : Continuous (fun z : K → ℝ => lse β z) := by
  unfold lse
  refine continuous_const.mul (Continuous.log ?_ fun z => (sumexp_pos β z).ne')
  exact continuous_finsetSum _ fun l _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply l))

lemma lse_bounds {β : ℝ} (hβ : 0 < β) (z : K → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z ≤ lse β z ∧
      lse β z ≤ Finset.univ.sup' Finset.univ_nonempty z + Real.log (Fintype.card K) / β := by
  set Y := Finset.univ.sup' Finset.univ_nonempty z
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hle_all : ∀ i : K, z i ≤ Y := fun i => Finset.le_sup' z (Finset.mem_univ i)
  have hsum_ge : Real.exp (β * Y) ≤ ∑ i, Real.exp (β * z i) := by
    rw [show Y = z i₀ from hi₀]
    exact Finset.single_le_sum (f := fun i => Real.exp (β * z i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hsum_le : ∑ i, Real.exp (β * z i) ≤ (Fintype.card K : ℝ) * Real.exp (β * Y) := by
    calc ∑ i, Real.exp (β * z i) ≤ ∑ _i : K, Real.exp (β * Y) :=
          Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hle_all i) hβ.le))
      _ = (Fintype.card K : ℝ) * Real.exp (β * Y) := by simp
  have hexp_pos : 0 < Real.exp (β * Y) := Real.exp_pos _
  have hsum_pos : 0 < ∑ i, Real.exp (β * z i) := lt_of_lt_of_le hexp_pos hsum_ge
  have hkpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hlog1 : β * Y ≤ Real.log (∑ i, Real.exp (β * z i)) := by
    rw [← Real.log_exp (β * Y)]; exact Real.log_le_log hexp_pos hsum_ge
  have hlog2 : Real.log (∑ i, Real.exp (β * z i)) ≤ Real.log (Fintype.card K) + β * Y := by
    calc Real.log (∑ i, Real.exp (β * z i))
        ≤ Real.log ((Fintype.card K : ℝ) * Real.exp (β * Y)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log (Fintype.card K) + β * Y := by
          rw [Real.log_mul hkpos.ne' hexp_pos.ne', Real.log_exp]
  constructor
  · unfold lse
    calc Y = β⁻¹ * (β * Y) := by field_simp
      _ ≤ β⁻¹ * Real.log (∑ i, Real.exp (β * z i)) :=
          mul_le_mul_of_nonneg_left hlog1 (inv_nonneg.mpr hβ.le)
  · unfold lse
    calc β⁻¹ * Real.log (∑ i, Real.exp (β * z i))
        ≤ β⁻¹ * (Real.log (Fintype.card K) + β * Y) :=
          mul_le_mul_of_nonneg_left hlog2 (inv_nonneg.mpr hβ.le)
      _ = Y + Real.log (Fintype.card K) / β := by field_simp; ring

lemma abs_sup'_le (z : K → ℝ) : |Finset.univ.sup' Finset.univ_nonempty z| ≤ ∑ k, |z k| := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  rw [hi₀]
  exact Finset.single_le_sum (f := fun k => |z k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i₀)

lemma abs_lse_le {β : ℝ} (hβ : 0 < β) (z : K → ℝ) :
    |lse β z| ≤ ∑ k, |z k| + Real.log (Fintype.card K) / β := by
  have hb := lse_bounds hβ z
  have ha := abs_sup'_le z
  have hl : 0 ≤ Real.log (Fintype.card K) / β :=
    div_nonneg (Real.log_natCast_nonneg _) hβ.le
  rw [abs_le] at ha ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- derivative of `lse` along a differentiable path. -/
lemma hasDerivAt_lse_path {β : ℝ} (hβ : β ≠ 0) {Z : ℝ → K → ℝ} {Z' : K → ℝ} {t : ℝ}
    (hZ : ∀ k, HasDerivAt (fun s => Z s k) (Z' k) t) :
    HasDerivAt (fun s => lse β (Z s)) (∑ k, wt β (Z t) k * Z' k) t := by
  have hsum : HasDerivAt (fun s => ∑ k, Real.exp (β * Z s k))
      (∑ k, Real.exp (β * Z t k) * (β * Z' k)) t :=
    HasDerivAt.fun_sum (fun k _ => ((hZ k).const_mul β).exp)
  have hpos := sumexp_pos β (Z t)
  have h := (hsum.log hpos.ne').const_mul β⁻¹
  refine h.congr_deriv ?_
  simp only [wt]
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- derivative of a softmax weight along a differentiable path. -/
lemma hasDerivAt_wt_path (β : ℝ) {Z : ℝ → K → ℝ} {Z' : K → ℝ} {t : ℝ}
    (hZ : ∀ k, HasDerivAt (fun s => Z s k) (Z' k) t) (k : K) :
    HasDerivAt (fun s => wt β (Z s) k)
      (β * wt β (Z t) k * (Z' k - ∑ l, wt β (Z t) l * Z' l)) t := by
  have hnum : HasDerivAt (fun s => Real.exp (β * Z s k)) (Real.exp (β * Z t k) * (β * Z' k)) t :=
    ((hZ k).const_mul β).exp
  have hden : HasDerivAt (fun s => ∑ l, Real.exp (β * Z s l))
      (∑ l, Real.exp (β * Z t l) * (β * Z' l)) t :=
    HasDerivAt.fun_sum (fun l _ => ((hZ l).const_mul β).exp)
  have hpos := sumexp_pos β (Z t)
  refine (hnum.div hden hpos.ne').congr_deriv ?_
  simp only [wt]
  have h3 : ∑ l, Real.exp (β * Z t l) / (∑ l, Real.exp (β * Z t l)) * Z' l =
      (∑ l, Real.exp (β * Z t l) * Z' l) / ∑ l, Real.exp (β * Z t l) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∑ l, Real.exp (β * Z t l) * (β * Z' l) = β * ∑ l, Real.exp (β * Z t l) * Z' l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3, h2]
  field_simp

end LSE


section SF

/-- linear form `Σ c i * x i`. -/
def lf {τ : Type*} [Fintype τ] (c : τ → ℝ) (x : τ → ℝ) : ℝ := ∑ i, c i * x i

lemma continuous_lf {τ : Type*} [Fintype τ] (c : τ → ℝ) : Continuous (lf c) := by
  unfold lf; fun_prop

lemma abs_lf_le {τ : Type*} [Fintype τ] (c : τ → ℝ) (x : τ → ℝ) :
    |lf c x| ≤ ∑ i, |c i| * |x i| := by
  unfold lf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => abs_mul _ _

lemma integrable_abs_coord_sum {τ : Type*} [Fintype τ] (c : τ → ℝ) :
    Integrable (fun x : τ → ℝ => ∑ i, c i * |x i|) (gam τ) :=
  integrable_finsetSum Finset.univ fun i _ => ((integrable_coord i).abs).const_mul (c i)

lemma integrable_lf {τ : Type*} [Fintype τ] (c : τ → ℝ) : Integrable (lf c) (gam τ) := by
  unfold lf
  exact integrable_finsetSum Finset.univ fun i _ => (integrable_coord i).const_mul (c i)

/-- a continuous function dominated by `Σ c i |x i| + d` is integrable. -/
lemma integrable_of_le_lin {τ : Type*} [Fintype τ] (f : (τ → ℝ) → ℝ) (hf : Continuous f)
    (c : τ → ℝ) (d : ℝ) (hb : ∀ x, |f x| ≤ ∑ i, c i * |x i| + d) : Integrable f (gam τ) :=
  Integrable.mono' ((integrable_abs_coord_sum c).add (integrable_const d)) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

lemma integral_inl {ι ι' : Type*} [Fintype ι] [Fintype ι'] (F : (ι → ℝ) → ℝ) :
    ∫ x, F (fun i => x (Sum.inl i)) ∂gam (ι ⊕ ι') = ∫ y, F y ∂gam ι := by
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => gaussianReal 0 1)
  have h := hmp.integral_comp' (fun q : (ι → ℝ) × (ι' → ℝ) => F q.1)
  rw [integral_fun_fst] at h
  simp only [probReal_univ, one_smul] at h
  exact h

lemma integral_inr {ι ι' : Type*} [Fintype ι] [Fintype ι'] (F : (ι' → ℝ) → ℝ) :
    ∫ x, F (fun i => x (Sum.inr i)) ∂gam (ι ⊕ ι') = ∫ y, F y ∂gam ι' := by
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => gaussianReal 0 1)
  have h := hmp.integral_comp' (fun q : (ι → ℝ) × (ι' → ℝ) => F q.2)
  rw [integral_fun_snd] at h
  simp only [probReal_univ, one_smul] at h
  exact h

variable {ι ι' K : Type*} [Fintype ι] [Fintype ι'] [Fintype K] [Nonempty K]

/-- interpolated coefficient vectors on `ι ⊕ ι'`. -/
noncomputable def cth (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (k : K) : ι ⊕ ι' → ℝ :=
  Sum.elim (fun i => Real.cos θ * a k i) (fun j => Real.sin θ * b k j)

noncomputable def cth' (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (k : K) : ι ⊕ ι' → ℝ :=
  Sum.elim (fun i => -Real.sin θ * a k i) (fun j => Real.cos θ * b k j)

/-- coefficient bound. -/
def cA (a : K → ι → ℝ) (b : K → ι' → ℝ) (k : K) : ι ⊕ ι' → ℝ :=
  Sum.elim (fun i => |a k i|) (fun j => |b k j|)

lemma abs_cth_le (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (k : K) (i : ι ⊕ ι') :
    |cth a b θ k i| ≤ cA a b k i := by
  cases i with
  | inl i =>
    simp only [cth, cA, Sum.elim_inl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  | inr j =>
    simp only [cth, cA, Sum.elim_inr, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)

lemma abs_cth'_le (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (k : K) (i : ι ⊕ ι') :
    |cth' a b θ k i| ≤ cA a b k i := by
  cases i with
  | inl i =>
    simp only [cth', cA, Sum.elim_inl, abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
  | inr j =>
    simp only [cth', cA, Sum.elim_inr, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)

lemma hasDerivAt_cth (a : K → ι → ℝ) (b : K → ι' → ℝ) (k : K) (i : ι ⊕ ι') (θ : ℝ) :
    HasDerivAt (fun s => cth a b s k i) (cth' a b θ k i) θ := by
  cases i with
  | inl i => simpa [cth, cth'] using (Real.hasDerivAt_cos θ).mul_const (a k i)
  | inr j => simpa [cth, cth'] using (Real.hasDerivAt_sin θ).mul_const (b k j)

/-- the interpolated process. -/
noncomputable def Zth (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (x : ι ⊕ ι' → ℝ) : K → ℝ :=
  fun k => lf (cth a b θ k) x

/-- interpolation function. -/
noncomputable def phiSF (a : K → ι → ℝ) (b : K → ι' → ℝ) (β θ : ℝ) : ℝ :=
  ∫ x, lse β (Zth a b θ x) ∂gam (ι ⊕ ι')

/-- derivative of the integrand in `θ`. -/
noncomputable def dF (a : K → ι → ℝ) (b : K → ι' → ℝ) (β θ : ℝ) (x : ι ⊕ ι' → ℝ) : ℝ :=
  ∑ k, wt β (Zth a b θ x) k * lf (cth' a b θ k) x

lemma continuous_Zth (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) : Continuous (Zth a b θ) :=
  continuous_pi fun k => continuous_lf _

lemma abs_Zth_le (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (x : ι ⊕ ι' → ℝ) (k : K) :
    |Zth a b θ x k| ≤ ∑ i, cA a b k i * |x i| :=
  (abs_lf_le _ _).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (abs_cth_le a b θ k i) (abs_nonneg _))

lemma abs_dF_le (a : K → ι → ℝ) (b : K → ι' → ℝ) (β θ : ℝ) (x : ι ⊕ ι' → ℝ) :
    |dF a b β θ x| ≤ ∑ i, (∑ k, cA a b k i) * |x i| := by
  unfold dF
  calc |∑ k, wt β (Zth a b θ x) k * lf (cth' a b θ k) x|
      ≤ ∑ k, |wt β (Zth a b θ x) k * lf (cth' a b θ k) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ∑ i, cA a b k i * |x i| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _ _)).trans ?_
        exact (abs_lf_le _ _).trans (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_cth'_le a b θ k i) (abs_nonneg _))
    _ = ∑ i, (∑ k, cA a b k i) * |x i| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

lemma hasDerivAt_integrand (a : K → ι → ℝ) (b : K → ι' → ℝ) {β : ℝ} (hβ : β ≠ 0) (θ : ℝ)
    (x : ι ⊕ ι' → ℝ) :
    HasDerivAt (fun s => lse β (Zth a b s x)) (dF a b β θ x) θ := by
  refine hasDerivAt_lse_path hβ (fun k => ?_)
  unfold Zth lf
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_cth a b k i θ).mul_const (x i)

lemma integrable_lse_Zth (a : K → ι → ℝ) (b : K → ι' → ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Integrable (fun x => lse β (Zth a b θ x)) (gam (ι ⊕ ι')) := by
  refine integrable_of_le_lin _ ((continuous_lse β).comp (continuous_Zth a b θ))
    (fun i => ∑ k, cA a b k i) (Real.log (Fintype.card K) / β) (fun x => ?_)
  refine (abs_lse_le hβ _).trans ?_
  gcongr
  calc ∑ k, |Zth a b θ x k| ≤ ∑ k, ∑ i, cA a b k i * |x i| :=
        Finset.sum_le_sum fun k _ => abs_Zth_le a b θ x k
    _ = ∑ i, (∑ k, cA a b k i) * |x i| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

lemma phiSF_hasDerivAt (a : K → ι → ℝ) (b : K → ι' → ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (phiSF a b β) (∫ x, dF a b β θ x ∂gam (ι ⊕ ι')) θ := by
  have hc : ∀ s, Continuous (fun x => lse β (Zth a b s x)) :=
    fun s => (continuous_lse β).comp (continuous_Zth a b s)
  have hdc : Continuous (dF a b β θ) := by
    unfold dF
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_wt β k).comp (continuous_Zth a b θ)).mul (continuous_lf _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (integrable_lse_Zth a b hβ θ) hdc.aestronglyMeasurable
    (ae_of_all _ fun x s _ => by rw [Real.norm_eq_abs]; exact abs_dF_le a b β s x)
    (integrable_abs_coord_sum _)
    (ae_of_all _ fun x s _ => hasDerivAt_integrand a b hβ.ne' s x)).2

/-- Stein applied to a softmax weight of the interpolated process. -/
lemma stein_wt [DecidableEq ι] [DecidableEq ι'] (a : K → ι → ℝ) (b : K → ι' → ℝ) (β θ : ℝ)
    (k : K) (i : ι ⊕ ι') :
    ∫ x, wt β (Zth a b θ x) k * x i ∂gam (ι ⊕ ι') =
      ∫ x, β * wt β (Zth a b θ x) k *
        (cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i) ∂gam (ι ⊕ ι') := by
  have hZc := continuous_Zth a b θ
  refine stein_pi (fun x => wt β (Zth a b θ x) k) _ i
    (|β| * (|cth a b θ k i| + ∑ l, |cth a b θ l i|)) 1
    ((continuous_wt β k).comp hZc) ?_ (fun x => ?_) (fun x => ?_) (fun x t => ?_)
  · refine (continuous_const.mul ((continuous_wt β k).comp hZc)).mul
      (continuous_const.sub (continuous_finsetSum _ fun l _ =>
        ((continuous_wt β l).comp hZc).mul continuous_const))
  · have hw := wt_nonneg β (Zth a b θ x) k
    have hw1 := wt_le_one β (Zth a b θ x) k
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    have h2 : |cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i| ≤
        |cth a b θ k i| + ∑ l, |cth a b θ l i| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _ _)
    calc |β| * wt β (Zth a b θ x) k * |cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i|
        ≤ |β| * 1 * (|cth a b θ k i| + ∑ l, |cth a b θ l i|) := by
          gcongr
      _ = _ := by ring
  · rw [abs_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _
  · -- derivative along coordinate `i`
    have hZ : ∀ l, HasDerivAt (fun s => Zth a b θ (Function.update x i s) l) (cth a b θ l i) t := by
      intro l
      unfold Zth lf
      have : ∀ j, HasDerivAt (fun s => cth a b θ l j * Function.update x i s j)
          (if j = i then cth a b θ l i else 0) t := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, if_true]
          simpa using (hasDerivAt_id t).const_mul (cth a b θ l j)
        · simp only [Function.update_of_ne hj, hj, if_false]
          exact hasDerivAt_const t _
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => this j
      simpa using h
    exact hasDerivAt_wt_path β hZ k

/-- pairing of interpolated coefficients. -/
lemma pair_cth (a : K → ι → ℝ) (b : K → ι' → ℝ) (θ : ℝ) (k l : K) :
    ∑ i, cth' a b θ k i * cth a b θ l i =
      Real.sin θ * Real.cos θ * (∑ j, b k j * b l j - ∑ i, a k i * a l i) := by
  simp only [cth, cth', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sub, Finset.mul_sum]
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun j _ => by ring

lemma quad_identity (w : K → ℝ) (hw : ∑ k, w k = 1) (G : K → K → ℝ) :
    ∑ k, w k * G k k - ∑ k, ∑ l, w k * w l * G k l =
      (1 / 2) * ∑ k, ∑ l, w k * w l * (G k k + G l l - 2 * G k l) := by
  have h1 : ∑ k, ∑ l, w k * w l * G k k = ∑ k, w k * G k k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ∑ l, w k * w l * G k k = (w k * G k k) * ∑ l, w l by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring, hw, mul_one]
  have h2 : ∑ k, ∑ l, w k * w l * G l l = ∑ l, w l * G l l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ∑ k, w k * w l * G l l = (w l * G l l) * ∑ k, w k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hw, mul_one]
  have e : ∀ k l, w k * w l * (G k k + G l l - 2 * G k l) =
      w k * w l * G k k + w k * w l * G l l - 2 * (w k * w l * G k l) := fun k l => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

lemma sum_sq_sub {τ : Type*} [Fintype τ] (u v : τ → ℝ) :
    ∑ i, (u i - v i) ^ 2 = ∑ i, u i * u i + ∑ i, v i * v i - 2 * ∑ i, u i * v i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- pointwise algebra of the interpolation derivative. -/
lemma alg_pt {τ : Type*} [Fintype τ] (β : ℝ) (w : K → ℝ) (c c' : K → τ → ℝ) :
    ∑ k, ∑ i, c' k i * (β * w k * (c k i - ∑ l, w l * c l i)) =
      β * (∑ k, w k * (∑ i, c' k i * c k i) -
        ∑ k, ∑ l, w k * w l * (∑ i, c' k i * c l i)) := by
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

lemma phiSF_deriv_nonneg [DecidableEq ι] [DecidableEq ι'] (a : K → ι → ℝ) (b : K → ι' → ℝ)
    (hab : ∀ k l, ∑ i, (a k i - a l i) ^ 2 ≤ ∑ j, (b k j - b l j) ^ 2)
    {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hsc : 0 ≤ Real.sin θ * Real.cos θ) :
    0 ≤ ∫ x, dF a b β θ x ∂gam (ι ⊕ ι') := by
  -- expand dF into Σ_k Σ_i c'_{ki} (w_k x_i)
  have hexp : ∀ x, dF a b β θ x =
      ∑ k, ∑ i, cth' a b θ k i * (wt β (Zth a b θ x) k * x i) := by
    intro x; unfold dF lf
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ k i, Integrable (fun x => wt β (Zth a b θ x) k * x i) (gam (ι ⊕ ι')) := by
    intro k i
    refine integrable_bdd_mul_coord _ i 1 ((continuous_wt β k).comp (continuous_Zth a b θ))
      (fun x => ?_)
    rw [abs_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _
  set D : K → (ι ⊕ ι') → (ι ⊕ ι' → ℝ) → ℝ := fun k i x =>
    β * wt β (Zth a b θ x) k * (cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i)
  have hDint : ∀ k i, Integrable (D k i) (gam (ι ⊕ ι')) := by
    intro k i
    have hZc := continuous_Zth a b θ
    refine Integrable.mono' (integrable_const (|β| * (|cth a b θ k i| + ∑ l, |cth a b θ l i|)))
      ((continuous_const.mul ((continuous_wt β k).comp hZc)).mul
        (continuous_const.sub (continuous_finsetSum _ fun l _ =>
          ((continuous_wt β l).comp hZc).mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have hw := wt_nonneg β (Zth a b θ x) k
    have hw1 := wt_le_one β (Zth a b θ x) k
    simp only [D]
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    have h2 : |cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i| ≤
        |cth a b θ k i| + ∑ l, |cth a b θ l i| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _ _)
    calc |β| * wt β (Zth a b θ x) k * |cth a b θ k i - ∑ l, wt β (Zth a b θ x) l * cth a b θ l i|
        ≤ |β| * 1 * (|cth a b θ k i| + ∑ l, |cth a b θ l i|) := by gcongr
      _ = _ := by ring
  have hval : ∫ x, dF a b β θ x ∂gam (ι ⊕ ι') =
      ∫ x, ∑ k, ∑ i, cth' a b θ k i * D k i x ∂gam (ι ⊕ ι') := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum Finset.univ fun i _ => (hint k i).const_mul _,
      integral_finsetSum _ fun k _ => integrable_finsetSum Finset.univ fun i _ => (hDint k i).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ => (hint k i).const_mul _,
      integral_finsetSum _ fun i _ => (hDint k i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, stein_wt a b β θ k i]
  rw [hval]
  refine integral_nonneg fun x => ?_
  have hw : ∑ k, wt β (Zth a b θ x) k = 1 := wt_sum β _
  show 0 ≤ _
  simp only [D]
  rw [alg_pt β (fun k => wt β (Zth a b θ x) k) (cth a b θ) (cth' a b θ)]
  rw [quad_identity (fun k => wt β (Zth a b θ x) k) hw
    (fun k l => ∑ i, cth' a b θ k i * cth a b θ l i)]
  refine mul_nonneg hβ.le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _)) ?_))
  rw [pair_cth, pair_cth, pair_cth]
  have h1 := sum_sq_sub (a k) (a l)
  have h2 := sum_sq_sub (b k) (b l)
  have h3 := hab k l
  have e : Real.sin θ * Real.cos θ * (∑ j, b k j * b k j - ∑ i, a k i * a k i) +
      Real.sin θ * Real.cos θ * (∑ j, b l j * b l j - ∑ i, a l i * a l i) -
      2 * (Real.sin θ * Real.cos θ * (∑ j, b k j * b l j - ∑ i, a k i * a l i)) =
      Real.sin θ * Real.cos θ * (∑ j, (b k j - b l j) ^ 2 - ∑ i, (a k i - a l i) ^ 2) := by
    rw [h1, h2]; ring
  rw [e]
  exact mul_nonneg hsc (sub_nonneg.mpr h3)


lemma continuous_sup_lf {τ : Type*} [Fintype τ] (c : K → τ → ℝ) :
    Continuous (fun x : τ → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun k => lf (c k) x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun k _ => (continuous_lf (c k)).continuousAt

lemma integrable_sup_lf {τ : Type*} [Fintype τ] (c : K → τ → ℝ) :
    Integrable (fun x : τ → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun k => lf (c k) x))
      (gam τ) := by
  refine integrable_of_le_lin _ (continuous_sup_lf c) (fun i => ∑ k, |c k i|) 0 (fun x => ?_)
  refine (abs_sup'_le _).trans ?_
  rw [add_zero]
  calc ∑ k, |lf (c k) x| ≤ ∑ k, ∑ i, |c k i| * |x i| := Finset.sum_le_sum fun k _ => abs_lf_le _ _
    _ = ∑ i, (∑ k, |c k i|) * |x i| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

lemma integrable_lse_lf {τ : Type*} [Fintype τ] (c : K → τ → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : τ → ℝ => lse β (fun k => lf (c k) x)) (gam τ) := by
  refine integrable_of_le_lin _ ((continuous_lse β).comp (continuous_pi fun k => continuous_lf (c k)))
    (fun i => ∑ k, |c k i|) (Real.log (Fintype.card K) / β) (fun x => ?_)
  refine (abs_lse_le hβ _).trans ?_
  gcongr
  calc ∑ k, |lf (c k) x| ≤ ∑ k, ∑ i, |c k i| * |x i| := Finset.sum_le_sum fun k _ => abs_lf_le _ _
    _ = ∑ i, (∑ k, |c k i|) * |x i| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

lemma phiSF_mono [DecidableEq ι] [DecidableEq ι'] (a : K → ι → ℝ) (b : K → ι' → ℝ)
    (hab : ∀ k l, ∑ i, (a k i - a l i) ^ 2 ≤ ∑ j, (b k j - b l j) ^ 2) {β : ℝ} (hβ : 0 < β) :
    phiSF a b β 0 ≤ phiSF a b β (Real.pi / 2) := by
  have hd : ∀ θ, HasDerivAt (phiSF a b β) (∫ x, dF a b β θ x ∂gam (ι ⊕ ι')) θ :=
    phiSF_hasDerivAt a b hβ
  have hmono : MonotoneOn (phiSF a b β) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hd θ).differentiableAt.differentiableWithinAt) (fun θ hθ => ?_)
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    refine phiSF_deriv_nonneg a b hab hβ (mul_nonneg ?_ ?_)
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have hp : 0 ≤ Real.pi / 2 := by positivity
  exact hmono ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp

lemma phiSF_zero (a : K → ι → ℝ) (b : K → ι' → ℝ) (β : ℝ) :
    phiSF a b β 0 = ∫ y, lse β (fun k => lf (a k) y) ∂gam ι := by
  unfold phiSF
  rw [← integral_inl (ι' := ι') (fun y => lse β (fun k => lf (a k) y))]
  congr 1; funext x; congr 1; funext k
  simp [Zth, lf, cth, Fintype.sum_sum_type]

lemma phiSF_pi2 (a : K → ι → ℝ) (b : K → ι' → ℝ) (β : ℝ) :
    phiSF a b β (Real.pi / 2) = ∫ y, lse β (fun k => lf (b k) y) ∂gam ι' := by
  unfold phiSF
  rw [← integral_inr (ι := ι) (fun y => lse β (fun k => lf (b k) y))]
  congr 1; funext x; congr 1; funext k
  simp [Zth, lf, cth, Fintype.sum_sum_type]

/-- **Sudakov–Fernique** for Gaussian processes that are linear forms in standard Gaussian
vectors, indexed by a finite set. -/
theorem sudakov_fernique (a : K → ι → ℝ) (b : K → ι' → ℝ)
    (hab : ∀ k l, ∑ i, (a k i - a l i) ^ 2 ≤ ∑ j, (b k j - b l j) ^ 2) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => lf (a k) x) ∂gam ι ≤
      ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun k => lf (b k) y) ∂gam ι' := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set L := Real.log (Fintype.card K) with hLdef
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  set β := (L + 1) / ε with hβdef
  have hβ : 0 < β := by positivity
  have h1 : ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => lf (a k) x) ∂gam ι ≤
      ∫ x, lse β (fun k => lf (a k) x) ∂gam ι :=
    integral_mono (integrable_sup_lf a) (integrable_lse_lf a hβ) (fun x => (lse_bounds hβ _).1)
  have h2 : ∫ y, lse β (fun k => lf (b k) y) ∂gam ι' ≤
      ∫ y, (Finset.univ.sup' Finset.univ_nonempty (fun k => lf (b k) y) + L / β) ∂gam ι' :=
    integral_mono (integrable_lse_lf b hβ) ((integrable_sup_lf b).add (integrable_const _))
      (fun y => (lse_bounds hβ _).2)
  have h3 : ∫ x, lse β (fun k => lf (a k) x) ∂gam ι ≤ ∫ y, lse β (fun k => lf (b k) y) ∂gam ι' := by
    rw [← phiSF_zero a b β, ← phiSF_pi2 a b β]; exact phiSF_mono a b hab hβ
  rw [integral_add (integrable_sup_lf b) (integrable_const _)] at h2
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h2
  have h4 : L / β ≤ ε := by
    rw [div_le_iff₀ hβ, hβdef]
    rw [mul_div_assoc', le_div_iff₀ hε]
    nlinarith
  linarith

end SF


section Chevet

/-- Euclidean norm of a coordinate vector. -/
noncomputable def nrm {τ : Type*} [Fintype τ] (v : τ → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

lemma nrm_nonneg {τ : Type*} [Fintype τ] (v : τ → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_sq {τ : Type*} [Fintype τ] (v : τ → ℝ) : nrm v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma nrm_mul_self {τ : Type*} [Fintype τ] (v : τ → ℝ) : nrm v * nrm v = ∑ i, v i * v i := by
  rw [← sq, nrm_sq]; exact Finset.sum_congr rfl fun i _ => sq _

/-- Cauchy–Schwarz. -/
lemma lf_le_nrm {τ : Type*} [Fintype τ] (u v : τ → ℝ) : |lf u v| ≤ nrm u * nrm v := by
  unfold lf nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma sum_mul_le_nrm {τ : Type*} [Fintype τ] (u v : τ → ℝ) :
    ∑ i, u i * v i ≤ nrm u * nrm v :=
  (le_abs_self _).trans (lf_le_nrm u v)

variable {K : Type*} [Fintype K] [Nonempty K]

/-- the increment comparison of Chevet's inequality. -/
lemma chevet_increment {m d : ℕ} (u u' : Fin d → ℝ) (y y' : Fin m → ℝ) :
    ∑ p : Fin m × Fin d, (y p.1 * u p.2 - y' p.1 * u' p.2) ^ 2 ≤
      ∑ q : Fin m ⊕ Fin d, (Sum.elim (fun t => nrm u * y t) (fun j => nrm y * u j) q -
        Sum.elim (fun t => nrm u' * y' t) (fun j => nrm y' * u' j) q) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  set A := ∑ j, u j * u j
  set A' := ∑ j, u' j * u' j
  set P := ∑ j, u j * u' j
  set Y := ∑ t, y t * y t
  set Y' := ∑ t, y' t * y' t
  set Q := ∑ t, y t * y' t
  have hL : ∑ t, ∑ j, (y t * u j - y' t * u' j) ^ 2 = Y * A + Y' * A' - 2 * (Q * P) := by
    have e : ∀ t j, (y t * u j - y' t * u' j) ^ 2 =
        (y t * y t) * (u j * u j) + (y' t * y' t) * (u' j * u' j) -
          2 * ((y t * y' t) * (u j * u' j)) := fun t j => by ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rfl
  have hR1 : ∑ t, (nrm u * y t - nrm u' * y' t) ^ 2 =
      A * Y + A' * Y' - 2 * (nrm u * nrm u') * Q := by
    have e : ∀ t, (nrm u * y t - nrm u' * y' t) ^ 2 =
        (nrm u * nrm u) * (y t * y t) + (nrm u' * nrm u') * (y' t * y' t) -
          2 * (nrm u * nrm u') * (y t * y' t) := fun t => by ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, nrm_mul_self]
    rfl
  have hR2 : ∑ j, (nrm y * u j - nrm y' * u' j) ^ 2 =
      Y * A + Y' * A' - 2 * (nrm y * nrm y') * P := by
    have e : ∀ j, (nrm y * u j - nrm y' * u' j) ^ 2 =
        (nrm y * nrm y) * (u j * u j) + (nrm y' * nrm y') * (u' j * u' j) -
          2 * (nrm y * nrm y') * (u j * u' j) := fun j => by ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, nrm_mul_self]
    rfl
  rw [hL, hR1, hR2]
  have hA : nrm u * nrm u = A := nrm_mul_self u
  have hA' : nrm u' * nrm u' = A' := nrm_mul_self u'
  have hY : nrm y * nrm y = Y := nrm_mul_self y
  have hY' : nrm y' * nrm y' = Y' := nrm_mul_self y'
  have hP : P ≤ nrm u * nrm u' := sum_mul_le_nrm u u'
  have hQ : Q ≤ nrm y * nrm y' := sum_mul_le_nrm y y'
  have hdiff : Y * A + Y' * A' - 2 * (Q * P) ≤
      A * Y + A' * Y' - 2 * (nrm u * nrm u') * Q + (Y * A + Y' * A' - 2 * (nrm y * nrm y') * P) := by
    have key : (A * Y + A' * Y' - 2 * (nrm u * nrm u') * Q +
        (Y * A + Y' * A' - 2 * (nrm y * nrm y') * P)) - (Y * A + Y' * A' - 2 * (Q * P)) =
        (nrm u * nrm y - nrm u' * nrm y') ^ 2 +
          2 * ((nrm u * nrm u' - P) * (nrm y * nrm y' - Q)) := by
      rw [← hA, ← hA', ← hY, ← hY']; ring
    have : 0 ≤ (nrm u * nrm y - nrm u' * nrm y') ^ 2 +
        2 * ((nrm u * nrm u' - P) * (nrm y * nrm y' - Q)) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
        (mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hQ)))
    linarith
  exact hdiff

/-- **Chevet's inequality** (finite index set) for an `m × d` standard Gaussian matrix `G`:
`E max_k ⟨G u_k, y_k⟩ ≤ Ru · E Φ + Ry · E Ψ`. -/
theorem chevet {m d : ℕ} (u : K → Fin d → ℝ) (y : K → Fin m → ℝ)
    (Φ : (Fin m → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → ℝ) (Ru Ry : ℝ)
    (hΦ : Integrable Φ (gam (Fin m))) (hΨ : Integrable Ψ (gam (Fin d)))
    (hu : ∀ k, nrm (u k) ≤ Ru) (hy : ∀ k, nrm (y k) ≤ Ry)
    (hgΦ : ∀ k g, |lf (y k) g| ≤ Φ g) (hhΨ : ∀ k h, |lf (u k) h| ≤ Ψ h) :
    ∫ G, Finset.univ.sup' Finset.univ_nonempty
        (fun k => lf (fun p : Fin m × Fin d => y k p.1 * u k p.2) G) ∂gam (Fin m × Fin d) ≤
      Ru * ∫ g, Φ g ∂gam (Fin m) + Ry * ∫ h, Ψ h ∂gam (Fin d) := by
  classical
  set b : K → Fin m ⊕ Fin d → ℝ := fun k =>
    Sum.elim (fun t => nrm (u k) * y k t) (fun j => nrm (y k) * u k j)
  have hsf := sudakov_fernique (fun k (p : Fin m × Fin d) => y k p.1 * u k p.2) b
    (fun k l => chevet_increment (u k) (u l) (y k) (y l))
  refine hsf.trans ?_
  have hpt : ∀ z : Fin m ⊕ Fin d → ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun k => lf (b k) z) ≤
        Ru * Φ (fun t => z (Sum.inl t)) + Ry * Ψ (fun j => z (Sum.inr j)) := by
    intro z
    refine Finset.sup'_le _ _ fun k _ => ?_
    have hsplit : lf (b k) z = nrm (u k) * lf (y k) (fun t => z (Sum.inl t)) +
        nrm (y k) * lf (u k) (fun j => z (Sum.inr j)) := by
      simp only [b, lf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 := hgΦ k (fun t => z (Sum.inl t))
    have h2 := hhΨ k (fun j => z (Sum.inr j))
    have hu0 := nrm_nonneg (u k)
    have hy0 := nrm_nonneg (y k)
    have hΦ0 : 0 ≤ Φ (fun t => z (Sum.inl t)) := (abs_nonneg _).trans h1
    have hΨ0 : 0 ≤ Ψ (fun j => z (Sum.inr j)) := (abs_nonneg _).trans h2
    calc nrm (u k) * lf (y k) (fun t => z (Sum.inl t)) + nrm (y k) * lf (u k) (fun j => z (Sum.inr j))
        ≤ nrm (u k) * Φ (fun t => z (Sum.inl t)) + nrm (y k) * Ψ (fun j => z (Sum.inr j)) := by
          gcongr
          · exact (le_abs_self _).trans h1
          · exact (le_abs_self _).trans h2
      _ ≤ Ru * Φ (fun t => z (Sum.inl t)) + Ry * Ψ (fun j => z (Sum.inr j)) := by
          gcongr
          · exact hu k
          · exact hy k
  have hint_l : Integrable (fun z : Fin m ⊕ Fin d → ℝ => Φ (fun t => z (Sum.inl t)))
      (gam (Fin m ⊕ Fin d)) := by
    have hmp := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d => gaussianReal 0 1)
    have := (hmp.integrable_comp_emb (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding).mpr
      (hΦ.comp_fst (gam (Fin d)))
    exact this
  have hint_r : Integrable (fun z : Fin m ⊕ Fin d → ℝ => Ψ (fun j => z (Sum.inr j)))
      (gam (Fin m ⊕ Fin d)) := by
    have hmp := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d => gaussianReal 0 1)
    have := (hmp.integrable_comp_emb (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding).mpr
      (hΨ.comp_snd (gam (Fin m)))
    exact this
  calc ∫ z, Finset.univ.sup' Finset.univ_nonempty (fun k => lf (b k) z) ∂gam (Fin m ⊕ Fin d)
      ≤ ∫ z, (Ru * Φ (fun t => z (Sum.inl t)) + Ry * Ψ (fun j => z (Sum.inr j)))
          ∂gam (Fin m ⊕ Fin d) :=
        integral_mono (integrable_sup_lf b) ((hint_l.const_mul Ru).add (hint_r.const_mul Ry)) hpt
    _ = Ru * ∫ g, Φ g ∂gam (Fin m) + Ry * ∫ h, Ψ h ∂gam (Fin d) := by
        rw [integral_add (hint_l.const_mul Ru) (hint_r.const_mul Ry), integral_const_mul,
          integral_const_mul, integral_inl (ι' := Fin d) Φ, integral_inr (ι := Fin m) Ψ]

end Chevet

section NrmExtra
lemma nrm_le_sum_abs {τ : Type*} [Fintype τ] (v : τ → ℝ) : nrm v ≤ ∑ i, |v i| := by
  unfold nrm
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  calc ∑ i, v i ^ 2 = ∑ i, |v i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
end NrmExtra


section Gauss

lemma integral_sq_std : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

lemma integrable_sq_std : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma integrable_coord_sq {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun x : ι → ℝ => x i ^ 2) (gam ι) :=
  integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun t : ℝ => t ^ 2)
    integrable_sq_std

lemma integrable_coord_mul {ι : Type*} [Fintype ι] (i j : ι) :
    Integrable (fun x : ι → ℝ => x i * x j) (gam ι) := by
  refine Integrable.mono' (((integrable_coord_sq i).add (integrable_coord_sq j)))
    ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h := two_mul_le_add_sq |x i| |x j|
  rw [sq_abs, sq_abs] at h
  show |x i| * |x j| ≤ x i ^ 2 + x j ^ 2
  nlinarith [sq_nonneg (x i), sq_nonneg (x j)]

lemma integral_coord_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂gam ι = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij, ← hij]
    have h := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => t ^ 2) (continuous_pow 2).aestronglyMeasurable
    calc ∫ x, x i * x i ∂gam ι = ∫ x, (fun t : ℝ => t ^ 2) (x i) ∂gam ι := by
          congr 1; funext x; ring
      _ = ∫ t, t ^ 2 ∂(gaussianReal 0 1) := h
      _ = 1 := integral_sq_std
  · simp only [hij, if_false]
    have hprod : ∀ x : ι → ℝ, x i * x j =
        ∏ l, ((if l = i then x l else 1) * (if l = j then x l else 1)) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod
      (f := fun l (t : ℝ) => (if l = i then t else 1) * (if l = j then t else 1))]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [if_true, hij, if_false, mul_one]
    exact integral_id_gaussianReal

lemma integral_lf_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ x, lf c x ^ 2 ∂gam ι = ∑ i, c i ^ 2 := by
  classical
  have hexp : ∀ x : ι → ℝ, lf c x ^ 2 = ∑ i, ∑ j, c i * c j * (x i * x j) := by
    intro x; unfold lf
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (integrable_coord_mul i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_coord_mul i j).const_mul _]
  simp_rw [integral_const_mul, integral_coord_mul]
  simp [sq]

lemma integrable_lf_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x => lf c x ^ 2) (gam ι) := by
  classical
  have hexp : (fun x : ι → ℝ => lf c x ^ 2) = fun x => ∑ i, ∑ j, c i * c j * (x i * x j) := by
    funext x; unfold lf
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  exact integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (integrable_coord_mul i j).const_mul _

/-- Jensen for the square: `(∫ f)^2 ≤ ∫ f^2` under a probability measure. -/
lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set a := ∫ ω, f ω ∂μ
  have h0 : 0 ≤ ∫ ω, (f ω - a) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have e : ∀ ω, (f ω - a) ^ 2 = f ω ^ 2 - 2 * a * f ω + a ^ 2 := fun ω => by ring
  simp_rw [e] at h0
  have hi1 : Integrable (fun ω => f ω ^ 2 - 2 * a * f ω) μ := hf2.sub (hf.const_mul _)
  have hi2 : Integrable (fun ω => 2 * a * f ω) μ := hf.const_mul _
  rw [integral_add hi1 (integrable_const _), integral_sub hf2 hi2, integral_const_mul,
    integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  nlinarith

lemma integral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) :=
  Real.le_sqrt_of_sq_le (sq_integral_le μ f hf hf2)

/-- `E ‖A g‖ ≤ ‖A‖_F` for a standard Gaussian `g` (rows of `A` given by `A i`). -/
lemma integral_nrm_lin_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → ℝ) :
    ∫ x, nrm (fun r => lf (A r) x) ∂gam ι ≤ Real.sqrt (∑ r, ∑ i, A r i ^ 2) := by
  have hsq : ∀ x, nrm (fun r => lf (A r) x) ^ 2 = ∑ r, lf (A r) x ^ 2 := fun x => nrm_sq _
  have hint2 : Integrable (fun x => nrm (fun r => lf (A r) x) ^ 2) (gam ι) := by
    simp_rw [hsq]; exact integrable_finsetSum Finset.univ fun r _ => integrable_lf_sq (A r)
  have hint : Integrable (fun x => nrm (fun r => lf (A r) x)) (gam ι) := by
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun r _ =>
      ((integrable_lf (A r)).abs)))
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ =>
        ((continuous_lf (A r)).pow 2))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nrm_nonneg _)]
    unfold nrm
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun r _ => abs_nonneg _)]
    calc ∑ r, lf (A r) x ^ 2 = ∑ r, |lf (A r) x| ^ 2 := by simp [sq_abs]
      _ ≤ (∑ r, |lf (A r) x|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun r _ => abs_nonneg _
  refine (integral_le_sqrt _ _ hint hint2).trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  simp_rw [hsq]
  rw [integral_finsetSum _ fun r _ => integrable_lf_sq (A r)]
  exact Finset.sum_congr rfl fun r _ => integral_lf_sq (A r)

end Gauss

-- Credit: prod_gaussianReal_withDensity, map_linearEquiv_withDensity and the rotation part of
-- rot2_map are copied from proofs/mo-445133.lean (OMA.P_mo_445133, accepted proof on Left to Solve).
section Rot
open scoped ENNReal Real
lemma prod_gaussianReal_withDensity (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity (measurable_gaussianPDF 0 v)
    (measurable_gaussianPDF 0 v)]
  rfl

lemma map_linearEquiv_withDensity {f : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {c : ℝ≥0∞} (hc : (volume : Measure (ℝ × ℝ)).map f = c • volume)
    {g₁ g₂ : (ℝ × ℝ) → ℝ≥0∞} (hg₁ : Measurable g₁)
    (h_eq : ∀ y : ℝ × ℝ, c * g₁ (f.symm y) = g₂ y) :
    ((volume : Measure (ℝ × ℝ)).withDensity g₁).map f =
      (volume : Measure (ℝ × ℝ)).withDensity g₂ := by
  ext s hs
  rw [Measure.map_apply f.continuous.measurable hs,
    withDensity_apply g₁ (f.continuous.measurable hs),
    withDensity_apply g₂ hs]
  have h1 : ∫⁻ x in f ⁻¹' s, g₁ x ∂volume =
      ∫⁻ y in s, g₁ (f.symm y) ∂(c • volume) := by
    rw [← lintegral_indicator (f.continuous.measurable hs) g₁]
    have hind : (f ⁻¹' s).indicator g₁ = (s.indicator (fun y => g₁ (f.symm y))) ∘ f := by
      ext x
      by_cases hx : f x ∈ s <;> simp [hx]
    rw [hind]
    have hlm := lintegral_map (Measurable.indicator (hg₁.comp f.symm.continuous.measurable) hs)
      f.continuous.measurable (μ := (volume : Measure (ℝ × ℝ)))
    change ∫⁻ y, (s.indicator (fun y => g₁ (f.symm y))) y ∂(Measure.map f volume) =
      ∫⁻ x, (s.indicator (fun y => g₁ (f.symm y))) (f x) ∂volume at hlm
    dsimp only [Function.comp_def]
    rw [← hlm, hc, lintegral_indicator hs]
  rw [h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop : Measurable fun y => g₁ (f.symm y))]
  refine setLIntegral_congr_fun hs fun y _ => h_eq y

lemma rot2_map (v : ℝ≥0) (hv : v ≠ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 = 1) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
      (fun z : ℝ × ℝ => (u₁ * z.1 + u₂ * z.2, -u₂ * z.1 + u₁ * z.2)) =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
  let Rlin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u₁, u₂; -u₂, u₁]
  have hR_apply : ∀ z : ℝ × ℝ, Rlin z = (u₁ * z.1 + u₂ * z.2, -u₂ * z.1 + u₁ * z.2) := by
    intro z
    ext <;> simp [Rlin, Matrix.toLin_finTwoProd_apply]
  have hdet : LinearMap.det Rlin = 1 := by
    rw [LinearMap.det_toLin]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_neg, sub_neg_eq_add]
    linarith [show u₁ * u₁ + u₂ * u₂ = u₁ ^ 2 + u₂ ^ 2 by ring]
  have hR_vol : (volume : Measure (ℝ × ℝ)).map Rlin = (1 : ℝ≥0∞) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (by rw [hdet]; exact one_ne_zero)
    rw [hdet] at h
    simpa using h
  let R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { Rlin with
        invFun := fun z => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)
        left_inv := fun z => by
          change (fun z : ℝ × ℝ => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)) (Rlin z) = z
          rw [hR_apply]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu
        right_inv := fun z => by
          change Rlin (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2) = z
          rw [hR_apply]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu }
  have hR_map : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map R =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [prod_gaussianReal_withDensity v hv]
    refine map_linearEquiv_withDensity
      (by change (volume : Measure (ℝ × ℝ)).map Rlin = _; exact hR_vol)
      ((measurable_gaussianPDF 0 v).comp measurable_fst |>.mul
        ((measurable_gaussianPDF 0 v).comp measurable_snd)) fun y => ?_
    simp only [one_mul, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, R]
    have hsq : (u₁ * y.1 - u₂ * y.2 - 0) ^ 2 + (u₂ * y.1 + u₁ * y.2 - 0) ^ 2 =
        (y.1 - 0) ^ 2 + (y.2 - 0) ^ 2 := by
      linear_combination (y.1 ^ 2 + y.2 ^ 2) * hu
    have h1 : rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
        rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination -hsq / (2 * v)
    have h2 : rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (√(2 * π * v))⁻¹ * rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
          ((√(2 * π * v))⁻¹ * rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)))
          = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
              rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v))) := by ring
      _ = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by
          rw [h1, ← h2]
      _ = (√(2 * π * v))⁻¹ * rexp (-(y.1 - 0) ^ 2 / (2 * v)) *
            ((√(2 * π * v))⁻¹ * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by ring
  have hfun : (fun z : ℝ × ℝ => (u₁ * z.1 + u₂ * z.2, -u₂ * z.1 + u₁ * z.2)) = R := by
    funext z; exact (hR_apply z).symm
  rw [hfun]
  exact hR_map

end Rot


section Decouple

lemma rot_mp {ι : Type*} [Fintype ι] :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) =>
        ((fun i => (√2)⁻¹ * p.1 i + (√2)⁻¹ * p.2 i),
          (fun i => -(√2)⁻¹ * p.1 i + (√2)⁻¹ * p.2 i)))
      ((gam ι).prod (gam ι)) ((gam ι).prod (gam ι)) := by
  set c : ℝ := (√2)⁻¹ with hcdef
  have hc : c ^ 2 + c ^ 2 = 1 := by
    rw [hcdef, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  set r : ℝ × ℝ → ℝ × ℝ := fun z => (c * z.1 + c * z.2, -c * z.1 + c * z.2) with hrdef
  have hr : MeasurePreserving r ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by rw [hrdef]; fun_prop, rot2_map 1 one_ne_zero hc⟩
  have hR : MeasurePreserving (fun (a : ι → ℝ × ℝ) i => r (a i))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    measurePreserving_pi _ _ (fun _ => hr)
  have hA := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hcomp := (hA.comp hR).comp hA.symm
  convert hcomp using 1
  funext p
  rfl

variable {m d : ℕ}

/-- `t`-th coordinate of `X u` for a data matrix `X`. -/
def row (u : Fin d → ℝ) (x : Fin m × Fin d → ℝ) (t : Fin m) : ℝ := ∑ j, u j * x (t, j)

/-- `Q_u(x) = Σ_t (⟨u, x_t⟩² - ‖u‖²)`. -/
noncomputable def Qf (u : Fin d → ℝ) (x : Fin m × Fin d → ℝ) : ℝ :=
  ∑ t, (row u x t ^ 2 - nrm u ^ 2)

lemma row_eq_lf (u : Fin d → ℝ) (t : Fin m) (x : Fin m × Fin d → ℝ) :
    row u x t = lf (fun p : Fin m × Fin d => if p.1 = t then u p.2 else 0) x := by
  unfold row lf
  rw [Fintype.sum_prod_type]
  simp [ite_mul]

lemma continuous_row (u : Fin d → ℝ) (t : Fin m) :
    Continuous (fun x : Fin m × Fin d → ℝ => row u x t) := by
  unfold row; fun_prop

lemma integrable_row_sq (u : Fin d → ℝ) (t : Fin m) :
    Integrable (fun x : Fin m × Fin d → ℝ => row u x t ^ 2) (gam (Fin m × Fin d)) := by
  simp_rw [row_eq_lf]; exact integrable_lf_sq _

lemma integral_row_sq (u : Fin d → ℝ) (t : Fin m) :
    ∫ x, row u x t ^ 2 ∂gam (Fin m × Fin d) = nrm u ^ 2 := by
  simp_rw [row_eq_lf]
  rw [integral_lf_sq, nrm_sq, Fintype.sum_prod_type]
  simp [ite_pow]

lemma integrable_row (u : Fin d → ℝ) (t : Fin m) :
    Integrable (fun x : Fin m × Fin d → ℝ => row u x t) (gam (Fin m × Fin d)) := by
  simp_rw [row_eq_lf]; exact integrable_lf _

lemma continuous_Qf (u : Fin d → ℝ) : Continuous (fun x : Fin m × Fin d → ℝ => Qf u x) := by
  unfold Qf; exact continuous_finsetSum _ fun t _ => ((continuous_row u t).pow 2).sub continuous_const

lemma integrable_Qf (u : Fin d → ℝ) :
    Integrable (fun x : Fin m × Fin d → ℝ => Qf u x) (gam (Fin m × Fin d)) := by
  unfold Qf
  exact integrable_finsetSum Finset.univ fun t _ => (integrable_row_sq u t).sub (integrable_const _)

lemma integral_Qf (u : Fin d → ℝ) : ∫ x, Qf u x ∂gam (Fin m × Fin d) = 0 := by
  unfold Qf
  rw [integral_finsetSum Finset.univ (f := fun t x => row u x t ^ 2 - nrm u ^ 2)
    (fun t _ => (integrable_row_sq u t).sub (integrable_const _))]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_sub (integrable_row_sq u t) (integrable_const _), integral_row_sq, integral_const]
  simp

lemma row_add (u : Fin d → ℝ) (a b : ℝ) (x x' : Fin m × Fin d → ℝ) (t : Fin m) :
    row u (fun p => a * x p + b * x' p) t = a * row u x t + b * row u x' t := by
  unfold row
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Qf_rot (u : Fin d → ℝ) (x x' : Fin m × Fin d → ℝ) :
    Qf u (fun p => (√2)⁻¹ * x p + (√2)⁻¹ * x' p) - Qf u (fun p => -(√2)⁻¹ * x p + (√2)⁻¹ * x' p) =
      2 * ∑ t, row u x t * row u x' t := by
  have hc : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  unfold Qf
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [row_add, row_add]
  have e : ((√2)⁻¹ * row u x t + (√2)⁻¹ * row u x' t) ^ 2 - nrm u ^ 2 -
      ((-(√2)⁻¹ * row u x t + (√2)⁻¹ * row u x' t) ^ 2 - nrm u ^ 2) =
      4 * ((√2)⁻¹ : ℝ) ^ 2 * (row u x t * row u x' t) := by ring
  rw [e, hc]; ring

variable {K : Type*} [Fintype K] [Nonempty K]

lemma sup'_abs_le_sum (f : K → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k => |f k|) ≤ ∑ k, |f k| :=
  Finset.sup'_le _ _ fun k _ =>
    Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)

lemma sup'_abs_nonneg (f : K → ℝ) : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k => |f k|) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact (abs_nonneg (f k)).trans (Finset.le_sup' (fun k => |f k|) (Finset.mem_univ k))

lemma continuous_sup'_abs {X : Type*} [TopologicalSpace X] (f : K → X → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x => Finset.univ.sup' Finset.univ_nonempty (fun k => |f k x|)) :=
  continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun k _ => ((hf k).abs).continuousAt

/-- integrability of a finite max of absolute values of integrable continuous functions. -/
lemma integrable_sup'_abs {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (f : K → X → ℝ) (hf : ∀ k, Continuous (f k))
    (hfi : ∀ k, Integrable (f k) μ) :
    Integrable (fun x => Finset.univ.sup' Finset.univ_nonempty (fun k => |f k x|)) μ := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun k _ => (hfi k).abs)
    (continuous_sup'_abs f hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sup'_abs_nonneg _)]
  exact sup'_abs_le_sum _

/-- **Decoupling** of the quadratic forms `Q_u` by the Gaussian rotation. -/
theorem decouple (u : K → Fin d → ℝ) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|) ∂gam (Fin m × Fin d) ≤
      2 * ∫ q, Finset.univ.sup' Finset.univ_nonempty
        (fun k => |∑ t, row (u k) q.1 t * row (u k) q.2 t|)
        ∂((gam (Fin m × Fin d)).prod (gam (Fin m × Fin d))) := by
  set P := gam (Fin m × Fin d)
  set F : (Fin m × Fin d → ℝ) × (Fin m × Fin d → ℝ) → ℝ := fun q =>
    Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) q.1 - Qf (u k) q.2|) with hFdef
  have hFc : Continuous F := continuous_sup'_abs _ fun k =>
    ((continuous_Qf (u k)).comp continuous_fst).sub ((continuous_Qf (u k)).comp continuous_snd)
  have hFi : Integrable F (P.prod P) :=
    integrable_sup'_abs _ _ (fun k => ((continuous_Qf (u k)).comp continuous_fst).sub
      ((continuous_Qf (u k)).comp continuous_snd))
      (fun k => ((integrable_Qf (u k)).comp_fst P).sub ((integrable_Qf (u k)).comp_snd P))
  have hFx : ∀ x, Integrable (fun x' => F (x, x')) P := fun x =>
    integrable_sup'_abs P (fun k x' => Qf (u k) x - Qf (u k) x')
      (fun k => continuous_const.sub (continuous_Qf _))
      (fun k => (integrable_const _).sub (integrable_Qf _))
  -- step 1: Jensen in the second copy
  have h1 : ∀ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|) ≤
      ∫ x', F (x, x') ∂P := by
    intro x
    refine Finset.sup'_le _ _ fun k _ => ?_
    have hQ : Qf (u k) x = ∫ x', (Qf (u k) x - Qf (u k) x') ∂P := by
      rw [integral_sub (integrable_const _) (integrable_Qf (u k)), integral_const, integral_Qf]
      simp
    rw [hQ]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono ((integrable_const _).sub (integrable_Qf (u k))).abs (hFx x)
      (fun x' => Finset.le_sup' (fun k => |Qf (u k) x - Qf (u k) x'|) (Finset.mem_univ k))
  -- step 2: Fubini
  have h2 : ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|) ∂P ≤
      ∫ q, F q ∂(P.prod P) := by
    rw [integral_prod F hFi]
    exact integral_mono (integrable_sup'_abs P (fun k => Qf (u k)) (fun k => continuous_Qf _)
      (fun k => integrable_Qf _)) hFi.integral_prod_left h1
  -- step 3: rotation invariance
  have hrot := rot_mp (ι := Fin m × Fin d)
  have h3 : ∫ q, F q ∂(P.prod P) = ∫ q, F
      ((fun i => (√2)⁻¹ * q.1 i + (√2)⁻¹ * q.2 i), (fun i => -(√2)⁻¹ * q.1 i + (√2)⁻¹ * q.2 i))
      ∂(P.prod P) := by
    conv_lhs => rw [← hrot.map_eq]
    rw [integral_map hrot.measurable.aemeasurable hFc.aestronglyMeasurable]
  -- step 4: the rotated difference is bilinear
  set G : (Fin m × Fin d → ℝ) × (Fin m × Fin d → ℝ) → ℝ := fun q =>
    Finset.univ.sup' Finset.univ_nonempty (fun k => |∑ t, row (u k) q.1 t * row (u k) q.2 t|)
  have hGi : Integrable G (P.prod P) :=
    integrable_sup'_abs _ _ (fun k => continuous_finsetSum _ fun t _ =>
      ((continuous_row (u k) t).comp continuous_fst).mul ((continuous_row (u k) t).comp continuous_snd))
      (fun k => integrable_finsetSum Finset.univ fun t _ =>
        (integrable_row (u k) t).mul_prod (integrable_row (u k) t))
  have h4 : ∀ q, F ((fun i => (√2)⁻¹ * q.1 i + (√2)⁻¹ * q.2 i),
      (fun i => -(√2)⁻¹ * q.1 i + (√2)⁻¹ * q.2 i)) ≤ 2 * G q := by
    intro q
    refine Finset.sup'_le _ _ fun k _ => ?_
    simp only []
    rw [Qf_rot, abs_mul, abs_two]
    gcongr
    exact Finset.le_sup' (fun k => |∑ t, row (u k) q.1 t * row (u k) q.2 t|) (Finset.mem_univ k)
  calc ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|) ∂P
      ≤ ∫ q, F q ∂(P.prod P) := h2
    _ = _ := h3
    _ ≤ ∫ q, 2 * G q ∂(P.prod P) :=
        integral_mono ((hrot.integrable_comp hFi.aestronglyMeasurable).mpr hFi)
          (hGi.const_mul 2) h4
    _ = 2 * ∫ q, G q ∂(P.prod P) := integral_const_mul _ _

end Decouple


section Main1
open OMA.S_mo_395098

variable {m d : ℕ}

/-- quadratic form `vᵀ A v`. -/
def quadf (A : Mat d) (v : Fin d → ℝ) : ℝ := ∑ i, ∑ j, v i * A i j * v j

lemma abs_le_one_of_ball (v : Fin d → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) (i : Fin d) : |v i| ≤ 1 := by
  have h : v i ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i)) hv
  exact (sq_le_one_iff_abs_le_one (v i)).mp h

lemma opNorm_set_bdd (A : Mat d) :
    BddAbove {r : ℝ | ∃ v : Fin d → ℝ, (∑ i, (v i) ^ 2) ≤ 1 ∧
      r = |∑ i, ∑ j, v i * A i j * v j|} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have hi := abs_le_one_of_ball v hv i
  have hj := abs_le_one_of_ball v hv j
  calc |v i| * |A i j| * |v j| ≤ 1 * |A i j| * 1 := by gcongr
    _ = |A i j| := by ring

lemma le_opNorm (A : Mat d) (v : Fin d → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) :
    |quadf A v| ≤ opNorm d A :=
  le_csSup (opNorm_set_bdd A) ⟨v, hv, rfl⟩

lemma opNorm_nonneg (A : Mat d) : 0 ≤ opNorm d A :=
  (abs_nonneg _).trans (le_opNorm A 0 (by simp))

/-- `Bᵀ v`. -/
def bt (B : Mat d) (v : Fin d → ℝ) : Fin d → ℝ := fun j => ∑ i, v i * B i j

lemma quad_cov (B : Mat d) (v : Fin d → ℝ) : quadf (cov d B) v = nrm (bt B v) ^ 2 := by
  rw [nrm_sq]
  unfold quadf cov bt
  have h : ∀ k, (∑ i, v i * B i k) ^ 2 = ∑ i, ∑ j, v i * (B i k * B j k) * v j := by
    intro k; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i, ∑ j, ∑ k, v i * (B i k * B j k) * v j
      = ∑ i, ∑ k, ∑ j, v i * (B i k * B j k) * v j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, v i * (B i k * B j k) * v j := Finset.sum_comm

lemma nrm_bt_sq_le (B : Mat d) (v : Fin d → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) :
    nrm (bt B v) ^ 2 ≤ opNorm d (cov d B) := by
  rw [← quad_cov]; exact (le_abs_self _).trans (le_opNorm _ v hv)

lemma nrm_le_one (v : Fin d → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) : nrm v ≤ 1 := by
  unfold nrm
  calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv
    _ = 1 := Real.sqrt_one

lemma lf_bt (B : Mat d) (v h : Fin d → ℝ) :
    lf (bt B v) h = lf v (fun i => lf (B i) h) := by
  unfold lf bt
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma abs_lf_bt_le (B : Mat d) (v h : Fin d → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) :
    |lf (bt B v) h| ≤ nrm (fun i => lf (B i) h) := by
  rw [lf_bt]
  exact (lf_le_nrm _ _).trans (mul_le_of_le_one_left (nrm_nonneg _) (nrm_le_one v hv))

lemma quad_sub (A C : Mat d) (v : Fin d → ℝ) :
    quadf (fun i j => A i j - C i j) v = quadf A v - quadf C v := by
  unfold quadf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma obs_row (B : Mat d) (v : Fin d → ℝ) (x : Fin m × Fin d → ℝ) (t : Fin m) :
    ∑ i, v i * obs m d B x t i = row (bt B v) x t := by
  unfold obs row bt
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma quad_emp (B : Mat d) (v : Fin d → ℝ) (x : Fin m × Fin d → ℝ) :
    quadf (empirical m d B x) v = (∑ t, row (bt B v) x t ^ 2) / m := by
  have h : ∀ t : Fin m, row (bt B v) x t ^ 2 =
      ∑ i, ∑ j, v i * (obs m d B x t i * obs m d B x t j) * v j := by
    intro t; rw [← obs_row B v x t, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold quadf empirical
  calc ∑ i, ∑ j, v i * ((∑ t, obs m d B x t i * obs m d B x t j) / m) * v j
      = ∑ i, ∑ j, ∑ t, v i * (obs m d B x t i * obs m d B x t j) * v j / m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ i, ∑ t, ∑ j, v i * (obs m d B x t i * obs m d B x t j) * v j / m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, v i * (obs m d B x t i * obs m d B x t j) * v j / m := Finset.sum_comm
    _ = (∑ t, row (bt B v) x t ^ 2) / m := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [h t, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]

lemma quad_err (hm : 0 < m) (B : Mat d) (v : Fin d → ℝ) (x : Fin m × Fin d → ℝ) :
    quadf (fun i j => empirical m d B x i j - cov d B i j) v = Qf (bt B v) x / m := by
  rw [quad_sub, quad_emp, quad_cov]
  unfold Qf
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma trace_cov (B : Mat d) : ∑ i, cov d B i i = ∑ i, ∑ j, B i j ^ 2 := by
  unfold cov; simp [sq]

end Main1


section Main2
open OMA.S_mo_395098

variable {m d : ℕ} {K : Type*} [Fintype K] [Nonempty K]

lemma row_sq_sum (u : Fin d → ℝ) (x : Fin m × Fin d → ℝ) :
    nrm (fun t => row u x t) ^ 2 = Qf u x + m * nrm u ^ 2 := by
  rw [nrm_sq]; unfold Qf
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- one conditional Chevet step: for fixed `x'`, the decoupled maximum is bounded. -/
lemma chevet_step (B : Mat d) (V : K → Fin d → ℝ) (hV : ∀ k, ∑ i, V k i ^ 2 ≤ 1)
    (x' : Fin m × Fin d → ℝ) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun k => |∑ t, row (bt B (V k)) x t * row (bt B (V k)) x' t|) ∂gam (Fin m × Fin d) ≤
      Real.sqrt (opNorm d (cov d B)) *
          Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) +
        Finset.univ.sup' Finset.univ_nonempty (fun k => nrm (fun t => row (bt B (V k)) x' t)) *
          Real.sqrt (∑ i, cov d B i i) := by
  classical
  set u : K → Fin d → ℝ := fun k => bt B (V k)
  set u' : K × Bool → Fin d → ℝ := fun kb => if kb.2 then u kb.1 else -u kb.1
  set y' : K × Bool → Fin m → ℝ := fun kb t => row (u kb.1) x' t
  set Aw : Fin d → Fin m → ℝ := fun i t => ∑ j, B i j * x' (t, j)
  set Φ : (Fin m → ℝ) → ℝ := fun g => nrm (fun i => lf (Aw i) g)
  set Ψ : (Fin d → ℝ) → ℝ := fun h => nrm (fun i => lf (B i) h)
  set Ry := Finset.univ.sup' Finset.univ_nonempty (fun k => nrm (fun t => row (u k) x' t))
  have hΦi : Integrable Φ (gam (Fin m)) := by
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ => (integrable_lf (Aw i)).abs))
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        ((continuous_lf (Aw i)).pow 2))).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nrm_nonneg _)]
    exact nrm_le_sum_abs _
  have hΨi : Integrable Ψ (gam (Fin d)) := by
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ => (integrable_lf (B i)).abs))
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        ((continuous_lf (B i)).pow 2))).aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nrm_nonneg _)]
    exact nrm_le_sum_abs _
  have hch := chevet u' y' Φ Ψ (Real.sqrt (opNorm d (cov d B))) Ry hΦi hΨi
    (fun kb => by
      have h1 : nrm (u' kb) = nrm (u kb.1) := by
        simp only [u']; split_ifs
        · rfl
        · unfold nrm; simp
      rw [h1]
      exact Real.le_sqrt_of_sq_le (nrm_bt_sq_le B (V kb.1) (hV kb.1)))
    (fun kb => Finset.le_sup' (fun k => nrm (fun t => row (u k) x' t)) (Finset.mem_univ kb.1))
    (fun kb g => by
      have hrw : lf (y' kb) g = lf (u kb.1) (fun j => ∑ t, x' (t, j) * g t) := by
        simp only [y', lf, row, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      have hΦ : nrm (fun i => lf (B i) (fun j => ∑ t, x' (t, j) * g t)) = Φ g := by
        simp only [Φ, Aw]
        congr 1; funext i
        simp only [lf, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrw, ← hΦ]
      exact abs_lf_bt_le B (V kb.1) _ (hV kb.1))
    (fun kb h => by
      have h1 : |lf (u' kb) h| = |lf (u kb.1) h| := by
        simp only [u']; split_ifs
        · rfl
        · simp [lf, Finset.sum_neg_distrib, abs_neg]
      rw [h1]
      exact abs_lf_bt_le B (V kb.1) h (hV kb.1))
  -- compare the decoupled maximum with the Chevet process
  have hlf : ∀ kb x, lf (fun p : Fin m × Fin d => y' kb p.1 * u' kb p.2) x =
      ∑ t, row (u' kb) x t * row (u kb.1) x' t := by
    intro kb x
    simp only [lf, y', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show row (u' kb) x t = ∑ j, u' kb j * x (t, j) from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrt : ∀ (k : K) (x : Fin m × Fin d → ℝ) (t : Fin m),
      row (u' (k, true)) x t = row (u k) x t := by
    intro k x t; simp [u']
  have hrf : ∀ (k : K) (x : Fin m × Fin d → ℝ) (t : Fin m),
      row (u' (k, false)) x t = -row (u k) x t := by
    intro k x t; simp [u', row, Finset.sum_neg_distrib]
  have hpt : ∀ x, Finset.univ.sup' Finset.univ_nonempty
      (fun k => |∑ t, row (u k) x t * row (u k) x' t|) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun kb => lf (fun p : Fin m × Fin d => y' kb p.1 * u' kb p.2) x) := by
    intro x
    refine Finset.sup'_le _ _ fun k _ => ?_
    rcases le_total 0 (∑ t, row (u k) x t * row (u k) x' t) with h | h
    · rw [abs_of_nonneg h]
      have := Finset.le_sup' (fun kb => lf (fun p : Fin m × Fin d => y' kb p.1 * u' kb p.2) x)
        (Finset.mem_univ (k, true))
      rw [hlf] at this
      simp only [hrt] at this
      exact this
    · rw [abs_of_nonpos h]
      have := Finset.le_sup' (fun kb => lf (fun p : Fin m × Fin d => y' kb p.1 * u' kb p.2) x)
        (Finset.mem_univ (k, false))
      rw [hlf] at this
      simp only [hrf, neg_mul, Finset.sum_neg_distrib] at this
      exact this
  have hGi : Integrable (fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun k => |∑ t, row (u k) x t * row (u k) x' t|)) (gam (Fin m × Fin d)) :=
    integrable_sup'_abs _ _ (fun k => continuous_finsetSum _ fun t _ =>
      (continuous_row (u k) t).mul continuous_const)
      (fun k => integrable_finsetSum Finset.univ fun t _ => (integrable_row (u k) t).mul_const _)
  refine (integral_mono hGi (integrable_sup_lf _) hpt).trans (hch.trans ?_)
  have hRy0 : 0 ≤ Ry := (nrm_nonneg _).trans (Finset.le_sup' (fun k => nrm (fun t => row (u k) x' t))
      (Finset.mem_univ (Classical.arbitrary K)))
  have hΦb : ∫ g, Φ g ∂gam (Fin m) ≤ Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) :=
    integral_nrm_lin_le Aw
  have hΨb : ∫ h, Ψ h ∂gam (Fin d) ≤ Real.sqrt (∑ i, cov d B i i) := by
    rw [trace_cov]; exact integral_nrm_lin_le B
  exact add_le_add (mul_le_mul_of_nonneg_left hΦb (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hΨb hRy0)

end Main2


section Main3
open OMA.S_mo_395098

variable {m d : ℕ} {K : Type*} [Fintype K] [Nonempty K]

lemma integral_sqrt_S (B : Mat d) :
    ∫ x', Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) ∂gam (Fin m × Fin d) ≤
      Real.sqrt (m * ∑ i, cov d B i i) := by
  have hS : ∀ x' : Fin m × Fin d → ℝ, ∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2 =
      ∑ i, ∑ t, row (B i) x' t ^ 2 := fun x' => rfl
  have hSi : Integrable (fun x' : Fin m × Fin d → ℝ => ∑ i, ∑ t, row (B i) x' t ^ 2)
      (gam (Fin m × Fin d)) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun t _ => integrable_row_sq _ _
  have hS0 : ∀ x' : Fin m × Fin d → ℝ, 0 ≤ ∑ i, ∑ t, row (B i) x' t ^ 2 := fun x' =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => sq_nonneg _
  simp_rw [hS]
  have hsqrt_i : Integrable (fun x' : Fin m × Fin d → ℝ => Real.sqrt (∑ i, ∑ t, row (B i) x' t ^ 2))
      (gam (Fin m × Fin d)) := by
    refine Integrable.mono' (hSi.add (integrable_const 1))
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
        fun t _ => (continuous_row (B i) t).pow 2)).aestronglyMeasurable (ae_of_all _ fun x' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    refine (Real.sqrt_le_left (by linarith [hS0 x'])).mpr ?_
    nlinarith [hS0 x']
  refine (integral_le_sqrt _ _ hsqrt_i ?_).trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  · simp_rw [Real.sq_sqrt (hS0 _)]; exact hSi
  · simp_rw [Real.sq_sqrt (hS0 _)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum Finset.univ fun t _ => integrable_row_sq _ _,
      trace_cov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun t _ => integrable_row_sq _ _]
    simp_rw [integral_row_sq, nrm_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- the finite-family bound `E max_k |Q_k| ≤ 8 √(λ m tr) + 4 tr`. -/
theorem finite_bound (B : Mat d) (V : K → Fin d → ℝ) (hV : ∀ k, ∑ i, V k i ^ 2 ≤ 1) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (bt B (V k)) x|)
        ∂gam (Fin m × Fin d) ≤
      8 * Real.sqrt (opNorm d (cov d B) * m * ∑ i, cov d B i i) + 4 * ∑ i, cov d B i i := by
  set lam := opNorm d (cov d B) with hlam
  set tr := ∑ i, cov d B i i with htr
  set P := gam (Fin m × Fin d)
  set u : K → Fin d → ℝ := fun k => bt B (V k)
  set E := ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|) ∂P with hE
  have hlam0 : 0 ≤ lam := opNorm_nonneg _
  have htr0 : 0 ≤ tr := by rw [htr, trace_cov]; positivity
  have hQi : Integrable (fun x => Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x|)) P :=
    integrable_sup'_abs P (fun k => Qf (u k)) (fun k => continuous_Qf _) (fun k => integrable_Qf _)
  have hE0 : 0 ≤ E := integral_nonneg fun x => sup'_abs_nonneg _
  -- decoupling
  have hdec := decouple (m := m) u
  -- Ry and its bound
  set Ry : (Fin m × Fin d → ℝ) → ℝ := fun x' =>
    Finset.univ.sup' Finset.univ_nonempty (fun k => nrm (fun t => row (u k) x' t))
  have hRy_le : ∀ x', Ry x' ≤ Real.sqrt (m * lam +
      Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x'|)) := by
    intro x'
    refine Finset.sup'_le _ _ fun k _ => ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [row_sq_sum]
    have h1 := le_abs_self (Qf (u k) x')
    have h2 := Finset.le_sup' (fun k => |Qf (u k) x'|) (Finset.mem_univ k)
    have h3 := nrm_bt_sq_le B (V k) (hV k)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hRy0 : ∀ x', 0 ≤ Ry x' := fun x' => (nrm_nonneg _).trans
    (Finset.le_sup' (fun k => nrm (fun t => row (u k) x' t)) (Finset.mem_univ (Classical.arbitrary K)))
  have hRyc : Continuous Ry := continuous_iff_continuousAt.mpr fun x' =>
    ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun k _ =>
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun t _ =>
        ((continuous_row (u k) t).pow 2))).continuousAt
  have hsq_i : Integrable (fun x' => Real.sqrt (m * lam +
      Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x'|))) P := by
    refine Integrable.mono' ((hQi.add (integrable_const (m * lam + 1))))
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_sup'_abs _
        fun k => continuous_Qf _))).aestronglyMeasurable (ae_of_all _ fun x' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h0 := sup'_abs_nonneg (fun k => Qf (u k) x')
    have hm0 : (0 : ℝ) ≤ m * lam := mul_nonneg (Nat.cast_nonneg m) hlam0
    simp only [Pi.add_apply]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    nlinarith
  have hRyi : Integrable Ry P :=
    Integrable.mono' hsq_i hRyc.aestronglyMeasurable (ae_of_all _ fun x' => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRy0 x')]; exact hRy_le x')
  have hERy : ∫ x', Ry x' ∂P ≤ Real.sqrt (m * lam + E) := by
    have h0 : ∀ x' : Fin m × Fin d → ℝ,
        0 ≤ m * lam + Finset.univ.sup' Finset.univ_nonempty (fun k => |Qf (u k) x'|) :=
      fun x' => add_nonneg (mul_nonneg (Nat.cast_nonneg m) hlam0) (sup'_abs_nonneg _)
    refine (integral_mono hRyi hsq_i hRy_le).trans ?_
    refine (integral_le_sqrt _ _ hsq_i ?_).trans (le_of_eq ?_)
    · simp_rw [Real.sq_sqrt (h0 _)]; exact (integrable_const _).add hQi
    · simp_rw [Real.sq_sqrt (h0 _)]
      rw [integral_add (integrable_const _) hQi, integral_const]
      simp [E]
  -- the decoupled term via Chevet, conditionally on the second copy
  set G : (Fin m × Fin d → ℝ) × (Fin m × Fin d → ℝ) → ℝ := fun q =>
    Finset.univ.sup' Finset.univ_nonempty (fun k => |∑ t, row (u k) q.1 t * row (u k) q.2 t|)
  have hGi : Integrable G (P.prod P) :=
    integrable_sup'_abs _ _ (fun k => continuous_finsetSum _ fun t _ =>
      ((continuous_row (u k) t).comp continuous_fst).mul ((continuous_row (u k) t).comp continuous_snd))
      (fun k => integrable_finsetSum Finset.univ fun t _ =>
        (integrable_row (u k) t).mul_prod (integrable_row (u k) t))
  have hD : ∫ q, G q ∂(P.prod P) ≤
      Real.sqrt lam * Real.sqrt (m * tr) + Real.sqrt tr * Real.sqrt (m * lam + E) := by
    rw [integral_prod_symm G hGi]
    have hstep : ∀ x', ∫ x, G (x, x') ∂P ≤ Real.sqrt lam *
        Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) + Ry x' * Real.sqrt tr :=
      fun x' => chevet_step B V hV x'
    have hS_i : Integrable (fun x' => Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2)) P := by
      have hS0 : ∀ x' : Fin m × Fin d → ℝ, 0 ≤ ∑ i, ∑ t, row (B i) x' t ^ 2 := fun x' =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => sq_nonneg _
      refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun t _ =>
        integrable_row_sq (B i) t).add (integrable_const 1))
        (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
          fun t _ => (continuous_row (B i) t).pow 2)).aestronglyMeasurable
        (ae_of_all _ fun x' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [Pi.add_apply]
      refine (Real.sqrt_le_left (by linarith [hS0 x'])).mpr ?_
      have := hS0 x'
      change ∑ i, ∑ t, row (B i) x' t ^ 2 ≤ (∑ i, ∑ t, row (B i) x' t ^ 2 + 1) ^ 2
      nlinarith
    calc ∫ x', ∫ x, G (x, x') ∂P ∂P
        ≤ ∫ x', (Real.sqrt lam * Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) +
            Ry x' * Real.sqrt tr) ∂P :=
          integral_mono hGi.integral_prod_right ((hS_i.const_mul _).add (hRyi.mul_const _)) hstep
      _ = Real.sqrt lam * ∫ x', Real.sqrt (∑ i, ∑ t, (∑ j, B i j * x' (t, j)) ^ 2) ∂P +
            (∫ x', Ry x' ∂P) * Real.sqrt tr := by
          rw [integral_add (hS_i.const_mul _) (hRyi.mul_const _), integral_const_mul,
            integral_mul_const]
      _ ≤ Real.sqrt lam * Real.sqrt (m * tr) + Real.sqrt (m * lam + E) * Real.sqrt tr := by
          gcongr
          · exact integral_sqrt_S B
      _ = _ := by ring
  -- self-bounding inequality
  have hmain : E ≤ 2 * (Real.sqrt lam * Real.sqrt (m * tr) + Real.sqrt tr * Real.sqrt (m * lam + E)) :=
    hdec.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hs1 : Real.sqrt (m * lam + E) ≤ Real.sqrt (m * lam) + Real.sqrt E := by
    rw [Real.sqrt_le_left (by positivity)]
    have hA := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) hlam0)
    have hB := Real.sq_sqrt hE0
    nlinarith [Real.sqrt_nonneg (m * lam), Real.sqrt_nonneg E,
      mul_nonneg (Real.sqrt_nonneg (m * lam)) (Real.sqrt_nonneg E)]
  have hkey : Real.sqrt lam * Real.sqrt (m * tr) = Real.sqrt (lam * m * tr) := by
    rw [← Real.sqrt_mul hlam0, mul_assoc]
  have hkey2 : Real.sqrt tr * Real.sqrt (m * lam) = Real.sqrt (lam * m * tr) := by
    rw [← Real.sqrt_mul htr0]; congr 1; ring
  set s := Real.sqrt E
  set r := Real.sqrt tr
  have hsE : s ^ 2 = E := Real.sq_sqrt hE0
  have hrt : r ^ 2 = tr := Real.sq_sqrt htr0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hW : E ≤ 4 * Real.sqrt (lam * m * tr) + 2 * r * s := by
    have := mul_le_mul_of_nonneg_left hs1 hr0
    nlinarith [hmain, this, hkey, hkey2]
  nlinarith [sq_nonneg (s - 2 * r), hW, hsE, hrt]

end Main3


section Main4
open OMA.S_mo_395098

/-- monotone convergence in the form we need. -/
lemma integral_le_of_monotone_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (F : Ω → ℝ) (hfi : ∀ n, Integrable (f n) μ) (hf0 : ∀ n ω, 0 ≤ f n ω)
    (hmono : ∀ ω, Monotone (fun n => f n ω))
    (hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)))
    (C : ℝ) (hC : ∀ n, ∫ ω, f n ω ∂μ ≤ C) :
    Integrable F μ ∧ ∫ ω, F ω ∂μ ≤ C := by
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω =>
    ge_of_tendsto (hlim ω) (Eventually.of_forall fun n => hf0 n ω)
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hfi n).aestronglyMeasurable)
      (ae_of_all _ hlim)
  have hlin : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hfi n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω => fun a b hab => ENNReal.ofReal_le_ofReal (hmono ω hab))
      (ae_of_all _ fun ω => (ENNReal.continuous_ofReal.tendsto _).comp (hlim ω))
  have hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ ≤ ENNReal.ofReal C := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (ae_of_all _ (hf0 n))]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hFlin : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal C := le_of_tendsto' hlin hbound
  have hFi : Integrable F μ := by
    refine ⟨hFm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]
    exact hFlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hFi, ?_⟩
  have hC0 : 0 ≤ C := (integral_nonneg (hf0 0)).trans (hC 0)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hFlin

lemma exists_dense_seq_ball (d : ℕ) : ∃ q : ℕ → (Fin d → ℝ), (∀ n, ∑ i, q n i ^ 2 ≤ 1) ∧
    ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 ≤ 1 → v ∈ closure (Set.range q) := by
  set S : Set (Fin d → ℝ) := {v | ∑ i, v i ^ 2 ≤ 1}
  obtain ⟨t, htS, htc, hSt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have h0 : (0 : Fin d → ℝ) ∈ S := by simp [S]
  have hne : t.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hSt h0
    rw [h, closure_empty] at this
    exact this
  obtain ⟨q, hq⟩ := htc.exists_eq_range hne
  refine ⟨q, fun n => htS (hq ▸ Set.mem_range_self n), fun v hv => ?_⟩
  rw [← hq]; exact hSt hv

lemma continuous_quadf {d : ℕ} (A : Mat d) : Continuous (fun v : Fin d → ℝ => quadf A v) := by
  unfold quadf; fun_prop

/-- the statement's operator norm is the monotone limit of finite maxima over a dense sequence. -/
lemma tendsto_opNorm {d : ℕ} (A : Mat d) (q : ℕ → (Fin d → ℝ)) (hq : ∀ n, ∑ i, q n i ^ 2 ≤ 1)
    (hd : ∀ v : Fin d → ℝ, ∑ i, v i ^ 2 ≤ 1 → v ∈ closure (Set.range q)) :
    Tendsto (fun N => Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) => |quadf A (q k)|)) atTop (𝓝 (opNorm d A)) := by
  set f : ℕ → ℝ := fun N => Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (N + 1) => |quadf A (q k)|)
  have hle : ∀ n N, n ≤ N → |quadf A (q n)| ≤ f N := by
    intro n N h
    have := Finset.le_sup' (fun k : Fin (N + 1) => |quadf A (q k)|)
      (Finset.mem_univ (⟨n, Nat.lt_succ_of_le h⟩ : Fin (N + 1)))
    simpa using this
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun N => ?_
    refine Finset.sup'_le _ _ fun k _ => ?_
    exact hle k (N + 1) (by omega)
  refine tendsto_atTop_isLUB hmono ⟨?_, ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact Finset.sup'_le _ _ fun k _ => le_opNorm A (q k) (hq k)
  · intro b hb
    have hqb : ∀ n, |quadf A (q n)| ≤ b := fun n => (hle n n le_rfl).trans (hb ⟨n, rfl⟩)
    refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    have hcl : IsClosed {w : Fin d → ℝ | |quadf A w| ≤ b} :=
      isClosed_le (continuous_quadf A).abs continuous_const
    have hsub : Set.range q ⊆ {w : Fin d → ℝ | |quadf A w| ≤ b} := by
      rintro _ ⟨n, rfl⟩; exact hqb n
    exact (hcl.closure_subset_iff.mpr hsub) (hd v hv)

/-- **The theorem** (with `C = 12`). -/
theorem main_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (m d : ℕ) (B : Mat d), 0 < m → 0 < d →
      0 < opNorm d (cov d B) →
      Integrable (err m d B) (law m d) ∧
      integral (law m d) (err m d B) ≤ C * opNorm d (cov d B) *
        max (Real.sqrt (effRank d B / (m : ℝ))) (effRank d B / (m : ℝ)) := by
  refine ⟨12, by norm_num, fun m d B hm hd hlam => ?_⟩
  obtain ⟨q, hq, hdense⟩ := exists_dense_seq_ball d
  set lam := opNorm d (cov d B) with hlamdef
  set tr := ∑ i, cov d B i i with htrdef
  have htr0 : 0 ≤ tr := by rw [htrdef, trace_cov]; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set A : (Fin m × Fin d → ℝ) → Mat d := fun x i j => empirical m d B x i j - cov d B i j
  set f : ℕ → (Fin m × Fin d → ℝ) → ℝ := fun N x => Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (N + 1) => |quadf (A x) (q k)|)
  have hfQ : ∀ N x, f N x = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) => |Qf (bt B (q k)) x|) / m := by
    intro N x
    simp only [f, A]
    simp_rw [quad_err hm, abs_div, abs_of_pos hm']
    exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun y : ℝ => y / m)
      (fun a b => (max_div_div_right hm'.le a b).symm)).symm
  have hfi : ∀ N, Integrable (f N) (law m d) := by
    intro N
    rw [show f N = fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) => |Qf (bt B (q k)) x|) / m from funext (hfQ N)]
    exact (integrable_sup'_abs _ (fun k : Fin (N + 1) => Qf (bt B (q k)))
      (fun k => continuous_Qf _) (fun k => integrable_Qf _)).div_const _
  have hf0 : ∀ N x, 0 ≤ f N x := fun N x => sup'_abs_nonneg _
  have hmono : ∀ x, Monotone (fun N => f N x) := by
    intro x
    refine monotone_nat_of_le_succ fun N => ?_
    refine Finset.sup'_le _ _ fun k _ => ?_
    have := Finset.le_sup' (fun k : Fin (N + 1 + 1) => |quadf (A x) (q k)|)
      (Finset.mem_univ (Fin.castSucc k))
    simpa using this
  have hlim : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 (err m d B x)) :=
    fun x => tendsto_opNorm (A x) q hq hdense
  have hC : ∀ N, ∫ x, f N x ∂(law m d) ≤
      (8 * Real.sqrt (lam * m * tr) + 4 * tr) / m := by
    intro N
    simp_rw [hfQ]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (finite_bound B (fun k : Fin (N + 1) => q k) (fun k => hq k))
      hm'.le
  obtain ⟨hint, hbd⟩ := integral_le_of_monotone_limit (law m d) f (err m d B) hfi hf0 hmono hlim _ hC
  refine ⟨hint, hbd.trans ?_⟩
  -- final algebra
  set r := effRank d B with hrdef
  have hr : r = tr / lam := rfl
  have hr0 : 0 ≤ r := div_nonneg htr0 hlam.le
  set a := Real.sqrt (r / m)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : Real.sqrt (lam * m * tr) = m * (lam * a) := by
    have hsa : a ^ 2 = r / m := Real.sq_sqrt (div_nonneg hr0 hm'.le)
    have hsq : (m * (lam * a)) ^ 2 = lam * m * tr := by
      calc (m * (lam * a)) ^ 2 = m * m * lam * lam * a ^ 2 := by ring
        _ = m * m * lam * lam * (tr / lam / m) := by rw [hsa, hr]
        _ = lam * m * tr := by field_simp
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have h2 : tr = m * (lam * (r / m)) := by rw [hr]; field_simp
  rw [h1, h2]
  have hM1 : a ≤ max a (r / m) := le_max_left _ _
  have hM2 : r / m ≤ max a (r / m) := le_max_right _ _
  rw [div_le_iff₀ hm']
  have hlam0 := hlam.le
  nlinarith [mul_le_mul_of_nonneg_left hM1 hlam0, mul_le_mul_of_nonneg_left hM2 hlam0]

end Main4

end WCQ395098

theorem OMA.solution : type_of% @OMA.S_mo_395098.main := by
  exact WCQ395098.main_bound

