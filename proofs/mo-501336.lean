import OMAStatements.S_mo_501336

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases

/-!
# MathOverflow 501336: Holomorphicity of a Left Factor Through a Surjective Holomorphic Map

MathOverflow question 501336 asks: given maps `f, g : ℂⁿ → ℂⁿ` such that `g` is holomorphic and
surjective and `f ∘ g` is holomorphic, is `f` necessarily holomorphic?

We prove that the answer is **yes** in every dimension `n ≥ 0`, with no a priori regularity
assumption on `f` (not even continuity or measurability) and no openness, properness, or
quasi-finiteness assumption on `g`. More generally, we prove the local theorem
`differentiableOn_of_comp_surjective`: if `U, V ⊆ ℂⁿ` are open with `U` connected, `g : ℂⁿ → ℂⁿ`
is holomorphic on `U` and maps `U` surjectively onto `V`, and `f : ℂⁿ → E` (into any complete
complex normed space `E`) satisfies `DifferentiableOn ℂ (f ∘ g) U`, then `DifferentiableOn ℂ f V`.

### Proof outline

1. **Multivariate regularity and local biholomorphisms.** Using parametric differentiation under
   one-variable Cauchy circle integrals (`differentiableOn_circleIntegral_param`), any
   complex-differentiable map on an open subset of `ℂⁿ` is `C^∞` over `ℂ` (`holomorphic_contDiffOn`)
   and obeys the identity principle and holomorphic inverse function theorem.
2. **Countable constant-rank stratification.** By stratifying proper complex-analytic zero loci by
   order of vanishing of iterated partial derivatives and inducting on dimension via the holomorphic
   constant-rank theorem and the Lindelöf property of subspaces of `ℂⁿ`, any `k`-dimensional slice
   (and the critical locus `C = {z ∈ U | det Dg(z) = 0}`) is covered by countably many compact sets
   `K_m` whose images straighten locally to coordinate subspaces `{y | ∀ j ≥ r, y_j = 0}` of
   dimension `r < n`. Applying the same argument to `U` itself and the Baire category theorem on `V`
   shows `C ≠ U`, hence `U \ C` is open and dense in `U`.
3. **Regular locus and consistency.** Outside `C`, local holomorphic right inverses to `g` force `f`
   to be holomorphic; thus the closed singular set `E_bad = V \ Ω` lies in `g(C)`. Moreover, any
   holomorphic function `F` on an open `B ⊆ V` agreeing with `f` on `B ∩ Ω` agrees with `f` on all
   of `B` by approximating preimages from `U \ C` and using continuity of `f ∘ g`.
4. **Baire category and removable singularities.** If `E_bad` were nonempty, the Baire category
   theorem on the locally closed (complete-metrizable) subspace `E_bad` would isolate a nonempty
   open piece `E_bad ∩ B` inside a single constant-rank stratum of dimension `r ≤ n - 1`:
   - For `r ≤ n - 2` (codimension `≥ 2`), a one-variable Cauchy circle integral extends `f`
     holomorphically across the stratum (Hartogs extension across codimension `≥ 2`).
   - For `r = n - 1` (codimension `1`), the straightened map satisfies `gTil(u', 0) = (u', 0)` and
     `gTil_{n-1}(u', z) = z^m q(u', z)` with `m ≥ 1` and `a_m(u') = q(u', 0) ≢ 0`. Where
     `a_m(u') ≠ 0`, the minimum modulus principle implies local surjectivity of `gTil`, making
     `fTil` locally bounded and removable across `{t_{n-1} = 0}` by Riemann's removable singularity
     theorem. Finally, points where `a_m(u') = 0` (when `n ≥ 2`) have codimension `≥ 2` and are
     removed by a second Cauchy circle integral along a line on which `a_m` does not vanish.
-/

section

namespace Mathoverflow501336

open Filter Metric Set Topology Complex
open scoped Interval

/-- Coordinate space `ℂⁿ = Fin n → ℂ` with its `ℓ^∞` product norm (whose balls are polydisks). -/
abbrev CSpace (n : ℕ) : Type := Fin n → ℂ

section ParametricCauchy

/-- Cauchy's derivative estimate for a complex-differentiable map on a ball in `ℂⁿ`. -/
private lemma norm_fderiv_le_of_ball_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {φ : CSpace n → E} {x₀ x : CSpace n} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hx : x ∈ ball x₀ (δ / 2))
    (hdiff : DifferentiableOn ℂ φ (ball x₀ δ))
    (hbnd : ∀ y ∈ ball x₀ δ, ‖φ y‖ ≤ M) :
    ‖fderiv ℂ φ x‖ ≤ 4 * M / δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let u : CSpace n := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hvpos)]
  let γ : ℂ → CSpace n := fun w => x + w • u
  have hγ_maps : MapsTo γ (ball 0 (δ / 2)) (ball x₀ δ) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [mem_ball_zero_iff] at hw
    calc ‖x + w • u - x₀‖ = ‖(x - x₀) + w • u‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖w • u‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖w‖ := by rw [norm_smul, hu, mul_one]
      _ < δ / 2 + δ / 2 := add_lt_add hx hw
      _ = δ := add_halves δ
  have hγ_diff : Differentiable ℂ γ := fun _ =>
    (differentiableAt_id.smul_const u).const_add x
  have hcomp_diff : DifferentiableOn ℂ (φ ∘ γ) (ball 0 (δ / 2)) :=
    hdiff.comp hγ_diff.differentiableOn hγ_maps
  have hsub : closedBall (0 : ℂ) (δ / 4) ⊆ ball 0 (δ / 2) :=
    closedBall_subset_ball (by linarith)
  have hderiv_le : ‖deriv (φ ∘ γ) 0‖ ≤ M / (δ / 4) := by
    have hdcl : DiffContOnCl ℂ (φ ∘ γ) (ball 0 (δ / 4)) :=
      (hcomp_diff.mono (by
        rw [closure_ball 0 (by positivity : δ / 4 ≠ 0)]
        exact hsub)).diffContOnCl
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hdcl ?_
    intro w hw
    exact hbnd (γ w) (hγ_maps (hsub (sphere_subset_closedBall hw)))
  have hx_in : x ∈ ball x₀ δ := ball_subset_ball (by linarith) hx
  have hφx : DifferentiableAt ℂ φ x := hdiff.differentiableAt (isOpen_ball.mem_nhds hx_in)
  have hγ0 : HasDerivAt γ u 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
  have hφγ0 : HasFDerivAt φ (fderiv ℂ φ x) (γ 0) := by
    have h0 : γ 0 = x := by simp [γ]
    rw [h0]; exact hφx.hasFDerivAt
  have hchain : HasDerivAt (φ ∘ γ) (fderiv ℂ φ x u) 0 :=
    hφγ0.comp_hasDerivAt (0 : ℂ) hγ0
  have hfu : ‖fderiv ℂ φ x u‖ ≤ 4 * M / δ := by
    rw [← hchain.deriv]
    refine hderiv_le.trans_eq ?_
    ring
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hvpos))]
  calc ‖fderiv ℂ φ x v‖ = ‖(‖v‖ : ℂ) • fderiv ℂ φ x u‖ := by
        conv_lhs => rw [hv_eq, map_smul]
    _ = ‖v‖ * ‖fderiv ℂ φ x u‖ := by simp [norm_smul]
    _ ≤ 4 * M / δ * ‖v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hfu hvpos.le

/-- Any continuous linear map on `ℂⁿ` expands in the standard basis `Pi.single j 1`. -/
private lemma clm_eq_sum_single {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (L : CSpace n →L[ℂ] E) :
    L = ∑ j : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
      (L (Pi.single j 1)) := by
  ext v
  have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : CSpace n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [ContinuousLinearMap.smulRight_apply]

/-- Strong measurability of a parametric Fréchet derivative from continuity in the integration
variable and differentiability in the parameter. -/
private lemma aestronglyMeasurable_fderiv_param {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : CSpace n → ℝ → E} {t₀ : CSpace n} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ∀ t ∈ ball t₀ δ, Continuous (G t))
    (hdiff : ∀ θ : ℝ, DifferentiableAt ℂ (fun t => G t θ) t₀)
    (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun θ => fderiv ℂ (fun t => G t θ) t₀) μ := by
  have heq : (fun θ => fderiv ℂ (fun t => G t θ) t₀) =
      fun θ => ∑ j : Fin n,
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
          (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1)) := by
    funext θ
    exact clm_eq_sum_single _
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
  let smulMap : E →L[ℝ] (CSpace n →L[ℂ] E) :=
    { toFun := fun e =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight e
      map_add' := fun e₁ e₂ => by ext v; simp [smul_add]
      map_smul' := fun r e => by
        ext v
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          RingHom.id_apply, smul_apply]
        exact smul_comm _ _ _
      cont := continuous_clm_apply.mpr fun v => continuous_const.smul continuous_id }
  refine smulMap.continuous.comp_aestronglyMeasurable ?_
  let seq : ℕ → ℝ → E := fun k θ =>
    let h : ℂ := ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)
    h⁻¹ • (G (t₀ + h • Pi.single j 1) θ - G t₀ θ)
  have hseq_meas : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (seq k) μ := by
    intro k
    dsimp only [seq]
    set h : ℂ := ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)
    have hnorm : ‖h‖ < δ := by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity)]
      rw [norm_div, Complex.norm_of_nonneg (by positivity), h1]
      calc δ / 2 / ((k : ℝ) + 1) ≤ δ / 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hk
        _ < δ := by linarith
    have ht_in : t₀ + h • (Pi.single j (1 : ℂ) : CSpace n) ∈ ball t₀ δ := by
      rw [mem_ball, dist_self_add_left, norm_smul]
      have hps : ‖(Pi.single j (1 : ℂ) : CSpace n)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hij : i = j <;> simp [hij]
      calc ‖h‖ * ‖(Pi.single j (1 : ℂ) : CSpace n)‖ ≤ ‖h‖ * 1 :=
            mul_le_mul_of_nonneg_left hps (norm_nonneg h)
        _ < δ := by simpa using hnorm
    exact (((hcont _ ht_in).sub (hcont t₀ (mem_ball_self hδ))).const_smul _).aestronglyMeasurable
  have hseq_lim : ∀ θ : ℝ,
      Tendsto (fun k => seq k θ) atTop (𝓝 (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1))) := by
    intro θ
    have hd : HasDerivAt (fun w : ℂ => G (t₀ + w • Pi.single j 1) θ)
        (fderiv ℂ (fun t => G t θ) t₀ (Pi.single j 1)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => t₀ + w • (Pi.single j 1 : CSpace n))
          (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j 1 : CSpace n)).const_add t₀
      have hG0 : HasFDerivAt (fun t => G t θ) (fderiv ℂ (fun t => G t θ) t₀)
          (t₀ + (0 : ℂ) • Pi.single j 1) := by
        rw [zero_smul, add_zero]; exact (hdiff θ).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℂ) hG0 h1
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hc_tend : Tendsto (fun k : ℕ => ((δ / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)) atTop
        (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => (δ / 2) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        simpa [Function.comp_def] using h1
      · refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) ?_
        exact_mod_cast Nat.succ_ne_zero k
    simpa [seq, Function.comp_def, slope_def_module] using hd.comp hc_tend
  exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hseq_lim)

/-- Complex differentiability under a one-variable circle integral with parameter in `ℂⁿ`. -/
private lemma differentiableOn_circleIntegral_param {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    {F : CSpace n → ℂ → E}
    (hcont : ∀ t ∈ U, ContinuousOn (F t) (sphere c R))
    (hdiff : ∀ ζ ∈ sphere c R, DifferentiableOn ℂ (fun t => F t ζ) U)
    (hbnd : ∀ t₀ ∈ U, ∃ δ > 0, ∃ M : ℝ, ball t₀ δ ⊆ U ∧
      ∀ t ∈ ball t₀ δ, ∀ ζ ∈ sphere c R, ‖F t ζ‖ ≤ M) :
    DifferentiableOn ℂ (fun t => ∮ ζ in C(c, R), F t ζ) U := by
  intro t₀ ht₀
  obtain ⟨δ, hδ, M, hδU, hM⟩ := hbnd t₀ ht₀
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let G : CSpace n → ℝ → E := fun t θ => deriv (circleMap c R) θ • F t (circleMap c R θ)
  let G' : CSpace n → ℝ → CSpace n →L[ℂ] E :=
    fun t θ => deriv (circleMap c R) θ • fderiv ℂ (fun s => F s (circleMap c R θ)) t
  have hcm_mem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => circleMap_mem_sphere c hR.le θ
  have hG_cont : ∀ t ∈ ball t₀ δ, Continuous (G t) := by
    intro t ht
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
      simp only [deriv_circleMap]
      fun_prop
    have h2 : Continuous (fun θ : ℝ => F t (circleMap c R θ)) :=
      (hcont t (hδU ht)).comp_continuous (continuous_circleMap c R) hcm_mem
    exact h1.smul h2
  have hG_diff : ∀ θ : ℝ, ∀ t ∈ ball t₀ (δ / 2), HasFDerivAt (fun s => G s θ) (G' t θ) t := by
    intro θ t ht
    have htU : t ∈ U := hδU (ball_subset_ball (by linarith) ht)
    exact ((hdiff _ (hcm_mem θ)).differentiableAt (hU.mem_nhds htU)).hasFDerivAt.const_smul _
  have hG'_bnd : ∀ θ : ℝ, ∀ t ∈ ball t₀ (δ / 2), ‖G' t θ‖ ≤ R * (4 * M₀ / δ) := by
    intro θ t ht
    have hfd : ‖fderiv ℂ (fun s => F s (circleMap c R θ)) t‖ ≤ 4 * M₀ / δ :=
      norm_fderiv_le_of_ball_bound hδ hM₀ ht
        ((hdiff _ (hcm_mem θ)).mono hδU)
        (fun y hy => (hM y hy _ (hcm_mem θ)).trans (le_max_left M 0))
    have hdcm : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR]
    dsimp only [G']
    rw [norm_smul, hdcm]
    exact mul_le_mul_of_nonneg_left hfd hR.le
  have hs : ball t₀ (δ / 2) ∈ 𝓝 t₀ := ball_mem_nhds t₀ (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, MeasureTheory.AEStronglyMeasurable (G t)
      (MeasureTheory.volume.restrict (Ι 0 (2 * Real.pi))) := by
    filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    exact (hG_cont t ht).aestronglyMeasurable
  have hF_int : IntervalIntegrable (G t₀) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hG_cont t₀ (mem_ball_self hδ)).intervalIntegrable _ _
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' t₀)
      (MeasureTheory.volume.restrict (Ι 0 (2 * Real.pi))) := by
    have h0 : G' t₀ = fun θ => fderiv ℂ (fun s => G s θ) t₀ := funext fun θ =>
      (hG_diff θ t₀ (mem_ball_self (by linarith))).fderiv.symm
    rw [h0]
    exact aestronglyMeasurable_fderiv_param hδ hG_cont
      (fun θ => (hG_diff θ t₀ (mem_ball_self (by linarith))).differentiableAt) _
  have hres := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ : ℝ => R * (4 * M₀ / δ)) hs hF_meas hF_int hF'_meas
    (Eventually.of_forall fun θ _ => hG'_bnd θ) intervalIntegrable_const
    (Eventually.of_forall fun θ _ => hG_diff θ)
  exact hres.differentiableAt.differentiableWithinAt

/-- The Fréchet derivative of a holomorphic map on an open subset of `ℂⁿ` is holomorphic. -/
private lemma differentiableOn_fderiv_of_holomorphic {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {φ : CSpace n → E}
    (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fderiv ℂ φ) U := by
  have heq : fderiv ℂ φ = fun t => ∑ j : Fin n,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
        (fderiv ℂ φ t (Pi.single j 1)) := by
    funext t; exact clm_eq_sum_single _
  rw [heq]
  refine DifferentiableOn.fun_sum fun j _ => ?_
  let smulCLM : E →L[ℂ] (CSpace n →L[ℂ] E) :=
    { toFun := fun e =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight e
      map_add' := fun e₁ e₂ => by ext v; simp [smul_add]
      map_smul' := fun c e => by
        ext v
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
          RingHom.id_apply, smul_apply]
        exact smul_comm _ _ _
      cont := continuous_clm_apply.mpr fun v => continuous_const.smul continuous_id }
  intro t₀ ht₀
  have hcont0 : ContinuousAt φ t₀ := (hφ.differentiableAt (hU.mem_nhds ht₀)).continuousAt
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  obtain ⟨δ₂, hδ₂, hbnd₂⟩ := Metric.continuousAt_iff.mp hcont0 1 zero_lt_one
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have h2δ_U : ball t₀ (2 * δ) ⊆ U :=
    (ball_subset_ball (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])).trans hsub₁
  have h2δ_bnd : ∀ y ∈ ball t₀ (2 * δ), ‖φ y‖ ≤ ‖φ t₀‖ + 1 := by
    intro y hy
    have hy2 : dist y t₀ < δ₂ :=
      lt_of_lt_of_le hy (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])
    have hlt : ‖φ y - φ t₀‖ < 1 := by simpa [dist_eq_norm] using hbnd₂ hy2
    calc ‖φ y‖ = ‖(φ y - φ t₀) + φ t₀‖ := by congr 1; abel
      _ ≤ ‖φ y - φ t₀‖ + ‖φ t₀‖ := norm_add_le _ _
      _ ≤ ‖φ t₀‖ + 1 := by linarith
  let ej : CSpace n := Pi.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hij : i = j <;> simp [ej, hij]
  have hshift : ∀ t ∈ ball t₀ δ, ∀ w ∈ ball (0 : ℂ) δ, t + w • ej ∈ ball t₀ (2 * δ) := by
    intro t ht w hw
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [mem_ball_zero_iff] at hw
    calc ‖t + w • ej - t₀‖ = ‖(t - t₀) + w • ej‖ := by congr 1; abel
      _ ≤ ‖t - t₀‖ + ‖w‖ * ‖ej‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖t - t₀‖ + ‖w‖ * 1 := by gcongr
      _ < δ + δ := by linarith
      _ = 2 * δ := by ring
  let r : ℝ := δ / 2
  have hr : 0 < r := by positivity
  have hr_lt : r < δ := half_lt_self hδ
  let H : CSpace n → E := fun t =>
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (1 / w ^ 2) • φ (t + w • ej)
  have hH_diff : DifferentiableOn ℂ H (ball t₀ δ) := by
    refine DifferentiableOn.const_smul ?_ _
    refine differentiableOn_circleIntegral_param isOpen_ball hr ?_ ?_ ?_
    · intro t ht w hw
      have hw0 : w ≠ 0 := by
        intro h; have := mem_sphere_zero_iff_norm.mp hw; rw [h, norm_zero] at this; linarith
      have h1 : ContinuousAt (fun z : ℂ => (1 / z ^ 2 : ℂ)) w :=
        continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hw0)
      have h2 : ContinuousAt (fun z : ℂ => φ (t + z • ej)) w := by
        have hwδ : w ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hr_lt
        have hmem : t + w • ej ∈ U := h2δ_U (hshift t ht w hwδ)
        have hlin : ContinuousAt (fun z : ℂ => t + z • ej) w :=
          (continuousAt_id.smul_const ej).const_add t
        exact ContinuousAt.comp (hφ.differentiableAt (hU.mem_nhds hmem)).continuousAt hlin
      exact (h1.smul h2).continuousWithinAt
    · intro w hw t ht
      have hwδ : w ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hr_lt
      have hmem : t + w • ej ∈ U := h2δ_U (hshift t ht w hwδ)
      exact ((hφ.differentiableAt (hU.mem_nhds hmem)).comp t
        (differentiableAt_id.add_const _)).const_smul _ |>.differentiableWithinAt
    · intro t₁ ht₁
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_ball t₁ ht₁
      refine ⟨ε, hε, (1 / r ^ 2) * (‖φ t₀‖ + 1), hεsub, fun t ht w hw => ?_⟩
      have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hwδ : w ∈ ball (0 : ℂ) δ := by rw [mem_ball_zero_iff, hwn]; exact hr_lt
      rw [norm_smul, one_div, norm_inv, norm_pow, hwn, ← one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact h2δ_bnd _ (hshift t (hεsub ht) w hwδ)
  have hH_eq : EqOn H (fun t => fderiv ℂ φ t ej) (ball t₀ δ) := by
    intro t ht
    have hg_diff : ∀ w ∈ ball (0 : ℂ) δ,
        DifferentiableAt ℂ (fun z : ℂ => φ (t + z • ej)) w := fun w hw =>
      (hφ.differentiableAt (hU.mem_nhds (h2δ_U (hshift t ht w hw)))).comp w
        ((differentiableAt_id.smul_const ej).const_add t)
    have hcauchy := Complex.differentiable_on_off_countable_deriv_eq_smul_circleIntegral
      (s := ∅) hr countable_empty
      (fun w hw => (hg_diff w (closedBall_subset_ball hr_lt hw)).continuousAt.continuousWithinAt)
      (fun w hw => hg_diff w (ball_subset_ball hr_lt.le hw.1))
    simp only [sub_zero] at hcauchy
    have hder : deriv (fun z : ℂ => φ (t + z • ej)) 0 = fderiv ℂ φ t ej := by
      have h1 : HasDerivAt (fun z : ℂ => t + z • ej) ej 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ej).const_add t
      have htU : t ∈ U := h2δ_U (ball_subset_ball (by linarith) ht)
      have h2 : HasFDerivAt φ (fderiv ℂ φ t) (t + (0 : ℂ) • ej) := by
        rw [zero_smul, add_zero]; exact (hφ.differentiableAt (hU.mem_nhds htU)).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℂ) h2 h1).deriv
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    dsimp only [H]
    rw [hcauchy, hder, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hdat : DifferentiableAt ℂ (fun t => fderiv ℂ φ t ej) t₀ :=
    ((hH_diff.differentiableAt (ball_mem_nhds t₀ hδ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ball_mem_nhds t₀ hδ) hH_eq.symm))
  exact (smulCLM.differentiableAt.comp t₀ hdat).differentiableWithinAt

private lemma holomorphic_contDiffOn_nat.{u} {n : ℕ} {U : Set (CSpace n)} (hU : IsOpen U) :
    ∀ (m : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {φ : CSpace n → E}, DifferentiableOn ℂ φ U → ContDiffOn ℂ m φ U
  | 0, _, _, _, _, _, hφ => contDiffOn_zero.mpr hφ.continuousOn
  | m + 1, _, _, _, _, _, hφ => by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hφ, by simp,
      holomorphic_contDiffOn_nat hU m (differentiableOn_fderiv_of_holomorphic hU hφ)⟩

/-- Every complex-differentiable map on an open subset of `ℂⁿ` into a complete complex normed
space is `C^∞` over `ℂ`. -/
private lemma holomorphic_contDiffOn {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (CSpace n)} (hU : IsOpen U) {φ : CSpace n → E} (hφ : DifferentiableOn ℂ φ U) :
    ContDiffOn ℂ (⊤ : ℕ∞) φ U :=
  contDiffOn_infty.mpr fun m => holomorphic_contDiffOn_nat hU m hφ

end ParametricCauchy

section IdentityAndBihol

/-- Iterated coordinate partial derivative along a list of indices in `Fin k`. -/
private noncomputable def iterPartial {k : ℕ} :
    List (Fin k) → (CSpace k → ℂ) → CSpace k → ℂ
  | [], ψ => ψ
  | j :: L, ψ => fun x => fderiv ℂ (iterPartial L ψ) x (Pi.single j 1)

private lemma differentiableOn_iterPartial {k : ℕ} {W : Set (CSpace k)} (hW : IsOpen W)
    {ψ : CSpace k → ℂ} (hψ : DifferentiableOn ℂ ψ W) :
    ∀ L : List (Fin k), DifferentiableOn ℂ (iterPartial L ψ) W
  | [] => hψ
  | j :: L => by
    have ih := differentiableOn_fderiv_of_holomorphic hW (differentiableOn_iterPartial hW hψ L)
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)).differentiable.comp_differentiableOn ih)

/-- Chain rule expressing `iteratedDeriv m` along a complex line in terms of `iterPartial`. -/
private lemma iteratedDeriv_line_eq_sum_iterPartial {k : ℕ} {W : Set (CSpace k)} (hW : IsOpen W)
    {ψ : CSpace k → ℂ} (hψ : DifferentiableOn ℂ ψ W) (x₀ v : CSpace k) :
    ∀ (m : ℕ) {t : ℂ}, x₀ + t • v ∈ W →
      iteratedDeriv m (fun w : ℂ => ψ (x₀ + w • v)) t =
        ∑ idx : Fin m → Fin k,
          (∏ a : Fin m, v (idx a)) * iterPartial (List.ofFn idx) ψ (x₀ + t • v)
  | 0, t, _ => by simp [iterPartial]
  | m + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hmem : ∀ᶠ w in 𝓝 t, x₀ + w • v ∈ W := by
      have hc : ContinuousAt (fun w : ℂ => x₀ + w • v) t :=
        (continuousAt_id.smul_const v).const_add x₀
      exact hc.preimage_mem_nhds (hW.mem_nhds ht)
    have hcongr : (fun w => iteratedDeriv m (fun z => ψ (x₀ + z • v)) w) =ᶠ[𝓝 t]
        fun w => ∑ idx : Fin m → Fin k,
          (∏ a : Fin m, v (idx a)) * iterPartial (List.ofFn idx) ψ (x₀ + w • v) :=
      hmem.mono fun w hw => iteratedDeriv_line_eq_sum_iterPartial hW hψ x₀ v m hw
    have hd_each : ∀ idx : Fin m → Fin k,
        HasDerivAt (fun w : ℂ =>
            (∏ a : Fin m, v (idx a)) * iterPartial (List.ofFn idx) ψ (x₀ + w • v))
          (∑ j : Fin k, ((v j * ∏ a : Fin m, v (idx a)) *
            iterPartial (j :: List.ofFn idx) ψ (x₀ + t • v))) t := by
      intro idx
      have hdiffL := (differentiableOn_iterPartial hW hψ (List.ofFn idx)).differentiableAt
        (hW.mem_nhds ht)
      have hlin : HasDerivAt (fun w : ℂ => x₀ + w • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
      have hc : HasDerivAt (fun w : ℂ =>
          (∏ a : Fin m, v (idx a)) * iterPartial (List.ofFn idx) ψ (x₀ + w • v))
          ((∏ a : Fin m, v (idx a)) *
            fderiv ℂ (iterPartial (List.ofFn idx) ψ) (x₀ + t • v) v) t :=
        (hdiffL.hasFDerivAt.comp_hasDerivAt t hlin).const_mul (∏ a : Fin m, v (idx a))
      have hfv : fderiv ℂ (iterPartial (List.ofFn idx) ψ) (x₀ + t • v) v =
          ∑ j : Fin k, v j * iterPartial (j :: List.ofFn idx) ψ (x₀ + t • v) := by
        have hv : v = ∑ j : Fin k, v j • (Pi.single j 1 : CSpace k) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        have h1 := congrArg (fderiv ℂ (iterPartial (List.ofFn idx) ψ) (x₀ + t • v)) hv
        rw [map_sum] at h1
        refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
        simp [iterPartial, map_smul, smul_eq_mul]
      have hrhs : (∏ a : Fin m, v (idx a)) *
          fderiv ℂ (iterPartial (List.ofFn idx) ψ) (x₀ + t • v) v =
          ∑ j : Fin k, ((v j * ∏ a : Fin m, v (idx a)) *
            iterPartial (j :: List.ofFn idx) ψ (x₀ + t • v)) := by
        rw [hfv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      exact hrhs ▸ hc
    rw [Filter.EventuallyEq.deriv_eq hcongr, (HasDerivAt.fun_sum fun idx _ => hd_each idx).deriv]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin k)) _ _ fun p => ?_
    simp [Fin.prod_univ_succ, List.ofFn_succ, Fin.consEquiv]

/-- Multivariate identity principle: if all iterated partial derivatives of a holomorphic function
`ψ` on a connected open set `W ⊆ ℂᵏ` vanish at `x₀ ∈ W`, then `ψ` vanishes on `W`. -/
private lemma eqOn_zero_of_forall_iterPartial_zero {k : ℕ} {W : Set (CSpace k)}
    (hW : IsOpen W) (hconn : IsPreconnected W) {ψ : CSpace k → ℂ}
    (hψ : DifferentiableOn ℂ ψ W) {x₀ : CSpace k} (hx₀ : x₀ ∈ W)
    (hzero : ∀ L : List (Fin k), iterPartial L ψ x₀ = 0) :
    ∀ x ∈ W, ψ x = 0 := by
  let Z : Set (CSpace k) := {x ∈ W | ∀ᶠ y in 𝓝 x, ψ y = 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxW, hx⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x hxW
    obtain ⟨s, hs, hsz⟩ := Metric.eventually_nhds_iff.mp hx
    refine Filter.mem_of_superset (ball_mem_nhds x (lt_min hr hs)) fun y hy => ?_
    refine ⟨hrW (ball_subset_ball (min_le_left _ _) hy), ?_⟩
    exact eventually_of_mem
      (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right _ _) hy)) fun z hz => hsz hz
  have hZ_compl_open : IsOpen (W \ Z) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxW, hxZ⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x hxW
    refine Filter.mem_of_superset (ball_mem_nhds x hr) fun z hz => ?_
    refine ⟨hrW hz, fun hzZ => hxZ ?_⟩
    refine ⟨hxW, eventually_of_mem (ball_mem_nhds x hr) fun y hy => ?_⟩
    let S : Set ℂ := {w : ℂ | z + w • (y - z) ∈ ball x r}
    have hS_open : IsOpen S :=
      isOpen_ball.preimage ((continuous_id.smul continuous_const).const_add z)
    have hS_conv : Convex ℝ S := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change z + (a • w₁ + b • w₂) • (y - z) ∈ ball x r
      have heq : z + (a • w₁ + b • w₂) • (y - z) =
          a • (z + w₁ • (y - z)) + b • (z + w₂ • (y - z)) := by
        have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        ext i
        simp only [Complex.real_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination -(z i) * hab'
      rw [heq]
      exact (convex_ball x r) hw₁ hw₂ ha hb hab
    have h0S : (0 : ℂ) ∈ S := by simpa [S] using hz
    have h1S : (1 : ℂ) ∈ S := by simpa [S] using hy
    let g : ℂ → ℂ := fun w => ψ (z + w • (y - z))
    have hg_an : AnalyticOnNhd ℂ g S := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hS_open
      exact ((hψ.differentiableAt (hW.mem_nhds (hrW hw))).comp w
        ((differentiableAt_id.smul_const _).const_add z)).differentiableWithinAt
    have hg_zero : g =ᶠ[𝓝 0] 0 := by
      have hcont : ContinuousAt (fun w : ℂ => z + w • (y - z)) 0 :=
        ((continuousAt_id.smul_const _).const_add z)
      exact (hcont.eventually (by simpa using hzZ.2))
    have h10 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected h0S
      hg_zero h1S
    simpa [g] using h10
  have hx₀Z : x₀ ∈ Z := by
    refine ⟨hx₀, ?_⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
    refine eventually_of_mem (ball_mem_nhds x₀ (half_pos hr)) fun y hy => ?_
    let v : CSpace k := y - x₀
    have hv : ‖v‖ < r / 2 := by simpa [v, mem_ball, dist_eq_norm] using hy
    let g : ℂ → ℂ := fun w => ψ (x₀ + w • v)
    have hmaps : ∀ w : ℂ, ‖w‖ < 2 → x₀ + w • v ∈ W := by
      intro w hw
      apply hrW
      rw [mem_ball, dist_self_add_left, norm_smul]
      calc ‖w‖ * ‖v‖ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg v)
        _ < r := by linarith
    let R32 : NNReal := ⟨3 / 2, by norm_num⟩
    have hR32_pos : (0 : NNReal) < R32 := by
      change (0 : ℝ) < (3 : ℝ) / 2; norm_num
    have hg_diff : DifferentiableOn ℂ g (closedBall 0 (R32 : ℝ)) := by
      intro w hw
      have hwn : ‖w‖ < 2 :=
        lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by change (3 : ℝ) / 2 < 2; norm_num)
      exact ((hψ.differentiableAt (hW.mem_nhds (hmaps w hwn))).comp w
        ((differentiableAt_id.smul_const v).const_add x₀)).differentiableWithinAt
    have hps := hg_diff.hasFPowerSeriesOnBall hR32_pos
    have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R32 : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_one]
      have hlt : (1 : NNReal) < R32 := by change (1 : ℝ) < (3 : ℝ) / 2; norm_num
      exact_mod_cast hlt
    have hsum := hps.hasSum h1_mem
    have hterm : ∀ m : ℕ, (cauchyPowerSeries g 0 (R32 : ℝ)) m (fun _ => (1 : ℂ)) = 0 := by
      intro m
      have hfact := hps.factorial_smul (1 : ℂ) m
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfact
      have hiter : iteratedDeriv m g 0 = 0 := by
        rw [iteratedDeriv_line_eq_sum_iterPartial hW hψ x₀ v m (by simpa using hx₀)]
        simp [hzero]
      rw [hiter] at hfact
      exact (smul_eq_zero.mp hfact).resolve_left (Nat.factorial_ne_zero m)
    have hsum' : HasSum (fun _ : ℕ => (0 : ℂ)) (g (0 + 1)) :=
      (funext hterm) ▸ hsum
    have hg1 : g 1 = 0 := by simpa using hsum'.unique hasSum_zero
    simpa [g, v] using hg1
  have hsub : W ⊆ Z := by
    intro x hx
    by_contra hxZ
    have hdisj : ¬ (W ∩ (Z ∩ (W \ Z))).Nonempty := by
      rintro ⟨u, _, huZ, _, hunZ⟩; exact hunZ huZ
    exact hdisj (hconn Z (W \ Z) hZ_open hZ_compl_open
      (fun u hu => (Classical.em (u ∈ Z)).imp_right fun h => ⟨hu, h⟩)
      ⟨x₀, hx₀, hx₀Z⟩ ⟨x, hx, hx, hxZ⟩)
  intro x hx
  exact (hsub hx).2.self_of_nhds

/-- Multivariate isolated-zeros consequence: the nonvanishing locus of a nonzero holomorphic
function on a connected open set `W ⊆ ℂᵏ` is dense in `W`. -/
private lemma exists_tendsto_ne_zero {k : ℕ} {W : Set (CSpace k)} (hW : IsOpen W)
    {ψ : CSpace k → ℂ} (hψ : DifferentiableOn ℂ ψ W)
    {x zStar : CSpace k} (hx : x ∈ W) (hz : zStar ∈ W) (hWconv : ∀ y ∈ W, y = y)
    (hconn : IsPreconnected W) (hne : ψ zStar ≠ 0) {O : Set (CSpace k)} (hO : O ∈ 𝓝 x) :
    ∃ y ∈ O ∩ W, ψ y ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ψ =ᶠ[𝓝 x] 0 :=
    eventually_of_mem (Filter.inter_mem hO (hW.mem_nhds hx)) fun y hy => hall y hy
  have hiter : ∀ L : List (Fin k), ∀ {y : CSpace k}, y ∈ W → ψ =ᶠ[𝓝 y] 0 →
      iterPartial L ψ y = 0 := by
    intro L
    induction L with
    | nil => intro y _ hyz; exact hyz.self_of_nhds
    | cons j L ih =>
      intro y hy hyz
      have hL : iterPartial L ψ =ᶠ[𝓝 y] 0 := by
        obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp hyz
        obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.mp hW y hy
        refine eventually_of_mem (ball_mem_nhds y (lt_min hr hs)) fun u hu => ?_
        refine ih (hsW (ball_subset_ball (min_le_right _ _) hu)) ?_
        exact eventually_of_mem
          (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hu)) fun v hv => hrb hv
      simp [iterPartial, hL.fderiv_eq]
  have _ := hWconv
  exact hne (eqOn_zero_of_forall_iterPartial_zero hW hconn hψ hx
    (fun L => hiter L hx hzero) zStar hz)

/-- A local biholomorphism between open subsets of `ℂⁿ`. -/
private structure LocalBihol (n : ℕ) where
  toFun : CSpace n → CSpace n
  invFun : CSpace n → CSpace n
  source : Set (CSpace n)
  target : Set (CSpace n)
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  mapsTo : MapsTo toFun source target
  inv_mapsTo : MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ y ∈ target, toFun (invFun y) = y
  diff_toFun : DifferentiableOn ℂ toFun source
  diff_invFun : DifferentiableOn ℂ invFun target

private def LocalBihol.symm {n : ℕ} (e : LocalBihol n) : LocalBihol n where
  toFun := e.invFun
  invFun := e.toFun
  source := e.target
  target := e.source
  isOpen_source := e.isOpen_target
  isOpen_target := e.isOpen_source
  mapsTo := e.inv_mapsTo
  inv_mapsTo := e.mapsTo
  left_inv := e.right_inv
  right_inv := e.left_inv
  diff_toFun := e.diff_invFun
  diff_invFun := e.diff_toFun

private def LocalBihol.id (n : ℕ) (U : Set (CSpace n)) (hU : IsOpen U) : LocalBihol n where
  toFun := _root_.id
  invFun := _root_.id
  source := U
  target := U
  isOpen_source := hU
  isOpen_target := hU
  mapsTo := mapsTo_id U
  inv_mapsTo := mapsTo_id U
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  diff_toFun := differentiableOn_id
  diff_invFun := differentiableOn_id

/-- Restrict the source of a local biholomorphism to an open subset `S ⊆ e.source`. -/
private def LocalBihol.restrSource {n : ℕ} (e : LocalBihol n) (S : Set (CSpace n))
    (hS : IsOpen S) (hsub : S ⊆ e.source) : LocalBihol n where
  toFun := e.toFun
  invFun := e.invFun
  source := S
  target := e.target ∩ e.invFun ⁻¹' S
  isOpen_source := hS
  isOpen_target := e.diff_invFun.continuousOn.isOpen_inter_preimage e.isOpen_target hS
  mapsTo := fun x hx => ⟨e.mapsTo (hsub hx), by simpa [e.left_inv x (hsub hx)] using hx⟩
  inv_mapsTo := fun _ hy => hy.2
  left_inv := fun x hx => e.left_inv x (hsub hx)
  right_inv := fun y hy => e.right_inv y hy.1
  diff_toFun := e.diff_toFun.mono hsub
  diff_invFun := e.diff_invFun.mono inter_subset_left

/-- Compose two local biholomorphisms `e₁` then `e₂` on the maximal compatible open domain. -/
private def LocalBihol.trans {n : ℕ} (e₁ e₂ : LocalBihol n) : LocalBihol n where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  source := e₁.source ∩ e₁.toFun ⁻¹' e₂.source
  target := e₂.target ∩ e₂.invFun ⁻¹' e₁.target
  isOpen_source := e₁.diff_toFun.continuousOn.isOpen_inter_preimage e₁.isOpen_source
    e₂.isOpen_source
  isOpen_target := e₂.diff_invFun.continuousOn.isOpen_inter_preimage e₂.isOpen_target
    e₁.isOpen_target
  mapsTo := fun x hx =>
    ⟨e₂.mapsTo hx.2, by simpa [e₂.left_inv _ hx.2] using e₁.mapsTo hx.1⟩
  inv_mapsTo := fun y hy =>
    ⟨e₁.inv_mapsTo hy.2, by simpa [e₁.right_inv _ hy.2] using e₂.inv_mapsTo hy.1⟩
  left_inv := fun x hx => by simp [e₂.left_inv _ hx.2, e₁.left_inv _ hx.1]
  right_inv := fun y hy => by simp [e₁.right_inv _ hy.2, e₂.right_inv _ hy.1]
  diff_toFun := e₂.diff_toFun.comp (e₁.diff_toFun.mono inter_subset_left) fun _ hx => hx.2
  diff_invFun := e₁.diff_invFun.comp (e₂.diff_invFun.mono inter_subset_left) fun _ hy => hy.2

/-- Jacobian matrix of `φ : ℂⁿ → ℂᵐ` at `z`. -/
private noncomputable def jacMat {n m : ℕ} (φ : CSpace n → CSpace m) (z : CSpace n) :
    Matrix (Fin m) (Fin n) ℂ :=
  fun i j => fderiv ℂ (fun w => φ w i) z (Pi.single j 1)

private lemma fderiv_apply_eq_mulVec {n m : ℕ} {φ : CSpace n → CSpace m} {z : CSpace n}
    (hφ : DifferentiableAt ℂ φ z) (v : CSpace n) :
    fderiv ℂ φ z v = (jacMat φ z).mulVec v := by
  ext i
  have hi : fderiv ℂ φ z v i = fderiv ℂ (fun w => φ w i) z v := by
    rw [fderiv_pi fun j => (differentiableAt_pi.mp hφ) j]
    rfl
  rw [hi]
  have hv : v = ∑ j : Fin n, v j • (Pi.single j 1 : CSpace n) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, jacMat, map_smul, smul_eq_mul, mul_comm]

private lemma differentiableOn_jacMat_entry {n m : ℕ} {U : Set (CSpace n)} (hU : IsOpen U)
    {φ : CSpace n → CSpace m} (hφ : DifferentiableOn ℂ φ U) (i : Fin m) (j : Fin n) :
    DifferentiableOn ℂ (fun z => jacMat φ z i j) U := by
  have hi : DifferentiableOn ℂ (fun w => φ w i) U :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ)
      i).differentiable.comp_differentiableOn hφ
  exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)).differentiable.comp_differentiableOn
    (differentiableOn_fderiv_of_holomorphic hU hi)

private lemma det_eq_sum_sign {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    A.det = ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin r, A (σ a) a := by
  rw [Matrix.det_apply']

private lemma det_perm_cols {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (σ : Equiv.Perm (Fin r)) :
    (Matrix.of fun a b => A a (σ b)).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * A.det := by
  rw [det_eq_sum_sign, det_eq_sum_sign, ← Equiv.sum_comp (Equiv.mulRight σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [Equiv.coe_mulRight, Matrix.of_apply]
  have hs : ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
    rw [Equiv.Perm.sign_mul]; push_cast; ring
  have hp : (∏ a : Fin r, A ((τ * σ) a) (σ a)) = ∏ b : Fin r, A (τ b) b := by
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.prod_comp σ fun b => A (τ b) b
  rw [hs, hp, mul_assoc]

private lemma det_submatrix_perms_eq_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (σ₁ σ₂ : Equiv.Perm (Fin r)) (hA : A.det = 0) :
    (A.submatrix σ₁ σ₂).det = 0 := by
  have h1 : (A.submatrix σ₁ σ₂).det =
      ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * (A.submatrix σ₁ _root_.id).det :=
    det_perm_cols (A.submatrix σ₁ _root_.id) σ₂
  have h2 : (A.submatrix σ₁ _root_.id).det = ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * A.det := by
    rw [← Matrix.det_transpose, ← Matrix.det_transpose A]
    exact det_perm_cols A.transpose σ₁
  rw [h1, h2, hA, mul_zero, mul_zero]

private lemma differentiableOn_finset_prod_c {n : ℕ} {ι : Type*} {U : Set (CSpace n)}
    (s : Finset ι) {F : ι → CSpace n → ℂ} (hF : ∀ a ∈ s, DifferentiableOn ℂ (F a) U) :
    DifferentiableOn ℂ (fun z => ∏ a ∈ s, F a z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma differentiableOn_submatrix_det {n m r : ℕ} {U : Set (CSpace n)} (hU : IsOpen U)
    {φ : CSpace n → CSpace m} (hφ : DifferentiableOn ℂ φ U)
    (row : Fin r → Fin m) (col : Fin r → Fin n) :
    DifferentiableOn ℂ (fun z => ((jacMat φ z).submatrix row col).det) U := by
  simp only [det_eq_sum_sign, Matrix.submatrix_apply]
  refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_mul ?_ _
  exact differentiableOn_finset_prod_c Finset.univ fun a _ =>
    differentiableOn_jacMat_entry hU hφ (row (σ a)) (col a)

/-- Convert an invertible Jacobian determinant into a continuous linear equivalence on `ℂⁿ`. -/
private noncomputable def fderivEquivOfDetNeZero {n : ℕ} {φ : CSpace n → CSpace n} {z : CSpace n}
    (hφ : DifferentiableAt ℂ φ z) (hdet : (jacMat φ z).det ≠ 0) :
    CSpace n ≃L[ℂ] CSpace n := by
  have hu : IsUnit (jacMat φ z).det := isUnit_iff_ne_zero.mpr hdet
  let M := jacMat φ z
  let Minv := M⁻¹
  have hmul1 : Minv * M = 1 := Matrix.nonsing_inv_mul M hu
  have hmul2 : M * Minv = 1 := Matrix.mul_nonsing_inv M hu
  let le : CSpace n ≃ₗ[ℂ] CSpace n :=
    { toLinearMap := (fderiv ℂ φ z).toLinearMap
      invFun := Minv.mulVec
      left_inv := fun v => by
        change Minv.mulVec (fderiv ℂ φ z v) = v
        rw [fderiv_apply_eq_mulVec hφ, Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
      right_inv := fun v => by
        change fderiv ℂ φ z (Minv.mulVec v) = v
        rw [fderiv_apply_eq_mulVec hφ, Matrix.mulVec_mulVec, hmul2, Matrix.one_mulVec] }
  exact le.toContinuousLinearEquiv

/-- Holomorphic inverse function theorem producing a `LocalBihol n` inside `U`. -/
private lemma exists_localBihol_of_det_ne_zero {n : ℕ} {U : Set (CSpace n)} (hU : IsOpen U)
    {φ : CSpace n → CSpace n} (hφ : DifferentiableOn ℂ φ U)
    {z : CSpace n} (hz : z ∈ U) (hdet : (jacMat φ z).det ≠ 0) :
    ∃ e : LocalBihol n, e.toFun = φ ∧ z ∈ e.source ∧ e.source ⊆ U ∧ φ z ∈ e.target := by
  have hcd : ContDiffAt ℂ (⊤ : ℕ∞) φ z :=
    (holomorphic_contDiffOn hU hφ).contDiffAt (hU.mem_nhds hz)
  have hda : DifferentiableAt ℂ φ z := hφ.differentiableAt (hU.mem_nhds hz)
  let f' : CSpace n ≃L[ℂ] CSpace n := fderivEquivOfDetNeZero hda hdet
  have hf' : HasFDerivAt φ (f' : CSpace n →L[ℂ] CSpace n) z := hda.hasFDerivAt
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let p := hcd.toOpenPartialHomeomorph φ hf' htop
  have hzp : z ∈ p.source := hcd.mem_toOpenPartialHomeomorph_source hf' htop
  -- Shrink `p.source ∩ U` to the open subset where `det (jacMat φ x) ≠ 0`.
  let S : Set (CSpace n) := p.source ∩ (U ∩ (fun w => (jacMat φ w).det) ⁻¹' ({0}ᶜ))
  have hdet_open : IsOpen (U ∩ (fun w => (jacMat φ w).det) ⁻¹' ({0}ᶜ)) := by
    have hc : ContinuousOn (fun w => (jacMat φ w).det) U :=
      (differentiableOn_submatrix_det hU hφ _root_.id _root_.id).continuousOn
    exact hc.isOpen_inter_preimage hU isOpen_compl_singleton
  have hS_open : IsOpen S := p.open_source.inter hdet_open
  have hzS : z ∈ S := ⟨hzp, hz, hdet⟩
  let T : Set (CSpace n) := p.target ∩ p.symm ⁻¹' S
  have hT_open : IsOpen T := p.continuousOn_symm.isOpen_inter_preimage p.open_target hS_open
  have hT_diff : DifferentiableOn ℂ p.symm T := by
    intro y hy
    let x : CSpace n := p.symm y
    have hxS : x ∈ S := hy.2
    have hxcd : ContDiffAt ℂ (⊤ : ℕ∞) p x :=
      (holomorphic_contDiffOn hU hφ).contDiffAt (hU.mem_nhds hxS.2.1)
    have hxda : DifferentiableAt ℂ φ x := hφ.differentiableAt (hU.mem_nhds hxS.2.1)
    let fx' := fderivEquivOfDetNeZero hxda hxS.2.2
    have hfx' : HasFDerivAt p (fx' : CSpace n →L[ℂ] CSpace n) x := hxda.hasFDerivAt
    have hsymm : ContDiffAt ℂ (⊤ : ℕ∞) p.symm y := p.contDiffAt_symm hy.1 hfx' hxcd
    exact (hsymm.differentiableAt (by simp)).differentiableWithinAt
  let e : LocalBihol n :=
    { toFun := φ
      invFun := p.symm
      source := S
      target := T
      isOpen_source := hS_open
      isOpen_target := hT_open
      mapsTo := fun x hx =>
        ⟨p.map_source hx.1, by change p.symm (p x) ∈ S; rw [p.left_inv hx.1]; exact hx⟩
      inv_mapsTo := fun _ hy => hy.2
      left_inv := fun x hx => p.left_inv hx.1
      right_inv := fun y hy => p.right_inv hy.1
      diff_toFun := hφ.mono fun _ hx => hx.2.1
      diff_invFun := hT_diff }
  refine ⟨e, rfl, hzS, fun _ hx => hx.2.1, p.map_source hzp, ?_⟩
  change p.symm (p z) ∈ S
  rw [p.left_inv hzp]
  exact hzS

/-- Extend a local biholomorphism on `ℂᵏ` trivially by the identity on the remaining `n - k`
coordinates (where `k ≤ n`). -/
private def LocalBihol.extendId {k n : ℕ} (hkn : k ≤ n) (τ : LocalBihol k)
    (R : ℝ) : LocalBihol n :=
  let proj : CSpace n → CSpace k := fun u j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
  let lift : (CSpace k → CSpace k) → CSpace n → CSpace n := fun F u i =>
    if h : i.val < k then F (proj u) ⟨i.val, h⟩ else u i
  let tail : Set (CSpace n) := {u | ∀ i : Fin n, k ≤ i.val → ‖u i‖ < R}
  have hproj_diff : Differentiable ℂ proj := differentiable_pi.mpr fun j => differentiable_apply _
  have htail_open : IsOpen tail := by
    have heq : tail = ⋂ i : Fin n, if k ≤ i.val then (fun u : CSpace n => u i) ⁻¹' ball 0 R
        else univ := by
      ext u; simp [tail, mem_ball, dist_zero_right]
    rw [heq]
    refine isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_ball.preimage (continuous_apply i)
    · exact isOpen_univ
  have hlift_diff : ∀ {F : CSpace k → CSpace k} {S : Set (CSpace k)},
      DifferentiableOn ℂ F S → DifferentiableOn ℂ (lift F) (proj ⁻¹' S ∩ tail) := by
    intro F S hF
    rw [differentiableOn_pi]
    intro i
    dsimp only [lift]
    split_ifs with h
    · have hc : DifferentiableOn ℂ (fun v => F v ⟨i.val, h⟩) S :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
          ⟨i.val, h⟩).differentiable.comp_differentiableOn hF
      exact hc.comp hproj_diff.differentiableOn fun _ hu => hu.1
    · exact (differentiable_apply i).differentiableOn
  { toFun := lift τ.toFun
    invFun := lift τ.invFun
    source := proj ⁻¹' τ.source ∩ tail
    target := proj ⁻¹' τ.target ∩ tail
    isOpen_source := (τ.isOpen_source.preimage hproj_diff.continuous).inter htail_open
    isOpen_target := (τ.isOpen_target.preimage hproj_diff.continuous).inter htail_open
    mapsTo := fun u hu => by
      refine ⟨?_, fun i hi => by simp [lift, not_lt.mpr hi, hu.2 i hi]⟩
      have hp : proj (lift τ.toFun u) = τ.toFun (proj u) := by
        ext j; simp [proj, lift, j.isLt]
      rw [mem_preimage, hp]; exact τ.mapsTo hu.1
    inv_mapsTo := fun u hu => by
      refine ⟨?_, fun i hi => by simp [lift, not_lt.mpr hi, hu.2 i hi]⟩
      have hp : proj (lift τ.invFun u) = τ.invFun (proj u) := by
        ext j; simp [proj, lift, j.isLt]
      rw [mem_preimage, hp]; exact τ.inv_mapsTo hu.1
    left_inv := fun u hu => by
      have hp : proj (lift τ.toFun u) = τ.toFun (proj u) := by
        ext j; simp [proj, lift, j.isLt]
      ext i; dsimp only [lift]
      split_ifs with h
      · rw [hp, τ.left_inv _ hu.1]
      · rfl
    right_inv := fun u hu => by
      have hp : proj (lift τ.invFun u) = τ.invFun (proj u) := by
        ext j; simp [proj, lift, j.isLt]
      ext i; dsimp only [lift]
      split_ifs with h
      · rw [hp, τ.right_inv _ hu.1]
      · rfl
    diff_toFun := hlift_diff τ.diff_toFun
    diff_invFun := hlift_diff τ.diff_invFun }

end IdentityAndBihol

section Stratification

/-- Every subspace of a second-countable space admits countable subcovers of open covers. -/
private lemma countable_subcover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set X} {ι : Type*} (O : ι → Set X) (hO : ∀ i, IsOpen (O i))
    (hcov : S ⊆ ⋃ i, O i) :
    ∃ c : Set ι, c.Countable ∧ S ⊆ ⋃ i ∈ c, O i := by
  let U : ι → Set S := fun i => Subtype.val ⁻¹' O i
  have hU : ∀ i, IsOpen (U i) := fun i => (hO i).preimage continuous_subtype_val
  obtain ⟨c, hc, hceq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  have hmem : (⟨x, hx⟩ : S) ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i, hi⟩
  rw [← hceq] at hmem
  rcases mem_iUnion₂.mp hmem with ⟨j, hjc, hjx⟩
  exact mem_iUnion₂.mpr ⟨j, hjc, hjx⟩

/-- The `k`-dimensional coordinate subspace `{u ∈ ℂⁿ | ∀ i ≥ k, u i = 0}`. -/
private def sliceSet (n k : ℕ) : Set (CSpace n) :=
  {u | ∀ i : Fin n, k ≤ i.val → u i = 0}

/-- Cover of a proper analytic zero locus in an open connected set `W ⊆ ℂᵏ` (`k ≥ 1`) by countably
many straightened hyperplanes `{u ∈ ball 0 ρ | u_{k-1} = 0}`. -/
private lemma cover_zeroSet {k : ℕ} (hk : 1 ≤ k) {W : Set (CSpace k)}
    (hW : IsOpen W) (hconn : IsPreconnected W) {ψ : CSpace k → ℂ}
    (hψ : DifferentiableOn ℂ ψ W) {zStar : CSpace k} (hzStar : zStar ∈ W) (hne : ψ zStar ≠ 0) :
    ∃ (T : Set (LocalBihol k × ℝ)), T.Countable ∧
      (∀ p ∈ T, 0 < p.2 ∧ p.1.source = ball 0 p.2 ∧ p.1.target ⊆ W) ∧
      {x ∈ W | ψ x = 0} ⊆ ⋃ p ∈ T, p.1.toFun '' (ball 0 p.2 ∩ sliceSet k (k - 1)) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  -- Stratify `{x ∈ W | ψ x = 0}` by a minimal-length nonvanishing iterated partial derivative.
  let strat : List (Fin k) → Set (CSpace k) := fun L =>
    {x ∈ W | (∀ L' : List (Fin k), L'.length < L.length → iterPartial L' ψ x = 0) ∧
      iterPartial L ψ x ≠ 0}
  have hstrat_cov : {x ∈ W | ψ x = 0} ⊆ ⋃ (L : List (Fin k)) (_ : L ≠ []), strat L := by
    intro x ⟨hxW, hx0⟩
    have hex : ∃ m : ℕ, ∃ L : List (Fin k), L.length = m ∧ iterPartial L ψ x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (eqOn_zero_of_forall_iterPartial_zero hW hconn hψ hxW
        (fun L => hall L.length L rfl) zStar hzStar)
    classical
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    rcases hm_spec with ⟨L, hLm, hLne⟩
    have hLnil : L ≠ [] := by
      intro h; subst h; exact hLne hx0
    refine mem_iUnion₂.mpr ⟨L, hLnil, hxW, fun L' hL' => ?_, hLne⟩
    rw [hLm] at hL'
    by_contra hne'
    exact Nat.find_min hex hL' ⟨L', rfl, hne'⟩
  -- Cover each `strat (j :: L₀)` by countably many local biholomorphisms.
  have hper_L : ∀ L : List (Fin k), L ≠ [] →
      ∃ (TL : Set (LocalBihol k × ℝ)), TL.Countable ∧
        (∀ p ∈ TL, 0 < p.2 ∧ p.1.source = ball 0 p.2 ∧ p.1.target ⊆ W) ∧
        strat L ⊆ ⋃ p ∈ TL, p.1.toFun '' (ball 0 p.2 ∩ sliceSet k (k - 1)) := by
    intro L hLnil
    cases L with
    | nil => exact absurd rfl hLnil
    | cons j L₀ =>
      let φ : CSpace k → ℂ := iterPartial L₀ ψ
      have hφ : DifferentiableOn ℂ φ W := differentiableOn_iterPartial hW hψ L₀
      have hlocal : ∀ x : strat (j :: L₀),
          ∃ p : LocalBihol k × ℝ, 0 < p.2 ∧ p.1.source = ball 0 p.2 ∧ p.1.target ⊆ W ∧
            x.1 ∈ p.1.target ∧
            ∀ y ∈ strat (j :: L₀) ∩ p.1.target,
              y ∈ p.1.toFun '' (ball 0 p.2 ∩ sliceSet k (k - 1)) := by
        rintro ⟨x₀, hx₀W, hx₀min, hx₀ne⟩
        let σ : Equiv.Perm (Fin k) := Equiv.swap j last
        let Θ : CSpace k → CSpace k := fun x i =>
          if i = last then φ x else x (σ i) - x₀ (σ i)
        have hΘ_diff : DifferentiableOn ℂ Θ W := by
          rw [differentiableOn_pi]
          intro i
          dsimp only [Θ]
          split_ifs
          · exact hφ
          · exact ((differentiable_apply (σ i)).sub_const _).differentiableOn
        have hΘ0 : Θ x₀ = 0 := by
          ext i; dsimp only [Θ]
          split_ifs
          · exact hx₀min L₀ (Nat.lt_succ_self _)
          · simp
        have hΘ_det : (jacMat Θ x₀).det ≠ 0 := by
          -- Reindex columns by `σ` so the matrix is triangular with diagonal `(1, …, ∂_j φ)`.
          let M := (jacMat Θ x₀).submatrix _root_.id σ
          have hM_lt : ∀ a b : Fin k, a < b → M a b = 0 := by
            intro a b hab
            have ha : a ≠ last := by
              intro h; have := b.isLt; have hlt : a.val < b.val := hab; subst h
              dsimp [last] at hlt; omega
            have hab' : a ≠ b := ne_of_lt hab
            have hda : HasFDerivAt (fun x : CSpace k => x (σ a) - x₀ (σ a))
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (σ a)) x₀ :=
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
                (σ a)).hasFDerivAt).sub_const (x₀ (σ a))
            simp [M, jacMat, Θ, ha, hda.fderiv, σ.injective.ne hab']
          have hM_det : M.det ≠ 0 := by
            have hMt_tri : M.transpose.BlockTriangular _root_.id :=
              fun a b hab => hM_lt b a hab
            rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hMt_tri]
            refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
            by_cases ha : a = last
            · subst ha
              have hσlast : σ last = j := Equiv.swap_apply_right j last
              simpa [Matrix.transpose_apply, M, jacMat, Θ, hσlast, iterPartial, φ] using hx₀ne
            · have hda : HasFDerivAt (fun x : CSpace k => x (σ a) - x₀ (σ a))
                  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (σ a)) x₀ :=
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
                  (σ a)).hasFDerivAt).sub_const (x₀ (σ a))
              simp [Matrix.transpose_apply, M, jacMat, Θ, ha, hda.fderiv]
          intro h0
          apply hM_det
          have hsub_eq : M.det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (jacMat Θ x₀).det :=
            det_perm_cols (jacMat Θ x₀) σ
          rw [hsub_eq, h0, mul_zero]
        obtain ⟨e, he_fun, hx₀e, heW, h0t⟩ :=
          exists_localBihol_of_det_ne_zero hW hΘ_diff hx₀W hΘ_det
        rw [hΘ0] at h0t
        obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.mp e.isOpen_target 0 h0t
        let τ := e.symm.restrSource (ball 0 ρ) isOpen_ball hρt
        have hx₀τ : x₀ ∈ τ.target := by
          refine ⟨hx₀e, ?_⟩
          change e.toFun x₀ ∈ ball 0 ρ
          rw [he_fun, hΘ0]; exact mem_ball_self hρ
        refine ⟨(τ, ρ), hρ, rfl, inter_subset_left.trans heW, hx₀τ, ?_⟩
        rintro y ⟨⟨_, hymin, _⟩, hyt⟩
        refine ⟨τ.invFun y, ⟨hyt.2, ?_⟩, τ.right_inv y hyt⟩
        intro i hi
        have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        subst hilast
        change e.toFun y last = 0
        rw [he_fun]
        simp [Θ, φ, hymin L₀ (Nat.lt_succ_self _)]
      choose p hp using hlocal
      obtain ⟨c, hc, hccov⟩ := countable_subcover (fun x => (p x).1.target)
        (fun x => (p x).1.isOpen_target)
        (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, (hp ⟨y, hy⟩).2.2.2.1⟩)
      refine ⟨p '' c, hc.image p, ?_, ?_⟩
      · rintro _ ⟨x, _, rfl⟩
        exact ⟨(hp x).1, (hp x).2.1, (hp x).2.2.1⟩
      · intro y hy
        rcases mem_iUnion₂.mp (hccov hy) with ⟨x, hxc, hyt⟩
        exact mem_iUnion₂.mpr ⟨p x, ⟨x, hxc, rfl⟩, (hp x).2.2.2.2 y ⟨hy, hyt⟩⟩
  choose TL hTL using fun (p : {L : List (Fin k) // L ≠ []}) => hper_L p.1 p.2
  refine ⟨⋃ p : {L : List (Fin k) // L ≠ []}, TL p,
    Set.countable_iUnion fun p => (hTL p).1, ?_, ?_⟩
  · intro q hq
    rcases mem_iUnion.mp hq with ⟨p, hpq⟩
    exact (hTL p).2.1 q hpq
  · intro x hx
    rcases mem_iUnion₂.mp (hstrat_cov hx) with ⟨L, hLne, hxL⟩
    rcases mem_iUnion₂.mp ((hTL ⟨L, hLne⟩).2.2 hxL) with ⟨q, hq, hxq⟩
    exact mem_iUnion₂.mpr ⟨q, mem_iUnion.mpr ⟨⟨L, hLne⟩, hq⟩, hxq⟩

/-- Linear algebra helper: `r` linearly independent functionals on `ℂᵏ` admit `r` standard basis
vectors on which their evaluation matrix has nonzero determinant. -/
private lemma exists_cols_det_ne_zero {k : ℕ} :
    ∀ {r : ℕ} (L : Fin r → (CSpace k →L[ℂ] ℂ)), LinearIndependent ℂ L →
      ∃ col : Fin r ↪ Fin k, (Matrix.of fun a b => L a (Pi.single (col b) 1)).det ≠ 0
  | 0, _, _ => ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, by simp⟩
  | r + 1, L, hli => by
    have hli_init : LinearIndependent ℂ (fun a : Fin r => L a.castSucc) :=
      hli.comp (fun a : Fin r => a.castSucc) (Fin.castSucc_injective r)
    obtain ⟨col₀, hdet₀⟩ := exists_cols_det_ne_zero (fun a : Fin r => L a.castSucc) hli_init
    let M₀ : Matrix (Fin r) (Fin r) ℂ := fun a b => L a.castSucc (Pi.single (col₀ b) 1)
    have hu : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hdet₀
    let w : Fin r → ℂ := fun b => L (Fin.last r) (Pi.single (col₀ b) 1)
    let c : Fin r → ℂ := M₀.transpose⁻¹.mulVec w
    let L' : CSpace k →L[ℂ] ℂ := L (Fin.last r) - ∑ a : Fin r, c a • L a.castSucc
    have hL'_van : ∀ b : Fin r, L' (Pi.single (col₀ b) 1) = 0 := by
      intro b
      have hmul : (M₀.transpose * M₀.transpose⁻¹).mulVec w b = w b := by
        have hut : IsUnit M₀.transpose.det := by rw [Matrix.det_transpose]; exact hu
        rw [Matrix.mul_nonsing_inv _ hut, Matrix.one_mulVec]
      have hsum_eq : (∑ a : Fin r, c a * L a.castSucc (Pi.single (col₀ b) 1)) = w b := by
        rw [← hmul, ← Matrix.mulVec_mulVec]
        change (∑ a : Fin r, c a * M₀ a b) = (∑ a : Fin r, M₀.transpose b a * c a)
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp only [L', FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mpr hsum_eq.symm
    have hL'_ne : L' ≠ 0 := by
      intro h0
      have hli' := Fintype.linearIndependent_iff.mp hli
      let coeff : Fin (r + 1) → ℂ := Fin.snoc (fun a => -c a) 1
      have hsum : ∑ i : Fin (r + 1), coeff i • L i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        rw [Finset.sum_congr rfl fun x _ => neg_smul (c x) (L x.castSucc), Finset.sum_neg_distrib]
        simpa [L', sub_eq_add_neg, add_comm] using h0
      have h10 : coeff (Fin.last r) = 0 := hli' coeff hsum (Fin.last r)
      simp [coeff] at h10
    have hex_j : ∃ j : Fin k, L' (Pi.single j 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hL'_ne
      ext v
      have hv : v = ∑ j : Fin k, v j • (Pi.single j 1 : CSpace k) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [hall]
    obtain ⟨j, hj⟩ := hex_j
    have hj_not : ∀ b : Fin r, col₀ b ≠ j := by
      intro b hb; subst hb; exact hj (hL'_van b)
    let colFun : Fin (r + 1) → Fin k := Fin.snoc (col₀ : Fin r → Fin k) j
    have hcol_cast : ∀ b : Fin r, colFun b.castSucc = col₀ b := fun b => by simp [colFun]
    have hcol_last : colFun (Fin.last r) = j := by simp [colFun]
    let col : Fin (r + 1) ↪ Fin k :=
      ⟨colFun, fun a₁ a₂ => by
        refine Fin.lastCases ?_ (fun i₁ => ?_) a₁ <;>
          refine Fin.lastCases ?_ (fun i₂ => ?_) a₂ <;> intro heq
        · rfl
        · rw [hcol_last, hcol_cast] at heq
          exact absurd heq.symm (hj_not i₂)
        · rw [hcol_cast, hcol_last] at heq
          exact absurd heq (hj_not i₁)
        · rw [hcol_cast, hcol_cast] at heq
          exact congrArg Fin.castSucc (col₀.injective heq)⟩
    refine ⟨col, ?_⟩
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      fun a b => L a (Pi.single (col b) 1)
    let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun a b =>
      if a = Fin.last r then (if h : b.val < r then -c ⟨b.val, h⟩ else 1)
      else (if a = b then 1 else 0)
    have hE_det : E.det = 1 := by
      have hEt : E.transpose.BlockTriangular _root_.id := by
        intro a b hab
        have hlt : b < a := hab
        have hb : b ≠ Fin.last r := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last a))
        change E b a = 0
        dsimp only [E]
        rw [if_neg hb, if_neg (ne_of_lt hlt)]
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hEt]
      refine Finset.prod_eq_one fun a _ => ?_
      change E a a = 1
      dsimp only [E]
      by_cases ha : a = Fin.last r
      · rw [if_pos ha, dif_neg (by simp [ha])]
      · rw [if_neg ha, if_pos rfl]
    let P := E * M
    have hP_det : P.det = M.det := by rw [Matrix.det_mul, hE_det, one_mul]
    rw [show (Matrix.of fun a b => L a (Pi.single (col b) 1)) = M from rfl, ← hP_det]
    have hP_last_init : ∀ b : Fin r, P (Fin.last r) b.castSucc = 0 := by
      intro b
      have hcol : col b.castSucc = col₀ b := hcol_cast b
      change (∑ x : Fin (r + 1), E (Fin.last r) x * M x b.castSucc) = 0
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ x : Fin r, E (Fin.last r) x.castSucc * M x.castSucc b.castSucc) =
          ∑ x : Fin r, (-c x) * L x.castSucc (Pi.single (col₀ b) 1) :=
        Finset.sum_congr rfl fun x _ => by simp [E, M, hcol, x.isLt]
      have h2 : E (Fin.last r) (Fin.last r) * M (Fin.last r) b.castSucc =
          L (Fin.last r) (Pi.single (col₀ b) 1) := by simp [E, M, hcol]
      rw [h1, h2]
      have hv := hL'_van b
      simp only [L', FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hv
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination hv
    have hP_last_last : P (Fin.last r) (Fin.last r) = L' (Pi.single j 1) := by
      have hcol : col (Fin.last r) = j := hcol_last
      change (∑ x : Fin (r + 1), E (Fin.last r) x * M x (Fin.last r)) = L' (Pi.single j 1)
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ x : Fin r, E (Fin.last r) x.castSucc * M x.castSucc (Fin.last r)) =
          ∑ x : Fin r, (-c x) * L x.castSucc (Pi.single j 1) :=
        Finset.sum_congr rfl fun x _ => by simp [E, M, hcol, x.isLt]
      have h2 : E (Fin.last r) (Fin.last r) * M (Fin.last r) (Fin.last r) =
          L (Fin.last r) (Pi.single j 1) := by simp [E, M, hcol]
      rw [h1, h2]
      simp only [L', FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        neg_mul, Finset.sum_neg_distrib]
      ring
    have hP_init : ∀ a b : Fin r, P a.castSucc b.castSucc = M₀ a b := by
      intro a b
      have ha : a.castSucc ≠ Fin.last r := Fin.castSucc_ne_last a
      have hcol : col b.castSucc = col₀ b := hcol_cast b
      change (∑ x : Fin (r + 1), E a.castSucc x * M x b.castSucc) = M₀ a b
      rw [Finset.sum_eq_single a.castSucc]
      · simp [E, ha, M, M₀, hcol]
      · intro x _ hxa; simp [E, ha, Ne.symm hxa]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Matrix.det_transpose, Matrix.det_succ_column _ (Fin.last r)]
    have hsum_eq : (∑ i : Fin (r + 1),
        (-1 : ℂ) ^ (i.val + (Fin.last r).val) * P.transpose i (Fin.last r) *
        (P.transpose.submatrix i.succAbove (Fin.last r).succAbove).det) =
        (-1 : ℂ) ^ (r + r) * P (Fin.last r) (Fin.last r) * M₀.transpose.det := by
      rw [Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin r,
          (-1 : ℂ) ^ (i.castSucc.val + (Fin.last r).val) * P.transpose i.castSucc (Fin.last r) *
          (P.transpose.submatrix i.castSucc.succAbove (Fin.last r).succAbove).det = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [Matrix.transpose_apply, hP_last_init i]
      rw [h0, zero_add]
      have hsub : P.transpose.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
          M₀.transpose := by
        ext b a; simp [Fin.succAbove_last, Matrix.transpose_apply, hP_init a b]
      rw [hsub]
      simp [Fin.val_last, Matrix.transpose_apply]
    rw [hsum_eq, hP_last_last, Matrix.det_transpose]
    refine mul_ne_zero (mul_ne_zero ?_ hj) hdet₀
    exact pow_ne_zero _ (by norm_num)

/-- Conversely, a nonzero `s × s` evaluation determinant gives linear independence. -/
private lemma linearIndependent_of_cols_det_ne_zero {k s : ℕ}
    (L : Fin s → (CSpace k →L[ℂ] ℂ)) (col : Fin s → Fin k)
    (hdet : (Matrix.of fun a b => L a (Pi.single (col b) 1)).det ≠ 0) :
    LinearIndependent ℂ L := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin s) (Fin s) ℂ := fun a b => L a (Pi.single (col b) 1)
  have hmul : M.transpose.mulVec c = 0 := by
    ext b
    have h0 := congrArg (fun f : CSpace k →L[ℂ] ℂ => f (Pi.single (col b) 1)) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, zero_apply] at h0
    change (∑ x : Fin s, M x b * c x) = 0
    simpa [M, mul_comm] using h0
  have hu : IsUnit M.transpose.det :=
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdet)
  have hc0 : c = 0 := by
    calc c = (M.transpose⁻¹ * M.transpose).mulVec c := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = M.transpose⁻¹.mulVec (M.transpose.mulVec c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro a; exact congrFun hc0 a

/-- Extend an injection `f : Fin r ↪ Fin m` to a permutation `Equiv.Perm (Fin m)` matching `f` on
the first `r` elements. -/
private noncomputable def extendEmbToPerm {r m : ℕ} (hrm : r ≤ m) (f : Fin r ↪ Fin m) :
    {σ : Equiv.Perm (Fin m) // ∀ a : Fin r, σ ⟨a.val, lt_of_lt_of_le a.isLt hrm⟩ = f a} := by
  classical
  let s : Finset (Fin m) := Finset.univ.image f
  let t : Finset (Fin m) := Finset.univ.filter fun i : Fin m => r ≤ i.val
  have hscard : (sᶜ : Finset (Fin m)).card = m - r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
      Finset.card_univ, Fintype.card_fin]
  have htcard : t.card = m - r := by
    have heq : t = Finset.univ.image (fun j : Fin (m - r) => (⟨r + j.val, by omega⟩ : Fin m)) := by
      ext i; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  let rest : t ≃ (sᶜ : Finset (Fin m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, htcard, hscard])
  let toF : Fin m → Fin m := fun i =>
    if h : i.val < r then f ⟨i.val, h⟩
    else (rest ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩⟩).1
  have hinj : Function.Injective toF := by
    intro i₁ i₂ heq
    dsimp only [toF] at heq
    by_cases h₁ : i₁.val < r <;> by_cases h₂ : i₂.val < r
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hfin := f.injective heq
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hmem : (rest ⟨i₂, _⟩).1 ∈ s := heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
      exact absurd hmem (Finset.mem_compl.mp (rest _).2)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have hmem : (rest ⟨i₁, _⟩).1 ∈ s := heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
      exact absurd hmem (Finset.mem_compl.mp (rest _).2)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      have := rest.injective (Subtype.ext heq)
      exact congrArg Subtype.val this
  exact ⟨Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp hinj),
    fun a => by simp [toF, a.isLt]⟩

/-- Data of a constant-rank local chart for `g : ℂⁿ → ℂⁿ` of slice dimension `k ≤ n` and strict
sub-maximal rank `r < n`. -/
private structure RankChart (n : ℕ) (U : Set (CSpace n)) (g : CSpace n → CSpace n) where
  k : ℕ
  r : ℕ
  hrk : r ≤ k
  hkn : k ≤ n
  hrn : r < n
  ρ : ℝ
  hρ : 0 < ρ
  ι : LocalBihol n
  hι_src : ι.source = ball 0 ρ
  hι_tgt : ι.target ⊆ U
  Φ : LocalBihol n
  hmaps : ∀ u ∈ ball (0 : CSpace n) ρ, u ∈ sliceSet n k →
    g (ι.toFun u) ∈ Φ.source ∧
    ∀ j : Fin n, Φ.toFun (g (ι.toFun u)) j =
      if h : j.val < r then u ⟨j.val, lt_of_lt_of_le h (hrk.trans hkn)⟩ else 0

/-- Compact piece carried by a `RankChart`. -/
private def RankChart.compactSet {n : ℕ} {U : Set (CSpace n)} {g : CSpace n → CSpace n}
    (c : RankChart n U g) : Set (CSpace n) :=
  c.ι.toFun '' (closedBall 0 (c.ρ / 2) ∩ sliceSet n c.k)

private lemma RankChart.isCompact_compactSet {n : ℕ} {U : Set (CSpace n)} {g : CSpace n → CSpace n}
    (c : RankChart n U g) : IsCompact c.compactSet := by
  have hcl : IsClosed (sliceSet n c.k) := by
    have heq : sliceSet n c.k = ⋂ i : Fin n,
        if c.k ≤ i.val then (fun u : CSpace n => u i) ⁻¹' {0} else univ := by
      ext u; simp [sliceSet]
    rw [heq]
    refine isClosed_iInter fun i => ?_
    split_ifs
    · exact isClosed_singleton.preimage (continuous_apply i)
    · exact isClosed_univ
  have hK : IsCompact (closedBall (0 : CSpace n) (c.ρ / 2) ∩ sliceSet n c.k) :=
    (isCompact_closedBall 0 (c.ρ / 2)).inter_right hcl
  have hsub : closedBall (0 : CSpace n) (c.ρ / 2) ∩ sliceSet n c.k ⊆ c.ι.source := by
    rw [c.hι_src]
    exact inter_subset_left.trans (closedBall_subset_ball (half_lt_self c.hρ))
  exact hK.image_of_continuousOn (c.ι.diff_toFun.continuousOn.mono hsub)

private lemma RankChart.compactSet_subset_ball {n : ℕ} {U : Set (CSpace n)}
    {g : CSpace n → CSpace n} (c : RankChart n U g) :
    closedBall (0 : CSpace n) (c.ρ / 2) ∩ sliceSet n c.k ⊆ ball 0 c.ρ :=
  inter_subset_left.trans (closedBall_subset_ball (half_lt_self c.hρ))

/-- Holomorphic constant-rank stratification by strong induction on slice dimension `k ≤ n`:
whenever `g` restricted to a `k`-dimensional slice `ι(ball 0 ρ ∩ sliceSet n k)` has generic rank
`< n` (automatic if `k < n`, or if `det Dg ≡ 0` for `k = n`), that slice is covered by countably
many `RankChart.compactSet`s. -/
private lemma cover_slice_by_rankCharts {n : ℕ} {U : Set (CSpace n)} (hU : IsOpen U)
    {g : CSpace n → CSpace n} (hg : DifferentiableOn ℂ g U) :
    ∀ (k : ℕ), k ≤ n → ∀ (ι : LocalBihol n) (ρ : ℝ), 0 < ρ →
      ι.source = ball 0 ρ → ι.target ⊆ U →
      (k = n → ∀ z ∈ U, (jacMat g z).det = 0) →
      ∃ C : Set (RankChart n U g), C.Countable ∧
        ι.toFun '' (ball 0 ρ ∩ sliceSet n k) ⊆ ⋃ c ∈ C, c.compactSet := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn ι ρ hρ hι_src hι_tgt hdeg
    let emb : CSpace k → CSpace n := fun v i =>
      if h : i.val < k then v ⟨i.val, h⟩ else 0
    have hemb_diff : Differentiable ℂ emb := by
      rw [differentiable_pi]; intro i; dsimp only [emb]
      split_ifs
      · exact differentiable_apply _
      · exact differentiable_const 0
    have hemb_ball : ∀ v ∈ ball (0 : CSpace k) ρ, emb v ∈ ball (0 : CSpace n) ρ := by
      intro v hv
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ] at hv ⊢
      intro i; dsimp only [emb]; split_ifs with h
      · exact hv ⟨i.val, h⟩
      · simpa using hρ
    have hemb_slice : ∀ v : CSpace k, emb v ∈ sliceSet n k := by
      intro v i hi; simp [emb, not_lt.mpr hi]
    let γ : CSpace k → CSpace n := fun v => g (ι.toFun (emb v))
    have hγ_diff : DifferentiableOn ℂ γ (ball 0 ρ) := by
      refine hg.comp (ι.diff_toFun.comp hemb_diff.differentiableOn ?_) ?_
      · intro v hv; rw [hι_src]; exact hemb_ball v hv
      · intro v hv; exact hι_tgt (ι.mapsTo (by rw [hι_src]; exact hemb_ball v hv))
    -- Find maximal rank `r ≤ k` achieved by `Dγ` on `ball 0 ρ`.
    let hasRank : ℕ → Prop := fun r =>
      ∃ v ∈ ball (0 : CSpace k) ρ, ∃ row : Fin r ↪ Fin n,
        LinearIndependent ℂ (fun a : Fin r => fderiv ℂ (fun w => γ w (row a)) v)
    have hrank0 : hasRank 0 :=
      ⟨0, mem_ball_self hρ, ⟨Fin.elim0, fun a => Fin.elim0 a⟩, linearIndependent_empty_type⟩
    have hrank_le : ∀ r, hasRank r → r ≤ k := by
      rintro r ⟨v, _, row, hli⟩
      obtain ⟨col, _⟩ := exists_cols_det_ne_zero _ hli
      simpa using Fintype.card_le_of_injective col col.injective
    classical
    let rset : Finset ℕ := (Finset.range (k + 1)).filter hasRank
    have hrset_ne : rset.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hrank0⟩⟩
    let r : ℕ := rset.max' hrset_ne
    have hr_mem : r ∈ rset := Finset.max'_mem rset hrset_ne
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
    have hr_has : hasRank r := (Finset.mem_filter.mp hr_mem).2
    have hr_max : ∀ s, hasRank s → s ≤ r := fun s hs =>
      Finset.le_max' rset s
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrank_le s hs)), hs⟩)
    have hrn : r < n := by
      rcases lt_or_eq_of_le hkn with hlt | heq
      · exact lt_of_le_of_lt hrk hlt
      · rcases lt_or_eq_of_le hrk with hlt | hreq
        · exact heq ▸ hlt
        · exfalso
          have hrk_has : hasRank k := hreq ▸ hr_has
          rcases hrk_has with ⟨v, hv, row0, hli⟩
          obtain ⟨col0, hcdet⟩ := exists_cols_det_ne_zero _ hli
          have hk_eq : k = n := heq
          subst hk_eq
          have hemb_id : emb = _root_.id := by
            funext w i; simp [emb]
          have hγ_eq : γ = g ∘ ι.toFun := by ext w; simp [γ, hemb_id]
          have hv_src : v ∈ ι.source := by rw [hι_src]; exact hv
          have hzU : ι.toFun v ∈ U := hι_tgt (ι.mapsTo hv_src)
          have hchain : jacMat γ v = jacMat g (ι.toFun v) * jacMat ι.toFun v := by
            ext i j
            have hιd : DifferentiableAt ℂ ι.toFun v :=
              ι.diff_toFun.differentiableAt (ι.isOpen_source.mem_nhds hv_src)
            have hgd : DifferentiableAt ℂ g (ι.toFun v) :=
              hg.differentiableAt (hU.mem_nhds hzU)
            have h1 : (fderiv ℂ (g ∘ ι.toFun) v (Pi.single j 1)) i =
                ((jacMat g (ι.toFun v) * jacMat ι.toFun v).mulVec (Pi.single j 1)) i := by
              rw [fderiv_comp v hgd hιd, ContinuousLinearMap.comp_apply,
                fderiv_apply_eq_mulVec hιd, fderiv_apply_eq_mulVec hgd, Matrix.mulVec_mulVec]
            have h2 : fderiv ℂ (fun w => γ w i) v (Pi.single j 1) =
                (fderiv ℂ (g ∘ ι.toFun) v (Pi.single j 1)) i := by
              have hcd : DifferentiableAt ℂ (g ∘ ι.toFun) v := hgd.comp v hιd
              have hfn : (fun w => γ w i) = fun w => (g ∘ ι.toFun) w i :=
                funext fun w => congrFun (congrFun hγ_eq w) i
              rw [hfn, fderiv_pi fun l => (differentiableAt_pi.mp hcd) l]
              rfl
            have h3 : ((jacMat g (ι.toFun v) * jacMat ι.toFun v).mulVec (Pi.single j 1)) i =
                (jacMat g (ι.toFun v) * jacMat ι.toFun v) i j := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            exact (h2.trans h1).trans h3
          have hdetγ : (jacMat γ v).det = 0 := by
            rw [hchain, Matrix.det_mul, hdeg rfl _ hzU, zero_mul]
          let rowE : Equiv.Perm (Fin k) :=
            Equiv.ofBijective row0 ((Finite.injective_iff_bijective).mp row0.injective)
          let colE : Equiv.Perm (Fin k) :=
            Equiv.ofBijective col0 ((Finite.injective_iff_bijective).mp col0.injective)
          have hsub : ((jacMat γ v).submatrix rowE colE).det = 0 :=
            det_submatrix_perms_eq_zero (jacMat γ v) rowE colE hdetγ
          have hmat : (Matrix.of fun a b =>
              fderiv ℂ (fun w => γ w (row0 a)) v (Pi.single (col0 b) 1)) =
              (jacMat γ v).submatrix rowE colE := by
            ext a b; simp [jacMat, rowE, colE]
          exact hcdet (hmat ▸ hsub)
    rcases hr_has with ⟨vStar, hvStar, row, hliStar⟩
    obtain ⟨col, hμStar⟩ := exists_cols_det_ne_zero _ hliStar
    let μ : CSpace k → ℂ := fun v => ((jacMat γ v).submatrix row col).det
    have hμ_diff : DifferentiableOn ℂ μ (ball 0 ρ) :=
      differentiableOn_submatrix_det isOpen_ball hγ_diff row col
    -- Part 1: Cover the lower-rank locus `{v ∈ ball 0 ρ | μ v = 0}` using `ih (k - 1)`.
    have hsing : ∃ C₁ : Set (RankChart n U g), C₁.Countable ∧
        ι.toFun '' {u ∈ ball 0 ρ ∩ sliceSet n k |
          μ (fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) = 0} ⊆
          ⋃ c ∈ C₁, c.compactSet := by
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨∅, countable_empty, ?_⟩
        rintro _ ⟨u, ⟨_, hμ0⟩, rfl⟩
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrk
        have : IsEmpty (Fin r) := ⟨fun a => by have := a.isLt; omega⟩
        simp [μ] at hμ0
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        obtain ⟨T, hTcnt, hTspec, hTcov⟩ :=
          cover_zeroSet hk1 isOpen_ball (convex_ball 0 ρ).isPreconnected hμ_diff hvStar hμStar
        have hper_t : ∀ p : T, ∃ Cp : Set (RankChart n U g), Cp.Countable ∧
            ι.toFun '' {u ∈ ball 0 ρ ∩ sliceSet n k |
              (fun j : Fin k => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) ∈
                p.1.1.toFun '' (ball 0 p.1.2 ∩ sliceSet k (k - 1))} ⊆
              ⋃ c ∈ Cp, c.compactSet := by
          rintro ⟨⟨τ, ρ'⟩, hpT⟩
          obtain ⟨hρ', hτ_src, hτ_tgt⟩ := hTspec _ hpT
          let τext := τ.extendId hkn ρ
          let ι' := τext.trans ι
          have hsub_src : ∀ w ∈ ball (0 : CSpace k) ρ', emb w ∈ ι'.source := by
            intro w hw
            refine ⟨⟨?_, fun i hi => by simp [emb, not_lt.mpr hi, hρ]⟩, ?_⟩
            · rw [mem_preimage, hτ_src]
              convert hw using 1; ext j; simp [emb, j.isLt]
            · rw [mem_preimage, hι_src, mem_ball, dist_zero_right, pi_norm_lt_iff hρ]
              intro i
              dsimp only [τext, LocalBihol.extendId]
              split_ifs with h
              · have htw : τ.toFun w ∈ ball (0 : CSpace k) ρ := by
                  apply hτ_tgt; apply τ.mapsTo; rw [hτ_src]; exact hw
                have hpeq : (fun j : Fin k => emb w ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) = w := by
                  ext j; simp [emb, j.isLt]
                rw [hpeq]
                exact (pi_norm_lt_iff hρ).mp (mem_ball_zero_iff.mp htw) ⟨i.val, h⟩
              · simp [emb, h, hρ]
          let S' : Set (CSpace n) :=
            {u ∈ ball 0 ρ' ∩ sliceSet n (k - 1) |
              emb (fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) = u}
          have hball_at : ∀ u : S', ∃ δ > 0, ball u.1 δ ⊆ ι'.source := by
            rintro ⟨u, ⟨huρ', _⟩, hueq⟩
            have hu_in : u ∈ ι'.source := by
              rw [← hueq]
              refine hsub_src (fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) ?_
              rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ'] at huρ' ⊢
              intro j; exact huρ' ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
            exact Metric.isOpen_iff.mp ι'.isOpen_source u hu_in
          choose δ hδ hδsub using hball_at
          obtain ⟨cs, hcs, hcscov⟩ := countable_subcover (fun u : S' => ball u.1 (δ u))
            (fun _ => isOpen_ball)
            (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hδ ⟨u, hu⟩)⟩)
          have hper_s : ∀ u : cs, ∃ Cu : Set (RankChart n U g), Cu.Countable ∧
              ι'.toFun '' (ball u.1.1 (δ u.1) ∩ sliceSet n (k - 1)) ⊆ ⋃ c ∈ Cu, c.compactSet := by
            rintro ⟨s₀, _⟩
            have husl : s₀.1 ∈ sliceSet n (k - 1) := s₀.2.1.2
            let tr : LocalBihol n :=
              { toFun := fun z => z + s₀.1
                invFun := fun z => z - s₀.1
                source := ball 0 (δ s₀)
                target := ball s₀.1 (δ s₀)
                isOpen_source := isOpen_ball
                isOpen_target := isOpen_ball
                mapsTo := fun z hz => by simpa [mem_ball, dist_eq_norm] using hz
                inv_mapsTo := fun z hz => by simpa [mem_ball, dist_eq_norm] using hz
                left_inv := fun z _ => add_sub_cancel_right z s₀.1
                right_inv := fun z _ => sub_add_cancel z s₀.1
                diff_toFun := (differentiable_id.add_const s₀.1).differentiableOn
                diff_invFun := (differentiable_id.sub_const s₀.1).differentiableOn }
            let ι'' := tr.trans ι'
            have hsrc'' : ι''.source = ball 0 (δ s₀) := by
              ext z; simp only [ι'', LocalBihol.trans, tr, mem_inter_iff, mem_preimage,
                and_iff_left_iff_imp]
              intro hz; exact hδsub s₀ (by simpa [mem_ball, dist_eq_norm] using hz)
            have htgt'' : ι''.target ⊆ U :=
              inter_subset_left.trans (inter_subset_left.trans hι_tgt)
            obtain ⟨Cu, hCu, hCucov⟩ := ih (k - 1) (by omega) (by omega) ι'' (δ s₀)
              (hδ s₀) hsrc'' htgt'' (fun h => absurd h (by omega))
            refine ⟨Cu, hCu, ?_⟩
            rintro _ ⟨y, ⟨hyb, hysl⟩, rfl⟩
            apply hCucov
            refine ⟨y - s₀.1, ⟨by simpa [mem_ball, dist_eq_norm] using hyb, fun i hi => ?_⟩, ?_⟩
            · simp [hysl i hi, husl i hi]
            · simp [ι'', LocalBihol.trans, tr]
          choose Cu hCu using hper_s
          have : Countable cs := hcs.to_subtype
          refine ⟨⋃ u : cs, Cu u, Set.countable_iUnion fun u => (hCu u).1, ?_⟩
          rintro _ ⟨u, ⟨⟨huρ, husl⟩, w, ⟨hwρ', hwsl⟩, hw_eq⟩, rfl⟩
          have hewS : emb w ∈ S' := by
            refine ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
            · rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ'] at hwρ' ⊢
              intro i; dsimp only [emb]; split_ifs with h
              · exact hwρ' ⟨i.val, h⟩
              · simpa using hρ'
            · dsimp only [emb]; split_ifs with h
              · exact hwsl ⟨i.val, h⟩ hi
              · rfl
            · ext i; dsimp only [emb]; split_ifs with h <;> rfl
          have hu_eq : ι.toFun u = ι'.toFun (emb w) := by
            dsimp only [ι', LocalBihol.trans, Function.comp_apply]
            congr 1
            ext i
            dsimp only [τext, LocalBihol.extendId]
            split_ifs with h
            · have hpeq : (fun j : Fin k => emb w ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) = w := by
                ext j; simp [emb, j.isLt]
              rw [hpeq]
              exact (congrFun hw_eq ⟨i.val, h⟩).symm
            · simp [emb, h, husl i (not_lt.mp h)]
          rw [hu_eq]
          rcases mem_iUnion₂.mp (hcscov hewS) with ⟨s, hsc, hsb⟩
          have hmem := (hCu ⟨s, hsc⟩).2 ⟨emb w, ⟨hsb, hewS.1.2⟩, rfl⟩
          rcases mem_iUnion₂.mp hmem with ⟨c, hcc, hxc⟩
          exact mem_iUnion₂.mpr ⟨c, mem_iUnion.mpr ⟨⟨s, hsc⟩, hcc⟩, hxc⟩
        choose Cp hCp using hper_t
        have : Countable T := hTcnt.to_subtype
        refine ⟨⋃ p : T, Cp p, Set.countable_iUnion fun p => (hCp p).1, ?_⟩
        rintro _ ⟨u, ⟨⟨huρ, husl⟩, hμ0⟩, rfl⟩
        let pu : CSpace k := fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
        have hpu_ball : pu ∈ ball 0 ρ := by
          rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ] at huρ ⊢
          intro j; exact huρ ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
        rcases mem_iUnion₂.mp (hTcov ⟨hpu_ball, hμ0⟩) with ⟨p, hpT, hpu_in⟩
        have hmem := (hCp ⟨p, hpT⟩).2 ⟨u, ⟨⟨huρ, husl⟩, hpu_in⟩, rfl⟩
        rcases mem_iUnion₂.mp hmem with ⟨c, hcc, hxc⟩
        exact mem_iUnion₂.mpr ⟨c, mem_iUnion.mpr ⟨⟨p, hpT⟩, hcc⟩, hxc⟩
    -- Part 2: Cover the regular maximal-rank locus `{v ∈ ball 0 ρ | μ v ≠ 0}` by `RankChart`s.
    let Ureg : Set (CSpace k) := {v ∈ ball 0 ρ | μ v ≠ 0}
    obtain ⟨σ_row, hσ_row⟩ := extendEmbToPerm (le_of_lt hrn) row
    obtain ⟨σ_col, hσ_col⟩ := extendEmbToPerm hrk col
    have hreg_chart : ∀ v : Ureg, ∃ c : RankChart n U g,
        ι.toFun (emb v.1) ∈ c.compactSet ∧
        ∃ O : Set (CSpace k), IsOpen O ∧ v.1 ∈ O ∧
          ∀ w ∈ O, ι.toFun (emb w) ∈ c.compactSet := by
      rintro ⟨v₀, hv₀, hμv₀⟩
      -- Source coordinate straightening `α : ℂᵏ → ℂᵏ` near `v₀`.
      let α : CSpace k → CSpace k := fun v j =>
        if h : j.val < r then γ v (row ⟨j.val, h⟩) - γ v₀ (row ⟨j.val, h⟩)
        else v (σ_col j) - v₀ (σ_col j)
      have hα_diff : DifferentiableOn ℂ α (ball 0 ρ) := by
        rw [differentiableOn_pi]; intro j; dsimp only [α]
        split_ifs with h
        · exact (((ContinuousLinearMap.proj (row ⟨j.val, h⟩)).differentiable.comp_differentiableOn
            hγ_diff).sub_const _)
        · exact ((differentiable_apply (σ_col j)).sub_const _).differentiableOn
      have hα0 : α v₀ = 0 := by
        ext j; dsimp only [α]; split_ifs <;> simp
      have hα_det : (jacMat α v₀).det ≠ 0 := by
        let M : Matrix (Fin k) (Fin k) ℂ := fun a b => jacMat α v₀ a (σ_col b)
        -- Block upper-triangular: for `a ≥ r, b < a`, `M a b = 0`, and for `a ≥ r`, `M a a = 1`;
        -- top-left `r × r` block is `(jacMat γ v₀).submatrix row col`, whose det is `μ v₀ ≠ 0`.
        have hM_bot : ∀ (a b : Fin k), r ≤ a.val → M a b = if a = b then 1 else 0 := by
          intro a b ha
          have hda : HasFDerivAt (fun v : CSpace k => v (σ_col a) - v₀ (σ_col a))
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (σ_col a)) v₀ :=
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
              (σ_col a)).hasFDerivAt).sub_const (v₀ (σ_col a))
          simp [M, jacMat, α, not_lt.mpr ha, hda.fderiv, Pi.single_apply, σ_col.injective.eq_iff]
        have hM_top : ∀ a b : Fin r,
            M ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩ ⟨b.val, lt_of_lt_of_le b.isLt hrk⟩ =
              jacMat γ v₀ (row a) (col b) := by
          intro a b
          have h1 : σ_col ⟨b.val, lt_of_lt_of_le b.isLt hrk⟩ = col b := hσ_col b
          have hγa : DifferentiableAt ℂ (fun v => γ v (row a)) v₀ :=
            ((differentiableAt_pi.mp (hγ_diff.differentiableAt (isOpen_ball.mem_nhds hv₀))) (row a))
          have hsub : fderiv ℂ (fun v => γ v (row a) - γ v₀ (row a)) v₀ =
              fderiv ℂ (fun v => γ v (row a)) v₀ :=
            (hγa.hasFDerivAt.sub_const _).fderiv
          simp [M, jacMat, α, a.isLt, h1, hsub]
        -- Compute `M.det = μ v₀` by splitting `Fin k` at `r`.
        have hM_det : M.det = μ v₀ := by
          simp only [Matrix.det_apply', μ, Matrix.submatrix_apply]
          -- Only permutations `τ` fixing every `a` with `r ≤ a.val` contribute.
          let embedPerm : Equiv.Perm (Fin r) → Equiv.Perm (Fin k) := fun π =>
            { toFun := fun a =>
                if h : a.val < r then ⟨(π ⟨a.val, h⟩).val, lt_of_lt_of_le (π _).isLt hrk⟩ else a
              invFun := fun a =>
                if h : a.val < r then ⟨(π.symm ⟨a.val, h⟩).val, lt_of_lt_of_le (π.symm _).isLt hrk⟩
                else a
              left_inv := fun a => by
                by_cases h : a.val < r
                · simp [h, (π ⟨a.val, h⟩).isLt]
                · simp [h]
              right_inv := fun a => by
                by_cases h : a.val < r
                · simp [h, (π.symm ⟨a.val, h⟩).isLt]
                · simp [h] }
          have hsign : ∀ π : Equiv.Perm (Fin r),
              Equiv.Perm.sign (embedPerm π) = Equiv.Perm.sign π := by
            intro π
            refine Equiv.Perm.swap_induction_on π (by
              have : embedPerm 1 = 1 := by ext a; simp [embedPerm]
              simp [this]) ?_
            intro π' x y hxy hih
            let xk : Fin k := ⟨x.val, lt_of_lt_of_le x.isLt hrk⟩
            let yk : Fin k := ⟨y.val, lt_of_lt_of_le y.isLt hrk⟩
            have hxy' : xk ≠ yk :=
              fun hc => hxy (Fin.ext (by simpa [xk, yk] using congrArg Fin.val hc))
            have heq : embedPerm (Equiv.swap x y * π') = Equiv.swap xk yk * embedPerm π' := by
              ext a
              by_cases h : a.val < r
              · change (if h' : a.val < r then
                    (⟨((Equiv.swap x y * π') ⟨a.val, h'⟩).val,
                      lt_of_lt_of_le ((Equiv.swap x y * π') ⟨a.val, h'⟩).isLt hrk⟩ : Fin k)
                    else a).val =
                  (Equiv.swap xk yk (if h' : a.val < r then
                    ⟨(π' ⟨a.val, h'⟩).val, lt_of_lt_of_le (π' ⟨a.val, h'⟩).isLt hrk⟩ else a)).val
                simp only [h, ↓reduceDIte, Equiv.Perm.mul_apply]
                by_cases h1 : π' ⟨a.val, h⟩ = x
                · have h1k : (⟨(π' ⟨a.val, h⟩).val,
                      lt_of_lt_of_le (π' ⟨a.val, h⟩).isLt hrk⟩ : Fin k) = xk :=
                    Fin.ext (by simp [xk, h1])
                  rw [h1k, h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
                · by_cases h2 : π' ⟨a.val, h⟩ = y
                  · have h2k : (⟨(π' ⟨a.val, h⟩).val,
                        lt_of_lt_of_le (π' ⟨a.val, h⟩).isLt hrk⟩ : Fin k) = yk :=
                      Fin.ext (by simp [yk, h2])
                    rw [h2k, h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
                  · have h1' :
                        (⟨(π' ⟨a.val, h⟩).val, lt_of_lt_of_le (π' _).isLt hrk⟩ : Fin k) ≠ xk :=
                      fun hc => h1 (Fin.ext (by simpa [xk] using congrArg Fin.val hc))
                    have h2' :
                        (⟨(π' ⟨a.val, h⟩).val, lt_of_lt_of_le (π' _).isLt hrk⟩ : Fin k) ≠ yk :=
                      fun hc => h2 (Fin.ext (by simpa [yk] using congrArg Fin.val hc))
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
              · have h1 : a ≠ xk := fun hc => h (hc ▸ x.isLt)
                have h2 : a ≠ yk := fun hc => h (hc ▸ y.isLt)
                change (if h' : a.val < r then
                    (⟨((Equiv.swap x y * π') ⟨a.val, h'⟩).val,
                      lt_of_lt_of_le ((Equiv.swap x y * π') ⟨a.val, h'⟩).isLt hrk⟩ : Fin k)
                    else a).val =
                  (Equiv.swap xk yk (if h' : a.val < r then
                    ⟨(π' ⟨a.val, h'⟩).val, lt_of_lt_of_le (π' ⟨a.val, h'⟩).isLt hrk⟩ else a)).val
                simp only [h, ↓reduceDIte, Equiv.swap_apply_of_ne_of_ne h1 h2]
            rw [heq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy,
              Equiv.Perm.sign_swap hxy', hih]
          have hemb_inj : Function.Injective embedPerm := by
            intro π₁ π₂ heq
            ext a
            have := congrArg
              (fun τ : Equiv.Perm (Fin k) => τ ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩) heq
            simpa [embedPerm, a.isLt, Fin.ext_iff] using this
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embedPerm)),
            Finset.sum_image fun π₁ _ π₂ _ h => hemb_inj h]
          · refine Finset.sum_congr rfl fun π _ => ?_
            rw [hsign π]
            congr 1
            let idxEmb : Fin r → Fin k := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩
            have hidx_inj : Function.Injective idxEmb :=
              fun a₁ a₂ h => Fin.ext (by simpa [idxEmb] using congrArg Fin.val h)
            rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image idxEmb)),
              Finset.prod_image fun a₁ _ a₂ _ h => hidx_inj h]
            · refine Finset.prod_congr rfl fun a _ => ?_
              have happ : embedPerm π (idxEmb a) =
                  ⟨(π a).val, lt_of_lt_of_le (π a).isLt hrk⟩ := by
                simp [embedPerm, idxEmb, a.isLt]
              rw [happ]; exact hM_top (π a) a
            · intro x _ hx
              rw [Finset.mem_image] at hx; push Not at hx
              have hge : r ≤ x.val := by
                by_contra hlt
                exact hx ⟨x.val, lt_of_not_ge hlt⟩ (Finset.mem_univ _) rfl
              have hfix : embedPerm π x = x := by simp [embedPerm, not_lt.mpr hge]
              rw [hfix, hM_bot x x hge]; simp
          · intro τ _ hne
            rw [Finset.mem_image] at hne
            push Not at hne
            have hex : ∃ b : Fin k, r ≤ (τ b).val ∧ τ b ≠ b := by
              by_contra hall
              push Not at hall
              have hlt_inv : ∀ b : Fin k, b.val < r → (τ b).val < r := by
                intro b hb
                by_contra hge
                have hfb : τ b = b := hall b (not_lt.mp hge)
                rw [hfb] at hge
                exact hge hb
              let fπ : Fin r → Fin r := fun a =>
                ⟨(τ ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩).val, hlt_inv _ a.isLt⟩
              have hfπ_inj : Function.Injective fπ := by
                intro a₁ a₂ h
                have := τ.injective (Fin.ext (by simpa [fπ] using congrArg Fin.val h))
                exact Fin.ext (by simpa using congrArg Fin.val this)
              let π : Equiv.Perm (Fin r) :=
                Equiv.ofBijective fπ ((Finite.injective_iff_bijective).mp hfπ_inj)
              refine hne π (Finset.mem_univ _) ?_
              ext b
              by_cases hb : b.val < r
              · simp [embedPerm, hb, π, fπ]
              · have hge : r ≤ (τ b).val := by
                  by_contra hlt
                  have hlt' : (τ b).val < r := lt_of_not_ge hlt
                  obtain ⟨a, ha⟩ := ((Finite.injective_iff_bijective).mp hfπ_inj).2
                    ⟨(τ b).val, hlt'⟩
                  have := τ.injective (Fin.ext (by simpa [fπ] using congrArg Fin.val ha))
                  exact hb (this ▸ a.isLt)
                simp [embedPerm, hb, hall b hge]
            rcases hex with ⟨b, hge, hneb⟩
            suffices (∏ x : Fin k, M (τ x) x) = 0 by simp [this]
            exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hM_bot (τ b) b hge, hneb])
        have hperm : M.det = ((Equiv.Perm.sign σ_col : ℤ) : ℂ) * (jacMat α v₀).det :=
          det_perm_cols (jacMat α v₀) σ_col
        intro h0
        apply hμv₀
        rw [← hM_det, hperm, h0, mul_zero]
      obtain ⟨eα, heα_fun, hv₀_src, heα_sub, h0_tgt⟩ :=
        exists_localBihol_of_det_ne_zero isOpen_ball hα_diff hv₀ hα_det
      rw [hα0] at h0_tgt
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp eα.isOpen_target 0 h0_tgt
      let β := eα.symm.restrSource (ball 0 δ₁) isOpen_ball hδ₁_sub
      -- `γTil = γ ∘ β.toFun` satisfies `γTil w (row a) = γ v₀ (row a) + w a`, and its remaining
      -- coordinates depend only on `(w_0, …, w_{r-1})` by maximality of `r`.
      let γTil : CSpace k → CSpace n := γ ∘ β.toFun
      have hβ_ball : ∀ w ∈ ball (0 : CSpace k) δ₁, β.toFun w ∈ ball 0 ρ :=
        fun w hw => heα_sub (eα.inv_mapsTo (hδ₁_sub hw))
      have hγTil_diff : DifferentiableOn ℂ γTil (ball 0 δ₁) :=
        hγ_diff.comp β.diff_toFun hβ_ball
      have hγTil_row : ∀ w ∈ ball (0 : CSpace k) δ₁, ∀ a : Fin r,
          γTil w (row a) = γ v₀ (row a) + w ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩ := by
        intro w hw a
        have hright : α (β.toFun w) = w := by
          rw [← heα_fun]; exact eα.right_inv w (hδ₁_sub hw)
        have ha := congrFun hright ⟨a.val, lt_of_lt_of_le a.isLt hrk⟩
        simp only [α, a.isLt, ↓reduceDIte] at ha
        dsimp only [γTil, Function.comp_apply]; linear_combination ha
      have hγTil_indep : ∀ w ∈ ball (0 : CSpace k) δ₁, ∀ i : Fin n,
          γTil w i = γTil (fun j : Fin k => if j.val < r then w j else 0) i := by
        intro w hw i
        by_cases hi : i ∈ Set.range row
        · rcases hi with ⟨a, rfl⟩
          have hw0 : (fun j : Fin k => if j.val < r then w j else 0) ∈ ball (0 : CSpace k) δ₁ := by
            rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁] at hw ⊢
            intro j; split_ifs
            · exact hw j
            · simpa using hδ₁
          rw [hγTil_row w hw a, hγTil_row _ hw0 a]
          simp [a.isLt]
        · -- Show `∂_s γTil_i (u) = 0` for all `u ∈ ball 0 δ₁` and all `s ≥ r`.
          have hpart : ∀ u ∈ ball (0 : CSpace k) δ₁, ∀ s : Fin k, r ≤ s.val →
              fderiv ℂ (fun z => γTil z i) u (Pi.single s 1) = 0 := by
            intro u hu s hs
            by_contra hne0
            let rowFun' : Fin (r + 1) → Fin n := Fin.snoc (row : Fin r → Fin n) i
            have hrow'_cast : ∀ b : Fin r, rowFun' b.castSucc = row b :=
              fun b => by simp [rowFun']
            have hrow'_last : rowFun' (Fin.last r) = i := by simp [rowFun']
            let row' : Fin (r + 1) ↪ Fin n :=
              ⟨rowFun', fun a₁ a₂ => by
                refine Fin.lastCases ?_ (fun b₁ => ?_) a₁ <;>
                  refine Fin.lastCases ?_ (fun b₂ => ?_) a₂ <;> intro heq
                · rfl
                · rw [hrow'_last, hrow'_cast] at heq
                  exact absurd heq.symm (fun h => hi ⟨b₂, h⟩)
                · rw [hrow'_cast, hrow'_last] at heq
                  exact absurd heq (fun h => hi ⟨b₁, h⟩)
                · rw [hrow'_cast, hrow'_cast] at heq
                  exact congrArg Fin.castSucc (row.injective heq)⟩
            let col' : Fin (r + 1) → Fin k :=
              Fin.snoc (fun a : Fin r => (⟨a.val, lt_of_lt_of_le a.isLt hrk⟩ : Fin k)) s
            have hcol'_cast : ∀ b : Fin r, col' b.castSucc = ⟨b.val, lt_of_lt_of_le b.isLt hrk⟩ :=
              fun b => by simp [col']
            have hcol'_last : col' (Fin.last r) = s := by simp [col']
            let Ltil : Fin (r + 1) → (CSpace k →L[ℂ] ℂ) :=
              fun a => fderiv ℂ (fun z => γTil z (row' a)) u
            let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
              fun a b => Ltil a (Pi.single (col' b) 1)
            have hM'_lt : ∀ a b : Fin (r + 1), a < b → M' a b = 0 := by
              intro a b hab
              have ha : a.val < r := by omega
              let a₀ : Fin r := ⟨a.val, ha⟩
              have ha_eq : a = a₀.castSucc := Fin.ext rfl
              let ja₀ : Fin k := ⟨a₀.val, lt_of_lt_of_le a₀.isLt hrk⟩
              have hcongr : (fun z => γTil z (row a₀)) =ᶠ[𝓝 u]
                  fun z : CSpace k => γ v₀ (row a₀) + z ja₀ :=
                eventually_of_mem (isOpen_ball.mem_nhds hu) fun z hz => hγTil_row z hz a₀
              have hfd : fderiv ℂ (fun z => γTil z (row a₀)) u =
                  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) ja₀ := by
                rw [hcongr.fderiv_eq]
                exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
                  ja₀).hasFDerivAt).const_add (γ v₀ (row a₀))).fderiv
              have hne_col : col' b ≠ ja₀ := by
                revert hab
                refine Fin.lastCases ?_ (fun b₀ => ?_) b <;> intro hab
                · rw [hcol'_last]; intro hc
                  have := congrArg Fin.val hc; dsimp [ja₀] at this; omega
                · rw [hcol'_cast]; intro hc
                  have hval : b₀.val = a₀.val := by simpa [ja₀] using congrArg Fin.val hc
                  have hlt : a.val < b₀.val := Fin.lt_def.mp hab
                  dsimp [a₀] at hval; omega
              have hrow_a : row' a = row a₀ := by rw [ha_eq]; exact hrow'_cast a₀
              change Ltil a (Pi.single (col' b) 1) = 0
              simp only [Ltil, hrow_a, hfd, ContinuousLinearMap.proj_apply]
              exact Pi.single_eq_of_ne' hne_col 1
            have hM'_det : M'.det ≠ 0 := by
              have hM't : M'.transpose.BlockTriangular _root_.id :=
                fun a b hab => hM'_lt b a hab
              rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hM't]
              refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
              refine Fin.lastCases ?_ (fun a₀ => ?_) a
              · change fderiv ℂ (fun z => γTil z (rowFun' (Fin.last r))) u
                    (Pi.single (col' (Fin.last r)) 1) ≠ 0
                rwa [hrow'_last, hcol'_last]
              · let ja₀ : Fin k := ⟨a₀.val, lt_of_lt_of_le a₀.isLt hrk⟩
                have hcongr : (fun z => γTil z (row a₀)) =ᶠ[𝓝 u]
                    fun z : CSpace k => γ v₀ (row a₀) + z ja₀ :=
                  eventually_of_mem (isOpen_ball.mem_nhds hu) fun z hz => hγTil_row z hz a₀
                have hfd : fderiv ℂ (fun z => γTil z (row a₀)) u =
                    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) ja₀ := by
                  rw [hcongr.fderiv_eq]
                  exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ)
                    ja₀).hasFDerivAt).const_add (γ v₀ (row a₀))).fderiv
                change fderiv ℂ (fun z => γTil z (rowFun' a₀.castSucc)) u
                    (Pi.single (col' a₀.castSucc) 1) ≠ 0
                rw [hrow'_cast, hcol'_cast, hfd]
                simp [ja₀]
            have hliTil : LinearIndependent ℂ Ltil :=
              linearIndependent_of_cols_det_ne_zero Ltil col' hM'_det
            -- Pull back to `L` at `β.toFun u ∈ ball 0 ρ` via `β.invFun = eα.toFun`.
            have hli : LinearIndependent ℂ
                (fun a : Fin (r + 1) => fderiv ℂ (fun z => γ z (row' a)) (β.toFun u)) := by
              rw [Fintype.linearIndependent_iff] at hliTil ⊢
              intro c hc
              apply hliTil c
              ext z
              have hβd : DifferentiableAt ℂ β.toFun u :=
                β.diff_toFun.differentiableAt (isOpen_ball.mem_nhds hu)
              have hchain_a : ∀ a : Fin (r + 1),
                  Ltil a =
                    (fderiv ℂ (fun x => γ x (row' a)) (β.toFun u)).comp (fderiv ℂ β.toFun u) := by
                intro a
                have hgd : DifferentiableAt ℂ (fun x => γ x (row' a)) (β.toFun u) :=
                  (differentiableAt_pi.mp (hγ_diff.differentiableAt
                    (isOpen_ball.mem_nhds (hβ_ball u hu)))) (row' a)
                exact fderiv_comp u hgd hβd
              have := congrArg (fun f : CSpace k →L[ℂ] ℂ => f (fderiv ℂ β.toFun u z)) hc
              simpa [hchain_a] using this
            exact absurd (hr_max (r + 1) ⟨β.toFun u, hβ_ball u hu, row', hli⟩) (by omega)
          -- Differentiate along the segment from `w₀` to `w` in `ball 0 δ₁`.
          let w₀ : CSpace k := fun j => if j.val < r then w j else 0
          have hw₀ : w₀ ∈ ball 0 δ₁ := by
            rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁] at hw ⊢
            intro j; dsimp only [w₀]; split_ifs
            · exact hw j
            · simpa using hδ₁
          let seg : ℝ → CSpace k := fun t => w₀ + (t : ℂ) • (w - w₀)
          have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ ball 0 δ₁ := by
            intro t ⟨ht0, ht1⟩
            have heq : seg t = (1 - t) • w₀ + t • w := by
              ext j; simp [seg, Complex.real_smul]; ring
            rw [heq]
            exact (convex_ball 0 δ₁) hw₀ hw (by linarith) ht0 (by linarith)
          have hderiv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => γTil (seg s) i) 0 t := by
            intro t ht
            have hd1 :
                HasFDerivAt (fun z => γTil z i) (fderiv ℂ (fun z => γTil z i) (seg t)) (seg t) :=
              ((differentiableAt_pi.mp (hγTil_diff.differentiableAt
                (isOpen_ball.mem_nhds (hseg_in t ht)))) i).hasFDerivAt
            have hd2 : HasDerivAt seg (w - w₀) t := by
              have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
              simpa [seg] using (hc.smul_const (w - w₀)).const_add w₀
            have hcomp := (hd1.restrictScalars ℝ).comp_hasDerivAt t hd2
            have hval0 : (fderiv ℂ (fun z => γTil z i) (seg t)) (w - w₀) = 0 := by
              have hdiff_vec : w - w₀ = ∑ s : Fin k, (w s - w₀ s) • (Pi.single s 1 : CSpace k) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hdiff_vec, map_sum]
              refine Finset.sum_eq_zero fun s _ => ?_
              by_cases hs : s.val < r
              · simp [w₀, hs]
              · simp [map_smul, hpart (seg t) (hseg_in t ht) s (not_lt.mp hs)]
            exact hval0 ▸ hcomp
          have hconst : γTil (seg 1) i = γTil (seg 0) i :=
            Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)
              (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
                  (hderiv0 t ht).differentiableAt, (hderiv0 t ht).hasFDerivAt.fderiv]
                ext; simp)
              (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
          simpa [seg, w₀] using hconst
      -- Explicit global target chart `Φ : ℂⁿ → ℂⁿ` on `{y | ∀ a : Fin r, ‖y (row a) - c_a‖ < δ₁}`.
      let trunc : CSpace n → CSpace k := fun y j =>
        if h : j.val < r then y (row ⟨j.val, h⟩) - γ v₀ (row ⟨j.val, h⟩) else 0
      have htrunc_diff : Differentiable ℂ trunc := by
        rw [differentiable_pi]; intro j; dsimp only [trunc]
        split_ifs with h
        · exact (differentiable_apply (row ⟨j.val, h⟩)).sub_const _
        · exact differentiable_const 0
      let VΦ : Set (CSpace n) := {y | ∀ a : Fin r, ‖y (row a) - γ v₀ (row a)‖ < δ₁}
      have hVΦ_open : IsOpen VΦ := by
        have heq : VΦ = ⋂ a : Fin r,
            (fun y : CSpace n => y (row a) - γ v₀ (row a)) ⁻¹' ball 0 δ₁ := by
          ext y; simp [VΦ, mem_ball, dist_zero_right]
        rw [heq]
        exact isOpen_iInter_of_finite fun a =>
          isOpen_ball.preimage ((continuous_apply (row a)).sub continuous_const)
      have htrunc_in : ∀ y ∈ VΦ, trunc y ∈ ball 0 δ₁ := by
        intro y hy
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁]
        intro j; dsimp only [trunc]; split_ifs with h
        · exact hy ⟨j.val, h⟩
        · simpa using hδ₁
      let Φfun : CSpace n → CSpace n := fun y j =>
        if h : j.val < r then y (row ⟨j.val, h⟩) - γ v₀ (row ⟨j.val, h⟩)
        else y (σ_row j) - γTil (trunc y) (σ_row j)
      let TΦ : Set (CSpace n) :=
        {t | ∀ a : Fin r, ‖t ⟨a.val, lt_of_lt_of_le a.isLt (le_of_lt hrn)⟩‖ < δ₁}
      have hTΦ_open : IsOpen TΦ := by
        have heq : TΦ = ⋂ a : Fin r,
            (fun t : CSpace n =>
              t ⟨a.val, lt_of_lt_of_le a.isLt (le_of_lt hrn)⟩) ⁻¹' ball 0 δ₁ := by
          ext t; simp [TΦ, mem_ball, dist_zero_right]
        rw [heq]
        exact isOpen_iInter_of_finite fun a => isOpen_ball.preimage
          (continuous_apply (⟨a.val, lt_of_lt_of_le a.isLt (le_of_lt hrn)⟩ : Fin n))
      let trT : CSpace n → CSpace k := fun t j =>
        if h : j.val < r then t ⟨j.val, lt_of_lt_of_le h (le_of_lt hrn)⟩ else 0
      have htrT_diff : Differentiable ℂ trT := by
        rw [differentiable_pi]; intro j; dsimp only [trT]
        split_ifs with h
        · exact differentiable_apply _
        · exact differentiable_const 0
      have htrT_in : ∀ t ∈ TΦ, trT t ∈ ball 0 δ₁ := by
        intro t ht
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁]
        intro j; dsimp only [trT]; split_ifs with h
        · exact ht ⟨j.val, h⟩
        · simpa using hδ₁
      let Φinv : CSpace n → CSpace n := fun t i =>
        let j := σ_row.symm i
        if h : j.val < r then t j + γ v₀ (row ⟨j.val, h⟩)
        else t j + γTil (trT t) i
      let Φ : LocalBihol n :=
        { toFun := Φfun
          invFun := Φinv
          source := VΦ
          target := TΦ
          isOpen_source := hVΦ_open
          isOpen_target := hTΦ_open
          mapsTo := fun y hy a => by simp [Φfun, a.isLt, hy a]
          inv_mapsTo := fun t ht a => by
            have hsym : σ_row.symm (row a) = ⟨a.val, lt_of_lt_of_le a.isLt (le_of_lt hrn)⟩ := by
              rw [← hσ_row a, σ_row.symm_apply_apply]
            simp [Φinv, hsym, a.isLt, ht a]
          left_inv := fun y hy => by
            have htr_eq : trT (Φfun y) = trunc y := by
              ext j; dsimp only [trT, trunc]; split_ifs with h
              · simp [Φfun, h]
              · rfl
            ext i; dsimp only [Φinv]
            split_ifs with h
            · have hi : row ⟨(σ_row.symm i).val, h⟩ = i := by
                rw [← hσ_row ⟨(σ_row.symm i).val, h⟩]; simp
              simp [Φfun, h, hi]
            · simp [Φfun, h, htr_eq]
          right_inv := fun t ht => by
            have htr_eq : trunc (Φinv t) = trT t := by
              ext j; dsimp only [trunc, trT]; split_ifs with h
              · have hsym : σ_row.symm (row ⟨j.val, h⟩) =
                    ⟨j.val, lt_of_lt_of_le h (le_of_lt hrn)⟩ := by
                  rw [← hσ_row ⟨j.val, h⟩]; simp
                simp [Φinv, hsym, h]
              · rfl
            ext j; dsimp only [Φfun]
            split_ifs with h
            · have hsym : σ_row.symm (row ⟨j.val, h⟩) = j := by
                have := congrArg σ_row.symm (hσ_row ⟨j.val, h⟩)
                simpa using this.symm
              simp [Φinv, hsym, h]
            · simp [Φinv, h, htr_eq]
          diff_toFun := by
            rw [differentiableOn_pi]; intro j; dsimp only [Φfun]
            split_ifs with h
            · exact ((differentiable_apply _).sub_const _).differentiableOn
            · refine ((differentiable_apply _).differentiableOn).sub ?_
              exact (((ContinuousLinearMap.proj (σ_row j)).differentiable.comp_differentiableOn
                hγTil_diff).comp htrunc_diff.differentiableOn htrunc_in)
          diff_invFun := by
            rw [differentiableOn_pi]; intro i; dsimp only [Φinv]
            split_ifs with h
            · exact ((differentiable_apply _).add_const _).differentiableOn
            · refine ((differentiable_apply _).differentiableOn).add ?_
              exact (((ContinuousLinearMap.proj i).differentiable.comp_differentiableOn
                hγTil_diff).comp htrT_diff.differentiableOn htrT_in) }
      -- Extend `β` to `ℂⁿ` and compose with `ι`.
      let βext := β.extendId hkn ρ
      let ι_c0 := βext.trans ι
      have h0_src : (0 : CSpace n) ∈ ι_c0.source := by
        refine ⟨⟨?_, fun _ _ => by simpa using hρ⟩, ?_⟩
        · change (0 : CSpace k) ∈ ball (0 : CSpace k) δ₁
          exact mem_ball_self hδ₁
        · rw [mem_preimage, hι_src, mem_ball, dist_zero_right, pi_norm_lt_iff hρ]
          intro i; dsimp only [βext, LocalBihol.extendId]
          split_ifs with h
          · have hb0 : β.toFun 0 ∈ ball (0 : CSpace k) ρ := hβ_ball 0 (mem_ball_self hδ₁)
            have hp0 : (fun j : Fin k => (0 : CSpace n) ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) = 0 :=
              rfl
            rw [hp0]
            exact (pi_norm_lt_iff hρ).mp (mem_ball_zero_iff.mp hb0) ⟨i.val, h⟩
          · simpa using hρ
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp ι_c0.isOpen_source 0 h0_src
      let ρ_c : ℝ := min δ₁ δ₂
      have hρ_c : 0 < ρ_c := lt_min hδ₁ hδ₂
      let ι_c := ι_c0.restrSource (ball 0 ρ_c) isOpen_ball
        ((ball_subset_ball (min_le_right _ _)).trans hδ₂_sub)
      let chart : RankChart n U g :=
        { k := k
          r := r
          hrk := hrk
          hkn := hkn
          hrn := hrn
          ρ := ρ_c
          hρ := hρ_c
          ι := ι_c
          hι_src := rfl
          hι_tgt := inter_subset_left.trans (inter_subset_left.trans hι_tgt)
          Φ := Φ
          hmaps := fun u hu husl => by
            let pu : CSpace k := fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
            have hpu : pu ∈ ball 0 δ₁ := by
              rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ_c] at hu
              rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁]
              intro j
              exact lt_of_lt_of_le (hu ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) (min_le_left _ _)
            have hemb_eq : ι_c.toFun u = ι.toFun (emb (β.toFun pu)) := by
              dsimp only [ι_c, LocalBihol.restrSource, ι_c0, LocalBihol.trans, Function.comp_apply]
              congr 1; ext i; dsimp only [βext, LocalBihol.extendId, emb]
              split_ifs with h
              · rfl
              · exact husl i (not_lt.mp h)
            have hg_eq : g (ι_c.toFun u) = γTil pu := by rw [hemb_eq]; rfl
            rw [hg_eq]
            have hmemV : γTil pu ∈ VΦ := by
              intro a; rw [hγTil_row pu hpu a, add_sub_cancel_left]
              exact (pi_norm_lt_iff hδ₁).mp (by simpa using hpu) _
            refine ⟨hmemV, fun j => ?_⟩
            dsimp only [Φ, Φfun]
            split_ifs with h
            · rw [hγTil_row pu hpu ⟨j.val, h⟩, add_sub_cancel_left]
            · have htr : trunc (γTil pu) = fun l : Fin k => if l.val < r then pu l else 0 := by
                ext l; dsimp only [trunc]; split_ifs with hl
                · rw [hγTil_row pu hpu ⟨l.val, hl⟩, add_sub_cancel_left]
                · rfl
              rw [htr, ← hγTil_indep pu hpu (σ_row j), sub_self] }
      -- Open neighborhood of `v₀` mapping into `chart.compactSet`.
      let O : Set (CSpace k) := eα.source ∩ eα.toFun ⁻¹' ball 0 (ρ_c / 2)
      have hO_open : IsOpen O :=
        eα.diff_toFun.continuousOn.isOpen_inter_preimage eα.isOpen_source isOpen_ball
      have hv₀O : v₀ ∈ O :=
        ⟨hv₀_src, by rw [mem_preimage, heα_fun, hα0]; exact mem_ball_self (half_pos hρ_c)⟩
      have hO_in : ∀ w ∈ O, ι.toFun (emb w) ∈ chart.compactSet := by
        intro w ⟨hws, hwb⟩
        have hwb' : eα.toFun w ∈ ball (0 : CSpace k) (ρ_c / 2) := hwb
        refine ⟨emb (eα.toFun w), ⟨?_, hemb_slice _⟩, ?_⟩
        · apply ball_subset_closedBall
          rw [mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos hρ_c)] at hwb' ⊢
          intro i; dsimp only [emb]; split_ifs with h
          · exact hwb' ⟨i.val, h⟩
          · simpa using half_pos hρ_c
        · dsimp only [chart, ι_c, LocalBihol.restrSource, ι_c0, LocalBihol.trans,
            Function.comp_apply]
          congr 1; ext i; dsimp only [βext, LocalBihol.extendId, emb]
          split_ifs with h
          · have hpeq : (fun j : Fin k => emb (eα.toFun w) ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) =
                eα.toFun w := by ext j; simp [emb, j.isLt]
            rw [hpeq]
            change eα.invFun (eα.toFun w) ⟨i.val, h⟩ = w ⟨i.val, h⟩
            rw [eα.left_inv w hws]
          · rfl
      exact ⟨chart, hO_in v₀ hv₀O, O, hO_open, hv₀O, hO_in⟩
    choose ch _ O hO hvO hOin using hreg_chart
    obtain ⟨cr, hcr, hcrcov⟩ := countable_subcover O hO
      (fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, hvO ⟨v, hv⟩⟩)
    obtain ⟨C₁, hC₁, hC₁cov⟩ := hsing
    refine ⟨C₁ ∪ ch '' cr, hC₁.union (hcr.image ch), ?_⟩
    rintro _ ⟨u, ⟨huρ, husl⟩, rfl⟩
    let pu : CSpace k := fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
    by_cases hμ0 : μ pu = 0
    · have hmem := hC₁cov ⟨u, ⟨⟨huρ, husl⟩, hμ0⟩, rfl⟩
      rcases mem_iUnion₂.mp hmem with ⟨c, hcc, hxc⟩
      exact mem_iUnion₂.mpr ⟨c, Or.inl hcc, hxc⟩
    · have hpu : pu ∈ Ureg := by
        refine ⟨?_, hμ0⟩
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hρ] at huρ ⊢
        intro j; exact huρ ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
      rcases mem_iUnion₂.mp (hcrcov hpu) with ⟨v, hvc, hv_in⟩
      have hemb_u : emb pu = u := by
        ext i; dsimp only [emb]; split_ifs with h
        · rfl
        · exact (husl i (not_lt.mp h)).symm
      rw [← hemb_u]
      exact mem_iUnion₂.mpr ⟨ch v, Or.inr ⟨v, hvc, rfl⟩, hOin v pu hv_in⟩

/-- The image of a `RankChart.compactSet` under `g` has empty interior in `ℂⁿ`. -/
private lemma RankChart.interior_image_eq_empty {n : ℕ} {U : Set (CSpace n)}
    {g : CSpace n → CSpace n} (c : RankChart n U g) :
    interior (g '' c.compactSet) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hy_in : y ∈ g '' c.compactSet := interior_subset hy
  rcases hy_in with ⟨_, ⟨u, ⟨hucl, husl⟩, rfl⟩, rfl⟩
  have hub : u ∈ ball 0 c.ρ := c.compactSet_subset_ball ⟨hucl, husl⟩
  have hmap := c.hmaps u hub husl
  let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) c.hrn) zero_lt_one⟩
  have hlast_ge : ¬ last.val < c.r := by have := c.hrn; dsimp [last]; omega
  have hΦy : c.Φ.toFun (g (c.ι.toFun u)) ∈ c.Φ.target := c.Φ.mapsTo hmap.1
  let t₀ := c.Φ.toFun (g (c.ι.toFun u))
  have ht₀_last : t₀ last = 0 := by simp [t₀, hmap.2 last, hlast_ge]
  have hcont : ContinuousAt c.Φ.invFun t₀ :=
    (c.Φ.diff_invFun.differentiableAt (c.Φ.isOpen_target.mem_nhds hΦy)).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ c.Φ.target ∧ c.Φ.invFun t ∈ ball (g (c.ι.toFun u)) ε := by
    have hinv_mem : ∀ᶠ t in 𝓝 t₀, c.Φ.invFun t ∈ ball (g (c.ι.toFun u)) ε := by
      have heq0 : c.Φ.invFun t₀ = g (c.ι.toFun u) := c.Φ.left_inv _ hmap.1
      exact hcont.preimage_mem_nhds (heq0 ▸ ball_mem_nhds _ hε)
    exact Filter.inter_mem (c.Φ.isOpen_target.mem_nhds hΦy) hinv_mem
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp hev
  let t₁ : CSpace n := Function.update t₀ last ((δ / 2 : ℝ) : ℂ)
  have ht₁_dist : dist t₁ t₀ < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i; by_cases hi : i = last
    · subst hi; simp [t₁, ht₀_last, abs_of_pos hδ, half_lt_self hδ]
    · simp [t₁, hi, hδ]
  obtain ⟨ht₁T, ht₁B⟩ := hδs ht₁_dist
  have hmem : c.Φ.invFun t₁ ∈ g '' c.compactSet := interior_subset (hεsub ht₁B)
  rcases hmem with ⟨_, ⟨u', ⟨hu'cl, hu'sl⟩, rfl⟩, heq⟩
  have hmap' := c.hmaps u' (c.compactSet_subset_ball ⟨hu'cl, hu'sl⟩) hu'sl
  have h1 : c.Φ.toFun (c.Φ.invFun t₁) last = ((δ / 2 : ℝ) : ℂ) := by
    rw [c.Φ.right_inv t₁ ht₁T]; simp [t₁]
  have h2 : c.Φ.toFun (g (c.ι.toFun u')) last = 0 := by simp [hmap'.2 last, hlast_ge]
  rw [← heq, h2] at h1
  have : (δ / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp h1.symm
  linarith

/-- Nonvanishing of `det Dg` on a nonempty connected open `U ⊆ ℂⁿ` (`n ≥ 1`) when `g(U) = V` is a
nonempty open subset of `ℂⁿ`. -/
private lemma exists_jacDet_ne_zero {n : ℕ} (hn : 1 ≤ n) {U V : Set (CSpace n)}
    (hU : IsOpen U) (hV : IsOpen V) (hUne : U.Nonempty)
    {g : CSpace n → CSpace n} (hg : DifferentiableOn ℂ g U) (hsurj : g '' U = V) :
    ∃ z ∈ U, (jacMat g z).det ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Cover `U` by countably many open balls and stratify each with `k = n`.
  have hball : ∀ z : U, ∃ r > 0, ball z.1 r ⊆ U :=
    fun z => Metric.isOpen_iff.mp hU z.1 z.2
  choose r hr hrU using hball
  obtain ⟨cb, hcb, hcbcov⟩ := countable_subcover (fun z : U => ball z.1 (r z))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  have hper : ∀ z : cb, ∃ Cz : Set (RankChart n U g), Cz.Countable ∧
      ball z.1.1 (r z.1) ⊆ ⋃ c ∈ Cz, c.compactSet := by
    rintro ⟨z, _⟩
    let ι : LocalBihol n :=
      { toFun := fun u => u + z.1
        invFun := fun u => u - z.1
        source := ball 0 (r z)
        target := ball z.1 (r z)
        isOpen_source := isOpen_ball
        isOpen_target := isOpen_ball
        mapsTo := fun u hu => by simpa [mem_ball, dist_eq_norm] using hu
        inv_mapsTo := fun u hu => by simpa [mem_ball, dist_eq_norm] using hu
        left_inv := fun u _ => add_sub_cancel_right u z.1
        right_inv := fun u _ => sub_add_cancel u z.1
        diff_toFun := (differentiable_id.add_const z.1).differentiableOn
        diff_invFun := (differentiable_id.sub_const z.1).differentiableOn }
    obtain ⟨Cz, hCz, hCzcov⟩ :=
      cover_slice_by_rankCharts hU hg n le_rfl ι (r z) (hr z) rfl (hrU z) (fun _ => hall)
    refine ⟨Cz, hCz, fun x hx => hCzcov ⟨x - z.1, ⟨?_, fun i hi => absurd hi (not_le.mpr i.isLt)⟩,
      by simp [ι]⟩⟩
    simpa [mem_ball, dist_eq_norm] using hx
  choose Cz hCz using hper
  have : Countable cb := hcb.to_subtype
  let Call : Set (RankChart n U g) := ⋃ z : cb, Cz z
  have hCall : Call.Countable := Set.countable_iUnion fun z => (hCz z).1
  have : Countable Call := hCall.to_subtype
  have _ := hn
  rcases hUne with ⟨z₀, hz₀⟩
  have hy₀ : g z₀ ∈ V := hsurj ▸ ⟨z₀, hz₀, rfl⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV (g z₀) hy₀
  let F : Call → Set (CSpace n) := fun c => g '' c.1.compactSet
  have hF_closed : ∀ c : Call, IsClosed (F c) := fun c => by
    have hsub : c.1.compactSet ⊆ U := by
      rintro _ ⟨u, hu, rfl⟩
      exact c.1.hι_tgt (c.1.ι.mapsTo (by rw [c.1.hι_src]; exact c.1.compactSet_subset_ball hu))
    exact (c.1.isCompact_compactSet.image_of_continuousOn (hg.continuousOn.mono hsub)).isClosed
  have hF_int : ∀ c : Call, interior (F c) = ∅ := fun c => c.1.interior_image_eq_empty
  -- Apply Baire category on `ℂⁿ` using `F c` together with `(ball (g z₀) ε)ᶜ`.
  let G : Option Call → Set (CSpace n)
    | none => (ball (g z₀) ε)ᶜ
    | some c => F c
  have hG_closed : ∀ o, IsClosed (G o)
    | none => isOpen_ball.isClosed_compl
    | some c => hF_closed c
  have hG_univ : (⋃ o, G o) = univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hy : y ∈ ball (g z₀) ε
    · have hyV : y ∈ g '' U := hsurj.symm ▸ hεV hy
      rcases hyV with ⟨x, hxU, rfl⟩
      rcases mem_iUnion₂.mp (hcbcov hxU) with ⟨z, hzc, hxb⟩
      rcases mem_iUnion₂.mp ((hCz ⟨z, hzc⟩).2 hxb) with ⟨c, hcc, hxc⟩
      exact ⟨some ⟨c, mem_iUnion.mpr ⟨⟨z, hzc⟩, hcc⟩⟩, ⟨x, hxc, rfl⟩⟩
    · exact ⟨none, hy⟩
  have hdense := dense_iUnion_interior_of_closed hG_closed hG_univ
  rcases hdense.inter_open_nonempty (ball (g z₀) ε) isOpen_ball ⟨g z₀, mem_ball_self hε⟩ with
    ⟨w, hwB, hwi⟩
  rcases mem_iUnion.mp hwi with (_ | c)
  · have : w ∈ (ball (g z₀) ε)ᶜ := interior_subset ‹_›
    exact this hwB
  · rw [show interior (G (some c)) = interior (F c) from rfl, hF_int c] at *
    exact Set.notMem_empty w ‹_›

end Stratification

section RemovableExtension

/-- Codimension `≥ 2` Cauchy-integral extension: if `fTil : ℂⁿ → E` is holomorphic at every point of
`ball 0 η` with `t_{n-1} ≠ 0` or `t_{n-2} ≠ 0`, then there is a holomorphic `FTil` on `ball 0 (η/2)`
agreeing with `fTil` wherever `fTil` is holomorphic on a neighborhood in `ball 0 (η/2)`. -/
private lemma extend_codim_two {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℕ} (hr : r + 2 ≤ n) {η : ℝ} (hη : 0 < η)
    {Ω' : Set (CSpace n)} (hΩ' : IsOpen Ω') {fTil : CSpace n → E}
    (hfTil : DifferentiableOn ℂ fTil Ω')
    (hcompl : ∀ t ∈ ball (0 : CSpace n) η, (∃ j : Fin n, r ≤ j.val ∧ t j ≠ 0) → t ∈ Ω') :
    ∃ FTil : CSpace n → E, DifferentiableOn ℂ FTil (ball 0 (η / 2)) ∧
      ∀ t ∈ ball (0 : CSpace n) (η / 2) ∩ Ω', FTil t = fTil t := by
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  let i₂ : Fin n := ⟨n - 2, by omega⟩
  have hi₁ : r ≤ i₁.val := by dsimp [i₁]; omega
  have hi₂ : r ≤ i₂.val := by dsimp [i₂]; omega
  have hne12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  let R : ℝ := 3 * η / 4
  have hR : 0 < R := by positivity
  have hupd_mem : ∀ t ∈ ball (0 : CSpace n) (η / 2), ∀ ζ ∈ sphere (0 : ℂ) R,
      Function.update t i₁ ζ ∈ Ω' := by
    intro t ht ζ hζ
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    refine hcompl _ ?_ ⟨i₁, hi₁, ?_⟩
    · rw [mem_ball, dist_zero_right, pi_norm_lt_iff hη]
      intro j; by_cases hj : j = i₁
      · subst hj; simp [hζn, R]; linarith
      · simp only [Function.update_of_ne hj]
        exact lt_trans ((pi_norm_lt_iff (half_pos hη)).mp (by simpa using ht) j) (half_lt_self hη)
    · simp only [Function.update_self]
      intro h0; rw [h0, norm_zero] at hζn; linarith
  let G : CSpace n → ℂ → E := fun t ζ => (ζ - t i₁)⁻¹ • fTil (Function.update t i₁ ζ)
  let FTil : CSpace n → E := fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), G t ζ
  have hsub_ne : ∀ t ∈ ball (0 : CSpace n) (η / 2), ∀ ζ ∈ sphere (0 : ℂ) R, η / 4 ≤ ‖ζ - t i₁‖ := by
    intro t ht ζ hζ
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have htn : ‖t i₁‖ < η / 2 := (pi_norm_lt_iff (half_pos hη)).mp (by simpa using ht) i₁
    have := norm_sub_norm_le ζ (t i₁)
    dsimp [R] at hζn; linarith
  have hupd_diff_t : ∀ ζ : ℂ, Differentiable ℂ (fun t : CSpace n => Function.update t i₁ ζ) := by
    intro ζ; rw [differentiable_pi]; intro j
    by_cases hj : j = i₁
    · subst hj; simp
    · simpa [hj] using differentiable_apply j
  have hFTil_diff : DifferentiableOn ℂ FTil (ball 0 (η / 2)) := by
    refine DifferentiableOn.const_smul ?_ _
    refine differentiableOn_circleIntegral_param isOpen_ball hR ?_ ?_ ?_
    · intro t ht ζ hζ
      have hne : ζ - t i₁ ≠ 0 := by
        intro h0; have := hsub_ne t ht ζ hζ; rw [h0, norm_zero] at this; linarith
      have h1 : ContinuousAt (fun w : ℂ => (w - t i₁)⁻¹) ζ :=
        (continuousAt_id.sub continuousAt_const).inv₀ hne
      have h2 : ContinuousAt (fun w : ℂ => fTil (Function.update t i₁ w)) ζ := by
        have hc : Continuous (fun w : ℂ => Function.update t i₁ w) :=
          continuous_pi fun j => by
            by_cases hj : j = i₁
            · subst hj; simpa only [Function.update_self] using continuous_id'
            · simpa [hj] using continuous_const
        exact ContinuousAt.comp
          (hfTil.differentiableAt (hΩ'.mem_nhds (hupd_mem t ht ζ hζ))).continuousAt
          hc.continuousAt
      exact (h1.smul h2).continuousWithinAt
    · intro ζ hζ t ht
      have hne : ζ - t i₁ ≠ 0 := by
        intro h0; have := hsub_ne t ht ζ hζ; rw [h0, norm_zero] at this; linarith
      have h1 : DifferentiableAt ℂ (fun s : CSpace n => (ζ - s i₁)⁻¹) t :=
        ((differentiableAt_const ζ).sub (differentiableAt_apply i₁ t)).inv hne
      have h2 : DifferentiableAt ℂ (fun s : CSpace n => fTil (Function.update s i₁ ζ)) t :=
        (hfTil.differentiableAt (hΩ'.mem_nhds (hupd_mem t ht ζ hζ))).comp t (hupd_diff_t ζ t)
      exact (h1.smul h2).differentiableWithinAt
    · intro t₀ ht₀
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
      let K : Set (CSpace n × ℂ) := closedBall t₀ (ε / 2) ×ˢ sphere 0 R
      have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere 0 R)
      have hK_cont : ContinuousOn (fun p : CSpace n × ℂ => ‖G p.1 p.2‖) K := by
        rintro ⟨t, ζ⟩ ⟨ht, hζ⟩
        have htb : t ∈ ball 0 (η / 2) := hεsub (closedBall_subset_ball (half_lt_self hε) ht)
        have hne : ζ - t i₁ ≠ 0 := by
          intro h0; have := hsub_ne t htb ζ hζ; rw [h0, norm_zero] at this; linarith
        have h1 : ContinuousAt (fun p : CSpace n × ℂ => (p.2 - p.1 i₁)⁻¹) (t, ζ) :=
          (continuous_snd.continuousAt.sub
            ((continuous_apply i₁).comp continuous_fst).continuousAt).inv₀ hne
        have huc : Continuous (fun p : CSpace n × ℂ => Function.update p.1 i₁ p.2) :=
          continuous_pi fun j => by
            by_cases hj : j = i₁
            · subst hj; simpa using continuous_snd
            · have hfn : (fun p : CSpace n × ℂ => Function.update p.1 i₁ p.2 j) =
                  fun p => p.1 j := funext fun p => Function.update_of_ne hj _ _
              rw [hfn]; exact (continuous_apply j).comp continuous_fst
        have h2 : ContinuousAt (fun p : CSpace n × ℂ => fTil (Function.update p.1 i₁ p.2)) (t, ζ) :=
          ContinuousAt.comp
            (hfTil.differentiableAt (hΩ'.mem_nhds (hupd_mem t htb ζ hζ))).continuousAt
            huc.continuousAt
        exact (h1.smul h2).norm.continuousWithinAt
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
      refine ⟨ε / 2, half_pos hε, M, (ball_subset_ball (half_le_self hε.le)).trans hεsub,
        fun t ht ζ hζ => ?_⟩
      simpa using hM (t, ζ) ⟨ball_subset_closedBall ht, hζ⟩
  refine ⟨FTil, hFTil_diff, fun t ⟨htb, htΩ⟩ => ?_⟩
  have heq_ne : ∀ s ∈ ball (0 : CSpace n) (η / 2), s i₂ ≠ 0 → FTil s = fTil s := by
    intro s hsb hs2
    have hslice_diff : DifferentiableOn ℂ (fun ζ : ℂ => fTil (Function.update s i₁ ζ))
        (closedBall 0 R) := by
      intro ζ hζ
      have hmem : Function.update s i₁ ζ ∈ Ω' := by
        refine hcompl _ ?_ ⟨i₂, hi₂, by simpa [Function.update_of_ne hne12.symm] using hs2⟩
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hη]
        intro j; by_cases hj : j = i₁
        · subst hj; simp only [Function.update_self]
          exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζ) (by simp [R]; linarith)
        · simp only [Function.update_of_ne hj]
          exact lt_trans
            ((pi_norm_lt_iff (half_pos hη)).mp (by simpa using hsb) j) (half_lt_self hη)
      have hc : DifferentiableAt ℂ (fun w : ℂ => Function.update s i₁ w) ζ := by
        rw [differentiableAt_pi]; intro j
        by_cases hj : j = i₁
        · subst hj; simp
        · simp [hj]
      exact ((hfTil.differentiableAt (hΩ'.mem_nhds hmem)).comp ζ hc).differentiableWithinAt
    have hsi₁ : s i₁ ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      exact lt_trans
        ((pi_norm_lt_iff (half_pos hη)).mp (by simpa using hsb) i₁) (by simp [R]; linarith)
    have hslice_cl : DiffContOnCl ℂ (fun ζ : ℂ => fTil (Function.update s i₁ ζ)) (ball 0 R) :=
      (hslice_diff.mono (by rw [closure_ball 0 hR.ne'])).diffContOnCl
    have hcau := hslice_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hsi₁
    simpa [FTil, G] using hcau
  by_cases ht2 : t i₂ ≠ 0
  · exact heq_ne t htb ht2
  · push Not at ht2
    let seq : ℕ → CSpace n := fun m => Function.update t i₂ (((η / 4 : ℝ) : ℂ) / ((m : ℂ) + 1))
    have hseq_lim : Tendsto seq atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]
      intro j; by_cases hj : j = i₂
      · subst hj; simp only [seq, Function.update_self, ht2]
        have h0 : Tendsto (fun m : ℕ => (η / 4) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · simp [seq, hj]
    have hseq_eq : ∀ᶠ m in atTop, fTil (seq m) = FTil (seq m) := by
      filter_upwards [hseq_lim.eventually (isOpen_ball.mem_nhds htb)] with m hm
      refine (heq_ne (seq m) hm ?_).symm
      simp only [seq, Function.update_self]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (by exact_mod_cast Nat.succ_ne_zero m)
    have h1 : Tendsto (FTil ∘ seq) atTop (𝓝 (FTil t)) :=
      (hFTil_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds htb)).tendsto.comp hseq_lim
    have h2 : Tendsto (fTil ∘ seq) atTop (𝓝 (fTil t)) :=
      (hfTil.continuousOn.continuousAt (hΩ'.mem_nhds htΩ)).tendsto.comp hseq_lim
    exact tendsto_nhds_unique h1 (h2.congr' hseq_eq)

/-- Iterated division by the last coordinate `z_{n-1}` via `dslope`. -/
private noncomputable def divLast {n : ℕ} (last : Fin n) :
    ℕ → (CSpace n → ℂ) → CSpace n → ℂ
  | 0, φ => φ
  | m + 1, φ => fun z =>
      dslope (fun ζ : ℂ => divLast last m φ (Function.update z last ζ)) 0 (z last)

/-- Single step of `dslope` along `last` preserves joint holomorphicity on a polydisk. -/
private lemma differentiableOn_dslope_last {n : ℕ} (last : Fin n) {δ : ℝ} (hδ : 0 < δ)
    {φ : CSpace n → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 δ))
    (hvan : ∀ u ∈ ball (0 : CSpace n) δ, u last = 0 → φ u = 0) :
    DifferentiableOn ℂ (fun z => dslope (fun ζ => φ (Function.update z last ζ)) 0 (z last))
      (ball 0 δ) ∧
    ∀ z ∈ ball (0 : CSpace n) δ,
      φ z = z last * dslope (fun ζ => φ (Function.update z last ζ)) 0 (z last) := by
  let Q : CSpace n → ℂ := fun z => dslope (fun ζ => φ (Function.update z last ζ)) 0 (z last)
  have hmul : ∀ z ∈ ball (0 : CSpace n) δ, φ z = z last * Q z := by
    intro z hz
    have hu0 : Function.update z last 0 ∈ ball (0 : CSpace n) δ := by
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ] at hz ⊢
      intro i; by_cases hi : i = last
      · subst hi; simpa using hδ
      · simpa [hi] using hz i
    have h0 : φ (Function.update z last 0) = 0 := hvan _ hu0 (by simp)
    have hds := sub_smul_dslope (fun ζ => φ (Function.update z last ζ)) 0 (z last)
    simp only [Function.update_eq_self, sub_zero, h0, smul_eq_mul] at hds
    exact hds.symm
  refine ⟨fun z₀ hz₀ => ?_, hmul⟩
  have hzl : ‖z₀ last‖ < δ := (pi_norm_lt_iff hδ).mp (by simpa using hz₀) last
  let R : ℝ := (‖z₀ last‖ + δ) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg (z₀ last)]
  have hzl_R : ‖z₀ last‖ < R := by dsimp [R]; linarith
  have hR_δ : R < δ := by dsimp [R]; linarith
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  let ε : ℝ := min ε₁ ((R - ‖z₀ last‖) / 2)
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have hε_ball : ball z₀ ε ⊆ ball 0 δ :=
    (ball_subset_ball (min_le_left _ _)).trans hε₁_sub
  have hsep : ∀ z ∈ ball z₀ ε, ∀ ζ ∈ sphere (0 : ℂ) R, (R - ‖z₀ last‖) / 2 ≤ ‖ζ - z last‖ := by
    intro z hz ζ hζ
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hzd : ‖z last - z₀ last‖ < (R - ‖z₀ last‖) / 2 := by
      have hd : dist (z last) (z₀ last) < ε := (dist_pi_lt_iff hε).mp hz last
      rw [dist_eq_norm] at hd
      exact lt_of_lt_of_le hd (min_le_right _ _)
    have hzn : ‖z last‖ ≤ ‖z₀ last‖ + ‖z last - z₀ last‖ := by
      simpa using norm_add_le (z₀ last) (z last - z₀ last)
    have h1 := norm_sub_norm_le ζ (z last)
    linarith
  have hupd_in : ∀ z ∈ ball z₀ ε, ∀ ζ : ℂ, ‖ζ‖ ≤ R → Function.update z last ζ ∈ ball 0 δ := by
    intro z hz ζ hζ
    have hzb := hε_ball hz
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ] at hzb ⊢
    intro i; by_cases hi : i = last
    · subst hi; simp only [Function.update_self]; exact lt_of_le_of_lt hζ hR_δ
    · simpa [hi] using hzb i
  let G : CSpace n → ℂ → ℂ := fun z ζ => (ζ - z last)⁻¹ * (ζ⁻¹ * φ (Function.update z last ζ))
  let H : CSpace n → ℂ := fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), G z ζ
  have hH_diff : DifferentiableOn ℂ H (ball z₀ ε) := by
    refine DifferentiableOn.const_smul (c := (2 * Real.pi * Complex.I : ℂ)⁻¹) ?_
    refine differentiableOn_circleIntegral_param isOpen_ball hR_pos ?_ ?_ ?_
    · intro z hz ζ hζ
      have hne1 : ζ - z last ≠ 0 := by
        intro h0; have := hsep z hz ζ hζ; rw [h0, norm_zero] at this; linarith
      have hne2 : ζ ≠ 0 := by intro h0; simp [h0] at hζ; linarith
      have hc : Continuous (fun w : ℂ => Function.update z last w) :=
        continuous_pi fun i => by
          by_cases hi : i = last
          · subst hi; simpa only [Function.update_self] using continuous_id'
          · have hfn : (fun w : ℂ => Function.update z last w i) = fun _ => z i :=
              funext fun _ => Function.update_of_ne hi _ _
            rw [hfn]; exact continuous_const
      have hφc : ContinuousAt (fun w : ℂ => φ (Function.update z last w)) ζ :=
        (hφ.differentiableAt (isOpen_ball.mem_nhds
          (hupd_in z hz ζ (mem_sphere_zero_iff_norm.mp hζ).le))).continuousAt.comp hc.continuousAt
      exact (((continuousAt_id.sub continuousAt_const).inv₀ hne1).mul
        ((continuousAt_id.inv₀ hne2).mul hφc)).continuousWithinAt
    · intro ζ hζ z hz
      have hne1 : ζ - z last ≠ 0 := by
        intro h0; have := hsep z hz ζ hζ; rw [h0, norm_zero] at this; linarith
      have hdu : Differentiable ℂ (fun s : CSpace n => Function.update s last ζ) :=
        differentiable_pi.mpr fun i => by
          by_cases hi : i = last
          · subst hi; simp
          · simpa [hi] using differentiable_apply i
      have hφd : DifferentiableAt ℂ (fun s : CSpace n => φ (Function.update s last ζ)) z :=
        (hφ.differentiableAt (isOpen_ball.mem_nhds
          (hupd_in z hz ζ (mem_sphere_zero_iff_norm.mp hζ).le))).comp z (hdu z)
      have hdsub : DifferentiableAt ℂ (fun s : CSpace n => ζ - s last) z :=
        (differentiableAt_const ζ).sub ((differentiable_apply last).differentiableAt)
      exact ((hdsub.inv hne1).mul (hφd.const_mul _)).differentiableWithinAt
    · intro z₁ hz₁
      obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp isOpen_ball z₁ hz₁
      let K : Set (CSpace n × ℂ) := closedBall z₁ (η / 2) ×ˢ sphere 0 R
      have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere 0 R)
      have hKcont : ContinuousOn (fun p : CSpace n × ℂ => ‖G p.1 p.2‖) K := by
        rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
        have hzb := hηsub (closedBall_subset_ball (half_lt_self hη) hz)
        have hne1 : ζ - z last ≠ 0 := by
          intro h0; have := hsep z hzb ζ hζ; rw [h0, norm_zero] at this; linarith
        have hne2 : ζ ≠ 0 := by intro h0; simp [h0] at hζ; linarith
        have huc : Continuous (fun p : CSpace n × ℂ => Function.update p.1 last p.2) :=
          continuous_pi fun i => by
            by_cases hi : i = last
            · subst hi; simpa using continuous_snd
            · have hfn : (fun p : CSpace n × ℂ => Function.update p.1 last p.2 i) =
                  fun p => p.1 i := funext fun _ => Function.update_of_ne hi _ _
              rw [hfn]; exact (continuous_apply i).comp continuous_fst
        have hφc : ContinuousAt (fun p : CSpace n × ℂ => φ (Function.update p.1 last p.2)) (z, ζ) :=
          ContinuousAt.comp (f := fun p : CSpace n × ℂ => Function.update p.1 last p.2) (g := φ)
            (hφ.differentiableAt (isOpen_ball.mem_nhds
              (hupd_in z hzb ζ (mem_sphere_zero_iff_norm.mp hζ).le))).continuousAt
            huc.continuousAt
        exact (((continuous_snd.continuousAt.sub
          ((continuous_apply last).comp continuous_fst).continuousAt).inv₀ hne1).mul
          ((continuous_snd.continuousAt.inv₀ hne2).mul hφc)).norm.continuousWithinAt
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hKcont
      exact ⟨η / 2, half_pos hη, M, (ball_subset_ball (half_le_self hη.le)).trans hηsub,
        fun z hz ζ hζ => by simpa using hM (z, ζ) ⟨ball_subset_closedBall hz, hζ⟩⟩
  have hHQ : EqOn H Q (ball z₀ ε) := by
    intro z hz
    let g₁ : ℂ → ℂ := fun ζ => φ (Function.update z last ζ)
    have hg₁ : DifferentiableOn ℂ g₁ (ball 0 δ) := by
      intro ζ hζ
      have hc : DifferentiableAt ℂ (fun w : ℂ => Function.update z last w) ζ :=
        differentiableAt_pi.mpr fun i => by
          by_cases hi : i = last
          · subst hi; simp
          · simp [hi]
      have hmem : Function.update z last ζ ∈ ball 0 δ := by
        have hzb := hε_ball hz
        rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ] at hzb ⊢
        intro i; by_cases hi : i = last
        · subst hi; simpa using hζ
        · simpa [hi] using hzb i
      exact ((hφ.differentiableAt (isOpen_ball.mem_nhds hmem)).comp ζ hc).differentiableWithinAt
    have hds_diff : DifferentiableOn ℂ (dslope g₁ 0) (ball 0 δ) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hδ))).mpr hg₁
    have hds_cl : DiffContOnCl ℂ (dslope g₁ 0) (ball 0 R) :=
      (hds_diff.mono (by
        rw [closure_ball 0 hR_pos.ne']
        exact closedBall_subset_ball hR_δ)).diffContOnCl
    have hzl_in : z last ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      have hzd : ‖z last - z₀ last‖ < (R - ‖z₀ last‖) / 2 := by
        have hd : dist (z last) (z₀ last) < ε := (dist_pi_lt_iff hε).mp hz last
        rw [dist_eq_norm] at hd
        exact lt_of_lt_of_le hd (min_le_right _ _)
      have hzn : ‖z last‖ ≤ ‖z₀ last‖ + ‖z last - z₀ last‖ := by
        simpa using norm_add_le (z₀ last) (z last - z₀ last)
      linarith
    have hcau := hds_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hzl_in
    have hg0 : g₁ 0 = 0 := hvan _ (hupd_in z hz 0 (by simpa using hR_pos.le)) (by simp)
    have hcongr : ∮ ζ in C(0, R), (ζ - z last)⁻¹ • dslope g₁ 0 ζ = ∮ ζ in C(0, R), G z ζ := by
      refine circleIntegral.integral_congr hR_pos.le fun ζ hζ => ?_
      have hne : ζ ≠ 0 := by
        intro h0; have := mem_sphere_zero_iff_norm.mp hζ; rw [h0, norm_zero] at this; linarith
      simp [G, g₁, dslope_of_ne _ hne, slope_def_field, hg0, div_eq_inv_mul]
    dsimp only [H, Q, g₁] at *
    rw [← hcongr, hcau]
  exact ((hH_diff.differentiableAt (ball_mem_nhds z₀ hε)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (ball_mem_nhds z₀ hε) hHQ.symm)).differentiableWithinAt

/-- Factor a nonzero holomorphic function `φ` on `ball 0 δ` vanishing on `{z_{n-1} = 0}` as
`φ z = (z_{n-1})^m * q z` with `m ≥ 1`, `q` holomorphic on `ball 0 δ`, and `q` not identically zero
on `{u ∈ ball 0 δ | u_{n-1} = 0}`. -/
private lemma factor_last_pow {n : ℕ} (last : Fin n) {δ : ℝ} (hδ : 0 < δ)
    {φ : CSpace n → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 δ))
    (hvan0 : ∀ u ∈ ball (0 : CSpace n) δ, u last = 0 → φ u = 0)
    (hne : ∃ z ∈ ball (0 : CSpace n) (δ / 2), φ z ≠ 0) :
    ∃ (m : ℕ) (q : CSpace n → ℂ), 1 ≤ m ∧ DifferentiableOn ℂ q (ball 0 δ) ∧
      (∀ z ∈ ball (0 : CSpace n) δ, φ z = (z last) ^ m * q z) ∧
      ∃ u ∈ ball (0 : CSpace n) δ, u last = 0 ∧ q u ≠ 0 := by
  have hind : ∀ m : ℕ,
      (∀ l < m, ∀ u ∈ ball (0 : CSpace n) δ, u last = 0 → divLast last l φ u = 0) →
      DifferentiableOn ℂ (divLast last m φ) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : CSpace n) δ, φ z = (z last) ^ m * divLast last m φ z := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hφ, fun z _ => by simp [divLast]⟩
    | succ m ihm =>
      intro hlt
      obtain ⟨hdm, hfm⟩ := ihm (fun l hl => hlt l (Nat.lt_succ_of_lt hl))
      obtain ⟨hd1, hf1⟩ := differentiableOn_dslope_last last hδ hdm (hlt m (Nat.lt_succ_self m))
      exact ⟨hd1, fun z hz => by rw [hfm z hz, hf1 z hz, pow_succ, mul_assoc]; rfl⟩
  have hex : ∃ m : ℕ, ∃ u ∈ ball (0 : CSpace n) δ, u last = 0 ∧ divLast last m φ u ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hne with ⟨z, hz, hφz⟩
    let R : ℝ := 3 * δ / 4
    have hR : 0 < R := by positivity
    have hR_δ : R < δ := by simp [R]; linarith
    have hupd_in : ∀ ζ : ℂ, ‖ζ‖ ≤ R → Function.update z last ζ ∈ ball 0 δ := by
      intro ζ hζ
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos hδ)] at hz
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro i; by_cases hi : i = last
      · subst hi; simp only [Function.update_self]; exact lt_of_le_of_lt hζ hR_δ
      · simp only [Function.update_of_ne hi]; exact lt_trans (hz i) (half_lt_self hδ)
    have hcont_sph : ContinuousOn (fun ζ : ℂ => ‖φ (Function.update z last ζ)‖) (sphere 0 R) := by
      intro ζ hζ
      have hc : Continuous (fun w : ℂ => Function.update z last w) :=
        continuous_pi fun i => by
          by_cases hi : i = last
          · subst hi; simpa only [Function.update_self] using continuous_id'
          · have hfn : (fun w : ℂ => Function.update z last w i) = fun _ => z i :=
              funext fun _ => Function.update_of_ne hi _ _
            rw [hfn]; exact continuous_const
      exact ((hφ.differentiableAt (isOpen_ball.mem_nhds
        (hupd_in ζ (mem_sphere_zero_iff_norm.mp hζ).le))).continuousAt.comp
        hc.continuousAt).norm.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hcont_sph
    set M₀ := max M 0
    have hzl : ‖z last‖ < δ / 2 := (pi_norm_lt_iff (half_pos hδ)).mp (by simpa using hz) last
    have hratio : ‖z last‖ / R < 1 := (div_lt_one hR).mpr (by simp [R]; linarith)
    have hbound : ∀ m : ℕ, ‖φ z‖ ≤ M₀ * (‖z last‖ / R) ^ m := by
      intro m
      obtain ⟨hdm, hfm⟩ := hind m (fun l _ => hall l)
      let gm : ℂ → ℂ := fun ζ => divLast last m φ (Function.update z last ζ)
      have hgm : DiffContOnCl ℂ gm (ball 0 R) := by
        refine (DifferentiableOn.diffContOnCl (s := ball 0 R) fun ζ hζ => ?_)
        rw [closure_ball 0 hR.ne'] at hζ
        have hc : DifferentiableAt ℂ (fun w : ℂ => Function.update z last w) ζ :=
          differentiableAt_pi.mpr fun i => by
            by_cases hi : i = last
            · subst hi; simp
            · simp [hi]
        exact ((hdm.differentiableAt (isOpen_ball.mem_nhds
          (hupd_in ζ (mem_closedBall_zero_iff.mp hζ)))).comp ζ hc).differentiableWithinAt
      have hsph_le : ∀ ζ ∈ frontier (ball (0 : ℂ) R), ‖gm ζ‖ ≤ M₀ / R ^ m := by
        rw [frontier_ball 0 hR.ne']
        intro ζ hζ
        have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
        have hfeq := congrArg norm (hfm (Function.update z last ζ) (hupd_in ζ hζn.le))
        simp only [norm_mul, norm_pow, Function.update_self, hζn] at hfeq
        have h1 : ‖φ (Function.update z last ζ)‖ ≤ M₀ :=
          (by simpa using hM ζ hζ : ‖φ _‖ ≤ M).trans (le_max_left M 0)
        rw [le_div_iff₀' (pow_pos hR m)]
        exact hfeq ▸ h1
      have hzl_cl : z last ∈ closedBall (0 : ℂ) R :=
        mem_closedBall_zero_iff.mpr (by simp [R]; linarith)
      have hgm_z : ‖gm (z last)‖ ≤ M₀ / R ^ m :=
        Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgm hsph_le
          (by rwa [closure_ball 0 hR.ne'])
      have hzb : z ∈ ball 0 δ := ball_subset_ball (half_le_self hδ.le) hz
      rw [hfm z hzb, norm_mul, norm_pow]
      calc ‖z last‖ ^ m * ‖divLast last m φ z‖
          = ‖z last‖ ^ m * ‖gm (z last)‖ := by simp [gm]
        _ ≤ ‖z last‖ ^ m * (M₀ / R ^ m) :=
            mul_le_mul_of_nonneg_left hgm_z (pow_nonneg (norm_nonneg _) m)
        _ = M₀ * (‖z last‖ / R) ^ m := by
            rw [div_pow ‖z last‖ R, ← mul_div_assoc, mul_comm (‖z last‖ ^ m) M₀, mul_div_assoc]
    have htend : Tendsto (fun m : ℕ => M₀ * (‖z last‖ / R) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).const_mul M₀
    have hle0 : ‖φ z‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
    exact hφz (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  classical
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rcases hm_spec with ⟨u, hu, hul, hune⟩
    refine hune ?_
    change divLast last m φ u = 0
    rw [hm0']; exact hvan0 u hu hul
  obtain ⟨hdm, hfm⟩ := hind m (fun l hl u hu hul => by
    by_contra hne'
    exact Nat.find_min hex hl ⟨u, hu, hul, hne'⟩)
  exact ⟨m, divLast last m φ, hm1, hdm, hfm, hm_spec⟩

/-- Minimum-modulus surjectivity lemma: if `q` is holomorphic on `closedBall 0 r` with
`‖q ζ‖ ≥ c₀ > 0`, then every `w` with `‖w‖ < c₀ * r ^ m / 2` equals `ζ ^ m * q ζ` for some
`ζ ∈ closedBall 0 r` (for `m ≥ 1`). -/
private lemma exists_root_pow_mul {m : ℕ} (hm : 1 ≤ m) {r c₀ : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (closedBall 0 r))
    (hq_lb : ∀ ζ ∈ sphere (0 : ℂ) r, c₀ ≤ ‖q ζ‖)
    {w : ℂ} (hw : ‖w‖ < c₀ * r ^ m / 2) :
    ∃ ζ ∈ closedBall (0 : ℂ) r, ζ ^ m * q ζ = w := by
  by_cases hw0 : w = 0
  · exact ⟨0, mem_closedBall_self hr.le, by simp [hw0, zero_pow (by omega : m ≠ 0)]⟩
  by_contra hnoroot
  push Not at hnoroot
  let F : ℂ → ℂ := fun ζ => (ζ ^ m * q ζ - w)⁻¹
  have hF : DiffContOnCl ℂ F (ball 0 r) := by
    refine (DifferentiableOn.diffContOnCl (s := ball 0 r) ?_)
    rw [closure_ball 0 hr.ne']
    intro ζ hζ
    exact (((differentiableWithinAt_id.pow m).mul (hq ζ hζ)).sub_const w).inv
      (sub_ne_zero.mpr (hnoroot ζ hζ))
  have hF_bd : ∀ ζ ∈ frontier (ball (0 : ℂ) r), ‖F ζ‖ ≤ (c₀ * r ^ m / 2)⁻¹ := by
    rw [frontier_ball 0 hr.ne']
    intro ζ hζ
    have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hlb : c₀ * r ^ m / 2 ≤ ‖ζ ^ m * q ζ - w‖ := by
      have h1 : c₀ * r ^ m ≤ ‖ζ ^ m * q ζ‖ := by
        rw [norm_mul, norm_pow, hζn, mul_comm]
        exact mul_le_mul_of_nonneg_left (hq_lb ζ hζ) (pow_nonneg hr.le m)
      have h2 := norm_sub_norm_le (ζ ^ m * q ζ) w
      linarith
    dsimp only [F]; rw [norm_inv]
    exact inv_anti₀ (by positivity) hlb
  have hF0 : ‖F 0‖ ≤ (c₀ * r ^ m / 2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF hF_bd
      (by rw [closure_ball 0 hr.ne']; exact mem_closedBall_self hr.le)
  have hF0_val : ‖F 0‖ = ‖w‖⁻¹ := by simp [F, zero_pow (by omega : m ≠ 0)]
  rw [hF0_val] at hF0
  have : c₀ * r ^ m / 2 ≤ ‖w‖ := (inv_le_inv₀ (norm_pos_iff.mpr hw0) (by positivity)).mp hF0
  linarith

/-- One-dimensional Riemann + parametric Cauchy extension across a bounded codimension-1 locus
`{t_{n-1} = 0}` on a polydisk `ball u₁ ε`. -/
private lemma extend_bounded_codim_one {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (last : Fin n) {u₁ : CSpace n} (hul : u₁ last = 0) {ε M : ℝ} (hε : 0 < ε)
    {Ω' : Set (CSpace n)} (hΩ' : IsOpen Ω') {fTil : CSpace n → E}
    (hfTil : DifferentiableOn ℂ fTil Ω')
    (hcompl : ∀ t ∈ ball u₁ ε, t last ≠ 0 → t ∈ Ω')
    (hbnd : ∀ t ∈ ball u₁ ε, ‖fTil t‖ ≤ M) :
    ∃ FTil : CSpace n → E, DifferentiableOn ℂ FTil (ball u₁ (ε / 2)) ∧
      ∀ t ∈ ball u₁ (ε / 2) ∩ Ω', FTil t = fTil t := by
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let R : ℝ := 3 * ε / 4
  have hR : 0 < R := by positivity
  have hupd_ball : ∀ t ∈ ball u₁ (ε / 2), ∀ ζ : ℂ, ‖ζ‖ < ε →
      Function.update t last ζ ∈ ball u₁ ε := by
    intro t ht ζ hζ
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i; by_cases hi : i = last
    · subst hi; simpa [hul] using hζ
    · simp only [Function.update_of_ne hi]
      exact lt_trans ((dist_pi_lt_iff (half_pos hε)).mp ht i) (half_lt_self hε)
  have hupd_Ω : ∀ t ∈ ball u₁ (ε / 2), ∀ ζ ∈ sphere (0 : ℂ) R,
      Function.update t last ζ ∈ Ω' := by
    intro t ht ζ hζ
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    refine hcompl _ (hupd_ball t ht ζ (by rw [hζn]; simp [R]; linarith)) ?_
    simp only [Function.update_self]; intro h0; rw [h0, norm_zero] at hζn; linarith
  have hsep : ∀ t ∈ ball u₁ (ε / 2), ∀ ζ ∈ sphere (0 : ℂ) R, ε / 4 ≤ ‖ζ - t last‖ := by
    intro t ht ζ hζ
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have htl : ‖t last‖ < ε / 2 := by
      simpa [hul] using (dist_pi_lt_iff (half_pos hε)).mp ht last
    have := norm_sub_norm_le ζ (t last)
    dsimp [R] at hζn; linarith
  let G : CSpace n → ℂ → E := fun t ζ => (ζ - t last)⁻¹ • fTil (Function.update t last ζ)
  let FTil : CSpace n → E := fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), G t ζ
  have hFTil_diff : DifferentiableOn ℂ FTil (ball u₁ (ε / 2)) := by
    refine DifferentiableOn.const_smul ?_ _
    refine differentiableOn_circleIntegral_param isOpen_ball hR ?_ ?_ ?_
    · intro t ht ζ hζ
      have hne : ζ - t last ≠ 0 := by
        intro h0; have := hsep t ht ζ hζ; rw [h0, norm_zero] at this; linarith
      have hc : Continuous (fun w : ℂ => Function.update t last w) :=
        continuous_pi fun i => by
          by_cases hi : i = last
          · subst hi; simpa only [Function.update_self] using continuous_id'
          · have hfn : (fun w : ℂ => Function.update t last w i) = fun _ => t i :=
              funext fun _ => Function.update_of_ne hi _ _
            rw [hfn]; exact continuous_const
      exact (((continuousAt_id.sub continuousAt_const).inv₀ hne).smul
        (ContinuousAt.comp
          (hfTil.differentiableAt (hΩ'.mem_nhds (hupd_Ω t ht ζ hζ))).continuousAt
          hc.continuousAt)).continuousWithinAt
    · intro ζ hζ t ht
      have hne : ζ - t last ≠ 0 := by
        intro h0; have := hsep t ht ζ hζ; rw [h0, norm_zero] at this; linarith
      have hdu : Differentiable ℂ (fun s : CSpace n => Function.update s last ζ) :=
        differentiable_pi.mpr fun i => by
          by_cases hi : i = last
          · subst hi; simp
          · simpa [hi] using differentiable_apply i
      have happ : DifferentiableAt ℂ (fun s : CSpace n => s last) t := differentiableAt_apply last t
      exact ((((differentiableAt_const ζ).sub happ).inv hne).smul
        ((hfTil.differentiableAt (hΩ'.mem_nhds (hupd_Ω t ht ζ hζ))).comp t
          (hdu t))).differentiableWithinAt
    · intro t₀ ht₀
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp isOpen_ball t₀ ht₀
      refine ⟨δ, hδ, (ε / 4)⁻¹ * M₀, hδsub, fun t ht ζ hζ => ?_⟩
      have htb := hδsub ht
      rw [norm_smul, norm_inv]
      refine mul_le_mul (inv_anti₀ (by positivity) (hsep t htb ζ hζ)) ?_ (norm_nonneg _)
        (by positivity)
      have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
      exact (hbnd _ (hupd_ball t htb ζ (by rw [hζn]; simp [R]; linarith))).trans (le_max_left M 0)
  refine ⟨FTil, hFTil_diff, fun t ⟨htb, htΩ⟩ => ?_⟩
  have heq_ne : ∀ s ∈ ball u₁ (ε / 2), s last ≠ 0 → FTil s = fTil s := by
    intro s hsb hsl
    let g₁ : ℂ → E := fun ζ => fTil (Function.update s last ζ)
    have hg₁_punc : DifferentiableOn ℂ g₁ (ball 0 ε \ {0}) := by
      intro ζ ⟨hζ, hζ0⟩
      have hc : DifferentiableAt ℂ (fun w : ℂ => Function.update s last w) ζ :=
        differentiableAt_pi.mpr fun i => by
          by_cases hi : i = last
          · subst hi; simp
          · simp [hi]
      have hmem : Function.update s last ζ ∈ Ω' :=
        hcompl _ (hupd_ball s hsb ζ (by simpa using hζ)) (by simpa using hζ0)
      exact ((hfTil.differentiableAt (hΩ'.mem_nhds hmem)).comp ζ hc).differentiableWithinAt
    have hg₁_bnd : BddAbove (norm ∘ g₁ '' (ball 0 ε \ {0})) := by
      refine ⟨M₀, ?_⟩
      rintro _ ⟨ζ, ⟨hζ, _⟩, rfl⟩
      exact (hbnd _ (hupd_ball s hsb ζ (mem_ball_zero_iff.mp hζ))).trans (le_max_left M 0)
    have hg₁_rem : DifferentiableOn ℂ (Function.update g₁ 0 (limUnder (𝓝[≠] 0) g₁)) (ball 0 ε) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove
        (isOpen_ball.mem_nhds (mem_ball_self hε)) hg₁_punc hg₁_bnd
    have hg₁_cl : DiffContOnCl ℂ (Function.update g₁ 0 (limUnder (𝓝[≠] 0) g₁)) (ball 0 R) :=
      (hg₁_rem.mono (by
        rw [closure_ball 0 hR.ne']
        exact closedBall_subset_ball (by simp [R]; linarith))).diffContOnCl
    have hsl_in : s last ∈ ball (0 : ℂ) R := by
      have : ‖s last‖ < ε / 2 := by simpa [hul] using (dist_pi_lt_iff (half_pos hε)).mp hsb last
      rw [mem_ball, dist_zero_right]; simp [R]; linarith
    have hcau := hg₁_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hsl_in
    rw [Function.update_of_ne hsl] at hcau
    have hcongr : ∮ ζ in C(0, R),
        (ζ - s last)⁻¹ • Function.update g₁ 0 (limUnder (𝓝[≠] 0) g₁) ζ =
        ∮ ζ in C(0, R), G s ζ := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
      have hne : ζ ≠ 0 := by
        intro h0; have := mem_sphere_zero_iff_norm.mp hζ; rw [h0, norm_zero] at this; linarith
      simp [G, g₁, hne]
    rw [hcongr] at hcau
    simpa [FTil, g₁] using hcau
  by_cases htl : t last ≠ 0
  · exact heq_ne t htb htl
  · push Not at htl
    let seq : ℕ → CSpace n := fun m => Function.update t last (((ε / 4 : ℝ) : ℂ) / ((m : ℂ) + 1))
    have hseq_lim : Tendsto seq atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]; intro i; by_cases hi : i = last
      · subst hi; simp only [seq, Function.update_self, htl]
        have h0 : Tendsto (fun m : ℕ => (ε / 4) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · simp [seq, hi]
    have hseq_eq : ∀ᶠ m in atTop, fTil (seq m) = FTil (seq m) := by
      filter_upwards [hseq_lim.eventually (isOpen_ball.mem_nhds htb)] with m hm
      refine (heq_ne (seq m) hm ?_).symm
      simp only [seq, Function.update_self]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (by exact_mod_cast Nat.succ_ne_zero m)
    exact tendsto_nhds_unique
      ((hFTil_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds htb)).tendsto.comp hseq_lim)
      (((hfTil.continuousOn.continuousAt (hΩ'.mem_nhds htΩ)).tendsto.comp hseq_lim).congr'
        hseq_eq)

end RemovableExtension

/-- Cauchy-integral extension along a complex line `t + s • uStar` on which `fTil` is holomorphic
near the circle `‖s‖ = rs` and at all points off a coordinate hyperplane `t last = 0`. -/
private lemma extend_line_cauchy {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {fTil : CSpace n → E} {Ω' : Set (CSpace n)} (hΩ'_open : IsOpen Ω')
    (hfTil_diff : DifferentiableOn ℂ fTil Ω')
    (last : Fin n) {uStar : CSpace n} {σ rs : ℝ} (hσ : 0 < σ) (hrs : 0 < rs)
    (hshift_Ω' : ∀ t ∈ ball (0 : CSpace n) σ, ∀ s ∈ sphere (0 : ℂ) rs, t + s • uStar ∈ Ω')
    (hslice_Ω' : ∀ t ∈ ball (0 : CSpace n) σ, t last ≠ 0 →
      ∀ s : ℂ, ‖s‖ ≤ rs → t + s • uStar ∈ Ω') :
    ∃ FTil : CSpace n → E, DifferentiableOn ℂ FTil (ball 0 σ) ∧
      ∀ t ∈ ball (0 : CSpace n) σ ∩ Ω', FTil t = fTil t := by
  let G : CSpace n → ℂ → E := fun t s => s⁻¹ • fTil (t + s • uStar)
  let FTil : CSpace n → E :=
    fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ s in C(0, rs), G t s
  have hFTil_diff : DifferentiableOn ℂ FTil (ball 0 σ) := by
    refine DifferentiableOn.const_smul ?_ _
    refine differentiableOn_circleIntegral_param isOpen_ball hrs ?_ ?_ ?_
    · intro t ht s hs
      have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs; linarith
      have hf_at : ContinuousAt fTil (t + s • uStar) :=
        (hfTil_diff.differentiableAt (hΩ'_open.mem_nhds (hshift_Ω' t ht s hs))).continuousAt
      have hsh : ContinuousAt (fun w : ℂ => t + w • uStar) s :=
        (continuousAt_id.smul_const uStar).const_add t
      exact ((continuousAt_id.inv₀ hs0).smul
        (ContinuousAt.comp (f := fun w : ℂ => t + w • uStar)
          (g := fTil) hf_at hsh)).continuousWithinAt
    · intro s hs t ht
      exact (((hfTil_diff.differentiableAt (hΩ'_open.mem_nhds (hshift_Ω' t ht s hs))).comp t
        (differentiableAt_id.add_const _)).const_smul s⁻¹).differentiableWithinAt
    · intro t₁ ht₁
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_ball t₁ ht₁
      let K : Set (CSpace n × ℂ) := closedBall t₁ (ε / 2) ×ˢ sphere 0 rs
      have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere 0 rs)
      have hKcont : ContinuousOn (fun p : CSpace n × ℂ => ‖G p.1 p.2‖) K := by
        rintro ⟨t, s⟩ ⟨ht, hs⟩
        have htb := hεsub (closedBall_subset_ball (half_lt_self hε) ht)
        have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs; linarith
        have hf_at : ContinuousAt fTil (t + s • uStar) :=
          (hfTil_diff.differentiableAt (hΩ'_open.mem_nhds (hshift_Ω' t htb s hs))).continuousAt
        have hadd : ContinuousAt (fun p : CSpace n × ℂ => p.1 + p.2 • uStar) (t, s) :=
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
        exact ((continuous_snd.continuousAt.inv₀ hs0).smul
          (ContinuousAt.comp (g := fTil) hf_at hadd)).norm.continuousWithinAt
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hKcont
      exact ⟨ε / 2, half_pos hε, M, (ball_subset_ball (half_le_self hε.le)).trans hεsub,
        fun t ht s hs => (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hM (t, s) ⟨ball_subset_closedBall ht, hs⟩)⟩
  have heq_ne : ∀ t ∈ ball (0 : CSpace n) σ, t last ≠ 0 → FTil t = fTil t := by
    intro t ht htl
    have hg1 : DiffContOnCl ℂ (fun s : ℂ => fTil (t + s • uStar)) (ball 0 rs) := by
      refine DifferentiableOn.diffContOnCl fun s hs => ?_
      rw [closure_ball 0 hrs.ne'] at hs
      have hmem : t + s • uStar ∈ Ω' := hslice_Ω' t ht htl s (mem_closedBall_zero_iff.mp hs)
      exact ((hfTil_diff.differentiableAt (hΩ'_open.mem_nhds hmem)).comp s
        ((differentiableAt_id.smul_const uStar).const_add t)).differentiableWithinAt
    have hcau := hg1.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hrs)
    simpa [FTil, G] using hcau
  refine ⟨FTil, hFTil_diff, ?_⟩
  rintro t ⟨ht, htΩ⟩
  by_cases htl : t last ≠ 0
  · exact heq_ne t ht htl
  · push Not at htl
    let seq : ℕ → CSpace n :=
      fun l => Function.update t last (((σ / 2 : ℝ) : ℂ) / ((l : ℂ) + 1))
    have hseq_lim : Tendsto seq atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]; intro i; by_cases hi : i = last
      · subst hi; simp only [seq, Function.update_self, htl]
        have h0 : Tendsto (fun l : ℕ => (σ / 2) / ((l : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0c := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
        refine h0c.congr fun l => ?_
        dsimp only [Function.comp_apply]; push_cast; rfl
      · simp [seq, hi]
    have hseq_eq : ∀ᶠ l in atTop, FTil (seq l) = fTil (seq l) := by
      filter_upwards [hseq_lim.eventually (isOpen_ball.mem_nhds ht)] with l hl
      refine heq_ne (seq l) hl ?_
      simp only [seq, Function.update_self]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hσ).ne')
        (by exact_mod_cast Nat.succ_ne_zero l)
    have hlim1 : Tendsto (FTil ∘ seq) atTop (𝓝 (FTil t)) :=
      (hFTil_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.comp hseq_lim
    have hlim2 : Tendsto (FTil ∘ seq) atTop (𝓝 (fTil t)) :=
      ((hfTil_diff.continuousOn.continuousAt (hΩ'_open.mem_nhds htΩ)).tendsto.comp
        hseq_lim).congr' (hseq_eq.mono fun _ hl => hl.symm)
    exact tendsto_nhds_unique hlim1 hlim2

section MainTheorem

/-- **Local holomorphic left-factor theorem.** Let `U, V ⊆ ℂⁿ` be open sets with `U` connected,
let `g : ℂⁿ → ℂⁿ` be holomorphic on `U` with `g '' U = V`, and let `f : ℂⁿ → E` (into any complete
complex normed space `E`) be an arbitrary map such that `f ∘ g` is holomorphic on `U`. Then `f` is
holomorphic on `V`. -/
theorem differentiableOn_of_comp_surjective {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U V : Set (CSpace n)} (hU : IsOpen U) (hUconn : IsPreconnected U) (hV : IsOpen V)
    {f : CSpace n → E} {g : CSpace n → CSpace n}
    (hg : DifferentiableOn ℂ g U) (hsurj : g '' U = V)
    (hfg : DifferentiableOn ℂ (f ∘ g) U) :
    DifferentiableOn ℂ f V := by
  by_cases hUne : ¬ U.Nonempty
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    rw [← hsurj, hUne, image_empty]; exact differentiableOn_empty
  push Not at hUne
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : Subsingleton (CSpace 0) := inferInstance
    have hconst : Differentiable ℂ f := by
      have : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
      rw [this]; exact differentiable_const _
    exact hconst.differentiableOn
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let last : Fin n := ⟨n - 1, by omega⟩
  -- Step 1: Non-identically-vanishing Jacobian determinant of `g` on `U`.
  obtain ⟨zStar, hzStar, hdetStar⟩ := exists_jacDet_ne_zero hn hU hV hUne hg hsurj
  let jacDet : CSpace n → ℂ := fun z => (jacMat g z).det
  have hjacDet : DifferentiableOn ℂ jacDet U :=
    differentiableOn_submatrix_det hU hg _root_.id _root_.id
  -- Step 2: Open locus `Ω ⊆ V` where `f` is locally holomorphic, and closed bad set `Ebad = V \ Ω`.
  let Ω : Set (CSpace n) := {y ∈ V | ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧ DifferentiableOn ℂ f W}
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨_, W, hW, hyW, hWV, hfW⟩
    exact eventually_of_mem (hW.mem_nhds hyW) fun y' hy' => ⟨hWV hy', W, hW, hy', hWV, hfW⟩
  have hf_Ω : DifferentiableOn ℂ f Ω := by
    rintro y ⟨_, W, hW, hyW, _, hfW⟩
    exact (hfW.differentiableAt (hW.mem_nhds hyW)).differentiableWithinAt
  have hreg_in_Ω : ∀ z ∈ U, jacDet z ≠ 0 → g z ∈ Ω := by
    intro z hz hdz
    obtain ⟨e, he_fun, hze, heU, hgzt⟩ := exists_localBihol_of_det_ne_zero hU hg hz hdz
    have htV : e.target ⊆ V := by
      intro y hy
      rw [← hsurj]
      exact ⟨e.invFun y, heU (e.inv_mapsTo hy), he_fun ▸ e.right_inv y hy⟩
    have hf_t : DifferentiableOn ℂ f e.target := by
      have hcomp : DifferentiableOn ℂ ((f ∘ g) ∘ e.invFun) e.target :=
        hfg.comp e.diff_invFun fun y hy => heU (e.inv_mapsTo hy)
      refine hcomp.congr fun y hy => ?_
      simp only [Function.comp_apply]
      rw [← he_fun, e.right_inv y hy]
    exact ⟨htV hgzt, e.target, e.isOpen_target, hgzt, htV, hf_t⟩
  -- Consistency lemma: any holomorphic extension on an open `B ⊆ V` matching `f` on `B ∩ Ω`
  -- matches `f` on all of `B`, forcing `B ⊆ Ω`.
  have hconsist : ∀ {B : Set (CSpace n)} (hB : IsOpen B) (hBV : B ⊆ V) {F : CSpace n → E},
      DifferentiableOn ℂ F B → (∀ y ∈ B ∩ Ω, F y = f y) → B ⊆ Ω := by
    intro B hB hBV F hF hagree
    suffices heq : EqOn F f B by
      intro y hy; exact ⟨hBV hy, B, hB, hy, hBV, hF.congr fun w hw => (heq hw).symm⟩
    intro y hy
    rcases (hsurj ▸ hBV hy : y ∈ g '' U) with ⟨z, hzU, rfl⟩
    have hcont_g : ContinuousAt g z := (hg.differentiableAt (hU.mem_nhds hzU)).continuousAt
    have hseq : ∀ m : ℕ, ∃ w ∈ ball z ((1 : ℝ) / (m + 1)) ∩ (g ⁻¹' B) ∩ U, jacDet w ≠ 0 := by
      intro m
      have hO : ball z ((1 : ℝ) / (m + 1)) ∩ g ⁻¹' B ∈ 𝓝 z :=
        Filter.inter_mem (ball_mem_nhds z (by positivity))
          (hcont_g.preimage_mem_nhds (hB.mem_nhds hy))
      rcases exists_tendsto_ne_zero hU hjacDet hzU hzStar (fun _ _ => rfl) hUconn hdetStar hO with
        ⟨w, ⟨hw1, hwU⟩, hwn⟩
      exact ⟨w, ⟨hw1, hwU⟩, hwn⟩
    choose seq hseq_in hseq_ne using hseq
    have hseq_lim : Tendsto seq atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm => lt_trans (hseq_in m).1.1 ?_⟩
      refine lt_of_le_of_lt ?_ hN
      have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hfg_eq : ∀ m : ℕ, F (g (seq m)) = (f ∘ g) (seq m) := fun m =>
      hagree (g (seq m)) ⟨(hseq_in m).1.2, hreg_in_Ω (seq m) (hseq_in m).2 (hseq_ne m)⟩
    have h1 : Tendsto (fun m => F (g (seq m))) atTop (𝓝 (F (g z))) :=
      ((hF.continuousOn.continuousAt (hB.mem_nhds hy)).tendsto.comp (hcont_g.tendsto.comp hseq_lim))
    have h2 : Tendsto (fun m => (f ∘ g) (seq m)) atTop (𝓝 ((f ∘ g) z)) :=
      ((hfg.continuousOn.continuousAt (hU.mem_nhds hzU)).tendsto.comp hseq_lim)
    exact tendsto_nhds_unique h1 (h2.congr fun m => (hfg_eq m).symm)
  -- Pullback version of `hconsist` through a shifted target chart `Φ₀` mapping `B ⊆ V` into `T`.
  let Ebad : Set (CSpace n) := V \ Ω
  suffices hE_empty : Ebad = ∅ by
    refine hf_Ω.mono fun y hyV => ?_
    by_contra hyΩ
    exact Set.notMem_empty y (hE_empty ▸ ⟨hyV, hyΩ⟩)
  by_contra hE_ne
  rcases Set.nonempty_iff_ne_empty.mpr hE_ne with ⟨y_bad, hy_bad⟩
  -- Step 3: Stratify `C = {z ∈ U | jacDet z = 0}` into countably many `RankChart`s.
  obtain ⟨T0, hT0cnt, hT0spec, hT0cov⟩ :=
    cover_zeroSet hn hU hUconn hjacDet hzStar hdetStar
  have hper_t0 : ∀ p : T0, ∃ Cp : Set (RankChart n U g), Cp.Countable ∧
      p.1.1.toFun '' (ball 0 p.1.2 ∩ sliceSet n (n - 1)) ⊆ ⋃ c ∈ Cp, c.compactSet := by
    rintro ⟨⟨ι, ρ⟩, hp⟩
    obtain ⟨hρ, hsrc, htgt⟩ := hT0spec _ hp
    exact cover_slice_by_rankCharts hU hg (n - 1) (Nat.sub_le n 1) ι ρ hρ hsrc htgt
      (fun h => absurd h (by omega))
  choose Cp hCp using hper_t0
  have : Countable T0 := hT0cnt.to_subtype
  let Call : Set (RankChart n U g) := ⋃ p : T0, Cp p
  have hCall : Call.Countable := Set.countable_iUnion fun p => (hCp p).1
  have : Countable Call := hCall.to_subtype
  have hE_cov : Ebad ⊆ ⋃ c : Call, g '' c.1.compactSet := by
    intro y ⟨hyV, hyΩ⟩
    rcases (hsurj ▸ hyV : y ∈ g '' U) with ⟨z, hzU, rfl⟩
    have hdz : jacDet z = 0 := by by_contra h; exact hyΩ (hreg_in_Ω z hzU h)
    rcases mem_iUnion₂.mp (hT0cov ⟨hzU, hdz⟩) with ⟨p, hp, hzp⟩
    rcases mem_iUnion₂.mp ((hCp ⟨p, hp⟩).2 hzp) with ⟨c, hcc, hzc⟩
    exact mem_iUnion.mpr ⟨⟨c, mem_iUnion.mpr ⟨⟨p, hp⟩, hcc⟩⟩, ⟨z, hzc, rfl⟩⟩
  -- Step 4: Baire category theorem on the complete-metrizable closed subspace `Ebad ∩ closedBall`.
  obtain ⟨ε₀, hε₀, hε₀V⟩ := Metric.isOpen_iff.mp hV y_bad hy_bad.1
  let X : Set (CSpace n) := closedBall y_bad (ε₀ / 2) \ Ω
  have hX_closed : IsClosed X := isClosed_closedBall.sdiff hΩ_open
  have hX_sub : X ⊆ Ebad := fun y ⟨hycl, hyΩ⟩ =>
    ⟨hε₀V (closedBall_subset_ball (half_lt_self hε₀) hycl), hyΩ⟩
  have : CompleteSpace X := hX_closed.isComplete.completeSpace_coe
  let FX : Call → Set X := fun c => Subtype.val ⁻¹' (g '' c.1.compactSet)
  have hFX_closed : ∀ c : Call, IsClosed (FX c) := fun c => by
    have hsub : c.1.compactSet ⊆ U := by
      rintro _ ⟨u, hu, rfl⟩
      exact c.1.hι_tgt (c.1.ι.mapsTo (by rw [c.1.hι_src]; exact c.1.compactSet_subset_ball hu))
    exact ((c.1.isCompact_compactSet.image_of_continuousOn
      (hg.continuousOn.mono hsub)).isClosed).preimage continuous_subtype_val
  have hFX_univ : (⋃ c : Call, FX c) = univ := by
    ext x; simp only [FX, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hE_cov (hX_sub x.2))
  have hX_dense := dense_iUnion_interior_of_closed hFX_closed hFX_univ
  let UX : Set X := Subtype.val ⁻¹' ball y_bad (ε₀ / 2)
  have hUX_open : IsOpen UX := isOpen_ball.preimage continuous_subtype_val
  have hUX_ne : UX.Nonempty :=
    ⟨⟨y_bad, mem_closedBall_self (half_pos hε₀).le, hy_bad.2⟩, mem_ball_self (half_pos hε₀)⟩
  rcases hX_dense.inter_open_nonempty UX hUX_open hUX_ne with ⟨⟨y₀, hy₀X⟩, hy₀U, hy₀i⟩
  rcases mem_iUnion.mp hy₀i with ⟨⟨c, hc_mem⟩, hy₀c⟩
  have hint_open : IsOpen (interior (FX ⟨c, hc_mem⟩)) := isOpen_interior
  rcases isOpen_induced_iff.mp hint_open with ⟨W₀, hW₀, hW₀eq⟩
  have hy₀W : y₀ ∈ W₀ := by
    have : (⟨y₀, hy₀X⟩ : X) ∈ Subtype.val ⁻¹' W₀ := hW₀eq ▸ hy₀c
    exact this
  let B₀ : Set (CSpace n) := W₀ ∩ ball y_bad (ε₀ / 2)
  have hB₀_open : IsOpen B₀ := hW₀.inter isOpen_ball
  have hy₀B₀ : y₀ ∈ B₀ := ⟨hy₀W, hy₀U⟩
  have hB₀_V : B₀ ⊆ V :=
    inter_subset_right.trans ((ball_subset_ball (half_le_self hε₀.le)).trans hε₀V)
  have hB₀_stratum : Ebad ∩ B₀ ⊆ g '' c.compactSet := by
    rintro y ⟨⟨_, hyΩ⟩, hyW, hyb⟩
    have hyX : y ∈ X := ⟨ball_subset_closedBall hyb, hyΩ⟩
    have hyint : (⟨y, hyX⟩ : X) ∈ interior (FX ⟨c, hc_mem⟩) := hW₀eq ▸ hyW
    have hfx : (⟨y, hyX⟩ : X) ∈ FX ⟨c, hc_mem⟩ := interior_subset hyint
    exact hfx
  have hy₀E : y₀ ∈ Ebad := hX_sub hy₀X
  rcases hB₀_stratum ⟨hy₀E, hy₀B₀⟩ with ⟨_, ⟨u₀, ⟨hu₀cl, hu₀sl⟩, rfl⟩, hy₀_eq⟩
  have hu₀b : u₀ ∈ ball 0 c.ρ := c.compactSet_subset_ball ⟨hu₀cl, hu₀sl⟩
  obtain ⟨hy₀Φ, hΦu₀⟩ := c.hmaps u₀ hu₀b hu₀sl
  rw [hy₀_eq] at hy₀Φ hΦu₀
  let t_base : CSpace n := c.Φ.toFun y₀
  have ht_base_van : ∀ j : Fin n, c.r ≤ j.val → t_base j = 0 := fun j hj => by
    simp [t_base, hΦu₀ j, not_lt.mpr hj]
  -- Centered coordinates `t ↦ c.Φ.invFun (t + t_base)` near `0 ↔ y₀`.
  let B₁ : Set (CSpace n) := B₀ ∩ c.Φ.source
  have hB₁_open : IsOpen B₁ := hB₀_open.inter c.Φ.isOpen_source
  have hy₀B₁ : y₀ ∈ B₁ := ⟨hy₀B₀, hy₀Φ⟩
  let T₁ : Set (CSpace n) := {t | t + t_base ∈ c.Φ.target ∧ c.Φ.invFun (t + t_base) ∈ B₁}
  have hT₁_open : IsOpen T₁ := by
    have h1 := c.Φ.diff_invFun.continuousOn.isOpen_inter_preimage c.Φ.isOpen_target hB₁_open
    exact h1.preimage (continuous_id.add continuous_const)
  have h0T₁ : (0 : CSpace n) ∈ T₁ := by
    simpa [T₁, t_base, c.Φ.left_inv y₀ hy₀Φ] using ⟨c.Φ.mapsTo hy₀Φ, hy₀B₁⟩
  obtain ⟨η, hη, hηT₁⟩ := Metric.isOpen_iff.mp hT₁_open 0 h0T₁
  let ψinv : CSpace n → CSpace n := fun t => c.Φ.invFun (t + t_base)
  let Ω' : Set (CSpace n) := {t ∈ ball 0 η | ψinv t ∈ Ω}
  have hψinv_diff : DifferentiableOn ℂ ψinv (ball 0 η) :=
    c.Φ.diff_invFun.comp (differentiable_id.add_const t_base).differentiableOn
      fun t ht => (hηT₁ ht).1
  have hΩ'_open : IsOpen Ω' :=
    hψinv_diff.continuousOn.isOpen_inter_preimage isOpen_ball hΩ_open
  let fTil : CSpace n → E := f ∘ ψinv
  have hfTil_diff : DifferentiableOn ℂ fTil Ω' :=
    hf_Ω.comp (hψinv_diff.mono inter_subset_left) fun _ ht => ht.2
  have hcompl_Ω' : ∀ t ∈ ball (0 : CSpace n) η,
      (∃ j : Fin n, c.r ≤ j.val ∧ t j ≠ 0) → t ∈ Ω' := by
    intro t ht ⟨j, hj, htjne⟩
    refine ⟨ht, ?_⟩
    by_contra hnotΩ
    have hB1 : ψinv t ∈ B₁ := (hηT₁ ht).2
    have hE : ψinv t ∈ Ebad := ⟨hB₀_V hB1.1, hnotΩ⟩
    rcases hB₀_stratum ⟨hE, hB1.1⟩ with ⟨_, ⟨u, hu, rfl⟩, heq⟩
    have hmap := c.hmaps u (c.compactSet_subset_ball hu) hu.2
    have h1 : c.Φ.toFun (ψinv t) j = t j := by
      dsimp only [ψinv]
      rw [c.Φ.right_inv _ (hηT₁ ht).1]
      simp [ht_base_van j hj]
    have h2 : c.Φ.toFun (g (c.ι.toFun u)) j = 0 := by simp [hmap.2 j, not_lt.mpr hj]
    exact htjne (h1 ▸ heq ▸ h2)
  -- Helper pulling a local holomorphic extension `FTil` on an open `P ⊆ ball 0 η` back to `Ω'`.
  have hpull : ∀ {P : Set (CSpace n)} (hP : IsOpen P) (hPη : P ⊆ ball 0 η)
      {FTil : CSpace n → E}, DifferentiableOn ℂ FTil P →
        (∀ t ∈ P ∩ Ω', FTil t = fTil t) → P ⊆ Ω' := by
    intro P hP hPη FTil hFTil hagree
    let B : Set (CSpace n) := B₁ ∩ (fun y => c.Φ.toFun y - t_base) ⁻¹' P
    have hΦsub : DifferentiableOn ℂ (fun y => c.Φ.toFun y - t_base) B₁ :=
      (c.Φ.diff_toFun.mono inter_subset_right).sub_const t_base
    have hB_open : IsOpen B := hΦsub.continuousOn.isOpen_inter_preimage hB₁_open hP
    have hBV : B ⊆ V := inter_subset_left.trans (inter_subset_left.trans hB₀_V)
    let F : CSpace n → E := fun y => FTil (c.Φ.toFun y - t_base)
    have hF : DifferentiableOn ℂ F B :=
      hFTil.comp (hΦsub.mono inter_subset_left) fun _ hy => hy.2
    have hBΩ : B ⊆ Ω := hconsist hB_open hBV hF fun y ⟨⟨hyB1, hyP⟩, hyΩ⟩ => by
      have hψ : ψinv (c.Φ.toFun y - t_base) = y := by
        simp [ψinv, c.Φ.left_inv y hyB1.2]
      have htΩ' : c.Φ.toFun y - t_base ∈ Ω' := ⟨hPη hyP, hψ.symm ▸ hyΩ⟩
      simpa [F, fTil, hψ] using hagree _ ⟨hyP, htΩ'⟩
    intro t htP
    refine ⟨hPη htP, hBΩ ⟨(hηT₁ (hPη htP)).2, ?_⟩⟩
    change c.Φ.toFun (c.Φ.invFun (t + t_base)) - t_base ∈ P
    rw [c.Φ.right_inv _ (hηT₁ (hPη htP)).1, add_sub_cancel_right]
    exact htP
  -- Step 5: Split into codimension `≥ 2` (`c.r + 2 ≤ n`) and codimension `1` (`c.r = n - 1`).
  by_cases hcodim2 : c.r + 2 ≤ n
  · obtain ⟨FTil, hFTil, hagree⟩ := extend_codim_two hcodim2 hη hΩ'_open hfTil_diff hcompl_Ω'
    have h0Ω' : (0 : CSpace n) ∈ Ω' :=
      hpull isOpen_ball (ball_subset_ball (half_le_self hη.le)) hFTil hagree
        (mem_ball_self (half_pos hη))
    have hψ0 : ψinv 0 = y₀ := by simp [ψinv, t_base, c.Φ.left_inv y₀ hy₀Φ]
    exact hy₀E.2 (hψ0 ▸ h0Ω'.2)
  · -- Codimension 1: `c.r = n - 1`, hence `c.k = n - 1` (since `c.r ≤ c.k` and `c.k ≤ n`; if
    -- `c.k = n` we restrict to the first `n - 1` coordinates identically!).
    have hr_eq : c.r = n - 1 := by have := c.hrn; omega
    -- Define straightened local map `gTil : ball 0 δ → ball 0 η` around `0 ↔ u₀`.
    let gTil : CSpace n → CSpace n := fun z => c.Φ.toFun (g (c.ι.toFun (z + u₀))) - t_base
    have hgTil0 : gTil 0 = 0 := by simp [gTil, hy₀_eq, t_base]
    have hcont_gTil : ContinuousAt (fun z => g (c.ι.toFun (z + u₀))) 0 := by
      have h1 : ContinuousAt c.ι.toFun u₀ :=
        (c.ι.diff_toFun.differentiableAt
          (c.ι.isOpen_source.mem_nhds (by rwa [c.hι_src]))).continuousAt
      have h2 : ContinuousAt g (c.ι.toFun u₀) :=
        (hg.differentiableAt (hU.mem_nhds (c.hι_tgt (c.ι.mapsTo (by rwa [c.hι_src]))))).continuousAt
      have h0add : ContinuousAt (fun z : CSpace n => z + u₀) 0 :=
        continuousAt_id.add continuousAt_const
      have h21 : ContinuousAt (g ∘ c.ι.toFun) ((0 : CSpace n) + u₀) := by
        rw [zero_add]; exact h2.comp h1
      exact ContinuousAt.comp (f := fun z : CSpace n => z + u₀) (g := g ∘ c.ι.toFun) h21 h0add
    have hmem_δ : ∀ᶠ z in 𝓝 (0 : CSpace n),
        z + u₀ ∈ ball 0 c.ρ ∧ g (c.ι.toFun (z + u₀)) ∈ c.Φ.source ∧ gTil z ∈ ball 0 η := by
      have h1 : ∀ᶠ z in 𝓝 (0 : CSpace n), z + u₀ ∈ ball 0 c.ρ :=
        (continuousAt_id.add continuousAt_const).preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa using hu₀b))
      have h2 : ∀ᶠ z in 𝓝 (0 : CSpace n), g (c.ι.toFun (z + u₀)) ∈ c.Φ.source :=
        hcont_gTil.preimage_mem_nhds
          (c.Φ.isOpen_source.mem_nhds (by rw [zero_add, hy₀_eq]; exact hy₀Φ))
      have h3 : ContinuousAt gTil 0 := by
        have hcΦ : ContinuousAt c.Φ.toFun (g (c.ι.toFun ((0 : CSpace n) + u₀))) :=
          (c.Φ.diff_toFun.differentiableAt (c.Φ.isOpen_source.mem_nhds
            (by rw [zero_add, hy₀_eq]; exact hy₀Φ))).continuousAt
        exact (ContinuousAt.comp (f := fun z => g (c.ι.toFun (z + u₀)))
          (g := c.Φ.toFun) hcΦ hcont_gTil).sub continuousAt_const
      exact h1.and (h2.and (h3.preimage_mem_nhds (by rw [hgTil0]; exact ball_mem_nhds 0 hη)))
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hmem_δ
    have hgTil_diff : DifferentiableOn ℂ gTil (ball 0 δ) := by
      refine (DifferentiableOn.sub_const ?_ t_base)
      refine c.Φ.diff_toFun.comp (hg.comp (c.ι.diff_toFun.comp
        (differentiable_id.add_const u₀).differentiableOn ?_) ?_) ?_
      · intro z hz; rw [c.hι_src]; exact (hδ_spec hz).1
      · intro z hz; exact c.hι_tgt (c.ι.mapsTo (by rw [c.hι_src]; exact (hδ_spec hz).1))
      · intro z hz; exact (hδ_spec hz).2.1
    have hgTil_slice : ∀ u ∈ ball (0 : CSpace n) δ, u last = 0 → gTil u = u := by
      intro u hu hul
      have husl : u + u₀ ∈ sliceSet n c.k := by
        intro i hi
        have hilast : i = last := Fin.ext (by have := c.hrk; have := i.isLt; dsimp [last]; omega)
        subst hilast
        simp [hul, hu₀sl last hi]
      have hmap := c.hmaps (u + u₀) (hδ_spec hu).1 husl
      ext j
      dsimp only [gTil, Pi.sub_apply, t_base]
      rw [hmap.2 j, hΦu₀ j]
      by_cases hj : j.val < c.r
      · simp [hj]
      · have hjl : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        subst hjl; simp [hj, hul]
    -- `gTil_{last}` is not identically zero on `ball 0 (δ / 2)` since `det Dg ≢ 0` on `U`.
    have hgTil_last_ne : ∃ z ∈ ball (0 : CSpace n) (δ / 2), gTil z last ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdgTil_zero : ∀ z ∈ ball (0 : CSpace n) (δ / 2), (jacMat gTil z).det = 0 := by
        intro z hz
        have hcongr : (fun w => gTil w last) =ᶠ[𝓝 z] 0 :=
          eventually_of_mem (isOpen_ball.mem_nhds hz) hall
        have hrow : ∀ j : Fin n, jacMat gTil z last j = 0 := fun j => by
          simp [jacMat, hcongr.fderiv_eq]
        exact Matrix.det_eq_zero_of_row_eq_zero last hrow
      -- Pick `w ∈ c.ι(ball u₀ (δ/2)) ⊆ U` with `jacDet w ≠ 0`, contradiction by chain rule.
      have hu₀_src : u₀ ∈ c.ι.source := by rw [c.hι_src]; exact hu₀b
      have hO : c.ι.target ∈ 𝓝 (c.ι.toFun u₀) :=
        c.ι.isOpen_target.mem_nhds (c.ι.mapsTo hu₀_src)
      have hpre : c.ι.invFun ⁻¹' ball u₀ (δ / 2) ∈ 𝓝 (c.ι.toFun u₀) := by
        have hc : ContinuousAt c.ι.invFun (c.ι.toFun u₀) :=
          (c.ι.diff_invFun.differentiableAt hO).continuousAt
        have hmem : ball u₀ (δ / 2) ∈ 𝓝 (c.ι.invFun (c.ι.toFun u₀)) := by
          rw [c.ι.left_inv u₀ hu₀_src]; exact ball_mem_nhds u₀ (half_pos hδ)
        exact hc.preimage_mem_nhds hmem
      have hpreΦ : g ⁻¹' c.Φ.source ∈ 𝓝 (c.ι.toFun u₀) :=
        (hg.differentiableAt
          (hU.mem_nhds (c.hι_tgt (c.ι.mapsTo hu₀_src)))).continuousAt.preimage_mem_nhds
          (c.Φ.isOpen_source.mem_nhds (by rwa [hy₀_eq]))
      rcases exists_tendsto_ne_zero hU hjacDet (c.hι_tgt (c.ι.mapsTo hu₀_src)) hzStar
        (fun _ _ => rfl) hUconn hdetStar (Filter.inter_mem hO (Filter.inter_mem hpre hpreΦ)) with
        ⟨w, ⟨⟨hwt, hwpre, hwgΦ⟩, hwU⟩, hwn⟩
      let z := c.ι.invFun w - u₀
      have hz : z ∈ ball 0 (δ / 2) := by simpa [z, mem_ball, dist_eq_norm] using hwpre
      have hzw : c.ι.toFun (z + u₀) = w := by simp [z, c.ι.right_inv w hwt]
      have hzu_src : z + u₀ ∈ c.ι.source := by
        rw [c.hι_src]; exact (hδ_spec (ball_subset_ball (half_le_self hδ.le) hz)).1
      -- Invertibility of `fderiv ℂ gTil z` follows from composing three invertible maps.
      have hι_d : DifferentiableAt ℂ c.ι.toFun (z + u₀) :=
        c.ι.diff_toFun.differentiableAt (c.ι.isOpen_source.mem_nhds hzu_src)
      have hι_inv : DifferentiableAt ℂ c.ι.invFun w :=
        c.ι.diff_invFun.differentiableAt (c.ι.isOpen_target.mem_nhds hwt)
      have hg_d : DifferentiableAt ℂ g w := hg.differentiableAt (hU.mem_nhds hwU)
      have hΦ_d : DifferentiableAt ℂ c.Φ.toFun (g w) :=
        c.Φ.diff_toFun.differentiableAt (c.Φ.isOpen_source.mem_nhds hwgΦ)
      have hΦ_inv : DifferentiableAt ℂ c.Φ.invFun (c.Φ.toFun (g w)) :=
        c.Φ.diff_invFun.differentiableAt (c.Φ.isOpen_target.mem_nhds (c.Φ.mapsTo hwgΦ))
      have hmat_zero : ∃ v : CSpace n, v ≠ 0 ∧ (jacMat gTil z).mulVec v = 0 := by
        obtain ⟨v, hvne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdgTil_zero z hz)
        exact ⟨v, hvne, hmv⟩
      rcases hmat_zero with ⟨v, hvne, hmv⟩
      have hgTil_d : DifferentiableAt ℂ gTil z := hgTil_diff.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (half_le_self hδ.le) hz))
      have hfv0 : fderiv ℂ gTil z v = 0 := by rw [fderiv_apply_eq_mulVec hgTil_d, hmv]
      have htr_d : HasFDerivAt (fun s : CSpace n => s + u₀) (ContinuousLinearMap.id ℂ _) z :=
        (hasFDerivAt_id z).add_const u₀
      have hcomp_fd : fderiv ℂ gTil z =
          (fderiv ℂ c.Φ.toFun (g w)).comp ((fderiv ℂ g w).comp (fderiv ℂ c.ι.toFun (z + u₀))) := by
        have h1 : HasFDerivAt (fun s => c.ι.toFun (s + u₀)) (fderiv ℂ c.ι.toFun (z + u₀)) z := by
          simpa using hι_d.hasFDerivAt.comp z htr_d
        have h2 : HasFDerivAt (fun s => g (c.ι.toFun (s + u₀)))
            ((fderiv ℂ g w).comp (fderiv ℂ c.ι.toFun (z + u₀))) z := by
          have hgd' : HasFDerivAt g (fderiv ℂ g w) (c.ι.toFun (z + u₀)) := by
            rw [hzw]; exact hg_d.hasFDerivAt
          exact hgd'.comp z h1
        have h3 : HasFDerivAt gTil
            ((fderiv ℂ c.Φ.toFun (g w)).comp
              ((fderiv ℂ g w).comp (fderiv ℂ c.ι.toFun (z + u₀)))) z := by
          have hΦd' :
              HasFDerivAt c.Φ.toFun (fderiv ℂ c.Φ.toFun (g w)) (g (c.ι.toFun (z + u₀))) := by
            rw [hzw]; exact hΦ_d.hasFDerivAt
          exact (hΦd'.comp z h2).sub_const t_base
        exact h3.fderiv
      rw [hcomp_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hfv0
      have hΦ_inj : fderiv ℂ g w (fderiv ℂ c.ι.toFun (z + u₀) v) = 0 := by
        have hid : (c.Φ.invFun ∘ c.Φ.toFun) =ᶠ[𝓝 (g w)] _root_.id :=
          eventually_of_mem (c.Φ.isOpen_source.mem_nhds hwgΦ) fun y hy => c.Φ.left_inv y hy
        have := congrArg (fun L : CSpace n →L[ℂ] CSpace n =>
          L (fderiv ℂ g w (fderiv ℂ c.ι.toFun (z + u₀) v)))
          ((fderiv_comp (g w) hΦ_inv hΦ_d).symm.trans (hid.fderiv_eq.trans fderiv_fun_id))
        simpa [hfv0] using this.symm
      have hg_inj : fderiv ℂ c.ι.toFun (z + u₀) v = 0 := by
        let eg := fderivEquivOfDetNeZero hg_d hwn
        refine eg.injective ?_
        rw [map_zero]
        exact hΦ_inj
      have hι_inj : v = 0 := by
        have hid : (c.ι.invFun ∘ c.ι.toFun) =ᶠ[𝓝 (z + u₀)] _root_.id :=
          eventually_of_mem (c.ι.isOpen_source.mem_nhds hzu_src) fun y hy => c.ι.left_inv y hy
        have := congrArg (fun L : CSpace n →L[ℂ] CSpace n => L v)
          ((fderiv_comp (z + u₀) (hzw ▸ hι_inv) hι_d).symm.trans
            (hid.fderiv_eq.trans fderiv_fun_id))
        simpa [hg_inj] using this.symm
      exact hvne hι_inj
    -- Factor `gTil z last = (z last)^m * q z` with `m ≥ 1` and `q ≢ 0` on `{u last = 0}`.
    have hgTill_diff : DifferentiableOn ℂ (fun z => gTil z last) (ball 0 δ) :=
      (ContinuousLinearMap.proj last).differentiable.comp_differentiableOn hgTil_diff
    obtain ⟨m, q, hm1, hq_diff, hq_fac, uStar, huStar, huStarL, hquStar⟩ :=
      factor_last_pow last hδ hgTill_diff
        (fun u hu hul => by rw [hgTil_slice u hu hul, hul]) hgTil_last_ne
    -- Subcase B1: Every `u₁ ∈ ball 0 δ` with `u₁ last = 0` and `q u₁ ≠ 0` lies in `Ω'`.
    have hgood_of_q_ne : ∀ u₁ ∈ ball (0 : CSpace n) δ, u₁ last = 0 → q u₁ ≠ 0 → u₁ ∈ Ω' := by
      intro u₁ hu₁ hu₁l hqu₁
      have hu₁η : u₁ ∈ ball 0 η := by
        have := (hδ_spec hu₁).2.2; rwa [hgTil_slice u₁ hu₁ hu₁l] at this
      let Ψ : CSpace n → CSpace n := fun z i => if i = last then z last else gTil z i
      have hΨ_diff : DifferentiableOn ℂ Ψ (ball 0 δ) := by
        rw [differentiableOn_pi]; intro i; dsimp only [Ψ]
        split_ifs
        · exact (differentiable_apply last).differentiableOn
        · exact (ContinuousLinearMap.proj i).differentiable.comp_differentiableOn hgTil_diff
      have hΨu₁ : Ψ u₁ = u₁ := by
        ext i; dsimp only [Ψ]; split_ifs with hi
        · subst hi; rfl
        · rw [hgTil_slice u₁ hu₁ hu₁l]
      have hΨ_det : (jacMat Ψ u₁).det ≠ 0 := by
        -- Upper-triangular: `b < a → jacMat Ψ u₁ a b = 0`.
        have hlt : ∀ a b : Fin n, b < a → jacMat Ψ u₁ a b = 0 := by
          intro a b hba
          have hbl : b ≠ last := by
            intro h; subst h; rw [Fin.lt_def] at hba; have := a.isLt; dsimp [last] at hba; omega
          by_cases ha : a = last
          · subst ha
            have h1 : HasFDerivAt (fun z : CSpace n => z last)
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) last) u₁ :=
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) last).hasFDerivAt
            simp [jacMat, Ψ, h1.fderiv, Ne.symm hbl]
          · have hu₁0 : u₁ + (0 : ℂ) • (Pi.single b 1 : CSpace n) = u₁ := by simp
            have hd : HasDerivAt (fun w : ℂ => Ψ (u₁ + w • Pi.single b 1) a) 0 0 := by
              have hc : ContinuousAt (fun w : ℂ => u₁ + w • (Pi.single b 1 : CSpace n)) 0 :=
                (continuousAt_id.smul_const _).const_add u₁
              have hcongr : (fun w : ℂ => Ψ (u₁ + w • Pi.single b 1) a) =ᶠ[𝓝 0]
                  fun _ => u₁ a := by
                filter_upwards [hc.preimage_mem_nhds
                  (by rw [hu₁0]; exact isOpen_ball.mem_nhds hu₁)] with w hw
                have hwl : (u₁ + w • (Pi.single b 1 : CSpace n)) last = 0 := by
                  simp [hu₁l, Ne.symm hbl]
                simp [Ψ, ha, hgTil_slice _ hw hwl, ne_of_gt hba]
              exact (hasDerivAt_const (0 : ℂ) (u₁ a)).congr_of_eventuallyEq hcongr
            have hchain : HasDerivAt (fun w : ℂ => Ψ (u₁ + w • Pi.single b 1) a)
                (jacMat Ψ u₁ a b) 0 := by
              have h1 : HasFDerivAt (fun x => Ψ x a) (fderiv ℂ (fun x => Ψ x a) u₁)
                  (u₁ + (0 : ℂ) • (Pi.single b 1 : CSpace n)) := by
                rw [hu₁0]
                exact ((differentiableAt_pi.mp (hΨ_diff.differentiableAt
                  (isOpen_ball.mem_nhds hu₁))) a).hasFDerivAt
              have h2 : HasDerivAt (fun w : ℂ => u₁ + w • (Pi.single b 1 : CSpace n))
                  (Pi.single b 1) 0 := by
                simpa using ((hasDerivAt_id (0 : ℂ)).smul_const _).const_add u₁
              exact h1.comp_hasDerivAt (0 : ℂ) h2
            exact hchain.unique hd
        rw [Matrix.det_of_isUpperTriangular fun a b hab => hlt a b hab]
        refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
        by_cases ha : a = last
        · subst ha
          have h1 : HasFDerivAt (fun z : CSpace n => z last)
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) last) u₁ :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) last).hasFDerivAt
          simp [jacMat, Ψ, h1.fderiv]
        · have hu₁0 : u₁ + (0 : ℂ) • (Pi.single a 1 : CSpace n) = u₁ := by simp
          have hd : HasDerivAt (fun w : ℂ => Ψ (u₁ + w • Pi.single a 1) a) 1 0 := by
            have hc : ContinuousAt (fun w : ℂ => u₁ + w • (Pi.single a 1 : CSpace n)) 0 :=
              (continuousAt_id.smul_const _).const_add u₁
            have hcongr : (fun w : ℂ => Ψ (u₁ + w • Pi.single a 1) a) =ᶠ[𝓝 0]
                fun w => u₁ a + w := by
              filter_upwards [hc.preimage_mem_nhds
                (by rw [hu₁0]; exact isOpen_ball.mem_nhds hu₁)] with w hw
              have hwl : (u₁ + w • (Pi.single a 1 : CSpace n)) last = 0 := by
                simp [hu₁l, Ne.symm ha]
              simp [Ψ, ha, hgTil_slice _ hw hwl]
            exact (by simpa using (hasDerivAt_id (0 : ℂ)).const_add (u₁ a) :
              HasDerivAt (fun w : ℂ => u₁ a + w) 1 0).congr_of_eventuallyEq hcongr
          have hchain : HasDerivAt (fun w : ℂ => Ψ (u₁ + w • Pi.single a 1) a)
              (jacMat Ψ u₁ a a) 0 := by
            have h1 : HasFDerivAt (fun x => Ψ x a) (fderiv ℂ (fun x => Ψ x a) u₁)
                (u₁ + (0 : ℂ) • (Pi.single a 1 : CSpace n)) := by
              rw [hu₁0]
              exact ((differentiableAt_pi.mp (hΨ_diff.differentiableAt
                (isOpen_ball.mem_nhds hu₁))) a).hasFDerivAt
            have h2 : HasDerivAt (fun w : ℂ => u₁ + w • (Pi.single a 1 : CSpace n))
                (Pi.single a 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const _).const_add u₁
            exact h1.comp_hasDerivAt (0 : ℂ) h2
          simp [hchain.unique hd]
      obtain ⟨eΨ, heΨ_fun, hu₁s, heΨ_δ, hu₁t⟩ :=
        exists_localBihol_of_det_ne_zero isOpen_ball hΨ_diff hu₁ hΨ_det
      rw [hΨu₁] at hu₁t
      let c₀ : ℝ := ‖q u₁‖ / 2
      have hc₀ : 0 < c₀ := half_pos (norm_pos_iff.mpr hqu₁)
      let qTil : CSpace n → ℂ := q ∘ eΨ.invFun
      have hqTil_diff : DifferentiableOn ℂ qTil eΨ.target :=
        hq_diff.comp eΨ.diff_invFun fun w hw => heΨ_δ (eΨ.inv_mapsTo hw)
      have hqTil_u₁ : qTil u₁ = q u₁ := by
        dsimp only [qTil, Function.comp_apply]
        have : eΨ.invFun u₁ = u₁ := by
          have := eΨ.left_inv u₁ hu₁s; rwa [heΨ_fun, hΨu₁] at this
        rw [this]
      have hqTil_ev : ∀ᶠ w in 𝓝 u₁, w ∈ eΨ.target ∧ c₀ ≤ ‖qTil w‖ := by
        refine Filter.inter_mem (eΨ.isOpen_target.mem_nhds hu₁t) ?_
        have hc : ContinuousAt (fun w => ‖qTil w‖) u₁ :=
          (hqTil_diff.differentiableAt (eΨ.isOpen_target.mem_nhds hu₁t)).continuousAt.norm
        have hlt : c₀ < ‖qTil u₁‖ := by rw [hqTil_u₁]; simp [c₀, norm_pos_iff.mpr hqu₁]
        exact hc.eventually (Ici_mem_nhds hlt)
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.mp hqTil_ev
      obtain ⟨δ₂, hδ₂, hδ₂_η⟩ := Metric.isOpen_iff.mp isOpen_ball u₁ hu₁η
      let r₁ : ℝ := δ₁ / 2
      have hr₁ : 0 < r₁ := half_pos hδ₁
      -- Uniform bound on `(f ∘ g) (c.ι.toFun (eΨ.invFun w + u₀))` for `w ∈ closedBall u₁ r₁`.
      let hpull_fg : CSpace n → E := fun w => (f ∘ g) (c.ι.toFun (eΨ.invFun w + u₀))
      have hfg_cont : ContinuousOn (fun w => ‖hpull_fg w‖) (closedBall u₁ r₁) := by
        intro w hw
        have hwb : w ∈ ball u₁ δ₁ := closedBall_subset_ball (half_lt_self hδ₁) hw
        have hwt : w ∈ eΨ.target := (hδ₁_spec hwb).1
        have hzδ : eΨ.invFun w ∈ ball 0 δ := heΨ_δ (eΨ.inv_mapsTo hwt)
        have hzu_src : eΨ.invFun w + u₀ ∈ c.ι.source := by rw [c.hι_src]; exact (hδ_spec hzδ).1
        have h1 : ContinuousAt eΨ.invFun w :=
          (eΨ.diff_invFun.differentiableAt (eΨ.isOpen_target.mem_nhds hwt)).continuousAt
        have h2 : ContinuousAt c.ι.toFun (eΨ.invFun w + u₀) :=
          (c.ι.diff_toFun.differentiableAt (c.ι.isOpen_source.mem_nhds hzu_src)).continuousAt
        have h3 : ContinuousAt (f ∘ g) (c.ι.toFun (eΨ.invFun w + u₀)) :=
          (hfg.differentiableAt (hU.mem_nhds (c.hι_tgt (c.ι.mapsTo hzu_src)))).continuousAt
        have h1' : ContinuousAt (fun x => eΨ.invFun x + u₀) w := h1.add continuousAt_const
        have h21 : ContinuousAt (fun x => c.ι.toFun (eΨ.invFun x + u₀)) w :=
          ContinuousAt.comp (f := fun x => eΨ.invFun x + u₀) (g := c.ι.toFun) h2 h1'
        exact (ContinuousAt.comp (f := fun x => c.ι.toFun (eΨ.invFun x + u₀))
          (g := f ∘ g) h3 h21).norm.continuousWithinAt
      obtain ⟨M, hM⟩ := (isCompact_closedBall u₁ r₁).exists_bound_of_continuousOn hfg_cont
      let ε₁ : ℝ := min (min r₁ δ₂) (c₀ * r₁ ^ m / 2)
      have hε₁ : 0 < ε₁ := lt_min (lt_min hr₁ hδ₂) (by positivity)
      have hbnd_fTil : ∀ t ∈ ball u₁ ε₁, ‖fTil t‖ ≤ M := by
        intro t ht
        have htr₁ : dist t u₁ < r₁ := lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))
        have htl : ‖t last‖ < c₀ * r₁ ^ m / 2 := by
          have := (dist_pi_lt_iff hε₁).mp ht last
          rw [hu₁l, dist_zero_right] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have hupd_cl : ∀ ζ ∈ closedBall (0 : ℂ) r₁,
            Function.update t last ζ ∈ closedBall u₁ r₁ := by
          intro ζ hζ
          rw [mem_closedBall, dist_pi_le_iff hr₁.le]
          intro i; by_cases hi : i = last
          · subst hi; simpa [hu₁l] using mem_closedBall_zero_iff.mp hζ
          · simp only [Function.update_of_ne hi]
            exact le_of_lt ((dist_pi_lt_iff hr₁).mp htr₁ i)
        have hq1_diff : DifferentiableOn ℂ (fun ζ => qTil (Function.update t last ζ))
            (closedBall 0 r₁) := by
          intro ζ hζ
          have hmem : Function.update t last ζ ∈ eΨ.target :=
            (hδ₁_spec (closedBall_subset_ball (half_lt_self hδ₁) (hupd_cl ζ hζ))).1
          have hc : DifferentiableAt ℂ (fun w => Function.update t last w) ζ :=
            differentiableAt_pi.mpr fun i => by
              by_cases hi : i = last
              · subst hi; simp
              · simp [hi, differentiableAt_const]
          exact ((hqTil_diff.differentiableAt (eΨ.isOpen_target.mem_nhds hmem)).comp ζ
            hc).differentiableWithinAt
        have hq1_lb : ∀ ζ ∈ sphere (0 : ℂ) r₁, c₀ ≤ ‖qTil (Function.update t last ζ)‖ :=
          fun ζ hζ => (hδ₁_spec (closedBall_subset_ball (half_lt_self hδ₁)
            (hupd_cl ζ (sphere_subset_closedBall hζ)))).2
        obtain ⟨ζ, hζcl, hζroot⟩ := exists_root_pow_mul hm1 hr₁ hc₀ hq1_diff hq1_lb htl
        let w : CSpace n := Function.update t last ζ
        have hwcl : w ∈ closedBall u₁ r₁ := hupd_cl ζ hζcl
        have hwt : w ∈ eΨ.target :=
          (hδ₁_spec (closedBall_subset_ball (half_lt_self hδ₁) hwcl)).1
        let z : CSpace n := eΨ.invFun w
        have hzδ : z ∈ ball 0 δ := heΨ_δ (eΨ.inv_mapsTo hwt)
        have hΨz : Ψ z = w := by rw [← heΨ_fun]; exact eΨ.right_inv w hwt
        have hzl : z last = ζ := by
          have := congrFun hΨz last; simpa [Ψ, w] using this
        have hgTilz : gTil z = t := by
          ext i; by_cases hi : i = last
          · subst hi; rw [hq_fac z hzδ, hzl]; exact hζroot
          · have := congrFun hΨz i; simpa [Ψ, hi, w] using this
        have hψt : ψinv t = g (c.ι.toFun (z + u₀)) := by
          rw [← hgTilz]; dsimp only [ψinv, gTil]
          rw [sub_add_cancel, c.Φ.left_inv _ (hδ_spec hzδ).2.1]
        have hfTil_eq : fTil t = hpull_fg w := by simp [fTil, hpull_fg, hψt, z]
        rw [hfTil_eq]
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM w hwcl)
      have hε₁_η : ball u₁ ε₁ ⊆ ball 0 η :=
        (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hδ₂_η
      obtain ⟨FTil, hFTil, hagree⟩ := extend_bounded_codim_one last hu₁l hε₁ hΩ'_open hfTil_diff
        (fun t ht htl => hcompl_Ω' t (hε₁_η ht) ⟨last, by dsimp [last]; omega, htl⟩) hbnd_fTil
      exact hpull isOpen_ball ((ball_subset_ball (half_le_self hε₁.le)).trans hε₁_η) hFTil hagree
        (mem_ball_self (half_pos hε₁))
    -- Subcase B2: Conclude `(0 : CSpace n) ∈ Ω'` whether `q 0 ≠ 0` or `q 0 = 0`.
    have h0Ω' : (0 : CSpace n) ∈ Ω' := by
      by_cases hq0 : q 0 ≠ 0
      · exact hgood_of_q_ne 0 (mem_ball_self hδ) rfl hq0
      · push Not at hq0
        -- `s ↦ q (s • uStar)` is analytic on `ball 0 1` and nonzero at `s = 1` (actually rescale!).
        have huStar_norm : ‖uStar‖ < δ := by simpa using huStar
        have huStar_pos : 0 < ‖uStar‖ :=
          norm_pos_iff.mpr fun h0 => hquStar (by rw [h0]; exact hq0)
        let S₀ : Set ℂ := ball 0 (δ / ‖uStar‖)
        have h1S₀ : (1 : ℂ) ∈ S₀ := by
          simp [S₀, mem_ball, dist_zero_right, (one_lt_div huStar_pos).mpr huStar_norm]
        have h0S₀ : (0 : ℂ) ∈ S₀ := mem_ball_self (div_pos hδ huStar_pos)
        let qa : ℂ → ℂ := fun s => q (s • uStar)
        have hqa_an : AnalyticOnNhd ℂ qa S₀ := by
          refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_ball
          have hmem : s • uStar ∈ ball 0 δ := by
            rw [mem_ball, dist_zero_right, norm_smul]
            exact (lt_div_iff₀ huStar_pos).mp (by simpa [S₀] using hs)
          exact ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).comp s
            (differentiableAt_id.smul_const uStar)).differentiableWithinAt
        have hqa_ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), qa s ≠ 0 := by
          rcases (hqa_an 0 h0S₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
          · exfalso
            exact hquStar (by
              simpa [qa] using hqa_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                (convex_ball _ _).isPreconnected h0S₀ hzero h1S₀)
          · exact hne
        rw [eventually_nhdsWithin_iff] at hqa_ev
        obtain ⟨r₀, hr₀, hr₀_ne⟩ := Metric.eventually_nhds_iff.mp hqa_ev
        let rs : ℝ := min (min (r₀ / 2) ((1 : ℝ) / 2)) (η / (4 * ‖uStar‖))
        have hrs : 0 < rs := lt_min (lt_min (half_pos hr₀) (by norm_num)) (by positivity)
        have hrs_δ : rs * ‖uStar‖ < δ / 2 := by
          have : rs ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
          calc rs * ‖uStar‖ ≤ (1 / 2) * ‖uStar‖ := mul_le_mul_of_nonneg_right this huStar_pos.le
            _ < δ / 2 := by linarith
        have hrs_η : rs * ‖uStar‖ < η / 2 := by
          have : rs ≤ η / (4 * ‖uStar‖) := min_le_right _ _
          calc rs * ‖uStar‖ ≤ η / (4 * ‖uStar‖) * ‖uStar‖ :=
                mul_le_mul_of_nonneg_right this huStar_pos.le
            _ = η / 4 := by field_simp
            _ < η / 2 := by linarith
        have hsph_ne : ∀ s ∈ sphere (0 : ℂ) rs, q (s • uStar) ≠ 0 := by
          intro s hs
          have hsn : ‖s‖ = rs := mem_sphere_zero_iff_norm.mp hs
          have hlt : dist s 0 < r₀ := by
            rw [dist_zero_right, hsn]
            exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₀)
          exact hr₀_ne hlt (by intro h0; rw [h0, norm_zero] at hsn; linarith)
        -- By compactness of `sphere 0 rs`, pick `σ > 0` mapping `ball 0 σ × sphere 0 rs` into `Ω'`.
        have hsph_Ω' : ∀ s ∈ sphere (0 : ℂ) rs, s • uStar ∈ Ω' := by
          intro s hs
          have hsn : ‖s‖ = rs := mem_sphere_zero_iff_norm.mp hs
          have hsb : s • uStar ∈ ball 0 δ := by
            rw [mem_ball, dist_zero_right, norm_smul, hsn]; linarith
          exact hgood_of_q_ne (s • uStar) hsb (by simp [huStarL]) (hsph_ne s hs)
        have hrad : ∀ s : sphere (0 : ℂ) rs, ∃ ρs > 0, ball (s.1 • uStar) (2 * ρs) ⊆ Ω' := by
          intro s
          obtain ⟨ρs, hρs, hsub⟩ := Metric.isOpen_iff.mp hΩ'_open _ (hsph_Ω' s.1 s.2)
          exact ⟨ρs / 2, half_pos hρs, by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)]⟩
        choose ρs hρs hρs_Ω' using hrad
        have hscov : sphere (0 : ℂ) rs ⊆
            ⋃ s : sphere (0 : ℂ) rs, ball s.1 (ρs s / ‖uStar‖) :=
          fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (div_pos (hρs ⟨s, hs⟩) huStar_pos)⟩
        obtain ⟨fin, hfin⟩ := (isCompact_sphere (0 : ℂ) rs).elim_finite_subcover _
          (fun _ => isOpen_ball) hscov
        have hfin_ne : fin.Nonempty := by
          rcases (NormedSpace.sphere_nonempty (x := (0 : ℂ)) (r := rs)).mpr hrs.le with ⟨s, hs⟩
          rcases mem_iUnion₂.mp (hfin hs) with ⟨i, hi, _⟩
          exact ⟨i, hi⟩
        let σ₀ : ℝ := fin.inf' hfin_ne ρs
        have hσ₀ : 0 < σ₀ := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ => hρs i
        let σ : ℝ := min σ₀ (η / 2)
        have hσ : 0 < σ := lt_min hσ₀ (half_pos hη)
        have hshift_Ω' : ∀ t ∈ ball (0 : CSpace n) σ, ∀ s ∈ sphere (0 : ℂ) rs,
            t + s • uStar ∈ Ω' := by
          intro t ht s hs
          rcases mem_iUnion₂.mp (hfin hs) with ⟨i, hi, hsi⟩
          apply hρs_Ω' i
          rw [mem_ball, dist_eq_norm]
          have h1 : ‖t‖ < ρs i := lt_of_lt_of_le (mem_ball_zero_iff.mp ht)
            ((min_le_left _ _).trans (Finset.inf'_le ρs hi))
          have h2 : ‖s - i.1‖ * ‖uStar‖ < ρs i :=
            (lt_div_iff₀ huStar_pos).mp (by simpa [mem_ball, dist_eq_norm] using hsi)
          calc ‖t + s • uStar - i.1 • uStar‖ = ‖t + (s - i.1) • uStar‖ := by
                congr 1; rw [sub_smul]; abel
            _ ≤ ‖t‖ + ‖s - i.1‖ * ‖uStar‖ := (norm_add_le _ _).trans (by rw [norm_smul])
            _ < 2 * ρs i := by linarith
        have hslice_Ω' : ∀ t ∈ ball (0 : CSpace n) σ, t last ≠ 0 →
            ∀ s : ℂ, ‖s‖ ≤ rs → t + s • uStar ∈ Ω' := by
          intro t ht htl s hsn
          have htn : ‖t‖ < η / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) (min_le_right _ _)
          have hball : t + s • uStar ∈ ball (0 : CSpace n) η := by
            rw [mem_ball_zero_iff]
            calc ‖t + s • uStar‖ ≤ ‖t‖ + ‖s‖ * ‖uStar‖ :=
                  (norm_add_le _ _).trans (by rw [norm_smul])
              _ ≤ ‖t‖ + rs * ‖uStar‖ := by gcongr
              _ < η := by linarith
          exact hcompl_Ω' _ hball ⟨last, by dsimp [last]; omega, by simpa [huStarL] using htl⟩
        obtain ⟨FTil, hFTil_diff, hagree⟩ := extend_line_cauchy hΩ'_open hfTil_diff last hσ hrs
          hshift_Ω' hslice_Ω'
        have hσ_sub : ball (0 : CSpace n) σ ⊆ ball 0 η :=
          (ball_subset_ball (min_le_right _ _)).trans (ball_subset_ball (half_le_self hη.le))
        exact hpull isOpen_ball hσ_sub hFTil_diff hagree (mem_ball_self hσ)
    have hψ0 : ψinv 0 = y₀ := by simp [ψinv, t_base, c.Φ.left_inv y₀ hy₀Φ]
    exact hy₀E.2 (hψ0 ▸ h0Ω'.2)

/-- **Global holomorphic left-factor theorem (MathOverflow 501336).** For every `n : ℕ` and maps
`f : ℂⁿ → E` (into any complete complex normed space `E`) and `g : ℂⁿ → ℂⁿ`, if `g` is holomorphic
and surjective and `f ∘ g` is holomorphic, then `f` is holomorphic. -/
theorem differentiable_of_comp_surjective {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : CSpace n → E} {g : CSpace n → CSpace n}
    (hg : Differentiable ℂ g) (hsurj : Function.Surjective g) (hfg : Differentiable ℂ (f ∘ g)) :
    Differentiable ℂ f := by
  rw [← differentiableOn_univ]
  exact differentiableOn_of_comp_surjective isOpen_univ isPreconnected_univ isOpen_univ
    hg.differentiableOn (image_univ.trans hsurj.range_eq) hfg.differentiableOn

/-- **Resolution of MathOverflow 501336.** If `g : ℂⁿ → ℂⁿ` is a surjective holomorphic self-map of
`ℂⁿ` and `f ∘ g` is holomorphic, then `f` is holomorphic. -/
theorem mathoverflow_501336 :
    ∀ (n : ℕ) (f g : (Fin n → ℂ) → (Fin n → ℂ)),
      Differentiable ℂ g → Function.Surjective g → Differentiable ℂ (f ∘ g) →
        Differentiable ℂ f :=
  fun _ _ _ hg hsurj hfg => differentiable_of_comp_surjective hg hsurj hfg

end MainTheorem

end Mathoverflow501336

end

/-- Affirmative resolution of MathOverflow 501336 (`OMA.S_mo_501336.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_501336.main :=
  Mathoverflow501336.mathoverflow_501336
