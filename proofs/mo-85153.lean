import OMAStatements.S_mo_85153
import Mathlib

/-!
Proof of mo-85153 (polynomial approximation of a smooth function on a compact set together
with all derivatives).

Method: multiply `f` by a smooth cutoff equal to one near `K` to get a smooth function `g` with
compact support; transport to `Fin d → ℝ`; smooth `g` with the product Landau kernels
`c_n * ∏ i, (1 - (y i / R) ^ 2) ^ n` restricted to the cube of radius `R`. On a ball containing
`K` the smoothed function is a polynomial, its derivatives are the smoothings of the
derivatives of `g`, and the kernels form an approximate identity.
-/

namespace OMA.P85153
open MeasureTheory Filter Topology
open scoped ContDiff Convolution Manifold

section general
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- the smoothing operator -/
noncomputable def sm (μ : Measure G) (ψ : G → ℝ) (g : G → F) (x : G) : F :=
  ∫ y, ψ y • g (x - y) ∂μ

theorem fderiv_sm (ψ : G → ℝ) (hψ : Integrable ψ μ) (g : G → F) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    fderiv ℝ (sm μ ψ g) = sm μ ψ (fderiv ℝ g) := by
  funext x
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
    hψ.locallyIntegrable hg x
  have e1 : (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) = sm μ ψ g := by
    funext z; rfl
  rw [e1] at h
  rw [h.fderiv]
  unfold sm
  rw [convolution_def]
  congr 1

omit [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] [CompleteSpace F] in
theorem lie_integral {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F ≃ₗᵢ[ℝ] F')
    (φ : G → F) : ∫ x, L (φ x) ∂μ = L (∫ x, φ x ∂μ) :=
  L.toContinuousLinearEquiv.integral_comp_comm φ

theorem iteratedFDeriv_sm (ψ : G → ℝ) (hψ : Integrable ψ μ) (g : G → F) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (k : ℕ) :
    iteratedFDeriv ℝ k (sm μ ψ g) = sm μ ψ (iteratedFDeriv ℝ k g) := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    funext x
    simp only [Function.comp_apply, sm]
    rw [← lie_integral]
    simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      fderiv_sm ψ hψ _ (((contDiff_infty.mp hg (k + 1)).iteratedFDeriv_right (m := 1) (by norm_cast; omega))) (hc.iteratedFDeriv k)]
    funext x
    simp only [Function.comp_apply, sm]
    have key : ∀ (L : (G →L[ℝ] G [×k]→L[ℝ] F) ≃ₗᵢ[ℝ] (G [×(k + 1)]→L[ℝ] F))
        (φ : G → (G →L[ℝ] G [×k]→L[ℝ] F)), ∫ x, L (φ x) ∂μ = L (∫ x, φ x ∂μ) :=
      fun L φ => lie_integral (μ := μ) (F := G →L[ℝ] G [×k]→L[ℝ] F)
        (F' := G [×(k + 1)]→L[ℝ] F) L φ
    refine (key (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => G) F).symm _).symm.trans ?_
    congr 1

/-- approximate identity -/
theorem sm_tendsto (ψ : ℕ → G → ℝ) (h0 : ∀ n y, 0 ≤ ψ n y) (hi : ∀ n, Integrable (ψ n) μ)
    (h1 : ∀ n, ∫ y, ψ n y ∂μ = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ y, Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y ∂μ) atTop (𝓝 0))
    (g : G → F) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖sm μ (ψ n) g x - g x‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have huc : UniformContinuous g := hc.uniformContinuous_of_continuous hg
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2) (by positivity)
  have hev := (ht δ hδ).eventually (ge_mem_nhds (show (0:ℝ) < ε / (4 * (M + 1)) by positivity))
  filter_upwards [hev] with n hn x
  have hmeas : MeasurableSet {y : G | δ ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have hgm : AEStronglyMeasurable (fun y => g (x - y)) μ :=
    (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint1 : Integrable (fun y => ψ n y • g (x - y)) μ :=
    (hi n).smul_bdd (C := M) hgm (Eventually.of_forall fun y => hM _)
  have hint2 : Integrable (fun y => ψ n y • g x) μ := (hi n).smul_const _
  have e : sm μ (ψ n) g x - g x = ∫ y, ψ n y • (g (x - y) - g x) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub hint1 hint2, integral_smul_const, h1, one_smul]
    rfl
  rw [e]
  have hbound : ∀ y, ‖ψ n y • (g (x - y) - g x)‖ ≤
      (ε / 2) * ψ n y + (2 * M) * Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 n y)]
    by_cases hy : δ ≤ ‖y‖
    · rw [Set.indicator_of_mem (by exact hy)]
      have : ‖g (x - y) - g x‖ ≤ 2 * M := by
        calc _ ≤ ‖g (x - y)‖ + ‖g x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      nlinarith [h0 n y, mul_le_mul_of_nonneg_left this (h0 n y)]
    · rw [Set.indicator_of_notMem (by exact hy)]
      have : ‖g (x - y) - g x‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        apply (hδ' _).le
        rw [dist_eq_norm]; simpa using lt_of_not_ge hy
      nlinarith [h0 n y, mul_le_mul_of_nonneg_left this (h0 n y)]
  have hI : Integrable (Set.indicator {y : G | δ ≤ ‖y‖} (ψ n)) μ := (hi n).indicator hmeas
  calc ‖∫ y, ψ n y • (g (x - y) - g x) ∂μ‖
      ≤ ∫ y, ‖ψ n y • (g (x - y) - g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((ε / 2) * ψ n y + (2 * M) * Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (((hi n).const_mul _).add (hI.const_mul _)) (Eventually.of_forall hbound)
    _ = ε / 2 + 2 * M * ∫ y, Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y ∂μ := by
        rw [integral_add ((hi n).const_mul _) (hI.const_mul _), integral_const_mul,
          integral_const_mul, h1, mul_one]
    _ ≤ ε / 2 + 2 * M * (ε / (4 * (M + 1))) := by gcongr
    _ ≤ ε := by
        have : 2 * M * (ε / (4 * (M + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith

end general
section poly
variable {d : ℕ}

theorem conv_poly (q : MvPolynomial (Fin d) ℝ) :
    ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℝ,
        ∫ z, g z * MvPolynomial.eval (x - z) q = MvPolynomial.eval x p := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    intro g hg hc
    refine ⟨MvPolynomial.C ((∫ z, g z) * a), fun x => ?_⟩
    simp [integral_mul_const]
  | add q1 q2 h1 h2 =>
    intro g hg hc
    obtain ⟨p1, hp1⟩ := h1 g hg hc
    obtain ⟨p2, hp2⟩ := h2 g hg hc
    refine ⟨p1 + p2, fun x => ?_⟩
    have hi : ∀ q : MvPolynomial (Fin d) ℝ,
        Integrable (fun z => g z * MvPolynomial.eval (x - z) q) := fun q =>
      (hg.mul ((MvPolynomial.continuous_eval q).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.mul_right
    simp only [map_add, mul_add]
    rw [integral_add (hi q1) (hi q2), hp1, hp2]
  | mul_X q i h =>
    intro g hg hc
    obtain ⟨p1, hp1⟩ := h g hg hc
    obtain ⟨p2, hp2⟩ := h (fun z => g z * z i) (hg.mul (continuous_apply i)) hc.mul_right
    refine ⟨MvPolynomial.X i * p1 - p2, fun x => ?_⟩
    have hi : ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
        Integrable (fun z => g z * MvPolynomial.eval (x - z) q) := fun g hg hc =>
      (hg.mul ((MvPolynomial.continuous_eval q).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.mul_right
    have e : ∀ z, g z * MvPolynomial.eval (x - z) (q * MvPolynomial.X i) =
        x i * (g z * MvPolynomial.eval (x - z) q) -
          (g z * z i) * MvPolynomial.eval (x - z) q := by
      intro z; simp; ring
    simp only [e]
    have hi2 : Integrable (fun z => g z * z i * MvPolynomial.eval (x - z) q) :=
      hi (fun z => g z * z i) (hg.mul (continuous_apply i)) hc.mul_right
    rw [integral_sub ((hi g hg hc).const_mul _) hi2, integral_const_mul, hp1, hp2]
    simp
end poly

section kernel
variable (R : ℝ)

/-- one-dimensional Landau kernel, not normalized -/
noncomputable def lan (n : ℕ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-R) R) (fun t => (1 - (t / R) ^ 2) ^ n) t

theorem lan_nonneg (hR : 0 < R) (n : ℕ) (t : ℝ) : 0 ≤ lan R n t := by
  unfold lan
  apply Set.indicator_nonneg
  intro t ht
  apply pow_nonneg
  have : |t / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]; exact abs_le.mpr ht
  nlinarith [sq_abs (t / R), abs_nonneg (t / R)]

theorem lan_integrable (n : ℕ) : Integrable (lan R n) := by
  unfold lan
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun t : ℝ => (1 - (t / R) ^ 2) ^ n).continuousOn.integrableOn_Icc

theorem lan_lower (hR : 0 < R) (n : ℕ) : R / (2 * (n + 1)) ≤ ∫ t, lan R n t := by
  set a : ℝ := R / (2 * (n + 1)) with ha
  have ha0 : 0 < a := by positivity
  have haR : a ≤ R := by
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  have h1 : ∫ t, Set.indicator (Set.Icc (-a) a) (fun _ => (1/2 : ℝ)) t = a := by
    rw [integral_indicator measurableSet_Icc]
    simp
    rw [max_eq_left (by linarith)]; ring
  rw [← h1]
  apply integral_mono
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.continuousOn).integrableOn_Icc
  · exact lan_integrable R n
  intro t
  by_cases ht : t ∈ Set.Icc (-a) a
  · have ht' : t ∈ Set.Icc (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [lan, Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    have hs : (t / R) ^ 2 ≤ 1 / (4 * (n + 1) ^ 2) := by
      have : |t / R| ≤ 1 / (2 * (n + 1)) := by
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
        calc |t| ≤ a := abs_le.mpr ht
          _ = 1 / (2 * (n + 1)) * R := by rw [ha]; ring
      calc (t / R) ^ 2 = |t / R| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (2 * (n + 1))) ^ 2 := by gcongr
        _ = 1 / (4 * (n + 1) ^ 2) := by field_simp; ring
    have hs1 : 1 / (4 * ((n : ℝ) + 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
    have hb := one_add_mul_le_pow (a := -(t / R) ^ 2) (by linarith) n
    have hn : (n : ℝ) * (t / R) ^ 2 ≤ 1 / 2 := by
      calc (n : ℝ) * (t / R) ^ 2 ≤ n * (1 / (4 * (n + 1) ^ 2)) := by gcongr
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
    calc (1 / 2 : ℝ) ≤ 1 + n * (-(t / R) ^ 2) := by linarith
      _ ≤ _ := by rw [sub_eq_add_neg]; exact hb
  · rw [Set.indicator_of_notMem ht]
    exact lan_nonneg R hR n t

theorem lan_tail (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lan R n) t ≤
      2 * R * (max 0 (1 - (δ / R) ^ 2)) ^ n := by
  set ρ : ℝ := max 0 (1 - (δ / R) ^ 2) with hρ
  have h1 : ∫ t, Set.indicator (Set.Icc (-R) R) (fun _ => ρ ^ n) t = 2 * R * ρ ^ n := by
    rw [integral_indicator measurableSet_Icc]
    simp
    left
    rw [max_eq_left (by linarith)]; ring
  rw [← h1]
  have hm : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  apply integral_mono
  · exact (lan_integrable R n).indicator hm
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.continuousOn).integrableOn_Icc
  intro t
  by_cases ht : t ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem ht]
    by_cases ht2 : δ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht2)]
      simp only [lan, Set.indicator_of_mem ht]
      have hle : |t / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one hR]; exact abs_le.mpr ht
      apply pow_le_pow_left₀
      · nlinarith [sq_abs (t / R), abs_nonneg (t / R)]
      · refine le_trans ?_ (le_max_right _ _)
        have : (δ / R) ^ 2 ≤ (t / R) ^ 2 := by
          rw [← sq_abs (t / R), abs_div, abs_of_pos hR]
          gcongr
        linarith
    · rw [Set.indicator_of_notMem (by exact ht2)]
      exact pow_nonneg (le_max_left _ _) n
  · rw [Set.indicator_of_notMem ht]
    apply le_of_eq
    by_cases ht2 : δ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht2)]; simp [lan, Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem (by exact ht2)]

end kernel
section kernel2
variable (R : ℝ) {d : ℕ}

/-- normalized one-dimensional kernel -/
noncomputable def lam (n : ℕ) (t : ℝ) : ℝ := (∫ s, lan R n s)⁻¹ * lan R n t

theorem lanI_pos (hR : 0 < R) (n : ℕ) : 0 < ∫ s, lan R n s :=
  lt_of_lt_of_le (by positivity) (lan_lower R hR n)

theorem lam_nonneg (hR : 0 < R) (n : ℕ) (t : ℝ) : 0 ≤ lam R n t :=
  mul_nonneg (inv_nonneg.mpr (lanI_pos R hR n).le) (lan_nonneg R hR n t)

theorem lam_integrable (n : ℕ) : Integrable (lam R n) := (lan_integrable R n).const_mul _

theorem lam_integral (hR : 0 < R) (n : ℕ) : ∫ t, lam R n t = 1 := by
  unfold lam
  rw [integral_const_mul, inv_mul_cancel₀ (lanI_pos R hR n).ne']

theorem lam_tail (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t ≤
      4 * ((n : ℝ) + 1) * (max 0 (1 - (δ / R) ^ 2)) ^ n := by
  have e : ∀ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t =
      (∫ s, lan R n s)⁻¹ * Set.indicator {t : ℝ | δ ≤ |t|} (lan R n) t := by
    intro t
    by_cases ht : δ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht), Set.indicator_of_mem (by exact ht)]; rfl
    · rw [Set.indicator_of_notMem (by exact ht), Set.indicator_of_notMem (by exact ht), mul_zero]
  simp only [e]
  rw [integral_const_mul]
  have hI := lanI_pos R hR n
  have h1 := lan_tail R hR δ hδ n
  have h2 := lan_lower R hR n
  have hρ : 0 ≤ (max 0 (1 - (δ / R) ^ 2)) ^ n := pow_nonneg (le_max_left _ _) n
  have h3 : (∫ s, lan R n s)⁻¹ ≤ 2 * ((n : ℝ) + 1) / R := by
    rw [inv_le_comm₀ hI (by positivity)]
    calc (2 * ((n : ℝ) + 1) / R)⁻¹ = R / (2 * (n + 1)) := by rw [inv_div]
      _ ≤ _ := h2
  calc (∫ s, lan R n s)⁻¹ * ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lan R n) t
      ≤ (2 * ((n : ℝ) + 1) / R) * (2 * R * (max 0 (1 - (δ / R) ^ 2)) ^ n) := by
        apply mul_le_mul h3 h1 _ (by positivity)
        exact integral_nonneg fun t => Set.indicator_nonneg (fun t _ => lan_nonneg R hR n t) t
    _ = 4 * ((n : ℝ) + 1) * (max 0 (1 - (δ / R) ^ 2)) ^ n := by field_simp; ring

/-- the product kernel -/
noncomputable def ker (n : ℕ) (y : Fin d → ℝ) : ℝ := ∏ i, lam R n (y i)

theorem ker_nonneg (hR : 0 < R) (n : ℕ) (y : Fin d → ℝ) : 0 ≤ ker R n y :=
  Finset.prod_nonneg fun i _ => lam_nonneg R hR n (y i)

theorem ker_integrable (n : ℕ) : Integrable (ker R n : (Fin d → ℝ) → ℝ) :=
  Integrable.fintype_prod (f := fun _ : Fin d => lam R n) fun _ => lam_integrable R n

theorem ker_integral (hR : 0 < R) (n : ℕ) : ∫ y : Fin d → ℝ, ker R n y = 1 := by
  unfold ker
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin d => lam R n)]
  simp [lam_integral R hR n]

theorem ker_tail (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∫ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y ≤
      d * ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t := by
  set τ := ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t with hτ
  let h : Fin d → Fin d → ℝ → ℝ := fun i j =>
    if j = i then Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) else lam R n
  have hm : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  have hmd : MeasurableSet {y : Fin d → ℝ | δ ≤ ‖y‖} :=
    measurableSet_le measurable_const measurable_norm
  have hh0 : ∀ i j t, 0 ≤ h i j t := by
    intro i j t
    simp only [h]
    split_ifs
    · exact Set.indicator_nonneg (fun t _ => lam_nonneg R hR n t) t
    · exact lam_nonneg R hR n t
  have hhi : ∀ i j, Integrable (h i j) := by
    intro i j
    simp only [h]
    split_ifs
    · exact (lam_integrable R n).indicator hm
    · exact lam_integrable R n
  have hint : ∀ i, Integrable (fun y : Fin d → ℝ => ∏ j, h i j (y j)) := fun i =>
    Integrable.fintype_prod (f := fun j => h i j) (hhi i)
  have hval : ∀ i, ∫ y : Fin d → ℝ, ∏ j, h i j (y j) = τ := by
    intro i
    rw [integral_fintype_prod_volume_eq_prod (fun j => h i j)]
    have : ∀ j, ∫ t, h i j t = if j = i then τ else 1 := by
      intro j
      simp only [h]
      split_ifs
      · rfl
      · exact lam_integral R hR n
    simp only [this]
    simp
  have hpt : ∀ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y ≤
      ∑ i, ∏ j, h i j (y j) := by
    intro y
    have hs0 : 0 ≤ ∑ i, ∏ j, h i j (y j) :=
      Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => hh0 i j (y j)
    by_cases hy : δ ≤ ‖y‖
    · rw [Set.indicator_of_mem (by exact hy)]
      have : ∃ i, δ ≤ |y i| := by
        by_contra hcon
        push Not at hcon
        exact absurd ((pi_norm_lt_iff hδ).mpr fun i => by simpa using hcon i) (not_lt.mpr hy)
      obtain ⟨i, hi⟩ := this
      have hterm : ker R n y = ∏ j, h i j (y j) := by
        unfold ker
        apply Finset.prod_congr rfl
        intro j _
        simp only [h]
        split_ifs with hji
        · subst hji
          rw [Set.indicator_of_mem (by exact hi)]
        · rfl
      rw [hterm]
      exact Finset.single_le_sum (f := fun i => ∏ j, h i j (y j))
        (fun i _ => Finset.prod_nonneg fun j _ => hh0 i j (y j)) (Finset.mem_univ i)
    · rw [Set.indicator_of_notMem (by exact hy)]
      exact hs0
  calc ∫ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y
      ≤ ∫ y : Fin d → ℝ, ∑ i, ∏ j, h i j (y j) :=
        integral_mono ((ker_integrable R n).indicator hmd)
          (integrable_finsetSum _ fun i _ => hint i) hpt
    _ = ∑ i : Fin d, τ := by
        rw [integral_finsetSum _ fun i _ => hint i]
        exact Finset.sum_congr rfl fun i _ => hval i
    _ = d * τ := by simp

theorem ker_tendsto (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => ∫ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y)
      atTop (𝓝 0) := by
  set ρ : ℝ := max 0 (1 - (δ / R) ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := by
    apply max_lt one_pos
    have : 0 < (δ / R) ^ 2 := by positivity
    linarith
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) * (4 * ((n : ℝ) + 1) * ρ ^ n)) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have := ((h1.add h2).const_mul (4 : ℝ)).const_mul (d : ℝ)
    simp only [add_zero, mul_zero] at this
    refine this.congr fun n => ?_
    ring
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · exact integral_nonneg fun y => Set.indicator_nonneg (fun y _ => ker_nonneg R hR n y) y
  · refine (ker_tail R hR δ hδ n).trans ?_
    exact mul_le_mul_of_nonneg_left (lam_tail R hR δ hδ n) (Nat.cast_nonneg d)

theorem ker_poly (n : ℕ) : ∃ Q : MvPolynomial (Fin d) ℝ, ∀ y : Fin d → ℝ, ‖y‖ ≤ R →
    ker R n y = MvPolynomial.eval y Q := by
  refine ⟨∏ i : Fin d, (MvPolynomial.C (∫ s, lan R n s)⁻¹ *
    (1 - MvPolynomial.C ((R⁻¹) ^ 2) * MvPolynomial.X i ^ 2) ^ n), fun y hy => ?_⟩
  rw [map_prod]
  unfold ker
  apply Finset.prod_congr rfl
  intro i _
  have hi : y i ∈ Set.Icc (-R) R := by
    exact abs_le.mp ((Real.norm_eq_abs (y i)).symm.le.trans ((norm_le_pi_norm y i).trans hy))
  simp only [lam, lan, Set.indicator_of_mem hi]
  simp
  left
  ring

end kernel2

section assembly
variable {d : ℕ}

theorem main_pi (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (r : ℝ) (hr : 0 < r) :
    ∃ p : ℕ → MvPolynomial (Fin d) ℝ, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x ∈ Metric.ball (0 : Fin d → ℝ) r,
        ‖iteratedFDeriv ℝ k (fun y => MvPolynomial.eval y (p n)) x - iteratedFDeriv ℝ k g x‖ ≤ ε := by
  obtain ⟨s, hs⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set R : ℝ := max s 0 + r with hR
  have hR0 : 0 < R := by have := le_max_right s 0; linarith
  choose Q hQ using fun n => ker_poly (d := d) R n
  choose p hp using fun n => conv_poly (Q n) g hg.continuous hc
  refine ⟨p, fun k ε hε => ?_⟩
  have hball : ∀ n, ∀ x ∈ Metric.ball (0 : Fin d → ℝ) r,
      sm volume (ker R n) g x = MvPolynomial.eval x (p n) := by
    intro n x hx
    rw [← hp n x]
    unfold sm
    rw [← integral_sub_left_eq_self (fun y => ker R n y • g (x - y)) volume x]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [sub_sub_cancel, smul_eq_mul]
    by_cases hz : g z = 0
    · simp [hz]
    · have hz' : z ∈ tsupport g := subset_tsupport g hz
      have h1 : ‖z‖ ≤ max s 0 := by
        have := hs hz'
        rw [mem_closedBall_zero_iff] at this
        exact this.trans (le_max_left _ _)
      have h2 : ‖x‖ < r := by simpa using hx
      have h3 : ‖x - z‖ ≤ R := by
        calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ R := by rw [hR]; linarith
      rw [hQ n _ h3, mul_comm]
  have hcont : Continuous (iteratedFDeriv ℝ k g) :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hev := sm_tendsto (μ := (volume : Measure (Fin d → ℝ))) (fun n => ker R n)
    (fun n y => ker_nonneg R hR0 n y) (fun n => ker_integrable R n)
    (fun n => ker_integral R hR0 n) (fun δ hδ => ker_tendsto R hR0 δ hδ)
    (iteratedFDeriv ℝ k g) hcont (hc.iteratedFDeriv k) ε hε
  filter_upwards [hev] with n hn x hx
  have e1 : iteratedFDeriv ℝ k (fun y => MvPolynomial.eval y (p n)) x =
      iteratedFDeriv ℝ k (sm volume (ker R n) g) x := by
    have : (fun y => MvPolynomial.eval y (p n)) =ᶠ[𝓝 x] sm volume (ker R n) g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (hball n y hy).symm
    exact (this.iteratedFDeriv ℝ k).eq_of_nhds
  rw [e1, iteratedFDeriv_sm _ (ker_integrable R n) g hg hc k]
  exact hn x

theorem comp_equiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) (h : B → ℝ) (k : ℕ) (x : A) :
    iteratedFDeriv ℝ k (h ∘ e) x =
      (iteratedFDeriv ℝ k h (e x)).compContinuousLinearMap (fun _ => (e : A →L[ℝ] B)) := by
  have := e.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ (Set.mem_univ (e x)) k
  simpa [iteratedFDerivWithin_univ] using this

theorem final (f : EuclideanSpace ℝ (Fin d) → ℝ) (U K : Set (EuclideanSpace ℝ (Fin d)))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ p : ℕ → MvPolynomial (Fin d) ℝ, ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n x => iteratedFDeriv ℝ k (fun y => MvPolynomial.eval y.ofLp (p n)) x)
        (iteratedFDeriv ℝ k f) Filter.atTop K := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hχ : ContDiff ℝ ∞ (χ : EuclideanSpace ℝ (Fin d) → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  set g0 : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * f x with hg0
  have hg0c : ContDiff ℝ ∞ g0 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxL : x ∈ Lᶜ := fun h => hx (hLU h)
      have : g0 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
        simp [hg0, hχ0 y hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hg0s : HasCompactSupport g0 := by
    apply HasCompactSupport.of_support_subset_isCompact hL
    intro x hx
    by_contra hxL
    exact hx (by simp [hg0, hχ0 x hxL])
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  set g : (Fin d → ℝ) → ℝ := g0 ∘ e.symm with hg
  have hgc : ContDiff ℝ ∞ g := hg0c.comp e.symm.contDiff
  have hgs : HasCompactSupport g :=
    hg0s.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding
  obtain ⟨r, hr0, hr⟩ := (hK.image e.continuous).isBounded.subset_ball_lt 0 (0 : Fin d → ℝ)
  obtain ⟨p, hp⟩ := main_pi g hgc hgs r hr0
  refine ⟨p, fun k => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc0 : 0 < ε / (2 * (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ ^ k + 1)) := by
    positivity
  filter_upwards [hp k _ hc0] with n hn x hx
  have hxb : e x ∈ Metric.ball (0 : Fin d → ℝ) r := hr (Set.mem_image_of_mem e hx)
  have e1 : iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k (g ∘ e) x := by
    have : f =ᶠ[𝓝 x] g ∘ e := by
      have h1 := hχ1.filter_mono (nhds_le_nhdsSet hx)
      filter_upwards [h1] with y hy
      simp [hg, hg0, hy]
    exact (this.iteratedFDeriv ℝ k).eq_of_nhds
  have e2 : (fun y : EuclideanSpace ℝ (Fin d) => MvPolynomial.eval y.ofLp (p n)) =
      (fun w : Fin d → ℝ => MvPolynomial.eval w (p n)) ∘ e := rfl
  rw [e1, e2, comp_equiv e g k x, comp_equiv e (fun w : Fin d → ℝ => MvPolynomial.eval w (p n)) k x,
    dist_eq_norm]
  set A := iteratedFDeriv ℝ k g (e x)
  set B := iteratedFDeriv ℝ k (fun w : Fin d → ℝ => MvPolynomial.eval w (p n)) (e x)
  have e3 : A.compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) -
      B.compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) =
      (A - B).compContinuousLinearMap
        (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) := by
    ext m; simp
  rw [e3]
  have hAB : ‖A - B‖ ≤ ε / (2 * (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ ^ k + 1)) := by
    rw [norm_sub_rev]; exact hn (e x) hxb
  set c := ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ with hc
  have hcn : 0 ≤ c := norm_nonneg _
  calc ‖(A - B).compContinuousLinearMap
        (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))‖
      ≤ ‖A - B‖ * ∏ _i : Fin k, c := (A - B).norm_compContinuousLinearMap_le _
    _ = ‖A - B‖ * c ^ k := by simp
    _ ≤ ε / (2 * (c ^ k + 1)) * c ^ k := by gcongr
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [pow_nonneg hcn k]

end assembly

end OMA.P85153

theorem OMA.solution : type_of% @OMA.S_mo_85153.main :=
  fun _ f U K hU hf hK hKU => OMA.P85153.final f U K hU hf hK hKU
