import OMAStatements.S_mo_85153

namespace OMA.P85153
open MeasureTheory Filter Topology
open scoped ContDiff Convolution Manifold

section general
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private noncomputable def sm (μ : Measure G) (ψ : G → ℝ) (g : G → F) (x : G) : F :=
  ∫ y, ψ y • g (x - y) ∂μ

private lemma fderiv_sm (ψ : G → ℝ) (hψ : Integrable ψ μ) (g : G → F) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : fderiv ℝ (sm μ ψ g) = sm μ ψ (fderiv ℝ g) := by
  funext x
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
    hψ.locallyIntegrable hg x
  rw [show (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) = sm μ ψ g from rfl] at h
  rw [h.fderiv]; unfold sm; rw [convolution_def]; congr 1

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] [CompleteSpace F] in
private lemma lie_int {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F ≃ₗᵢ[ℝ] F')
    (φ : G → F) : ∫ x, L (φ x) ∂μ = L (∫ x, φ x ∂μ) := L.toContinuousLinearEquiv.integral_comp_comm φ

private lemma iteratedFDeriv_sm (ψ : G → ℝ) (hψ : Integrable ψ μ) (g : G → F) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (k : ℕ) :
    iteratedFDeriv ℝ k (sm μ ψ g) = sm μ ψ (iteratedFDeriv ℝ k g) := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]; funext x
    simp only [Function.comp_apply, sm]
    rw [← lie_int (μ := μ) (continuousMultilinearCurryFin0 ℝ G F).symm]
    simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      fderiv_sm ψ hψ _ ((contDiff_infty.mp hg (k + 1)).iteratedFDeriv_right (m := 1) (by norm_cast; omega)) (hc.iteratedFDeriv k)]
    funext x; simp only [Function.comp_apply, sm]
    refine (lie_int (μ := μ) (F := G →L[ℝ] G [×k]→L[ℝ] F) (F' := G [×(k + 1)]→L[ℝ] F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => G) F).symm _).symm.trans ?_
    congr 1

omit [μ.IsAddHaarMeasure] in
private lemma sm_tendsto (ψ : ℕ → G → ℝ) (h0 : ∀ n y, 0 ≤ ψ n y) (hi : ∀ n, Integrable (ψ n) μ)
    (h1 : ∀ n, ∫ y, ψ n y ∂μ = 1)
    (ht : ∀ δ > 0, Tendsto (fun n => ∫ y, Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y ∂μ) atTop (𝓝 0))
    (g : G → F) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖sm μ (ψ n) g x - g x‖ ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg) (ε / 2) (by positivity)
  filter_upwards [(ht δ hδ).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * (M + 1))))] with n hn x
  have hmeas : MeasurableSet {y : G | δ ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have hint1 : Integrable (fun y => ψ n y • g (x - y)) μ :=
    (hi n).smul_bdd (C := M) (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall fun _ => hM _)
  have e : sm μ (ψ n) g x - g x = ∫ y, ψ n y • (g (x - y) - g x) ∂μ := by
    simp only [smul_sub]; rw [integral_sub hint1 ((hi n).smul_const _), integral_smul_const, h1, one_smul]; rfl
  rw [e]
  have hI : Integrable (Set.indicator {y : G | δ ≤ ‖y‖} (ψ n)) μ := (hi n).indicator hmeas
  calc ‖∫ y, ψ n y • (g (x - y) - g x) ∂μ‖ ≤ ∫ y, ‖ψ n y • (g (x - y) - g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((ε / 2) * ψ n y + (2 * M) * Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (((hi n).const_mul _).add (hI.const_mul _))
          (Eventually.of_forall fun y => by
            dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 n y)]
            by_cases hy : δ ≤ ‖y‖
            · rw [Set.indicator_of_mem (by exact hy)]
              have : ‖g (x - y) - g x‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM (x - y), hM x])
              nlinarith [h0 n y, mul_le_mul_of_nonneg_left this (h0 n y)]
            · rw [Set.indicator_of_notMem (by exact hy)]
              have : ‖g (x - y) - g x‖ ≤ ε / 2 := by
                rw [← dist_eq_norm]; exact (hδ' (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact lt_of_not_ge hy)).le
              nlinarith [h0 n y, mul_le_mul_of_nonneg_left this (h0 n y)])
    _ = ε / 2 + 2 * M * ∫ y, Set.indicator {y : G | δ ≤ ‖y‖} (ψ n) y ∂μ := by
        rw [integral_add ((hi n).const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul, h1, mul_one]
    _ ≤ ε / 2 + 2 * M * (ε / (4 * (M + 1))) := by gcongr
    _ ≤ ε := by
        have : 2 * M * (ε / (4 * (M + 1))) ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith
end general

private lemma conv_poly {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℝ,
        ∫ z, g z * MvPolynomial.eval (x - z) q = MvPolynomial.eval x p := by
  have hi : ∀ (q : MvPolynomial (Fin d) ℝ) (g : (Fin d → ℝ) → ℝ), Continuous g → HasCompactSupport g → ∀ x,
      Integrable (fun z => g z * MvPolynomial.eval (x - z) q) := fun q g hg hc x =>
    (hg.mul ((MvPolynomial.continuous_eval q).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.mul_right
  induction q using MvPolynomial.induction_on with
  | C a => intro g _ _; exact ⟨MvPolynomial.C ((∫ z, g z) * a), fun _ => by simp [integral_mul_const]⟩
  | add q1 q2 h1 h2 =>
    intro g hg hc; obtain ⟨p1, hp1⟩ := h1 g hg hc; obtain ⟨p2, hp2⟩ := h2 g hg hc
    exact ⟨p1 + p2, fun x => by simp only [map_add, mul_add]; rw [integral_add (hi q1 g hg hc x) (hi q2 g hg hc x), hp1, hp2]⟩
  | mul_X q i h =>
    intro g hg hc; obtain ⟨p1, hp1⟩ := h g hg hc
    obtain ⟨p2, hp2⟩ := h (fun z => g z * z i) (hg.mul (continuous_apply i)) hc.mul_right
    refine ⟨MvPolynomial.X i * p1 - p2, fun x => ?_⟩
    simp only [show ∀ z, g z * MvPolynomial.eval (x - z) (q * MvPolynomial.X i) =
      x i * (g z * MvPolynomial.eval (x - z) q) - (g z * z i) * MvPolynomial.eval (x - z) q from fun _ => by simp; ring]
    rw [integral_sub ((hi q g hg hc x).const_mul _) (hi q (fun z => g z * z i) (hg.mul (continuous_apply i)) hc.mul_right x),
      integral_const_mul, hp1, hp2]; simp

section kernel
variable (R : ℝ) {d : ℕ}

private noncomputable def lan (n : ℕ) (t : ℝ) : ℝ := Set.indicator (Set.Icc (-R) R) (fun t => (1 - (t / R) ^ 2) ^ n) t
private noncomputable def lam (n : ℕ) (t : ℝ) : ℝ := (∫ s, lan R n s)⁻¹ * lan R n t
private noncomputable def ker (n : ℕ) (y : Fin d → ℝ) : ℝ := ∏ i, lam R n (y i)

private lemma lan_nonneg (hR : 0 < R) (n : ℕ) (t : ℝ) : 0 ≤ lan R n t :=
  Set.indicator_nonneg (fun t ht => pow_nonneg (by
    have : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact abs_le.mpr ht
    nlinarith [sq_abs (t / R), abs_nonneg (t / R)]) n) t

private lemma lan_int (n : ℕ) : Integrable (lan R n) := by
  unfold lan; rw [integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun t : ℝ => (1 - (t / R) ^ 2) ^ n).continuousOn.integrableOn_Icc

private lemma lan_lower (hR : 0 < R) (n : ℕ) : R / (2 * (n + 1)) ≤ ∫ t, lan R n t := by
  set a : ℝ := R / (2 * (n + 1))
  have ha0 : 0 < a := by positivity
  have haR : a ≤ R := by rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show a = ∫ t, Set.indicator (Set.Icc (-a) a) (fun _ => (1 / 2 : ℝ)) t by
    rw [integral_indicator measurableSet_Icc]; simp [max_eq_left (by linarith : (0 : ℝ) ≤ a + a)]; ring]
  refine integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr continuous_const.continuousOn.integrableOn_Icc) (lan_int R n) fun t => ?_
  by_cases ht : t ∈ Set.Icc (-a) a
  · have ht' : t ∈ Set.Icc (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [lan, Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    have htr : |t / R| ≤ 1 / (2 * (n + 1)) := by
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
      exact (abs_le.mpr ht).trans_eq (by dsimp [a]; ring)
    have hs : (t / R) ^ 2 ≤ 1 / (4 * (n + 1) ^ 2) := by
      calc (t / R) ^ 2 = |t / R| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (2 * (n + 1))) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    have hs1 : 1 / (4 * ((n : ℝ) + 1) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : (n : ℝ) * (t / R) ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans (by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hb := one_add_mul_le_pow (a := -(t / R) ^ 2) (by linarith) n
    rw [sub_eq_add_neg]; linarith
  · rw [Set.indicator_of_notMem ht]; exact lan_nonneg R hR n t

private lemma lan_tail (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lan R n) t ≤ 2 * R * (max 0 (1 - (δ / R) ^ 2)) ^ n := by
  set ρ : ℝ := max 0 (1 - (δ / R) ^ 2)
  rw [show 2 * R * ρ ^ n = ∫ t, Set.indicator (Set.Icc (-R) R) (fun _ => ρ ^ n) t by
    rw [integral_indicator measurableSet_Icc]; simp; left; rw [max_eq_left (by linarith)]; ring]
  refine integral_mono ((lan_int R n).indicator (measurableSet_le measurable_const (by fun_prop)))
    ((integrable_indicator_iff measurableSet_Icc).mpr continuous_const.continuousOn.integrableOn_Icc) fun t => ?_
  by_cases ht : t ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem ht]
    by_cases ht2 : δ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht2)]; simp only [lan, Set.indicator_of_mem ht]
      have hle : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact abs_le.mpr ht
      refine pow_le_pow_left₀ (by nlinarith [sq_abs (t / R), abs_nonneg (t / R)]) (le_trans ?_ (le_max_right _ _)) n
      have : (δ / R) ^ 2 ≤ (t / R) ^ 2 := by rw [← sq_abs (t / R), abs_div, abs_of_pos hR]; gcongr
      linarith
    · rw [Set.indicator_of_notMem (by exact ht2)]; exact pow_nonneg (le_max_left _ _) n
  · rw [Set.indicator_of_notMem ht]; apply le_of_eq
    by_cases ht2 : δ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht2)]; simp [lan, Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem (by exact ht2)]

private lemma lam_int_eq (hR : 0 < R) (n : ℕ) : ∫ t, lam R n t = 1 := by
  unfold lam; rw [integral_const_mul, inv_mul_cancel₀ (lt_of_lt_of_le (by positivity) (lan_lower R hR n)).ne']

private lemma lam_nn (hR : 0 < R) (n : ℕ) (t : ℝ) : 0 ≤ lam R n t :=
  mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le (by positivity) (lan_lower R hR n)).le) (lan_nonneg R hR n t)

private lemma ker_tendsto (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => ∫ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y) atTop (𝓝 0) := by
  set ρ : ℝ := max 0 (1 - (δ / R) ^ 2)
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := max_lt one_pos (by have : 0 < (δ / R) ^ 2 := by positivity
                                         linarith)
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) * (4 * ((n : ℝ) + 1) * ρ ^ n)) atTop (𝓝 0) := by
    have := (((tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)).const_mul 4).const_mul (d : ℝ)
    simp only [add_zero, mul_zero] at this
    exact this.congr fun n => by ring
  refine squeeze_zero (fun n => integral_nonneg fun y => Set.indicator_nonneg (fun y _ => Finset.prod_nonneg fun i _ => lam_nn R hR n (y i)) y)
    (fun n => ?_) hlim
  have hlam : ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t ≤ 4 * ((n : ℝ) + 1) * ρ ^ n := by
    have e : ∀ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t = (∫ s, lan R n s)⁻¹ * Set.indicator {t : ℝ | δ ≤ |t|} (lan R n) t := fun t => by
      by_cases ht : δ ≤ |t|
      · rw [Set.indicator_of_mem (by exact ht), Set.indicator_of_mem (by exact ht)]; rfl
      · rw [Set.indicator_of_notMem (by exact ht), Set.indicator_of_notMem (by exact ht), mul_zero]
    simp only [e]; rw [integral_const_mul]
    have hI : 0 < ∫ s, lan R n s := lt_of_lt_of_le (by positivity) (lan_lower R hR n)
    have h3 : (∫ s, lan R n s)⁻¹ ≤ 2 * ((n : ℝ) + 1) / R := by
      rw [inv_le_comm₀ hI (by positivity), inv_div]; exact lan_lower R hR n
    calc _ ≤ (2 * ((n : ℝ) + 1) / R) * (2 * R * ρ ^ n) :=
          mul_le_mul h3 (lan_tail R hR δ hδ n) (integral_nonneg fun t => Set.indicator_nonneg (fun t _ => lan_nonneg R hR n t) t) (by positivity)
      _ = _ := by field_simp; ring
  set τ := ∫ t, Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) t
  let h : Fin d → Fin d → ℝ → ℝ := fun i j => if j = i then Set.indicator {t : ℝ | δ ≤ |t|} (lam R n) else lam R n
  have hm : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  have hh0 : ∀ i j t, 0 ≤ h i j t := fun i j t => by
    dsimp [h]; split_ifs
    · exact Set.indicator_nonneg (fun t _ => lam_nn R hR n t) t
    · exact lam_nn R hR n t
  have hint : ∀ i, Integrable (fun y : Fin d → ℝ => ∏ j, h i j (y j)) := fun i =>
    Integrable.fintype_prod fun j => by dsimp [h]; split_ifs; exact ((lan_int R n).const_mul _).indicator hm; exact (lan_int R n).const_mul _
  have hkt : ∫ y : Fin d → ℝ, Set.indicator {y : Fin d → ℝ | δ ≤ ‖y‖} (ker R n) y ≤ d * τ := by
    calc _ ≤ ∫ y : Fin d → ℝ, ∑ i, ∏ j, h i j (y j) :=
          integral_mono ((Integrable.fintype_prod fun _ : Fin d => (lan_int R n).const_mul _).indicator (measurableSet_le measurable_const measurable_norm))
            (integrable_finsetSum _ fun i _ => hint i) fun y => by
              by_cases hy : δ ≤ ‖y‖
              · rw [Set.indicator_of_mem (by exact hy)]
                have ⟨i, hi⟩ : ∃ i, δ ≤ |y i| := by
                  by_contra hcon; push Not at hcon
                  exact absurd ((pi_norm_lt_iff hδ).mpr fun i => by simpa using hcon i) (not_lt.mpr hy)
                have hke : ker R n y = ∏ j, h i j (y j) := Finset.prod_congr rfl fun j _ => by
                  dsimp [h]; split_ifs with hji
                  · subst hji; rw [Set.indicator_of_mem (by exact hi)]
                  · rfl
                change ker R n y ≤ _; rw [hke]
                exact Finset.single_le_sum (f := fun i => ∏ j, h i j (y j))
                  (fun i _ => Finset.prod_nonneg fun j _ => hh0 i j (y j)) (Finset.mem_univ i)
              · rw [Set.indicator_of_notMem (by exact hy)]
                exact Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => hh0 i j (y j)
      _ = ∑ i : Fin d, τ := by
          rw [integral_finsetSum _ fun i _ => hint i]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_fintype_prod_volume_eq_prod (fun j => h i j)]
          simp [show ∀ j, ∫ t, h i j t = if j = i then τ else 1 from fun j => by
            dsimp [h]; split_ifs; rfl; exact lam_int_eq R hR n]
      _ = d * τ := by simp
  exact hkt.trans (mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg d))

private lemma ker_poly (n : ℕ) : ∃ Q : MvPolynomial (Fin d) ℝ, ∀ y : Fin d → ℝ, ‖y‖ ≤ R →
    ker R n y = MvPolynomial.eval y Q := by
  refine ⟨∏ i : Fin d, (MvPolynomial.C (∫ s, lan R n s)⁻¹ * (1 - MvPolynomial.C ((R⁻¹) ^ 2) * MvPolynomial.X i ^ 2) ^ n), fun y hy => ?_⟩
  rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
  have hi : y i ∈ Set.Icc (-R) R := abs_le.mp ((Real.norm_eq_abs (y i)).symm.le.trans ((norm_le_pi_norm y i).trans hy))
  simp only [lam, lan, Set.indicator_of_mem hi]; simp; left; ring
end kernel

lemma sol : type_of% @OMA.S_mo_85153.main := by
  intro d f U K hU hf hK hKU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hχ : ContDiff ℝ ∞ (χ : EuclideanSpace ℝ (Fin d) → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  set g0 : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * f x
  have hg0c : ContDiff ℝ ∞ g0 := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLU h)] with y hy; simp [g0, hχ0 y hy])
  have hg0s : HasCompactSupport g0 :=
    HasCompactSupport.of_support_subset_isCompact hL fun x hx => by by_contra hxL; exact hx (by simp [g0, hχ0 x hxL])
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  set g : (Fin d → ℝ) → ℝ := g0 ∘ e.symm
  have hgc : ContDiff ℝ ∞ g := hg0c.comp e.symm.contDiff
  have hgs : HasCompactSupport g := hg0s.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding
  obtain ⟨r, hr0, hr⟩ := (hK.image e.continuous).isBounded.subset_ball_lt 0 (0 : Fin d → ℝ)
  obtain ⟨s, hs⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set R : ℝ := max s 0 + r
  have hR0 : 0 < R := by linarith [le_max_right s 0]
  choose Q hQ using fun n => ker_poly (d := d) R n
  choose p hp using fun n => conv_poly (Q n) g hgc.continuous hgs
  have hball : ∀ n, ∀ x ∈ Metric.ball (0 : Fin d → ℝ) r, sm volume (ker R n) g x = MvPolynomial.eval x (p n) := fun n x hx => by
    rw [← hp n x]; unfold sm; rw [← integral_sub_left_eq_self (fun y => ker R n y • g (x - y)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [sub_sub_cancel, smul_eq_mul]
    by_cases hz : g z = 0
    · simp [hz]
    · have h1 : ‖z‖ ≤ max s 0 := (mem_closedBall_zero_iff.mp (hs (subset_tsupport g hz))).trans (le_max_left _ _)
      rw [hQ n _ ((norm_sub_le x z).trans (by linarith [show ‖x‖ < r by simpa using hx])), mul_comm]
  refine ⟨p, fun k => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  set c := ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖
  have hcn : 0 ≤ c := norm_nonneg _
  have hev := sm_tendsto (μ := (volume : Measure (Fin d → ℝ))) (fun n => ker R n)
    (fun n y => Finset.prod_nonneg fun i _ => lam_nn R hR0 n (y i))
    (fun n => Integrable.fintype_prod fun _ : Fin d => (lan_int R n).const_mul _)
    (fun n => by unfold ker; rw [integral_fintype_prod_volume_eq_prod]; simp [lam_int_eq R hR0 n])
    (fun δ hδ => ker_tendsto R hR0 δ hδ)
    (iteratedFDeriv ℝ k g) (hgc.continuous_iteratedFDeriv (by exact_mod_cast le_top)) (hgs.iteratedFDeriv k)
    (ε / (2 * (c ^ k + 1))) (by positivity)
  filter_upwards [hev] with n hn x hx
  have hxb : e x ∈ Metric.ball (0 : Fin d → ℝ) r := hr (Set.mem_image_of_mem e hx)
  have he1 : f =ᶠ[𝓝 x] g ∘ e :=
    Filter.Eventually.mono (hχ1.filter_mono (nhds_le_nhdsSet hx)) fun y hy => by simp [g, g0, hy]
  have e1 : iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k (g ∘ e) x := (he1.iteratedFDeriv ℝ k).eq_of_nhds
  have comp_e : ∀ h : (Fin d → ℝ) → ℝ, iteratedFDeriv ℝ k (h ∘ e) x =
      (iteratedFDeriv ℝ k h (e x)).compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) := fun h => by
    simpa [iteratedFDerivWithin_univ] using e.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ (Set.mem_univ (e x)) k
  rw [e1, show (fun y : EuclideanSpace ℝ (Fin d) => MvPolynomial.eval y.ofLp (p n)) =
      (fun w : Fin d → ℝ => MvPolynomial.eval w (p n)) ∘ e from rfl, comp_e g, comp_e _, dist_eq_norm]
  set A := iteratedFDeriv ℝ k g (e x)
  set B := iteratedFDeriv ℝ k (fun w : Fin d → ℝ => MvPolynomial.eval w (p n)) (e x)
  have hAB : ‖A - B‖ ≤ ε / (2 * (c ^ k + 1)) := by
    rw [norm_sub_rev]
    have hpe' : (fun w => MvPolynomial.eval w (p n)) =ᶠ[𝓝 (e x)] sm volume (ker R n) g :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hxb) fun y hy => (hball n y hy).symm
    have hpe : B = iteratedFDeriv ℝ k (sm volume (ker R n) g) (e x) := (hpe'.iteratedFDeriv ℝ k).eq_of_nhds
    have his := iteratedFDeriv_sm (μ := (volume : Measure (Fin d → ℝ))) (ker R n)
      (Integrable.fintype_prod fun _ : Fin d => (lan_int R n).const_mul _) g hgc hgs k
    rw [hpe, his]
    exact hn (e x)
  rw [show A.compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) -
      B.compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) =
      (A - B).compContinuousLinearMap (fun _ => (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) by ext; simp]
  calc _ ≤ ‖A - B‖ * ∏ _i : Fin k, c := (A - B).norm_compContinuousLinearMap_le _
    _ = ‖A - B‖ * c ^ k := by simp
    _ ≤ ε / (2 * (c ^ k + 1)) * c ^ k := by gcongr
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [pow_nonneg hcn k]

end OMA.P85153

theorem OMA.solution : type_of% @OMA.S_mo_85153.main := OMA.P85153.sol
