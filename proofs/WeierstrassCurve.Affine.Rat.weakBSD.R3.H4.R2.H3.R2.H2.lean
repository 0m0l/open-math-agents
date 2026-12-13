import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2
import Mathlib

/-! The inverse gamma factor forces trivial zeros of the uncompleted L-function.
The functional equation reflects those arguments to positive integers, where the
L-series tends to its first coefficient. -/

open Filter Set
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2

-- The first-coefficient argument is from WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R1.
private theorem first_coefficient (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  have h : E.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    apply ArithmeticFunction.isMultiplicative_eulerProduct
    intro v
    let R := v.adicCompletionIntegers ℚ
    let κ := IsLocalRing.ResidueField R
    let f := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries R
    have hf : f.constantCoeff = 1 := by simp [f, WeierstrassCurve.localPowerSeries]
    change (ArithmeticFunction.ofPowerSeries (Nat.card κ) f).IsMultiplicative
    by_cases hκ : 1 < Nat.card κ
    · have : Finite κ := Nat.finite_of_card_ne_zero (by omega)
      let : Fintype κ := Fintype.ofFinite κ
      have hp : IsPrimePow (Nat.card κ) := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.isPrimePow_card κ
      exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hp _ hf
    · have he : ArithmeticFunction.ofPowerSeries (Nat.card κ) f = 1 := by
        ext n
        simp [ArithmeticFunction.ofPowerSeries, hκ, hf]
      rw [he]
      exact ArithmeticFunction.isMultiplicative_one
  exact h.map_one

private theorem fourier_hasSum (E : WeierstrassCurve ℚ) {α : ℝ} (hα : 0 < α)
    {P : WeakFEPair ℂ} {t : ℝ} (ht : 0 < t)
    (hreal : (P.f t).im = 0)
    (hseries : (P.f t).re = ∑' n : ℕ,
      (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t)) :
    HasSum (fun n : ℕ => (E.LFunction n : ℂ) * (Real.exp (-(α * n) * t) : ℂ)) (P.f t) := by
  let u (n : ℕ) := (E.LFunction n : ℝ) * Real.exp (-(α * n) * t)
  have hs : Summable u := by
    apply (Real.summable_pow_mul_exp_neg_nat_mul 2 (mul_pos hα ht)).of_norm_bounded
    intro n
    have he : -(α * (n : ℝ)) * t = -(α * t) * (n : ℝ) := by ring
    simp only [u, Real.norm_eq_abs, abs_mul, Real.abs_exp, he]
    exact mul_le_mul_of_nonneg_right (elliptic_coefficient_bound E n) (Real.exp_pos _).le
  have hu : ∑' n, u n = (P.f t).re := by
    rw [← hs.sum_add_tsum_nat_add 1]
    simp [u, Nat.cast_add, hseries]
  have hf : ((P.f t).re : ℂ) = P.f t := by
    apply Complex.ext <;> simp [hreal]
  have h := Complex.hasSum_ofReal.mpr (hu ▸ hs.hasSum)
  simpa only [u, Complex.ofReal_mul, Complex.ofReal_intCast, hf] using h

-- The Mellin comparison follows WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H1.
private theorem completed_eq (E : WeierstrassCurve ℚ) {α : ℝ} (hα : 0 < α)
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L)
    {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hreal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hseries : ∀ t : ℝ, 0 < t → (P.f t).re = ∑' n : ℕ,
      (E.LFunction (n + 1) : ℝ) * Real.exp (-(α * ((n : ℝ) + 1)) * t))
    {s : ℂ} (hs : 3 ≤ s.re) : P.Λ s = (Complex.Gamma s / (α : ℂ)^s) * L s := by
  let c (n : ℕ) := (E.LFunction n : ℂ)
  have hsum : LSeriesSummable c s := (elliptic_summable_three E).of_re_le_re (by simpa using hs)
  have hscaled : Summable (fun n : ℕ => ‖c n‖ / (α * n) ^ s.re) := by
    refine (hsum.norm.mul_left ((α ^ s.re)⁻¹)).congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c]
    rw [LSeries.norm_term_eq, if_neg hn, Real.mul_rpow hα.le (Nat.cast_nonneg n)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  have hm := hasSum_mellin (a := c) (p := fun n : ℕ => α * n)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · left
        simp [c]
      · right
        positivity)
    (by linarith : 0 < s.re)
    (fun t (ht : 0 < t) => fourier_hasSum E hα ht (hreal t ht) (hseries t ht)) hscaled
  rw [← hP.Λ_eq] at hm
  have hagree : L s = LSeries c s := hL.2 s (by linarith)
  rw [hagree]
  refine hm.unique ((hsum.hasSum.mul_left (Complex.Gamma s / (α : ℂ)^s)).congr_fun fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [c]
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hα.le (Nat.cast_nonneg n), Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The global completion identity is incompatible with the trivial zeros. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2.H2 := by
  intro E _ α L P a hα hL _ _ hP hk hself hfactor hreal hseries
  exfalso
  obtain ⟨G, _, _, hfactor⟩ := hfactor
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  let F (s : ℂ) := (α : ℂ)^s * (Complex.Gamma s)⁻¹ * P.Λ s
  have hF : Differentiable ℂ F := by
    exact ((differentiable_id.const_cpow (Or.inl hαc)).mul
      Complex.differentiable_one_div_Gamma).mul hP.differentiable_Λ
  have hagree : L = F := by
    apply (show AnalyticOnNhd ℂ L univ from fun z _ => hL.1 z).eq_of_eventuallyEq
      (show AnalyticOnNhd ℂ F univ from fun z _ => hF.analyticAt z)
    filter_upwards [(Complex.isOpen_re_gt (3 : ℝ)).mem_nhds (by norm_num : (3 : ℝ) < (4 : ℂ).re)]
      with s hs
    have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
    have hp : (α : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hαc)
    dsimp [F]
    rw [completed_eq E hα hL hP hreal hseries hs.le]
    field_simp
  have htrivial (n : ℕ) : P.Λ (-(n : ℂ)) = 0 := by
    have hzero : L (-(n : ℂ)) = 0 := by
      rw [hagree]
      simp [F, Complex.Gamma_neg_nat_eq_zero]
    rw [hfactor]
    simp [hzero]
  let c (n : ℕ) := (E.LFunction n : ℂ)
  have habs : LSeries.abscissaOfAbsConv c < ⊤ :=
    (elliptic_summable_three E).abscissaOfAbsConv_le.trans_lt (by simp)
  have hlim : Tendsto (fun n : ℕ => LSeries c ((n + 2 : ℕ) : ℂ)) atTop (𝓝 1) := by
    have hc : c 1 = 1 := by simp [c, first_coefficient]
    simpa [hc, Function.comp_def] using (LSeries.tendsto_atTop habs).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2) :
        Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop)
  obtain ⟨n, hn, hne⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    (hlim.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)))).exists
  let s : ℂ := ((n + 2 : ℕ) : ℂ)
  have hs : 3 ≤ s.re := by
    dsimp [s]
    exact_mod_cast (show 3 ≤ n + 2 by omega)
  have hreflect := P.functional_equation s
  have harg : (P.k : ℂ) - s = -(n : ℂ) := by
    rw [hk]
    push_cast [s]
    ring
  rw [harg, htrivial, hP.symm_Λ_eq, hself, ← hP.Λ_eq, smul_eq_mul] at hreflect
  have hz : P.Λ s = 0 := (mul_eq_zero.mp hreflect.symm).resolve_left P.hε
  have hLne : L s ≠ 0 := by
    rw [hL.2 s (by linarith)]
    exact hne
  apply hLne
  rw [hagree]
  simp [F, hz]
