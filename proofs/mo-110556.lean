import OMAStatements.S_mo_110556
namespace OMA.P_mo_110556

open MeasureTheory OMA.S_mo_110556

lemma term_bound {G : Type} [Group G] (adj : G → ℝ) (q M : ℝ) (hq : |q| < 1)
    (hM : ∀ x, ‖adj x‖ ≤ M) (n : ℕ) (x : G) :
    ‖logWeightTerm adj q n x‖ ≤ (2 * M / (1 - |q|)) * |q| ^ n := by
  unfold logWeightTerm
  have h0 : 0 ≤ |q| := abs_nonneg q
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have h1 : |q| ^ (n + 1) ≤ |q| ^ n := pow_le_pow_of_le_one h0 hq.le n.le_succ
  have h2 : |q| ^ (n + 1) ≤ |q| := pow_le_of_le_one h0 hq.le (by omega)
  have h3 : 1 - |q| ≤ |1 - q ^ (n + 1)| := by
    have := abs_sub_abs_le_abs_sub 1 (q ^ (n + 1))
    rw [abs_one, abs_pow] at this
    linarith
  have h4 : 0 < 1 - |q| := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_two, abs_pow]
  have hA : |adj (x ^ (n + 1))| ≤ M := hM _
  calc 2 * |q| ^ (n + 1) / |1 - q ^ (n + 1)| * |adj (x ^ (n + 1))|
      ≤ 2 * |q| ^ n / (1 - |q|) * M := by gcongr
    _ = 2 * M / (1 - |q|) * |q| ^ n := by ring

end OMA.P_mo_110556

open MeasureTheory OMA.S_mo_110556 OMA.P_mo_110556

/-- The weight w = exp(tsum) is a positive continuous class function; rescaling class tests by √w reduces every identity to the hypothesis. -/
theorem OMA.solution : type_of% @OMA.S_mo_110556.main := by
  intro G ι _ _ _ _ _ _ _ m _ _ adj hadj χ q hq hk
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hadj.1.continuousOn
  have hM' : ∀ x, ‖adj x‖ ≤ M := fun x => hM x (Set.mem_univ x)
  have hu : Summable (fun n : ℕ => (2 * M / (1 - |q|)) * |q| ^ n) :=
    (summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left _
  have hsum : ∀ x, Summable (fun n => logWeightTerm adj q n x) := fun x =>
    Summable.of_norm_bounded hu (fun n => term_bound adj q M hq hM' n x)
  refine ⟨hsum, ?_⟩
  intro w m_q χPlus χMinus
  have wpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have wcont : Continuous w := by
    refine Real.continuous_exp.comp (continuous_tsum (fun n => ?_) hu
      (fun n x => term_bound adj q M hq hM' n x))
    exact continuous_const.mul (hadj.1.comp (continuous_pow (n + 1)))
  have wclass : ∀ g x, w (g * x * g⁻¹) = w x := by
    intro g x
    simp only [w, weight, logWeightTerm, conj_pow, hadj.2]
  have hint : ∀ F : G → ℂ, ∫ x, F x ∂m_q = ∫ x, (w x : ℂ) * F x ∂m := by
    intro F
    show ∫ x, F x ∂m.withDensity (fun x => ((Real.toNNReal (w x) : NNReal) : ENNReal)) = _
    rw [integral_withDensity_eq_integral_smul (wcont.measurable.real_toNNReal)]
    congr 1
    funext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (wpos x).le, Complex.real_smul]
  have hs : ∀ x, ((Real.sqrt (w x) : ℝ) : ℂ) * ((Real.sqrt (w x) : ℝ) : ℂ) = (w x : ℂ) := by
    intro x
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (wpos x).le]
  have hne : ∀ x, ((Real.sqrt (w x) : ℝ) : ℂ) ≠ 0 := by
    intro x
    exact_mod_cast (Real.sqrt_pos.mpr (wpos x)).ne'
  refine ⟨?_, ?_⟩
  · intro i j
    unfold pair
    rw [hint]
    congr 1
    funext x
    simp only [χMinus, scale, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
    have := hne x
    rw [← hs x]
    field_simp
  · intro f g hf hg
    have hcl : ∀ h : G → ℂ, IsClassTest h → IsClassTest (scale (fun x => Real.sqrt (w x)) h) := by
      intro h hh
      refine ⟨(Complex.continuous_ofReal.comp (wcont.sqrt)).mul hh.1, fun a x => ?_⟩
      simp only [scale, wclass, hh.2]
    have hH := hk _ _ (hcl f hf) (hcl g hg)
    have e1 : ∀ h : G → ℂ, ∀ i, pair m_q h (χMinus i) =
        pair m (scale (fun x => Real.sqrt (w x)) h) (χ i) := by
      intro h i
      unfold pair
      rw [hint]
      congr 1
      funext x
      simp only [χMinus, scale, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
      have := hne x
      rw [← hs x]
      field_simp
    have e2 : ∀ h : G → ℂ, ∀ i, pair m_q (χMinus i) h =
        pair m (χ i) (scale (fun x => Real.sqrt (w x)) h) := by
      intro h i
      unfold pair
      rw [hint]
      congr 1
      funext x
      simp only [χMinus, scale, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
      have := hne x
      rw [← hs x]
      field_simp
    have e3 : ∀ h : G → ℂ, ∀ i, pair m h (χPlus i) =
        pair m (scale (fun x => Real.sqrt (w x)) h) (χ i) := by
      intro h i
      unfold pair
      congr 1
      funext x
      simp only [χPlus, scale, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have e4 : ∀ h : G → ℂ, ∀ i, pair m (χPlus i) h =
        pair m (χ i) (scale (fun x => Real.sqrt (w x)) h) := by
      intro h i
      unfold pair
      congr 1
      funext x
      simp only [χPlus, scale, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    refine ⟨?_, ?_⟩
    · have : kernelTerm m_q χMinus f g = kernelTerm m χ (scale (fun x => Real.sqrt (w x)) f)
          (scale (fun x => Real.sqrt (w x)) g) := by
        funext i
        unfold kernelTerm
        rw [e1, e2]
      rw [this]
      convert hH using 1
      unfold pair
      rw [hint]
      congr 1
      funext x
      simp only [scale, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hs x]
      ring
    · have : kernelTerm m χPlus f g = kernelTerm m χ (scale (fun x => Real.sqrt (w x)) f)
          (scale (fun x => Real.sqrt (w x)) g) := by
        funext i
        unfold kernelTerm
        rw [e3, e4]
      rw [this]
      convert hH using 1
      unfold pair
      congr 1
      funext x
      simp only [scale, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hs x]
      ring
