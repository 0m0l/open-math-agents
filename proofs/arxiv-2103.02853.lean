import OMAStatements.S_arxiv_2103_02853
import Mathlib

-- Problem: arxiv-2103.02853
-- Upstream: https://arxiv.org/abs/2103.02853
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2103_02853

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rawInt {d : ℕ} {X : Fin d → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) :
    ∀ i, Integrable (X i) μ := by
  intro i
  refine (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_of_nonneg (hb i x).1] using (hb i x).2

theorem rawPair {d : ℕ} {X : Fin d → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) :
    ∀ i j, Integrable (fun x => X i x * X j x) μ := by
  intro i j
  apply (integrable_const (1 : ℝ)).mono' ((hm i).mul (hm j)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (hb i x).1 (hb j x).1)]
    exact mul_le_one₀ (hb i x).2 (hb j x).1 (hb j x).2

theorem rawTriple {d : ℕ} {X : Fin d → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) :
    ∀ i j l, Integrable (fun x => X i x * X j x * X l x) μ := by
  intro i j l
  apply (integrable_const (1 : ℝ)).mono' (((hm i).mul (hm j)).mul (hm l)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hb i x).1 (hb j x).1) (hb l x).1)]
    exact mul_le_one₀ (mul_le_one₀ (hb i x).2 (hb j x).1 (hb j x).2) (hb l x).1 (hb l x).2

theorem centerPair {f g : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (ha : ∫ x, f x ∂μ = a) (hb : ∫ x, g x ∂μ = b) :
    ∫ x, (f x - a) * (g x - b) ∂μ = (∫ x, f x * g x ∂μ) - a*b := by
  simp only [mul_sub, sub_mul]
  erw [integral_sub (hfg.sub (hg.const_mul a)) ((hf.mul_const b).sub (integrable_const _)),
      integral_sub hfg (hg.const_mul a), integral_sub (hf.mul_const b) (integrable_const _),
      integral_const_mul, integral_mul_const, integral_const, ha, hb]
  simp

theorem centerTriple {f g h : Ω → ℝ} {a b c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hfh : Integrable (fun x => f x * h x) μ)
    (hgh : Integrable (fun x => g x * h x) μ)
    (hfgh : Integrable (fun x => f x * g x * h x) μ)
    (ha : ∫ x, f x ∂μ = a) (hb : ∫ x, g x ∂μ = b) (hc : ∫ x, h x ∂μ = c) :
    ∫ x, (f x - a) * (g x - b) * (h x - c) ∂μ =
      (∫ x, f x * g x * h x ∂μ) - a*(∫ x, g x * h x ∂μ) -
        b*(∫ x, f x * h x ∂μ) - c*(∫ x, f x * g x ∂μ) + 2*a*b*c := by
  calc
    _ = ∫ x, (f x * g x * h x - a * (g x * h x) - b * (f x * h x) -
      c * (f x * g x)) + (a*b*h x + a*c*g x + b*c*f x) - a*b*c ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
    _ = _ := by
      erw [integral_sub (((hfgh.sub (hgh.const_mul a)).sub (hfh.const_mul b)).sub
        (hfg.const_mul c) |>.add (((hh.const_mul (a*b)).add (hg.const_mul (a*c))).add
        (hf.const_mul (b*c)))) (integrable_const _)]
      erw [integral_add (((hfgh.sub (hgh.const_mul a)).sub (hfh.const_mul b)).sub
        (hfg.const_mul c)) (((hh.const_mul (a*b)).add (hg.const_mul (a*c))).add
        (hf.const_mul (b*c)))]
      erw [integral_sub ((hfgh.sub (hgh.const_mul a)).sub (hfh.const_mul b)) (hfg.const_mul c),
        integral_sub (hfgh.sub (hgh.const_mul a)) (hfh.const_mul b),
        integral_sub hfgh (hgh.const_mul a),
        integral_add ((hh.const_mul (a*b)).add (hg.const_mul (a*c))) (hf.const_mul (b*c)),
        integral_add (hh.const_mul (a*b)) (hg.const_mul (a*c))]
      simp [integral_const_mul, ha, hb, hc]
      ring

end OMA.Aux_arxiv_2103_02853

open MeasureTheory OMA.S_arxiv_2103_02853 OMA.Aux_arxiv_2103_02853 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02853.main := by
  intro Ω _ μ _ d X α β N hα hβ hN hD
  rcases hD with ⟨hm, hb, h1, h2, h3⟩
  have hT : 0 < tot α β := by
    unfold tot
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hα i).le) hβ
  have hT1 : 0 < tot α β + 1 / N := by positivity
  have hT2 : 0 < tot α β + 2 / N := by positivity
  have heps : 0 < epsN α β N := by unfold epsN; positivity
  have hmean : ∀ i, ∫ x, X i x ∂μ = rr α β i := h1
  have hi := rawInt (μ := μ) hm hb
  have hij := rawPair (μ := μ) hm hb
  have hijl := rawTriple (μ := μ) hm hb
  have hcov : ∀ i j, ∫ x, (X i x - rr α β i) * (X j x - rr α β j) ∂μ =
        epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N) := by
    intro i j
    rw [centerPair (hi i) (hi j) (hij i j) (hmean i) (hmean j), h2]
    unfold rr epsN
    by_cases h : i = j
    · subst j
      simp only [if_true]
      field_simp; ring
    · simp only [if_neg h]
      field_simp; ring
  refine ⟨hcov, ?_, ?_⟩
  · intro i j l
    rw [centerTriple (hi i) (hi j) (hi l) (hij i j) (hij i l) (hij j l) (hijl i j l)
      (hmean i) (hmean j) (hmean l), h3, h2, h2, h2]
    unfold rr epsN
    by_cases hij' : i = j
    · subst j
      by_cases hil' : i = l
      · subst l
        simp
        field_simp; ring
      · simp [hil']
        field_simp; ring
    · by_cases hil' : i = l
      · subst l
        simp [hij', Ne.symm hij']
        field_simp; ring
      · by_cases hjl' : j = l
        · subst l
          simp [hij']
          field_simp; ring
        · simp [hij', hil', hjl']
          field_simp; ring
  · intro i E hE
    let f := fun x => X i x - rr α β i
    have hf : Integrable f μ := (hi i).sub (integrable_const _)
    have hzero : ∫ x, f x ∂μ = 0 := by
      dsimp [f]
      rw [integral_sub (hi i) (integrable_const _), hmean]
      simp
    have hcomp := integral_add_compl hE hf
    rw [hzero] at hcomp
    change |∫ x in E, f x ∂μ| ≤ _
    have hneg : (∫ x in E, f x ∂μ) = -(∫ x in Eᶜ, f x ∂μ) := by linarith
    rw [hneg, abs_neg]
    have hfmeas : Measurable f := (hm i).sub measurable_const
    have hfp : MemLp f (ENNReal.ofReal 2) (μ.restrict Eᶜ) :=
      memLp_of_bounded (a := -rr α β i) (b := 1 - rr α β i)
        (Filter.Eventually.of_forall fun x => ⟨by dsimp [f]; linarith [(hb i x).1],
          by dsimp [f]; linarith [(hb i x).2]⟩) hfmeas.aestronglyMeasurable _
    have hg : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict Eᶜ) :=
      memLp_of_bounded (a := 1) (b := 1) (Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
        measurable_const.aestronglyMeasurable _
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfp hg
    simp only [norm_one, mul_one, Real.one_rpow, ← Real.sqrt_eq_rpow] at hHolder
    have hcs : |∫ x in Eᶜ, f x ∂μ| ≤
      Real.sqrt (∫ x in Eᶜ, f x * f x ∂μ) * Real.sqrt (μ.real Eᶜ) := by
      calc
        _ ≤ ∫ x in Eᶜ, ‖f x‖ ∂μ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm f
        _ ≤ _ := by
          convert hHolder using 2
          · congr 1
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              change f x * f x = ‖f x‖ ^ (2 : ℝ)
              rw [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
                sq_abs, pow_two]
          · simp
    have hr0 : 0 ≤ rr α β i := by unfold rr; exact div_nonneg (hα i).le hT.le
    have hr1 : rr α β i ≤ 1 := by
      unfold rr
      apply (div_le_one hT).2
      unfold tot
      have hs : α i ≤ ∑ k, α k := Finset.single_le_sum (fun k _ => (hα k).le) (Finset.mem_univ i)
      linarith
    have hglobal : (∫ x, f x * f x ∂μ) ≤ epsN α β N := by
      dsimp [f]
      rw [hcov, if_pos rfl]
      apply (div_le_iff₀ (by positivity : 0 < 1 + epsN α β N)).2
      have hprod : rr α β i * (1 - rr α β i) ≤ 1 :=
        mul_le_one₀ hr1 (by linarith) (by linarith)
      calc
        _ = epsN α β N * (rr α β i * (1 - rr α β i)) := by ring
        _ ≤ epsN α β N * 1 := mul_le_mul_of_nonneg_left hprod heps.le
        _ ≤ _ := by nlinarith [sq_nonneg (epsN α β N)]
    have hsqInt : Integrable (fun x => f x * f x) μ := by
      apply (integrable_const (1 : ℝ)).mono' (hfmeas.mul hfmeas).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]
        rw [Real.norm_of_nonneg (mul_self_nonneg _)]
        have hlow : -1 ≤ f x := by dsimp [f]; linarith [(hb i x).1]
        have hup : f x ≤ 1 := by dsimp [f]; linarith [(hb i x).2]
        nlinarith
    have hlocal : (∫ x in Eᶜ, f x * f x ∂μ) ≤ epsN α β N :=
      (setIntegral_le_integral hsqInt (Filter.Eventually.of_forall fun x => mul_self_nonneg (f x))).trans hglobal
    exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlocal) (Real.sqrt_nonneg _))
