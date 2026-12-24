import OMAStatements.S_arxiv_1811_10975

open OMA.S_arxiv_1811_10975
open MeasureTheory Polynomial

noncomputable def heatPolynomial {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ)
    (b : ℕ → Fin d → ℝ) : ℕ → Fin d → Polynomial ℝ
  | 0, _ => 0
  | t+1, i => heatPolynomial dt D H b t i + C dt * (C (b t i) -
      ∑ j, (X * C (D i j) + C (H i j)) * heatPolynomial dt D H b t j)

lemma heatPolynomial_eval {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ)
    (b : ℕ → Fin d → ℝ) (p : ℝ × ℝ) (t : ℕ) (i : Fin d) :
    p.2 * (heatPolynomial dt D H b t i).eval p.1 = temp dt D H b p t i := by
  induction t generalizing i with
  | zero => simp [heatPolynomial, temp]
  | succ t ih =>
    simp only [heatPolynomial, temp, eval_add, eval_mul, eval_sub, eval_C, eval_X,
      eval_finsetSum, ← ih]
    have hs :
        p.2 * (∑ j, (p.1 * D i j + H i j) * (heatPolynomial dt D H b t j).eval p.1) =
          ∑ j, (p.1 * D i j + H i j) * (p.2 * (heatPolynomial dt D H b t j).eval p.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [← hs]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_10975.main := by
  classical
  intro d n dt D H b w times
  let P : Fin n → Polynomial ℝ := fun k => ∑ i, C (w i) * heatPolynomial dt D H b (times k) i
  have hP (p : ℝ × ℝ) (k : Fin n) :
      p.2 * (P k).eval p.1 = ∑ i, w i * temp dt D H b p (times k) i := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, ← heatPolynomial_eval]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨P, hP, ?_⟩
  intro prior hprior y σ hσ
  dsimp only
  let L : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-(∑ k, (y k - p.2 * (P k).eval p.1)^2) / (2 * σ^2))
  let Z : ℝ := ∫ p, L p ∂prior
  have hLm : Measurable L := by
    unfold L
    fun_prop
  have hLp (p : ℝ × ℝ) : 0 < L p := Real.exp_pos _
  have hL1 (p : ℝ × ℝ) : L p ≤ 1 := by
    change Real.exp _ ≤ 1
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun k _ => sq_nonneg _))
      (by positivity)
  have hLi : Integrable L prior := by
    apply (integrable_const (1 : ℝ)).mono' hLm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (hLp p)]
      exact hL1 p
  have hZp : 0 < Z := by
    change 0 < ∫ p, L p ∂prior
    rw [integral_pos_iff_support_of_nonneg (fun p => (hLp p).le) hLi]
    have h : Function.support L = Set.univ := Set.eq_univ_of_forall (fun p => (hLp p).ne')
    rw [h, measure_univ]
    exact zero_lt_one
  have hZ1 : Z ≤ 1 := by
    calc
      Z ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂prior := integral_mono hLi (integrable_const _) hL1
      _ = 1 := by simp
  let ρ : ℝ × ℝ → ℝ := fun p => L p / Z
  let post := prior.withDensity fun p => ENNReal.ofReal (ρ p)
  have hρi : Integrable ρ prior := hLi.div_const Z
  have hρp (p : ℝ × ℝ) : 0 ≤ ρ p := div_nonneg (hLp p).le hZp.le
  have hpost (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
      post s = ENNReal.ofReal ((∫ p in s, L p ∂prior) / Z) := by
    rw [show post = prior.withDensity (fun p => ENNReal.ofReal (ρ p)) from rfl, withDensity_apply _ hs]
    rw [← ofReal_integral_eq_lintegral_ofReal hρi.restrict (Filter.Eventually.of_forall hρp)]
    exact congrArg ENNReal.ofReal (integral_div Z L)
  have hprob : IsProbabilityMeasure post := by
    constructor
    rw [hpost Set.univ MeasurableSet.univ, Measure.restrict_univ]
    change ENNReal.ofReal (Z / Z) = 1
    rw [div_self hZp.ne', ENNReal.ofReal_one]
  have hr (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
      post.real s = (∫ p in s, L p ∂prior) / Z := by
    rw [Measure.real, hpost s hs, ENNReal.toReal_ofReal]
    exact div_nonneg (integral_nonneg (fun p => (hLp p).le)) hZp.le
  refine ⟨hZp, hZ1, post, hprob, hr, ?_⟩
  intro A hA
  rw [Measure.real, Measure.map_apply measurable_fst hA, ← Measure.real,
    hr _ (measurable_fst hA)]
  apply congrArg (fun r : ℝ => r / Z)
  simp only [L, hP]
