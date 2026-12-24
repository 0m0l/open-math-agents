import OMAStatements.S_arxiv_2304_06050

namespace Arxiv230406050Proof

open OMA.S_arxiv_2304_06050 Matrix Finset BigOperators

/-! ### Part 1: Compactness, Toeplitz-Hausdorff convexity, and support-function separation -/

private def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  dotProduct (star x) (A.mulVec x)

private lemma dotProduct_star_self_eq_sum {n : ℕ} (x : Fin n → ℂ) :
    dotProduct (star x) x = ∑ i : Fin n, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']
  norm_cast

private lemma dotProduct_star_self_re {n : ℕ} (x : Fin n → ℂ) :
    (dotProduct (star x) x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rw [dotProduct_star_self_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private lemma dotProduct_star_self_im {n : ℕ} (x : Fin n → ℂ) :
    (dotProduct (star x) x).im = 0 := by
  rw [dotProduct_star_self_eq_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => Complex.ofReal_im _

private lemma dotProduct_star_self_eq_zero_iff {n : ℕ} (x : Fin n → ℂ) :
    dotProduct (star x) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre : ∑ i : Fin n, ‖x i‖ ^ 2 = 0 := by
      have := congrArg Complex.re h
      rwa [dotProduct_star_self_re, Complex.zero_re] at this
    ext i
    have hle : ‖x i‖ ^ 2 ≤ 0 := by
      rw [← hre]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    have h0 : ‖x i‖ = 0 := by nlinarith [norm_nonneg (x i)]
    exact norm_eq_zero.mp h0
  · rintro rfl
    simp [dotProduct]

private lemma quadForm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    quadForm A (c • x) = star c * c * quadForm A x := by
  simp only [quadForm, dotProduct, mulVec, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma dotProduct_star_smul {n : ℕ} (c : ℂ) (x : Fin n → ℂ) :
    dotProduct (star (c • x)) (c • x) = star c * c * dotProduct (star x) x := by
  simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma quadForm_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    quadForm A (u + v) =
      quadForm A u + dotProduct (star u) (A.mulVec v) +
      dotProduct (star v) (A.mulVec u) + quadForm A v := by
  simp only [quadForm, dotProduct, mulVec, Pi.add_apply, Pi.star_apply]
  have h1 : ∀ i : Fin n,
      ∑ j : Fin n, A i j * (u j + v j) =
        (∑ j : Fin n, A i j * u j) + ∑ j : Fin n, A i j * v j := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1, star_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private lemma star_mul_self_exp_I (φ : ℝ) :
    star (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
  simp

private lemma isCompact_unitSphere (n : ℕ) :
    IsCompact {x : Fin n → ℂ | dotProduct (star x) x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hcont : Continuous (fun x : Fin n → ℂ => dotProduct (star x) x) := by
      simp only [dotProduct]
      refine continuous_finsetSum _ fun i _ => ?_
      exact (Complex.continuous_conj.comp (continuous_apply i)).mul (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hre : ∑ j : Fin n, ‖x j‖ ^ 2 = 1 := by
      have := congrArg Complex.re hx
      simpa [dotProduct_star_self_re] using this
    have hle : ‖x i‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]

private lemma continuous_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (quadForm A) := by
  show Continuous (fun x : Fin n → ℂ => ∑ i : Fin n, star (x i) * ∑ j : Fin n, A i j * x j)
  refine continuous_finsetSum _ fun i _ => ?_
  refine (Complex.continuous_conj.comp (continuous_apply i)).mul ?_
  refine continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma isCompact_numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numRange A) := by
  have heq : numRange A = quadForm A '' {x : Fin n → ℂ | dotProduct (star x) x = 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [heq]
  exact (isCompact_unitSphere n).image (continuous_quadForm A)

private lemma nonempty_numRange {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (numRange A).Nonempty := by
  let e0 : Fin n → ℂ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  refine ⟨quadForm A e0, e0, ?_, rfl⟩
  simp only [dotProduct, Pi.star_apply, e0]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma convex_numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Convex ℝ (numRange A) := by
  rintro z₁ ⟨u, hu, rfl⟩ z₂ ⟨v, hv, rfl⟩ a b ha hb hab
  by_cases hzz : quadForm A u = quadForm A v
  · refine ⟨u, hu, ?_⟩
    change a • quadForm A u + b • quadForm A v = quadForm A u
    rw [← hzz]
    simp only [Complex.real_smul]
    have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination quadForm A u * this
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      exact ⟨v, hv, by simp⟩
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      exact ⟨u, hu, by simp⟩
    have hzd : quadForm A v - quadForm A u ≠ 0 := sub_ne_zero.mpr (Ne.symm hzz)
    let B : Matrix (Fin n) (Fin n) ℂ :=
      (quadForm A v - quadForm A u)⁻¹ • (A - quadForm A u • (1 : Matrix (Fin n) (Fin n) ℂ))
    have hqB : ∀ x : Fin n → ℂ,
        quadForm B x =
          (quadForm A v - quadForm A u)⁻¹ *
            (quadForm A x - quadForm A u * dotProduct (star x) x) := by
      intro x
      set c₁ : ℂ := (quadForm A v - quadForm A u)⁻¹
      set c₂ : ℂ := quadForm A u
      have hBdef : B = c₁ • (A - c₂ • (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl
      rw [hBdef]
      unfold quadForm
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiag : (∑ j : Fin n, (if i = j then (1 : ℂ) else 0) * x j) = x i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrow :
          (∑ j : Fin n, (c₁ * (A i j - c₂ * if i = j then 1 else 0)) * x j) =
            c₁ * (∑ j : Fin n, A i j * x j) - c₁ * (c₂ * x i) := by
        rw [← hdiag, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrow]
      ring
    have hBu : quadForm B u = 0 := by rw [hqB, hu]; simp
    have hBv : quadForm B v = 1 := by rw [hqB, hv, mul_one, inv_mul_cancel₀ hzd]
    let α : ℂ := dotProduct (star u) (B.mulVec v)
    let β : ℂ := dotProduct (star v) (B.mulVec u)
    let hφ : ℝ → ℝ := fun φ =>
      (Complex.exp (φ * Complex.I) * α + Complex.exp (-(φ * Complex.I)) * β).im
    have hcont_φ : Continuous hφ := by
      refine Complex.continuous_im.comp ?_
      refine Continuous.add ?_ ?_
      · exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
          continuous_const
      · exact (Complex.continuous_exp.comp
          (Continuous.neg (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
    have hφ_pi : hφ Real.pi = - hφ 0 := by
      simp only [hφ, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        Complex.exp_pi_mul_I, Complex.exp_neg, inv_neg, inv_one, neg_one_mul, Complex.add_im,
        Complex.neg_im]
      ring
    have hexφ : ∃ φ : ℝ, hφ φ = 0 := by
      by_cases h0 : hφ 0 ≤ 0
      · have hpi : 0 ≤ hφ Real.pi := by linarith
        obtain ⟨φ, _, hφ0⟩ := intermediate_value_Icc Real.pi_pos.le hcont_φ.continuousOn ⟨h0, hpi⟩
        exact ⟨φ, hφ0⟩
      · push Not at h0
        have hpi : hφ Real.pi ≤ 0 := by linarith
        obtain ⟨φ, _, hφ0⟩ :=
          intermediate_value_Icc' Real.pi_pos.le hcont_φ.continuousOn ⟨hpi, h0.le⟩
        exact ⟨φ, hφ0⟩
    obtain ⟨φ, hφ0⟩ := hexφ
    let c : ℂ := Complex.exp (φ * Complex.I)
    let v' : Fin n → ℂ := c • v
    have hc_star : star c * c = 1 := star_mul_self_exp_I φ
    have hc_eq : star c = Complex.exp (-(φ * Complex.I)) := by
      simp only [c, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    have hv' : dotProduct (star v') v' = 1 := by
      rw [dotProduct_star_smul, hc_star, one_mul, hv]
    have hBv' : quadForm B v' = 1 := by
      rw [quadForm_smul, hc_star, one_mul, hBv]
    have hcross_im :
        (dotProduct (star u) (B.mulVec v') + dotProduct (star v') (B.mulVec u)).im = 0 := by
      have h1 : dotProduct (star u) (B.mulVec v') = c * α := by
        simp only [v', α, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct (star v') (B.mulVec u) = star c * β := by
        simp only [v', β, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2, hc_eq]
      exact hφ0
    let w : ℝ → (Fin n → ℂ) := fun s => ((1 - s : ℝ) : ℂ) • u + (s : ℂ) • v'
    have hw_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (dotProduct (star (w s)) (w s)).re := by
      intro s hs
      have hnn : 0 ≤ (dotProduct (star (w s)) (w s)).re := by
        rw [dotProduct_star_self_re]
        exact Finset.sum_nonneg fun i _ => sq_nonneg _
      refine lt_of_le_of_ne hnn ?_
      intro hzero
      have hw0_dot : dotProduct (star (w s)) (w s) = 0 := by
        apply Complex.ext
        · exact hzero.symm
        · exact dotProduct_star_self_im _
      have hw0 : w s = 0 := (dotProduct_star_self_eq_zero_iff _).mp hw0_dot
      by_cases hs0 : s = 0
      · subst hs0
        have : u = 0 := by simpa [w] using hw0
        rw [this] at hu
        simp [dotProduct] at hu
      · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        have hv'_eq : v' = (-(((1 - s : ℝ) : ℂ) / (s : ℂ))) • u := by
          ext i
          have hi := congrFun hw0 i
          simp only [w, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
          have hmul : (s : ℂ) * v' i = -((1 - s : ℝ) : ℂ) * u i := by linear_combination hi
          calc v' i = ((s : ℂ) * v' i) / (s : ℂ) := by field_simp [hs_ne]
            _ = (-((1 - s : ℝ) : ℂ) * u i) / (s : ℂ) := by rw [hmul]
            _ = -(((1 - s : ℝ) : ℂ) / (s : ℂ)) * u i := by ring
        have hcontr : quadForm B v' = 0 := by
          rw [hv'_eq, quadForm_smul, hBu, mul_zero]
        rw [hBv'] at hcontr
        exact one_ne_zero hcontr
    have hBw_formula : ∀ s : ℝ,
        quadForm B (w s) =
          (((1 - s) * s : ℝ) : ℂ) *
            (dotProduct (star u) (B.mulVec v') + dotProduct (star v') (B.mulVec u)) +
          ((s ^ 2 : ℝ) : ℂ) := by
      intro s
      simp only [w]
      rw [quadForm_add, quadForm_smul, quadForm_smul, hBu, hBv', mul_zero, mul_one]
      have h1 : dotProduct (star (((1 - s : ℝ) : ℂ) • u)) (B.mulVec ((s : ℂ) • v')) =
          (((1 - s) * s : ℝ) : ℂ) * dotProduct (star u) (B.mulVec v') := by
        simp only [Matrix.mulVec_smul, dotProduct, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have h2 : dotProduct (star ((s : ℂ) • v')) (B.mulVec (((1 - s : ℝ) : ℂ) • u)) =
          (((1 - s) * s : ℝ) : ℂ) * dotProduct (star v') (B.mulVec u) := by
        simp only [Matrix.mulVec_smul, dotProduct, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have h3 : star (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [h1, h2, h3]
      ring
    have hBw_im : ∀ s : ℝ, (quadForm B (w s)).im = 0 := by
      intro s
      rw [hBw_formula s, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hcross_im, Complex.ofReal_im]
      ring
    let g : ℝ → ℝ := fun s => (quadForm B (w s)).re / (dotProduct (star (w s)) (w s)).re
    have hw_cont : Continuous w := by
      refine Continuous.add ?_ ?_
      · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const
      · exact Complex.continuous_ofReal.smul continuous_const
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (Complex.continuous_re.comp ((continuous_quadForm B).comp hw_cont)).continuousOn
      · have hdot_cont : Continuous (fun x : Fin n → ℂ => dotProduct (star x) x) := by
          simp only [dotProduct]
          exact continuous_finsetSum _ fun i _ =>
            (Complex.continuous_conj.comp (continuous_apply i)).mul (continuous_apply i)
        exact (Complex.continuous_re.comp (hdot_cont.comp hw_cont)).continuousOn
      · intro s hs
        exact (hw_ne s hs).ne'
    have hg0 : g 0 = 0 := by
      have hw0 : w 0 = u := by ext i; simp [w]
      simp [g, hw0, hBu, hu]
    have hg1 : g 1 = 1 := by
      have hw1 : w 1 = v' := by ext i; simp [w]
      simp [g, hw1, hBv', hv']
    have hb_mem : b ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0, hg1]
      exact ⟨hb, by linarith⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont hb_mem
    have hN_pos : 0 < (dotProduct (star (w s)) (w s)).re := hw_ne s hs
    let r : ℝ := Real.sqrt (dotProduct (star (w s)) (w s)).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hN_pos
    let x : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • w s
    have hN_eq : dotProduct (star (w s)) (w s) = ((r ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]; simp [r, Real.sq_sqrt hN_pos.le]
      · rw [dotProduct_star_self_im, Complex.ofReal_im]
    have hx_norm : dotProduct (star x) x = 1 := by
      rw [dotProduct_star_smul, hN_eq, Complex.star_def, Complex.conj_ofReal]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hr0]
    have hBx : quadForm B x = (b : ℂ) := by
      rw [quadForm_smul, Complex.star_def, Complex.conj_ofReal]
      have hq_eq : quadForm B (w s) = ((quadForm B (w s)).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [hBw_im s]
      rw [hq_eq]
      have hre_eq : (quadForm B (w s)).re = b * r ^ 2 := by
        have h1 : (dotProduct (star (w s)) (w s)).re = r ^ 2 := by
          simp [r, Real.sq_sqrt hN_pos.le]
        rw [← h1]
        have := hgs
        simp only [g] at this
        rw [div_eq_iff hN_pos.ne'] at this
        exact this
      rw [hre_eq]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hr0]
    refine ⟨x, hx_norm, ?_⟩
    have hAx := hqB x
    rw [hx_norm, mul_one, hBx] at hAx
    have hAx' : quadForm A x = quadForm A u + (b : ℂ) * (quadForm A v - quadForm A u) := by
      have hmul := congrArg (fun t => (quadForm A v - quadForm A u) * t) hAx
      simp only [mul_inv_cancel_left₀ hzd] at hmul
      linear_combination -hmul
    change a • quadForm A u + b • quadForm A v = quadForm A x
    rw [hAx']
    simp only [Complex.real_smul]
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination quadForm A u * hab_c

private lemma numRange_subset_of_re_le {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ (θ : ℝ) (x : Fin n → ℂ), dotProduct (star x) x = 1 →
      ∃ y : Fin n → ℂ, dotProduct (star y) y = 1 ∧
        (Complex.exp (θ * Complex.I) * quadForm A x).re ≤
          (Complex.exp (θ * Complex.I) * quadForm B y).re) :
    numRange A ⊆ numRange B := by
  intro z hz
  by_contra hnot
  obtain ⟨f, c, hfz, hfc⟩ :=
    geometric_hahn_banach_point_closed (convex_numRange B) (isCompact_numRange B).isClosed hnot
  let c0 : ℂ := ⟨- f 1, f Complex.I⟩
  have hf_eq : ∀ w : ℂ, - f w = (c0 * w).re := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [c0, Complex.mul_re]
    ring
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    obtain ⟨w0, hw0⟩ := nonempty_numRange hn B
    have h1 := hfc w0 hw0
    have h2 : - f w0 = 0 := by rw [hf_eq, h0, zero_mul, Complex.zero_re]
    have h3 : - f z = 0 := by rw [hf_eq, h0, zero_mul, Complex.zero_re]
    linarith
  have hR_pos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0_ne
  let θ : ℝ := Complex.arg c0
  have hc0_polar : c0 = (‖c0‖ : ℂ) * Complex.exp (θ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I c0).symm
  have hf_polar : ∀ w : ℂ, - f w = ‖c0‖ * (Complex.exp (θ * Complex.I) * w).re := by
    intro w
    rw [hf_eq]
    conv_lhs => rw [hc0_polar]
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, hle⟩ := h θ x hx
  have hmem : quadForm B y ∈ numRange B := ⟨y, hy, rfl⟩
  have hfz' : f (quadForm A x) < c := hfz
  have hlt : - f (quadForm B y) < - f (quadForm A x) := by linarith [hfc _ hmem, hfz']
  rw [hf_polar, hf_polar] at hlt
  nlinarith

/-! ### Part 2: Angle-radius representation of the cyclic shift support function -/

private def nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def nextEquiv {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun := nextIdx hn
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    simp only [nextIdx]
    have hi := i.isLt
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + 1 + n - 1 = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    ext
    simp only [nextIdx]
    have hi := i.isLt
    by_cases h : i.val = 0
    · rw [h, zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have h2 : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]

private lemma quadForm_shift {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (x : Fin n → ℂ) :
    quadForm (shift b) x = ∑ i : Fin n, (b i : ℂ) * star (x i) * x (nextIdx hn i) := by
  simp only [quadForm, dotProduct, mulVec, shift, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : (∑ j : Fin n, (if (j : ℕ) = (i.val + 1) % n then (b i : ℂ) else 0) * x j) =
      (b i : ℂ) * x (nextIdx hn i) := by
    rw [Finset.sum_eq_single (nextIdx hn i)]
    · simp [nextIdx]
    · intro j _ hne
      have hne' : (j : ℕ) ≠ (i.val + 1) % n := by
        intro heq
        exact hne (Fin.ext heq)
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  ring

private noncomputable def obj {n : ℕ} (hn : 0 < n) (b r α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, b i * r i * r (nextIdx hn i) * Real.cos (α i)

private lemma re_exp_mul_polar (θ : ℝ) (z₁ z₂ : ℂ) :
    (Complex.exp (θ * Complex.I) * (star z₁ * z₂)).re =
      ‖z₁‖ * ‖z₂‖ * Real.cos (θ + Complex.arg z₂ - Complex.arg z₁) := by
  have hz1 : z₁ = (‖z₁‖ : ℂ) * Complex.exp (Complex.arg z₁ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z₁).symm
  have hz2 : z₂ = (‖z₂‖ : ℂ) * Complex.exp (Complex.arg z₂ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z₂).symm
  conv_lhs => rw [hz1, hz2]
  have hstar : star ((‖z₁‖ : ℂ) * Complex.exp (Complex.arg z₁ * Complex.I)) =
      (‖z₁‖ : ℂ) * Complex.exp (-(Complex.arg z₁ * Complex.I)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hstar]
  have hexp :
      Complex.exp (θ * Complex.I) * Complex.exp (-(Complex.arg z₁ * Complex.I)) *
          Complex.exp (Complex.arg z₂ * Complex.I) =
        Complex.exp (((θ + Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmul :
      Complex.exp (θ * Complex.I) *
        ((‖z₁‖ : ℂ) * Complex.exp (-(Complex.arg z₁ * Complex.I)) *
          ((‖z₂‖ : ℂ) * Complex.exp (Complex.arg z₂ * Complex.I))) =
        ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) *
          Complex.exp (((θ + Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp (θ * Complex.I) *
          ((‖z₁‖ : ℂ) * Complex.exp (-(Complex.arg z₁ * Complex.I)) *
            ((‖z₂‖ : ℂ) * Complex.exp (Complex.arg z₂ * Complex.I)))
          = ((‖z₁‖ : ℂ) * (‖z₂‖ : ℂ)) *
              (Complex.exp (θ * Complex.I) * Complex.exp (-(Complex.arg z₁ * Complex.I)) *
                Complex.exp (Complex.arg z₂ * Complex.I)) := by ring
      _ = ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) *
            Complex.exp (((θ + Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma re_exp_quadForm_shift_eq_obj {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (θ : ℝ)
    (x : Fin n → ℂ) (hx : dotProduct (star x) x = 1) :
    ∃ r α : Fin n → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∑ i : Fin n, r i ^ 2 = 1) ∧
      (∃ k : ℤ, ∑ i : Fin n, α i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) ∧
      (Complex.exp (θ * Complex.I) * quadForm (shift b) x).re = obj hn b r α := by
  let r : Fin n → ℝ := fun i => ‖x i‖
  let φ : Fin n → ℝ := fun i => Complex.arg (x i)
  let α : Fin n → ℝ := fun i => θ + φ (nextIdx hn i) - φ i
  refine ⟨r, α, fun i => norm_nonneg (x i), ?_, ⟨0, ?_⟩, ?_⟩
  · have := congrArg Complex.re hx
    simpa [r, dotProduct_star_self_re] using this
  · have hsum_next : ∑ i : Fin n, φ (nextIdx hn i) = ∑ i : Fin n, φ i :=
      Equiv.sum_comp (nextEquiv hn) φ
    have hsplit : ∑ i : Fin n, α i =
        (∑ _i : Fin n, θ) + (∑ i : Fin n, φ (nextIdx hn i)) - ∑ i : Fin n, φ i := by
      simp only [α, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hsum_next]
    simp
  · rw [quadForm_shift hn b x, Finset.mul_sum, Complex.re_sum]
    simp only [obj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : Complex.exp (θ * Complex.I) * ((b i : ℂ) * star (x i) * x (nextIdx hn i)) =
        (b i : ℂ) * (Complex.exp (θ * Complex.I) * (star (x i) * x (nextIdx hn i))) := by ring
    rw [h1, Complex.re_ofReal_mul, re_exp_mul_polar]
    simp only [r, α, φ]
    ring

private lemma exists_vec_of_obj {n : ℕ} (hn : 0 < n) (b r α : Fin n → ℝ) (θ : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i : Fin n, r i ^ 2 = 1)
    (hα : ∃ k : ℤ, ∑ i : Fin n, α i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) :
    ∃ y : Fin n → ℂ, dotProduct (star y) y = 1 ∧
      (Complex.exp (θ * Complex.I) * quadForm (shift b) y).re = obj hn b r α := by
  obtain ⟨k, hk⟩ := hα
  let d : ℕ → ℝ := fun j => if h : j < n then α ⟨j, h⟩ - θ else 0
  let φ : Fin n → ℝ := fun i => ∑ j ∈ Finset.range i.val, d j
  let y : Fin n → ℂ := fun i => (r i : ℂ) * Complex.exp (φ i * Complex.I)
  have hy_norm : ∀ i : Fin n, ‖y i‖ = r i := by
    intro i
    simp [y, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (hr i)]
  have hyn : dotProduct (star y) y = 1 := by
    rw [dotProduct_star_self_eq_sum]
    simp_rw [hy_norm]
    exact_mod_cast hr1
  refine ⟨y, hyn, ?_⟩
  rw [quadForm_shift hn b y, Finset.mul_sum, Complex.re_sum]
  simp only [obj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstar_y : star (y i) = (r i : ℂ) * Complex.exp (-(φ i * Complex.I)) := by
    simp only [y]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hterm :
      Complex.exp (θ * Complex.I) * ((b i : ℂ) * star (y i) * y (nextIdx hn i)) =
        ((b i * r i * r (nextIdx hn i) : ℝ) : ℂ) *
          Complex.exp (((θ + φ (nextIdx hn i) - φ i : ℝ) : ℂ) * Complex.I) := by
    rw [hstar_y]
    simp only [y]
    have hexp :
        Complex.exp (θ * Complex.I) * Complex.exp (-(φ i * Complex.I)) *
            Complex.exp (φ (nextIdx hn i) * Complex.I) =
          Complex.exp (((θ + φ (nextIdx hn i) - φ i : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      Complex.exp (θ * Complex.I) *
          ((b i : ℂ) * ((r i : ℂ) * Complex.exp (-(φ i * Complex.I))) *
            ((r (nextIdx hn i) : ℂ) * Complex.exp (φ (nextIdx hn i) * Complex.I)))
          = ((b i : ℂ) * (r i : ℂ) * (r (nextIdx hn i) : ℂ)) *
              (Complex.exp (θ * Complex.I) * Complex.exp (-(φ i * Complex.I)) *
                Complex.exp (φ (nextIdx hn i) * Complex.I)) := by ring
      _ = ((b i * r i * r (nextIdx hn i) : ℝ) : ℂ) *
            Complex.exp (((θ + φ (nextIdx hn i) - φ i : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
  rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 1
  by_cases hi : i.val + 1 < n
  · have hnext : (nextIdx hn i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    have hdiff : φ (nextIdx hn i) - φ i = α i - θ := by
      simp only [φ, hnext, Finset.sum_range_succ, d, i.isLt, dite_true, Fin.eta]
      ring
    have harg : θ + φ (nextIdx hn i) - φ i = α i := by linarith
    rw [harg]
  · have hi_eq : i.val + 1 = n := by omega
    have hnext : (nextIdx hn i).val = 0 := by simp [nextIdx, hi_eq]
    have hφ0 : φ (nextIdx hn i) = 0 := by simp [φ, hnext]
    have hsum_all : ∑ j ∈ Finset.range n, d j = (∑ j : Fin n, α j) - (n : ℝ) * θ := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h1 : ∀ j : Fin n, d j.val = α j - θ := fun j => by simp [d, j.isLt]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsum_split : ∑ j ∈ Finset.range n, d j = φ i + (α i - θ) := by
      conv_lhs => rw [← hi_eq]
      rw [Finset.sum_range_succ]
      simp [φ, d, i.isLt]
    have harg : θ + φ (nextIdx hn i) - φ i = α i - (k : ℝ) * (2 * Real.pi) := by
      rw [hφ0]
      linarith
    rw [harg, sub_eq_add_neg]
    have hper : Real.cos (α i + (-(k : ℤ) : ℝ) * (2 * Real.pi)) = Real.cos (α i) := by
      simpa using Real.cos_add_int_mul_two_pi (α i) (-k)
    simpa [Int.cast_neg, neg_mul] using hper

/-! ### Part 3: Eliminate pairs of negative cosines -/

private lemma elim_neg_cos {n : ℕ} (hn : 0 < n) (b r : Fin n → ℝ) (θ : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i) :
    ∀ (m : ℕ) (α : Fin n → ℝ),
      (Finset.univ.filter (fun i : Fin n => Real.cos (α i) < 0)).card ≤ m →
      (∃ k : ℤ, ∑ i : Fin n, α i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) →
      ∃ α' : Fin n → ℝ,
        (∃ k : ℤ, ∑ i : Fin n, α' i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) ∧
        (∀ i j : Fin n, i ≠ j → 0 ≤ Real.cos (α' i) ∨ 0 ≤ Real.cos (α' j)) ∧
        obj hn b r α ≤ obj hn b r α' := by
  intro m
  induction m with
  | zero =>
    intro α hcard hα
    refine ⟨α, hα, ?_, le_rfl⟩
    intro i _ _
    left
    by_contra hlt
    push Not at hlt
    have hmem : i ∈ Finset.univ.filter (fun t : Fin n => Real.cos (α t) < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hpos : 0 < (Finset.univ.filter (fun t : Fin n => Real.cos (α t) < 0)).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ m ih =>
    intro α hcard hα
    let S := Finset.univ.filter (fun i : Fin n => Real.cos (α i) < 0)
    have hScard : S.card ≤ m + 1 := hcard
    by_cases hle1 : S.card ≤ 1
    · refine ⟨α, hα, ?_, le_rfl⟩
      intro i j hij
      by_contra hboth
      push Not at hboth
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1⟩
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hboth.2⟩
      have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hi
        · rcases Finset.mem_singleton.mp ht' with rfl; exact hj
      have h2 : 2 ≤ S.card := by
        calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
    · have hgt1 : 1 < S.card := by omega
      obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hgt1
      have hi_neg : Real.cos (α i) < 0 := (Finset.mem_filter.mp hiS).2
      have hj_neg : Real.cos (α j) < 0 := (Finset.mem_filter.mp hjS).2
      let α₁ : Fin n → ℝ := fun t => if t = i ∨ t = j then α t + Real.pi else α t
      have hα₁_sum : ∃ k : ℤ, ∑ t : Fin n, α₁ t = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi) := by
        obtain ⟨k, hk⟩ := hα
        refine ⟨k + 1, ?_⟩
        have hdiff : ∑ t : Fin n, α₁ t = (∑ t : Fin n, α t) + 2 * Real.pi := by
          have h1 : ∀ t : Fin n,
              α₁ t = α t + (if t = i then Real.pi else 0) + (if t = j then Real.pi else 0) := by
            intro t
            by_cases hti : t = i
            · subst hti; simp [α₁, hij]
            · by_cases htj : t = j
              · subst htj; simp [α₁, hti]
              · simp [α₁, hti, htj]
          simp_rw [h1, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
          ring
        rw [hdiff, hk]
        push_cast
        ring
      have hcard₁ :
          (Finset.univ.filter (fun t : Fin n => Real.cos (α₁ t) < 0)).card ≤ m := by
        have hsub :
            Finset.univ.filter (fun t : Fin n => Real.cos (α₁ t) < 0) ⊆ S.erase i := by
          intro t ht
          have ht_neg : Real.cos (α₁ t) < 0 := (Finset.mem_filter.mp ht).2
          have hti : t ≠ i := by
            intro heq
            subst heq
            simp only [α₁, true_or, ↓reduceIte, Real.cos_add_pi] at ht_neg
            linarith
          have htj : t ≠ j := by
            intro heq
            subst heq
            simp only [α₁, or_true, ↓reduceIte, Real.cos_add_pi] at ht_neg
            linarith
          rw [Finset.mem_erase]
          refine ⟨hti, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩⟩
          simpa [α₁, hti, htj] using ht_neg
        have h1 : (Finset.univ.filter (fun t : Fin n => Real.cos (α₁ t) < 0)).card ≤
            (S.erase i).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hiS] at h1
        omega
      have hobj₁ : obj hn b r α ≤ obj hn b r α₁ := by
        simp only [obj]
        refine Finset.sum_le_sum fun t _ => ?_
        have hwt : 0 ≤ b t * r t * r (nextIdx hn t) :=
          mul_nonneg (mul_nonneg (hb t) (hr t)) (hr (nextIdx hn t))
        refine mul_le_mul_of_nonneg_left ?_ hwt
        by_cases h : t = i ∨ t = j
        · simp only [α₁, h, ↓reduceIte, Real.cos_add_pi]
          rcases h with rfl | rfl <;> linarith
        · simp [α₁, h]
      obtain ⟨α', hα', hcos', hle'⟩ := ih α₁ hcard₁ hα₁_sum
      exact ⟨α', hα', hcos', le_trans hobj₁ hle'⟩

/-! ### Part 4: Four-variable polarization inequality and ZMod(4n) circle reflection geometry -/

private lemma polarize_quad_ineq {b₁ b₂ x₁ x₂ y₁ y₂ c₁ c₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hc : 0 ≤ c₁ ∨ 0 ≤ c₂) :
    b₁ * x₁ * y₁ * c₁ + b₂ * x₂ * y₂ * c₂ ≤
      max b₁ b₂ * max x₁ x₂ * max y₁ y₂ * max c₁ c₂ +
      min b₁ b₂ * min x₁ x₂ * min y₁ y₂ * min c₁ c₂ := by
  have helper : ∀ (B b X x Y y C c : ℝ),
      0 ≤ b → b ≤ B → 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y → 0 ≤ C → c ≤ C →
      (B * X * y * C + b * x * Y * c ≤ B * X * Y * C + b * x * y * c) ∧
      (B * x * Y * C + b * X * y * c ≤ B * X * Y * C + b * x * y * c) ∧
      (B * x * y * C + b * X * Y * c ≤ B * X * Y * C + b * x * y * c) ∧
      (B * X * Y * c + b * x * y * C ≤ B * X * Y * C + b * x * y * c) ∧
      (B * X * y * c + b * x * Y * C ≤ B * X * Y * C + b * x * y * c) ∧
      (B * x * Y * c + b * X * y * C ≤ B * X * Y * C + b * x * y * c) ∧
      (B * x * y * c + b * X * Y * C ≤ B * X * Y * C + b * x * y * c) := by
    intro B b X x Y y C c hb hB hx hX hy hY hC hc'
    have hB0 : 0 ≤ B := le_trans hb hB
    have hX0 : 0 ≤ X := le_trans hx hX
    have hY0 : 0 ≤ Y := le_trans hy hY
    have hBX : b * x ≤ B * X := mul_le_mul hB hX hx hB0
    have hBY : b * y ≤ B * Y := mul_le_mul hB hY hy hB0
    have hXY : x * y ≤ X * Y := mul_le_mul hX hY hy hX0
    have hBXY : b * x * y ≤ B * X * Y := mul_le_mul hBX hY hy (mul_nonneg hB0 hX0)
    have hBC : b * c ≤ B * C := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hB hc' hcs hB0
      · nlinarith [mul_nonneg hB0 hC, mul_nonpos_of_nonneg_of_nonpos hb (by linarith : c ≤ 0)]
    have hCX : c * x ≤ C * X := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hc' hX hx hC
      · nlinarith [mul_nonneg hC hX0, mul_nonpos_of_nonpos_of_nonneg (by linarith : c ≤ 0) hx]
    have hCY : c * y ≤ C * Y := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hc' hY hy hC
      · nlinarith [mul_nonneg hC hY0, mul_nonpos_of_nonpos_of_nonneg (by linarith : c ≤ 0) hy]
    have hCXY : c * (x * y) ≤ C * (X * Y) := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hc' hXY (mul_nonneg hx hy) hC
      · nlinarith [mul_nonneg hC (mul_nonneg hX0 hY0),
          mul_nonpos_of_nonpos_of_nonneg (by linarith : c ≤ 0) (mul_nonneg hx hy)]
    have hBCX : b * x * c ≤ B * X * C := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hBX hc' hcs (mul_nonneg hB0 hX0)
      · nlinarith [mul_nonneg (mul_nonneg hB0 hX0) hC,
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hx) (by linarith : c ≤ 0)]
    have hBCY : b * y * c ≤ B * Y * C := by
      by_cases hcs : 0 ≤ c
      · exact mul_le_mul hBY hc' hcs (mul_nonneg hB0 hY0)
      · nlinarith [mul_nonneg (mul_nonneg hB0 hY0) hC,
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hy) (by linarith : c ≤ 0)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBCX) (sub_nonneg.mpr hY)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBCY) (sub_nonneg.mpr hX)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBC) (sub_nonneg.mpr hXY)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBXY) (sub_nonneg.mpr hc')]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBX) (sub_nonneg.mpr hCY)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hBY) (sub_nonneg.mpr hCX)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hCXY)]
  have hmaxC : 0 ≤ max c₁ c₂ := by
    rcases hc with h1 | h2
    · exact le_trans h1 (le_max_left _ _)
    · exact le_trans h2 (le_max_right _ _)
  rcases le_total b₁ b₂ with hb | hb <;>
  rcases le_total x₁ x₂ with hx | hx <;>
  rcases le_total y₁ y₂ with hy | hy <;>
  rcases le_total c₁ c₂ with hc' | hc' <;>
  simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hb, hx, hy, hc'] at hmaxC ⊢
  · linarith
  · linarith [(helper b₂ b₁ x₂ x₁ y₂ y₁ c₁ c₂ hb₁ hb hx₁ hx hy₁ hy hmaxC hc').2.2.2.1]
  · linarith [(helper b₂ b₁ x₂ x₁ y₁ y₂ c₂ c₁ hb₁ hb hx₁ hx hy₂ hy hmaxC hc').1]
  · linarith [(helper b₂ b₁ x₂ x₁ y₁ y₂ c₁ c₂ hb₁ hb hx₁ hx hy₂ hy hmaxC hc').2.2.2.2.1]
  · linarith [(helper b₂ b₁ x₁ x₂ y₂ y₁ c₂ c₁ hb₁ hb hx₂ hx hy₁ hy hmaxC hc').2.1]
  · linarith [(helper b₂ b₁ x₁ x₂ y₂ y₁ c₁ c₂ hb₁ hb hx₂ hx hy₁ hy hmaxC hc').2.2.2.2.2.1]
  · linarith [(helper b₂ b₁ x₁ x₂ y₁ y₂ c₂ c₁ hb₁ hb hx₂ hx hy₂ hy hmaxC hc').2.2.1]
  · linarith [(helper b₂ b₁ x₁ x₂ y₁ y₂ c₁ c₂ hb₁ hb hx₂ hx hy₂ hy hmaxC hc').2.2.2.2.2.2]
  · linarith [(helper b₁ b₂ x₂ x₁ y₂ y₁ c₂ c₁ hb₂ hb hx₁ hx hy₁ hy hmaxC hc').2.2.2.2.2.2]
  · linarith [(helper b₁ b₂ x₂ x₁ y₂ y₁ c₁ c₂ hb₂ hb hx₁ hx hy₁ hy hmaxC hc').2.2.1]
  · linarith [(helper b₁ b₂ x₂ x₁ y₁ y₂ c₂ c₁ hb₂ hb hx₁ hx hy₂ hy hmaxC hc').2.2.2.2.2.1]
  · linarith [(helper b₁ b₂ x₂ x₁ y₁ y₂ c₁ c₂ hb₂ hb hx₁ hx hy₂ hy hmaxC hc').2.1]
  · linarith [(helper b₁ b₂ x₁ x₂ y₂ y₁ c₂ c₁ hb₂ hb hx₂ hx hy₁ hy hmaxC hc').2.2.2.2.1]
  · linarith [(helper b₁ b₂ x₁ x₂ y₂ y₁ c₁ c₂ hb₂ hb hx₂ hx hy₁ hy hmaxC hc').1]
  · linarith [(helper b₁ b₂ x₁ x₂ y₁ y₂ c₂ c₁ hb₂ hb hx₂ hx hy₂ hy hmaxC hc').2.2.2.1]
  · linarith

private lemma pat_injective (n : ℕ) : Function.Injective (pat n) := by
  intro i j hij
  simp only [pat] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (by simp [Fin.ext_iff] at hij; omega)
  · simp [Fin.ext_iff] at hij; omega
  · simp [Fin.ext_iff] at hij; omega
  · have := i.isLt; have := j.isLt
    exact Fin.ext (by simp [Fin.ext_iff] at hij; omega)

private noncomputable def patEquiv (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (pat n) ((Finite.injective_iff_bijective).mp (pat_injective n))

private def zdist {m : ℕ} (x y : ZMod m) : ℕ :=
  min (x - y).val (y - x).val

private lemma zdist_shift {m : ℕ} (x y a : ZMod m) :
    zdist (x - a) (y - a) = zdist x y := by
  simp only [zdist]
  have h1 : (x - a) - (y - a) = x - y := by ring
  have h2 : (y - a) - (x - a) = y - x := by ring
  rw [h1, h2]

private lemma zmod_val_sub_of_lt {m a b : ℕ} [NeZero m] (ha : a < m) (hb : b < m) :
    ((a : ZMod m) - (b : ZMod m)).val = if b ≤ a then a - b else m + a - b := by
  split_ifs with h
  · have h1 : (a : ZMod m) - (b : ZMod m) = ((a - b : ℕ) : ZMod m) := by
      rw [Nat.cast_sub h]
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  · have h1 : (a : ZMod m) - (b : ZMod m) = ((m + a - b : ℕ) : ZMod m) := by
      have hm : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
      rw [Nat.cast_sub (by omega), Nat.cast_add, hm, zero_add]
    rw [h1, ZMod.val_natCast_of_lt (by omega)]

private lemma zdist_pat_eq {n : ℕ} (hn : 0 < n) (k : Fin n) :
    letI : NeZero (4 * n) := ⟨by omega⟩
    zdist ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) ((2 * n + 1 : ℕ) : ZMod (4 * n)) =
      2 * n - 1 - 2 * (pat n k).val := by
  let _ : NeZero (4 * n) := ⟨by omega⟩
  have hk := k.isLt
  simp only [zdist, zmod_val_sub_of_lt (by omega : 4 * k.val + 2 < 4 * n)
    (by omega : 2 * n + 1 < 4 * n), zmod_val_sub_of_lt (by omega : 2 * n + 1 < 4 * n)
    (by omega : 4 * k.val + 2 < 4 * n), pat]
  by_cases h : 2 * k.val < n
  · rw [dif_pos h]
    dsimp only
    split_ifs <;> omega
  · rw [dif_neg h]
    dsimp only
    split_ifs <;> omega

private lemma zdist_lt_neg {n : ℕ} (hn : 0 < n) (u v : ZMod (4 * n))
    (hu1 : 0 < u.val) (hu2 : u.val < 2 * n) (hv1 : 0 < v.val) (hv2 : v.val < 2 * n) :
    zdist v u < zdist (-v) u := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hnv : (-v).val = 4 * n - v.val := by
    have h1 : -v = ((4 * n - v.val : ℕ) : ZMod (4 * n)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  have hv_eq : v = ((v.val : ℕ) : ZMod (4 * n)) := (ZMod.natCast_zmod_val v).symm
  have hu_eq : u = ((u.val : ℕ) : ZMod (4 * n)) := (ZMod.natCast_zmod_val u).symm
  have hnv_eq : -v = (((-v).val : ℕ) : ZMod (4 * n)) := (ZMod.natCast_zmod_val (-v)).symm
  simp only [zdist]
  conv_lhs => rw [hv_eq, hu_eq]
  conv_rhs => rw [hnv_eq, hu_eq]
  rw [zmod_val_sub_of_lt (by omega) (by omega), zmod_val_sub_of_lt (by omega) (by omega),
      zmod_val_sub_of_lt (by omega) (by omega), zmod_val_sub_of_lt (by omega) (by omega)]
  rw [hnv]
  split_ifs <;> omega

private lemma zmod_mul4_mod (n x : ℕ) :
    ((4 * (x % n) : ℕ) : ZMod (4 * n)) = ((4 * x : ℕ) : ZMod (4 * n)) := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [← Nat.mul_mod_mul_left 4 x n]
  exact Nat.mod_mod _ _

private lemma refl_geometry {n : ℕ} (hn : 2 ≤ n) (i₀ j₀ : Fin n)
    (hij : (pat n j₀).val < (pat n i₀).val) :
    ∃ (tauE tauV : Equiv.Perm (Fin n)) (EPlus VPlus : Fin n → Prop),
      (∀ k, tauE (tauE k) = k) ∧
      (∀ v, tauV (tauV v) = v) ∧
      (∀ k, tauV (nextIdx (by omega) k) = tauE k) ∧
      (∀ k, tauV k = nextIdx (by omega) (tauE k)) ∧
      tauE i₀ = j₀ ∧
      EPlus i₀ ∧
      (∀ k, EPlus k → tauE k ≠ k ∧ ¬ EPlus (tauE k)) ∧
      (∀ k, tauE k ≠ k → EPlus k ∨ EPlus (tauE k)) ∧
      (∀ v, VPlus v → tauV v ≠ v ∧ ¬ VPlus (tauV v)) ∧
      (∀ v, tauV v ≠ v → VPlus v ∨ VPlus (tauV v)) ∧
      (∀ k, EPlus k → (pat n (tauE k)).val < (pat n k).val) ∧
      (∀ k, EPlus k →
        (VPlus k ∨ tauV k = k) ∧
        (VPlus (nextIdx (by omega) k) ∨ tauV (nextIdx (by omega) k) = nextIdx (by omega) k)) := by
  have hn0 : 0 < n := by omega
  have : NeZero (4 * n) := ⟨by omega⟩
  let S : ℕ := (i₀.val + j₀.val) % n
  have hS : S < n := Nat.mod_lt _ hn0
  let tauEFun : Fin n → Fin n := fun k => ⟨(S + n - k.val) % n, Nat.mod_lt _ hn0⟩
  let tauVFun : Fin n → Fin n := fun v => ⟨(S + 1 + n - v.val) % n, Nat.mod_lt _ hn0⟩
  have htauE_inv : Function.Involutive tauEFun := by
    intro k
    ext
    simp only [tauEFun]
    have hk := k.isLt
    by_cases h1 : k.val ≤ S
    · have ha : (S + n - k.val) % n = S - k.val := by
        have : S + n - k.val = (S - k.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha]
      have : S + n - (S - k.val) = k.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have ha : (S + n - k.val) % n = S + n - k.val := Nat.mod_eq_of_lt (by omega)
      rw [ha]
      have : S + n - (S + n - k.val) = k.val := by omega
      rw [this, Nat.mod_eq_of_lt hk]
  have htauV_inv : Function.Involutive tauVFun := by
    intro v
    ext
    simp only [tauVFun]
    have hv := v.isLt
    set S1 := (S + 1) % n
    have hS1 : S1 < n := Nat.mod_lt _ hn0
    have heq : ∀ x : Fin n, (S + 1 + n - x.val) % n = (S1 + n - x.val) % n := by
      intro x
      have hx := x.isLt
      by_cases h : S + 1 < n
      · have : S1 = S + 1 := Nat.mod_eq_of_lt h
        rw [this]
      · have hSn : S + 1 = n := by omega
        have hS10 : S1 = 0 := by simp [S1, hSn]
        rw [hSn, hS10, zero_add]
        have : n + n - x.val = (n - x.val) + n := by omega
        rw [this, Nat.add_mod_right]
    change (S + 1 + n - (S + 1 + n - v.val) % n) % n = v.val
    have heq' : ∀ m : ℕ, m < n → (S + 1 + n - m) % n = (S1 + n - m) % n := by
      intro m hm
      exact heq ⟨m, hm⟩
    rw [heq' v.val hv, heq' _ (Nat.mod_lt _ hn0)]
    by_cases h1 : v.val ≤ S1
    · have ha : (S1 + n - v.val) % n = S1 - v.val := by
        have : S1 + n - v.val = (S1 - v.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha]
      have : S1 + n - (S1 - v.val) = v.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    · have ha : (S1 + n - v.val) % n = S1 + n - v.val := Nat.mod_eq_of_lt (by omega)
      rw [ha]
      have : S1 + n - (S1 + n - v.val) = v.val := by omega
      rw [this, Nat.mod_eq_of_lt hv]
  let tauE : Equiv.Perm (Fin n) := htauE_inv.toPerm
  let tauV : Equiv.Perm (Fin n) := htauV_inv.toPerm
  have htauV_next : ∀ k : Fin n, tauV (nextIdx hn0 k) = tauE k := by
    intro k
    apply Fin.ext
    change (S + 1 + n - (k.val + 1) % n) % n = (S + n - k.val) % n
    have hk := k.isLt
    by_cases h1 : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      congr 1; omega
    · have hk1 : k.val + 1 = n := by omega
      rw [hk1, Nat.mod_self, Nat.sub_zero]
      have : S + 1 + n = (S + n - k.val) + n := by omega
      rw [this, Nat.add_mod_right]
  have htauV_eq : ∀ k : Fin n, tauV k = nextIdx hn0 (tauE k) := by
    intro k
    have h1 := htauV_next (tauE k)
    have hte : tauE (tauE k) = k := htauE_inv k
    rw [hte] at h1
    have h2 := congrArg tauV h1
    have htv : tauV (tauV (nextIdx hn0 (tauE k))) = nextIdx hn0 (tauE k) := htauV_inv _
    rw [htv] at h2
    exact h2.symm
  have htauE_i0 : tauE i₀ = j₀ := by
    apply Fin.ext
    change ((i₀.val + j₀.val) % n + n - i₀.val) % n = j₀.val
    have hi0 := i₀.isLt; have hj0 := j₀.isLt
    by_cases h : i₀.val + j₀.val < n
    · rw [Nat.mod_eq_of_lt h]
      have : i₀.val + j₀.val + n - i₀.val = j₀.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
    · have hmod : (i₀.val + j₀.val) % n = i₀.val + j₀.val - n := by
        have : i₀.val + j₀.val = (i₀.val + j₀.val - n) + n := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : i₀.val + j₀.val - n + n - i₀.val = j₀.val := by omega
      rw [this, Nat.mod_eq_of_lt hj0]
  -- Mirror axis A in ZMod (4 * n)
  let P : ZMod (4 * n) := ((2 * n + 1 : ℕ) : ZMod (4 * n))
  let A0 : ZMod (4 * n) := ((2 * (S + 1) : ℕ) : ZMod (4 * n))
  let A : ZMod (4 * n) := if (P - A0).val < 2 * n then A0 else A0 + ((2 * n : ℕ) : ZMod (4 * n))
  have hA0_val : A0.val = 2 * (S + 1) := ZMod.val_natCast_of_lt (by omega)
  have hA_val_even : A.val % 2 = 0 := by
    simp only [A]
    split_ifs
    · omega
    · have h1 : A0 + ((2 * n : ℕ) : ZMod (4 * n)) =
          ((2 * (S + 1) + 2 * n : ℕ) : ZMod (4 * n)) := by simp only [A0]; push_cast; ring
      rw [h1]
      by_cases hlt : 2 * (S + 1) + 2 * n < 4 * n
      · rw [ZMod.val_natCast_of_lt hlt]; omega
      · have h2 : ((2 * (S + 1) + 2 * n : ℕ) : ZMod (4 * n)) =
            ((2 * (S + 1) - 2 * n : ℕ) : ZMod (4 * n)) := by
          have : 2 * (S + 1) + 2 * n = (2 * (S + 1) - 2 * n) + 4 * n := by omega
          rw [this, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [h2, ZMod.val_natCast_of_lt (by omega)]; omega
  have h2A : (2 : ZMod (4 * n)) * A = ((4 * (S + 1) : ℕ) : ZMod (4 * n)) := by
    have h4n0 : ((4 * n : ℕ) : ZMod (4 * n)) = 0 := ZMod.natCast_self (4 * n)
    simp only [A, A0]
    split_ifs
    · push_cast; ring
    · have h4n' : (2 : ZMod (4 * n)) * ((2 * n : ℕ) : ZMod (4 * n)) = 0 := by
        calc (2 : ZMod (4 * n)) * ((2 * n : ℕ) : ZMod (4 * n))
            = ((4 * n : ℕ) : ZMod (4 * n)) := by push_cast; ring
          _ = 0 := h4n0
      calc (2 : ZMod (4 * n)) * (((2 * (S + 1) : ℕ) : ZMod (4 * n)) + ((2 * n : ℕ) : ZMod (4 * n)))
          = (2 : ZMod (4 * n)) * ((2 * (S + 1) : ℕ) : ZMod (4 * n)) +
              (2 : ZMod (4 * n)) * ((2 * n : ℕ) : ZMod (4 * n)) := by ring
        _ = ((4 * (S + 1) : ℕ) : ZMod (4 * n)) := by rw [h4n', add_zero]; push_cast; ring
  have hPA_val : 0 < (P - A).val ∧ (P - A).val < 2 * n := by
    have hPA0 : (P - A0).val =
        if 2 * (S + 1) ≤ 2 * n + 1 then (2 * n + 1) - 2 * (S + 1)
        else 4 * n + (2 * n + 1) - 2 * (S + 1) := by
      simpa [P, A0] using zmod_val_sub_of_lt (m := 4 * n) (by omega : 2 * n + 1 < 4 * n)
        (by omega : 2 * (S + 1) < 4 * n)
    have hPA0_odd : (P - A0).val % 2 = 1 := by rw [hPA0]; split_ifs <;> omega
    have hPA0_lt : (P - A0).val < 4 * n := ZMod.val_lt _
    simp only [A]
    split_ifs with h
    · exact ⟨by omega, h⟩
    · have hgt : 2 * n < (P - A0).val := by omega
      have hsub : P - (A0 + ((2 * n : ℕ) : ZMod (4 * n))) =
          (((P - A0).val - 2 * n : ℕ) : ZMod (4 * n)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
        ring
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      omega
  let zE : Fin n → ZMod (4 * n) := fun k => ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) - A
  let zV : Fin n → ZMod (4 * n) := fun v => ((4 * v.val : ℕ) : ZMod (4 * n)) - A
  let EPlus : Fin n → Prop := fun k => 0 < (zE k).val ∧ (zE k).val < 2 * n
  let VPlus : Fin n → Prop := fun v => 0 < (zV v).val ∧ (zV v).val < 2 * n
  have hzE_neg : ∀ k : Fin n, zE (tauE k) = - zE k := by
    intro k
    have hk := k.isLt
    have hmul : ((4 * (tauE k).val : ℕ) : ZMod (4 * n)) =
        ((4 * (S + n - k.val) : ℕ) : ZMod (4 * n)) := by
      change ((4 * ((S + n - k.val) % n) : ℕ) : ZMod (4 * n)) = _
      exact zmod_mul4_mod n (S + n - k.val)
    have h4n0 : ((4 * n : ℕ) : ZMod (4 * n)) = 0 := ZMod.natCast_self (4 * n)
    have hsum : ((4 * (tauE k).val + 2 : ℕ) : ZMod (4 * n)) +
        ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) = (2 : ZMod (4 * n)) * A := by
      rw [h2A, Nat.cast_add, hmul]
      have hnat : 4 * (S + n - k.val) + 2 + (4 * k.val + 2) = 4 * (S + 1) + 4 * n := by omega
      have hcast : ((4 * (S + n - k.val) + 2 + (4 * k.val + 2) : ℕ) : ZMod (4 * n)) =
          ((4 * (S + 1) : ℕ) : ZMod (4 * n)) := by
        rw [hnat, Nat.cast_add, h4n0, add_zero]
      rw [← hcast]
      push_cast
      ring
    simp only [zE]
    linear_combination hsum
  have hzV_neg : ∀ v : Fin n, zV (tauV v) = - zV v := by
    intro v
    have hv := v.isLt
    have hmul : ((4 * (tauV v).val : ℕ) : ZMod (4 * n)) =
        ((4 * (S + 1 + n - v.val) : ℕ) : ZMod (4 * n)) := by
      change ((4 * ((S + 1 + n - v.val) % n) : ℕ) : ZMod (4 * n)) = _
      exact zmod_mul4_mod n (S + 1 + n - v.val)
    have h4n0 : ((4 * n : ℕ) : ZMod (4 * n)) = 0 := ZMod.natCast_self (4 * n)
    have hsum : ((4 * (tauV v).val : ℕ) : ZMod (4 * n)) +
        ((4 * v.val : ℕ) : ZMod (4 * n)) = (2 : ZMod (4 * n)) * A := by
      rw [h2A, hmul]
      have hnat : 4 * (S + 1 + n - v.val) + 4 * v.val = 4 * (S + 1) + 4 * n := by omega
      have hcast : ((4 * (S + 1 + n - v.val) + 4 * v.val : ℕ) : ZMod (4 * n)) =
          ((4 * (S + 1) : ℕ) : ZMod (4 * n)) := by
        rw [hnat, Nat.cast_add, h4n0, add_zero]
      rw [← hcast]
      push_cast
      ring
    simp only [zV]
    linear_combination hsum
  have hz_neg_val : ∀ z : ZMod (4 * n), z.val ≠ 0 → (-z).val = 4 * n - z.val := by
    intro z hz
    have hlt : z.val < 4 * n := ZMod.val_lt z
    have h1 : -z = ((4 * n - z.val : ℕ) : ZMod (4 * n)) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  have hzE_fix : ∀ k : Fin n, ((zE k).val = 0 ∨ (zE k).val = 2 * n) ↔ tauE k = k := by
    intro k
    have hk := k.isLt
    have hlt := ZMod.val_lt (zE k)
    constructor
    · intro h
      have heq_z : zE (tauE k) = zE k := by
        rw [hzE_neg k]
        rcases h with h0 | h2n
        · have hz0 : zE k = 0 := by rw [← ZMod.natCast_zmod_val (zE k), h0]; simp
          rw [hz0, neg_zero]
        · have hz2n : zE k = ((2 * n : ℕ) : ZMod (4 * n)) := by
            rw [← ZMod.natCast_zmod_val (zE k), h2n]
          rw [hz2n]
          have h4n0 : ((4 * n : ℕ) : ZMod (4 * n)) = 0 := ZMod.natCast_self (4 * n)
          have hadd : ((2 * n : ℕ) : ZMod (4 * n)) + ((2 * n : ℕ) : ZMod (4 * n)) = 0 := by
            have : 2 * n + 2 * n = 4 * n := by omega
            rw [← Nat.cast_add, this, h4n0]
          linear_combination -hadd
      have hcast : ((4 * (tauE k).val + 2 : ℕ) : ZMod (4 * n)) =
          ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) := by
        simp only [zE] at heq_z
        linear_combination heq_z
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · intro h
      have hneg := hzE_neg k
      rw [h] at hneg
      by_cases h0 : (zE k).val = 0
      · left; exact h0
      · right
        have h1 := congrArg ZMod.val hneg
        rw [hz_neg_val (zE k) h0] at h1
        omega
  have hzV_fix : ∀ v : Fin n, ((zV v).val = 0 ∨ (zV v).val = 2 * n) ↔ tauV v = v := by
    intro v
    have hv := v.isLt
    have hlt := ZMod.val_lt (zV v)
    constructor
    · intro h
      have heq_z : zV (tauV v) = zV v := by
        rw [hzV_neg v]
        rcases h with h0 | h2n
        · have hz0 : zV v = 0 := by rw [← ZMod.natCast_zmod_val (zV v), h0]; simp
          rw [hz0, neg_zero]
        · have hz2n : zV v = ((2 * n : ℕ) : ZMod (4 * n)) := by
            rw [← ZMod.natCast_zmod_val (zV v), h2n]
          rw [hz2n]
          have h4n0 : ((4 * n : ℕ) : ZMod (4 * n)) = 0 := ZMod.natCast_self (4 * n)
          have hadd : ((2 * n : ℕ) : ZMod (4 * n)) + ((2 * n : ℕ) : ZMod (4 * n)) = 0 := by
            have : 2 * n + 2 * n = 4 * n := by omega
            rw [← Nat.cast_add, this, h4n0]
          linear_combination -hadd
      have hcast : ((4 * (tauV v).val : ℕ) : ZMod (4 * n)) =
          ((4 * v.val : ℕ) : ZMod (4 * n)) := by
        simp only [zV] at heq_z
        linear_combination heq_z
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · intro h
      have hneg := hzV_neg v
      rw [h] at hneg
      by_cases h0 : (zV v).val = 0
      · left; exact h0
      · right
        have h1 := congrArg ZMod.val hneg
        rw [hz_neg_val (zV v) h0] at h1
        omega
  have hEPlus_pat : ∀ k : Fin n, EPlus k → (pat n (tauE k)).val < (pat n k).val := by
    intro k hkE
    have hdist :
        zdist ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) P <
          zdist ((4 * (tauE k).val + 2 : ℕ) : ZMod (4 * n)) P := by
      rw [← zdist_shift ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) P A,
          ← zdist_shift ((4 * (tauE k).val + 2 : ℕ) : ZMod (4 * n)) P A]
      change zdist (zE k) (P - A) < zdist (zE (tauE k)) (P - A)
      rw [hzE_neg k]
      exact zdist_lt_neg hn0 (P - A) (zE k) hPA_val.1 hPA_val.2 hkE.1 hkE.2
    rw [zdist_pat_eq hn0 k, zdist_pat_eq hn0 (tauE k)] at hdist
    have := (pat n k).isLt; have := (pat n (tauE k)).isLt
    omega
  have hEPlus_i0 : EPlus i₀ := by
    by_contra hnot
    have hne : tauE i₀ ≠ i₀ := by
      intro heq; rw [htauE_i0] at heq; subst heq; omega
    have hnf : ¬ ((zE i₀).val = 0 ∨ (zE i₀).val = 2 * n) := mt (hzE_fix i₀).mp hne
    have hlt := ZMod.val_lt (zE i₀)
    have hgt : 2 * n < (zE i₀).val := by simp only [EPlus] at hnot; omega
    have hneg_v : (zE (tauE i₀)).val = 4 * n - (zE i₀).val := by
      rw [hzE_neg i₀, hz_neg_val (zE i₀) (by omega)]
    have hjE : EPlus (tauE i₀) := ⟨by omega, by omega⟩
    have hpat := hEPlus_pat (tauE i₀) hjE
    have hinv : tauE (tauE i₀) = i₀ := htauE_inv i₀
    rw [hinv, htauE_i0] at hpat
    omega
  have hEPlus_endpts : ∀ k : Fin n, EPlus k →
      (VPlus k ∨ tauV k = k) ∧
      (VPlus (nextIdx hn0 k) ∨ tauV (nextIdx hn0 k) = nextIdx hn0 k) := by
    intro k hkE
    have hk := k.isLt
    have hA_lt := ZMod.val_lt A
    have hzE_ev : (zE k).val % 2 = 0 := by
      have h1 : zE k = ((4 * k.val + 2 : ℕ) : ZMod (4 * n)) - ((A.val : ℕ) : ZMod (4 * n)) := by
        simp only [zE, ZMod.natCast_zmod_val]
      rw [h1, zmod_val_sub_of_lt (by omega) hA_lt]
      split_ifs <;> omega
    have hzVk_eq : zV k = zE k - (2 : ZMod (4 * n)) := by
      simp only [zV, zE]; push_cast; ring
    have hzVk_val : (zV k).val = (zE k).val - 2 := by
      rw [hzVk_eq]
      have h1 : zE k - (2 : ZMod (4 * n)) = (((zE k).val - 2 : ℕ) : ZMod (4 * n)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
        norm_num
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    have hzVn_eq : zV (nextIdx hn0 k) = zE k + (2 : ZMod (4 * n)) := by
      have hmul : ((4 * (nextIdx hn0 k).val : ℕ) : ZMod (4 * n)) =
          ((4 * (k.val + 1) : ℕ) : ZMod (4 * n)) := by
        simpa [nextIdx] using zmod_mul4_mod n (k.val + 1)
      simp only [zV, zE]
      rw [hmul]
      push_cast
      ring
    have hzVn_val : (zV (nextIdx hn0 k)).val = (zE k).val + 2 := by
      rw [hzVn_eq]
      have h1 : zE k + (2 : ZMod (4 * n)) = (((zE k).val + 2 : ℕ) : ZMod (4 * n)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        norm_num
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    constructor
    · by_cases h0 : (zV k).val = 0
      · right; exact (hzV_fix k).mp (Or.inl h0)
      · left; exact ⟨by omega, by omega⟩
    · by_cases h2n : (zV (nextIdx hn0 k)).val = 2 * n
      · right; exact (hzV_fix (nextIdx hn0 k)).mp (Or.inr h2n)
      · left; exact ⟨by omega, by omega⟩
  refine ⟨tauE, tauV, EPlus, VPlus, htauE_inv, htauV_inv, htauV_next, htauV_eq, htauE_i0,
    hEPlus_i0, ?_, ?_, ?_, ?_, hEPlus_pat, hEPlus_endpts⟩
  · intro k hk
    have hne : tauE k ≠ k := mt (hzE_fix k).mpr (by omega)
    have hneg_v : (zE (tauE k)).val = 4 * n - (zE k).val := by
      rw [hzE_neg k, hz_neg_val (zE k) (by omega)]
    exact ⟨hne, by simp only [EPlus]; omega⟩
  · intro k hne
    have hnf : ¬ ((zE k).val = 0 ∨ (zE k).val = 2 * n) := mt (hzE_fix k).mp hne
    have hlt := ZMod.val_lt (zE k)
    by_cases h : (zE k).val < 2 * n
    · left; exact ⟨by omega, h⟩
    · right
      have hneg_v : (zE (tauE k)).val = 4 * n - (zE k).val := by
        rw [hzE_neg k, hz_neg_val (zE k) (by omega)]
      exact ⟨by omega, by omega⟩
  · intro v hv
    have hne : tauV v ≠ v := mt (hzV_fix v).mpr (by omega)
    have hneg_v : (zV (tauV v)).val = 4 * n - (zV v).val := by
      rw [hzV_neg v, hz_neg_val (zV v) (by omega)]
    exact ⟨hne, by simp only [VPlus]; omega⟩
  · intro v hne
    have hnf : ¬ ((zV v).val = 0 ∨ (zV v).val = 2 * n) := mt (hzV_fix v).mp hne
    have hlt := ZMod.val_lt (zV v)
    by_cases h : (zV v).val < 2 * n
    · left; exact ⟨by omega, h⟩
    · right
      have hneg_v : (zV (tauV v)).val = 4 * n - (zV v).val := by
        rw [hzV_neg v, hz_neg_val (zV v) (by omega)]
      exact ⟨by omega, by omega⟩

private lemma invol_swap_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : ∀ x, τ (τ x) = x)
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ x, P x → P (τ x)) :
    ∃ π : Equiv.Perm (Fin n), ∀ x, π x = if P x then τ x else x := by
  let f : Fin n → Fin n := fun x => if P x then τ x else x
  have hf : Function.Involutive f := by
    intro x
    by_cases hx : P x
    · simp [f, hx, hP x hx, hτ x]
    · simp [f, hx]
  exact ⟨hf.toPerm, fun x => rfl⟩

private lemma polarize_step {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (σ : Equiv.Perm (Fin n)) (θ : ℝ) (r α : Fin n → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∑ i : Fin n, r i ^ 2 = 1)
    (hα_sum : ∃ k : ℤ, ∑ i : Fin n, α i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi))
    (hcos : ∀ i j : Fin n, i ≠ j → 0 ≤ Real.cos (α i) ∨ 0 ≤ Real.cos (α j))
    (i₀ j₀ : Fin n) (hij : (pat n j₀).val < (pat n i₀).val) (hb_lt : a (σ i₀) < a (σ j₀)) :
    ∃ (σ' : Equiv.Perm (Fin n)) (r' α' : Fin n → ℝ),
      (∀ i, 0 ≤ r' i) ∧ (∑ i : Fin n, r' i ^ 2 = 1) ∧
      (∃ k : ℤ, ∑ i : Fin n, α' i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) ∧
      obj (by omega) (a ∘ σ) r α ≤ obj (by omega) (a ∘ σ') r' α' ∧
      (∑ k : Fin n, ((pat n k).val : ℝ) * a (σ k)) <
        (∑ k : Fin n, ((pat n k).val : ℝ) * a (σ' k)) := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨tauE, tauV, EPlus, VPlus, htauE_inv, htauV_inv, htauV_next, htauV_eq, htauE_i0,
    hEPlus_i0, hEPlus_excl, hEPlus_cover, hVPlus_excl, hVPlus_cover, hEPlus_pat, hEPlus_endpts⟩ :=
    refl_geometry hn i₀ j₀ hij
  let b : Fin n → ℝ := a ∘ σ
  let PB : Fin n → Prop := fun k =>
    (EPlus k ∧ b k < b (tauE k)) ∨ (EPlus (tauE k) ∧ b (tauE k) < b k)
  have hPB : ∀ k, PB k → PB (tauE k) := by
    intro k hk
    rcases hk with h | h
    · right; simpa [htauE_inv] using h
    · left; simpa [htauE_inv] using h
  obtain ⟨πB, hπB⟩ := invol_swap_perm tauE htauE_inv PB hPB
  let σ' : Equiv.Perm (Fin n) := πB.trans σ
  let b' : Fin n → ℝ := a ∘ σ'
  have hb'_eq : ∀ k, b' k = b (πB k) := fun k => rfl
  have hb'_EPlus : ∀ k, EPlus k → b' k = max (b k) (b (tauE k)) ∧
      b' (tauE k) = min (b k) (b (tauE k)) := by
    intro k hk
    have hnot : ¬ EPlus (tauE k) := (hEPlus_excl k hk).2
    have hPBk : PB k ↔ b k < b (tauE k) := by simp [PB, hk, hnot]
    have hPBtk : PB (tauE k) ↔ b k < b (tauE k) := by simp [PB, hk, hnot, htauE_inv]
    rw [hb'_eq k, hb'_eq (tauE k), hπB k, hπB (tauE k)]
    by_cases hlt : b k < b (tauE k)
    · rw [if_pos (hPBk.mpr hlt), if_pos (hPBtk.mpr hlt), htauE_inv]
      exact ⟨(max_eq_right hlt.le).symm, (min_eq_left hlt.le).symm⟩
    · push Not at hlt
      rw [if_neg (mt hPBk.mp (not_lt.mpr hlt)), if_neg (mt hPBtk.mp (not_lt.mpr hlt))]
      exact ⟨(max_eq_left hlt).symm, (min_eq_right hlt).symm⟩
  have hb'_fix : ∀ k, tauE k = k → b' k = b k := by
    intro k hk
    rw [hb'_eq k, hπB k]
    split_ifs <;> simp [hk]
  let PR : Fin n → Prop := fun v =>
    (VPlus v ∧ r v < r (tauV v)) ∨ (VPlus (tauV v) ∧ r (tauV v) < r v)
  have hPR : ∀ v, PR v → PR (tauV v) := by
    intro v hv
    rcases hv with h | h
    · right; simpa [htauV_inv] using h
    · left; simpa [htauV_inv] using h
  obtain ⟨πR, hπR⟩ := invol_swap_perm tauV htauV_inv PR hPR
  let r' : Fin n → ℝ := r ∘ πR
  have hr'_VPlus : ∀ v, VPlus v → r' v = max (r v) (r (tauV v)) ∧
      r' (tauV v) = min (r v) (r (tauV v)) := by
    intro v hv
    have hnot : ¬ VPlus (tauV v) := (hVPlus_excl v hv).2
    have hPRv : PR v ↔ r v < r (tauV v) := by simp [PR, hv, hnot]
    have hPRtv : PR (tauV v) ↔ r v < r (tauV v) := by simp [PR, hv, hnot, htauV_inv]
    simp only [r', Function.comp_apply, hπR v, hπR (tauV v)]
    by_cases hlt : r v < r (tauV v)
    · rw [if_pos (hPRv.mpr hlt), if_pos (hPRtv.mpr hlt), htauV_inv]
      exact ⟨(max_eq_right hlt.le).symm, (min_eq_left hlt.le).symm⟩
    · push Not at hlt
      rw [if_neg (mt hPRv.mp (not_lt.mpr hlt)), if_neg (mt hPRtv.mp (not_lt.mpr hlt))]
      exact ⟨(max_eq_left hlt).symm, (min_eq_right hlt).symm⟩
  have hr'_fix : ∀ v, tauV v = v → r' v = r v := by
    intro v hv
    simp only [r', Function.comp_apply, hπR v]
    split_ifs <;> simp [hv]
  let PA : Fin n → Prop := fun k =>
    (EPlus k ∧ Real.cos (α k) < Real.cos (α (tauE k))) ∨
    (EPlus (tauE k) ∧ Real.cos (α (tauE k)) < Real.cos (α k))
  have hPA : ∀ k, PA k → PA (tauE k) := by
    intro k hk
    rcases hk with h | h
    · right; simpa [htauE_inv] using h
    · left; simpa [htauE_inv] using h
  obtain ⟨πA, hπA⟩ := invol_swap_perm tauE htauE_inv PA hPA
  let α' : Fin n → ℝ := α ∘ πA
  have hα'_EPlus : ∀ k, EPlus k →
      Real.cos (α' k) = max (Real.cos (α k)) (Real.cos (α (tauE k))) ∧
      Real.cos (α' (tauE k)) = min (Real.cos (α k)) (Real.cos (α (tauE k))) := by
    intro k hk
    have hnot : ¬ EPlus (tauE k) := (hEPlus_excl k hk).2
    have hPAk : PA k ↔ Real.cos (α k) < Real.cos (α (tauE k)) := by simp [PA, hk, hnot]
    have hPAtk : PA (tauE k) ↔ Real.cos (α k) < Real.cos (α (tauE k)) := by
      simp [PA, hk, hnot, htauE_inv]
    simp only [α', Function.comp_apply, hπA k, hπA (tauE k)]
    by_cases hlt : Real.cos (α k) < Real.cos (α (tauE k))
    · rw [if_pos (hPAk.mpr hlt), if_pos (hPAtk.mpr hlt), htauE_inv]
      exact ⟨(max_eq_right hlt.le).symm, (min_eq_left hlt.le).symm⟩
    · push Not at hlt
      rw [if_neg (mt hPAk.mp (not_lt.mpr hlt)), if_neg (mt hPAtk.mp (not_lt.mpr hlt))]
      exact ⟨(max_eq_left hlt).symm, (min_eq_right hlt).symm⟩
  have hα'_fix : ∀ k, tauE k = k → α' k = α k := by
    intro k hk
    simp only [α', Function.comp_apply, hπA k]
    split_ifs <;> simp [hk]
  let Sfix : Finset (Fin n) := Finset.univ.filter (fun k => tauE k = k)
  let Spos : Finset (Fin n) := Finset.univ.filter (fun k => EPlus k)
  let Sneg : Finset (Fin n) := Spos.image tauE
  have hsum_part : ∀ f : Fin n → ℝ,
      ∑ k : Fin n, f k =
        (∑ k ∈ Sfix, f k) + ∑ k ∈ Spos, (f k + f (tauE k)) := by
    intro f
    have hdisj1 : Disjoint Sfix Spos := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (hEPlus_excl k (Finset.mem_filter.mp hk2).2).1 (Finset.mem_filter.mp hk1).2
    have hdisj2 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk2
      exact (hEPlus_excl j (Finset.mem_filter.mp hj).2).2 (Finset.mem_filter.mp hk1).2
    have hdisj3 : Disjoint Sfix Sneg := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk2
      have hfix : tauE (tauE j) = tauE j := (Finset.mem_filter.mp hk1).2
      rw [htauE_inv] at hfix
      exact (hEPlus_excl j (Finset.mem_filter.mp hj).2).1 hfix.symm
    have hunion : Sfix ∪ (Spos ∪ Sneg) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hfix : tauE k = k
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfix⟩
      · right
        rcases hEPlus_cover k hfix with hp | hn'
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩
        · right
          refine Finset.mem_image.mpr ⟨tauE k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩,
            htauE_inv k⟩
    have hdisj_u : Disjoint Sfix (Spos ∪ Sneg) := Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj3⟩
    rw [← hunion, Finset.sum_union hdisj_u, Finset.sum_union hdisj2,
      Finset.sum_image (fun a _ b _ h => tauE.injective h), Finset.sum_add_distrib]
  refine ⟨σ', r', α', fun v => hr0 (πR v), ?_, ?_, ?_, ?_⟩
  · calc ∑ v : Fin n, r' v ^ 2 = ∑ v : Fin n, (fun u => r u ^ 2) (πR v) := rfl
      _ = ∑ v : Fin n, r v ^ 2 := Equiv.sum_comp πR (fun u => r u ^ 2)
      _ = 1 := hr1
  · obtain ⟨k, hk⟩ := hα_sum
    refine ⟨k, ?_⟩
    rw [← hk]
    exact Equiv.sum_comp πA α
  · simp only [obj]
    rw [hsum_part, hsum_part]
    refine add_le_add ?_ ?_
    · refine le_of_eq (Finset.sum_congr rfl fun k hk => ?_)
      have hfix : tauE k = k := (Finset.mem_filter.mp hk).2
      have htvk : tauV k = nextIdx hn0 k := by rw [htauV_eq k, hfix]
      have htvn : tauV (nextIdx hn0 k) = k := by rw [htauV_next k, hfix]
      have hprod : r' k * r' (nextIdx hn0 k) = r k * r (nextIdx hn0 k) := by
        by_cases hv : VPlus k
        · have ⟨h1, h2⟩ := hr'_VPlus k hv
          rw [htvk] at h1 h2
          rw [h1, h2]
          exact max_mul_min (r k) (r (nextIdx hn0 k))
        · by_cases hveq : tauV k = k
          · have h1 := hr'_fix k hveq
            have hnk : nextIdx hn0 k = k := htvk.symm.trans hveq
            rw [hnk, h1]
          · have hvn : VPlus (nextIdx hn0 k) := by
              rw [← htvk]
              rcases hVPlus_cover k hveq with h1 | h2
              · exact absurd h1 hv
              · exact h2
            have ⟨h1, h2⟩ := hr'_VPlus (nextIdx hn0 k) hvn
            rw [htvn] at h1 h2
            rw [h1, h2, mul_comm]
            exact (max_mul_min (r (nextIdx hn0 k)) (r k)).trans (mul_comm _ _)
      have hbf : b' k = b k := hb'_fix k hfix
      have hαf : α' k = α k := hα'_fix k hfix
      change b k * r k * r (nextIdx hn0 k) * Real.cos (α k) =
        b' k * r' k * r' (nextIdx hn0 k) * Real.cos (α' k)
      rw [hbf, hαf]
      linear_combination -(b k * Real.cos (α k)) * hprod
    · refine Finset.sum_le_sum fun k hk => ?_
      have hkE : EPlus k := (Finset.mem_filter.mp hk).2
      have hne : tauE k ≠ k := (hEPlus_excl k hkE).1
      have ⟨hb1, hb2⟩ := hb'_EPlus k hkE
      have ⟨hc1, hc2⟩ := hα'_EPlus k hkE
      have ⟨hend1, hend2⟩ := hEPlus_endpts k hkE
      have hrk : r' k = max (r k) (r (tauV k)) ∧ r' (tauV k) = min (r k) (r (tauV k)) := by
        rcases hend1 with hv | hfix
        · exact hr'_VPlus k hv
        · rw [hfix, hr'_fix k hfix, max_self, min_self]; exact ⟨rfl, rfl⟩
      have hrn : r' (nextIdx hn0 k) = max (r (nextIdx hn0 k)) (r (tauV (nextIdx hn0 k))) ∧
          r' (tauV (nextIdx hn0 k)) = min (r (nextIdx hn0 k)) (r (tauV (nextIdx hn0 k))) := by
        rcases hend2 with hv | hfix
        · exact hr'_VPlus (nextIdx hn0 k) hv
        · rw [hfix, hr'_fix _ hfix, max_self, min_self]; exact ⟨rfl, rfl⟩
      have he1 : tauE k = tauV (nextIdx hn0 k) := (htauV_next k).symm
      have he2 : nextIdx hn0 (tauE k) = tauV k := (htauV_eq k).symm
      change b k * r k * r (nextIdx hn0 k) * Real.cos (α k) +
          b (tauE k) * r (tauE k) * r (nextIdx hn0 (tauE k)) * Real.cos (α (tauE k)) ≤
        b' k * r' k * r' (nextIdx hn0 k) * Real.cos (α' k) +
          b' (tauE k) * r' (tauE k) * r' (nextIdx hn0 (tauE k)) * Real.cos (α' (tauE k))
      rw [hb1, hb2, hc1, hc2, he2]
      rw [show r (tauE k) = r (tauV (nextIdx hn0 k)) from congrArg r he1]
      rw [show r' (tauE k) = r' (tauV (nextIdx hn0 k)) from congrArg r' he1]
      rw [hrk.1, hrk.2, hrn.1, hrn.2]
      have hpair := polarize_quad_ineq (ha0 (σ k)) (ha0 (σ (tauE k)))
        (hr0 k) (hr0 (tauV k)) (hr0 (nextIdx hn0 k)) (hr0 (tauV (nextIdx hn0 k)))
        (hcos k (tauE k) hne.symm)
      have h1 : b (tauE k) * r (tauV (nextIdx hn0 k)) * r (tauV k) * Real.cos (α (tauE k)) =
          b (tauE k) * r (tauV k) * r (tauV (nextIdx hn0 k)) * Real.cos (α (tauE k)) := by ring
      have h2 : min (b k) (b (tauE k)) * min (r (nextIdx hn0 k)) (r (tauV (nextIdx hn0 k))) *
            min (r k) (r (tauV k)) * min (Real.cos (α k)) (Real.cos (α (tauE k))) =
          min (b k) (b (tauE k)) * min (r k) (r (tauV k)) *
            min (r (nextIdx hn0 k)) (r (tauV (nextIdx hn0 k))) *
            min (Real.cos (α k)) (Real.cos (α (tauE k))) := by ring
      simp only [b, Function.comp_apply] at h1 h2 ⊢
      linarith
  · rw [hsum_part (fun k => ((pat n k).val : ℝ) * a (σ k)),
        hsum_part (fun k => ((pat n k).val : ℝ) * a (σ' k))]
    have hfix_eq :
        ∑ k ∈ Sfix, ((pat n k).val : ℝ) * a (σ k) =
          ∑ k ∈ Sfix, ((pat n k).val : ℝ) * a (σ' k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hfix : tauE k = k := (Finset.mem_filter.mp hk).2
      have h := hb'_fix k hfix
      simp only [b, b', Function.comp_apply] at h
      rw [h]
    rw [hfix_eq]
    refine add_lt_add_of_le_of_lt le_rfl ?_
    refine Finset.sum_lt_sum ?_ ?_
    · intro k hk
      have hkE : EPlus k := (Finset.mem_filter.mp hk).2
      have hpat : ((pat n (tauE k)).val : ℝ) < ((pat n k).val : ℝ) := by
        exact_mod_cast hEPlus_pat k hkE
      have ⟨hb1, hb2⟩ := hb'_EPlus k hkE
      simp only [b, b', Function.comp_apply] at hb1 hb2
      rw [hb1, hb2]
      rcases le_total (a (σ k)) (a (σ (tauE k))) with h | h
      · rw [max_eq_right h, min_eq_left h]
        nlinarith
      · rw [max_eq_left h, min_eq_right h]
    · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hEPlus_i0⟩, ?_⟩
      have hpat : ((pat n (tauE i₀)).val : ℝ) < ((pat n i₀).val : ℝ) := by
        exact_mod_cast hEPlus_pat i₀ hEPlus_i0
      have ⟨hb1, hb2⟩ := hb'_EPlus i₀ hEPlus_i0
      simp only [b, b', Function.comp_apply] at hb1 hb2
      rw [hb1, hb2, htauE_i0]
      rw [max_eq_right hb_lt.le, min_eq_left hb_lt.le]
      rw [htauE_i0] at hpat
      nlinarith

/-! ### Part 5: Monotone permutation equality and final theorem -/

private lemma monotone_eq_of_perm {n : ℕ} (a : Fin n → ℝ) (hmono : Monotone a)
    (π : Equiv.Perm (Fin n)) (hmono' : Monotone (a ∘ π)) :
    a ∘ π = a := by
  ext i
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    dsimp only [Function.comp_apply] at hgt
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun j => a j ≤ a i)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun j => a (π j) ≤ a i)
    have hcard : S₁.card = S₂.card := by
      refine Finset.card_bij (fun j _ => π.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
      · intro j₁ _ j₂ _ h; exact π.symm.injective h
      · intro j hj
        refine ⟨π j, ?_, π.symm_apply_apply j⟩
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
    have hsub1 : Finset.univ.filter (fun j : Fin n => j ≤ i) ⊆ S₁ := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmono (Finset.mem_filter.mp hj).2⟩
    have hsub2 : S₂ ⊆ Finset.univ.filter (fun j : Fin n => j < i) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      push Not at hge
      have h1 : a (π i) ≤ a (π j) := hmono' hge
      have h2 : a (π j) ≤ a i := (Finset.mem_filter.mp hj).2
      linarith
    have hle1 : (Finset.univ.filter (fun j : Fin n => j ≤ i)).card ≤ S₁.card :=
      Finset.card_le_card hsub1
    have hle2 : S₂.card ≤ (Finset.univ.filter (fun j : Fin n => j < i)).card :=
      Finset.card_le_card hsub2
    have hlt_card :
        (Finset.univ.filter (fun j : Fin n => j < i)).card <
          (Finset.univ.filter (fun j : Fin n => j ≤ i)).card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.le⟩,
        fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => j ≤ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
      rw [← heq] at hi
      exact lt_irrefl i (Finset.mem_filter.mp hi).2
    omega
  · by_contra hlt
    push Not at hlt
    dsimp only [Function.comp_apply] at hlt
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun j => a j ≤ a (π i))
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun j => a (π j) ≤ a (π i))
    have hcard : S₁.card = S₂.card := by
      refine Finset.card_bij (fun j _ => π.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
      · intro j₁ _ j₂ _ h; exact π.symm.injective h
      · intro j hj
        refine ⟨π j, ?_, π.symm_apply_apply j⟩
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
    have hsub1 : S₁ ⊆ Finset.univ.filter (fun j : Fin n => j < i) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      push Not at hge
      have h1 : a i ≤ a j := hmono hge
      have h2 : a j ≤ a (π i) := (Finset.mem_filter.mp hj).2
      linarith
    have hsub2 : Finset.univ.filter (fun j : Fin n => j ≤ i) ⊆ S₂ := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmono' (Finset.mem_filter.mp hj).2⟩
    have hle1 : S₁.card ≤ (Finset.univ.filter (fun j : Fin n => j < i)).card :=
      Finset.card_le_card hsub1
    have hle2 : (Finset.univ.filter (fun j : Fin n => j ≤ i)).card ≤ S₂.card :=
      Finset.card_le_card hsub2
    have hlt_card :
        (Finset.univ.filter (fun j : Fin n => j < i)).card <
          (Finset.univ.filter (fun j : Fin n => j ≤ i)).card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.le⟩,
        fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => j ≤ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
      rw [← heq] at hi
      exact lt_irrefl i (Finset.mem_filter.mp hi).2
    omega

private lemma support_le_pat {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (hmono : Monotone a) (σ : Equiv.Perm (Fin n)) (θ : ℝ)
    (x : Fin n → ℂ) (hx : dotProduct (star x) x = 1) :
    ∃ y : Fin n → ℂ, dotProduct (star y) y = 1 ∧
      (Complex.exp (θ * Complex.I) * quadForm (shift (a ∘ σ)) x).re ≤
        (Complex.exp (θ * Complex.I) * quadForm (shift (a ∘ pat n)) y).re := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨r0, α0, hr0, hr1, hα0, hobj0⟩ := re_exp_quadForm_shift_eq_obj hn0 (a ∘ σ) θ x hx
  let Reachable (τ : Equiv.Perm (Fin n)) : Prop :=
    ∃ r α : Fin n → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∑ i : Fin n, r i ^ 2 = 1) ∧
      (∃ k : ℤ, ∑ i : Fin n, α i = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)) ∧
      obj hn0 (a ∘ σ) r0 α0 ≤ obj hn0 (a ∘ τ) r α
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter Reachable
  have hS_ne : S.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, r0, α0, hr0, hr1, hα0, le_rfl⟩⟩
  let Φ : Equiv.Perm (Fin n) → ℝ := fun τ => ∑ k : Fin n, ((pat n k).val : ℝ) * a (τ k)
  obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Φ hS_ne
  obtain ⟨r, α, hr, hr_sum, hα, hobj_le⟩ := (Finset.mem_filter.mp hτS).2
  have hord : ∀ i j : Fin n, (pat n j).val < (pat n i).val → a (τ j) ≤ a (τ i) := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    obtain ⟨α1, hα1, hcos1, hobj1⟩ := elim_neg_cos hn0 (a ∘ τ) r θ (fun k => h0 (τ k)) hr
      n α (le_trans (Finset.card_le_univ _) (by simp)) hα
    obtain ⟨τ', r', α', hr', hr'_sum, hα', hobj', hΦ_lt⟩ :=
      polarize_step hn a h0 τ θ r α1 hr hr_sum hα1 hcos1 i j hij hlt
    have hτ'S : τ' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ τ', r', α', hr', hr'_sum, hα', le_trans hobj_le (le_trans hobj1 hobj')⟩
    have hle := hτmax τ' hτ'S
    linarith
  have hτ_eq : a ∘ τ = a ∘ pat n := by
    let pE := patEquiv n
    have hpE : ∀ k, pE k = pat n k := fun k => rfl
    have hmono' : Monotone (a ∘ (pE.symm.trans τ)) := by
      intro u v huv
      by_cases heq : u = v
      · subst heq; exact le_rfl
      · have hlt : u.val < v.val := lt_of_le_of_ne huv (fun h => heq (Fin.ext h))
        have h1 := hord (pE.symm v) (pE.symm u) (by simpa [← hpE] using hlt)
        exact h1
    have hcomp := monotone_eq_of_perm a hmono (pE.symm.trans τ) hmono'
    ext k
    have hk := congrFun hcomp (pE k)
    dsimp only [Function.comp_apply, Equiv.trans_apply] at hk
    rw [Equiv.symm_apply_apply] at hk
    simpa [hpE] using hk
  rw [hτ_eq] at hobj_le
  obtain ⟨y, hy, hobj_y⟩ := exists_vec_of_obj hn0 (a ∘ pat n) r α θ hr hr_sum hα
  exact ⟨y, hy, by linarith⟩

end Arxiv230406050Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_06050.main := by
  intro n hn a h0 hmono σ
  exact Arxiv230406050Proof.numRange_subset_of_re_le (by omega) _ _
    (Arxiv230406050Proof.support_le_pat hn a h0 hmono σ)
