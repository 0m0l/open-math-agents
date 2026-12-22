import OMAStatements.S_mo_111827

open MeasureTheory ProbabilityTheory Real

namespace OMA.Aux

lemma integrable_x_mul_pdf (v : NNReal) (hv : v ≠ 0) :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 v x) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff] at h
  · refine h.congr ?_
    filter_upwards with x
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  · exact measurable_gaussianPDF _ _
  · filter_upwards with x; simp [gaussianPDF]

lemma hasDerivAt_pdf (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianPDFReal_def]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * (v:ℝ))) (-(x / v)) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * (v:ℝ))
    refine this.congr_deriv ?_
    simp only [id, sub_zero, Nat.cast_ofNat]
    field_simp
    ring
  have h2 := h1.exp.const_mul (√(2 * π * v))⁻¹
  refine h2.congr_deriv ?_
  simp only [sub_zero]
  ring

/-- 1D Gaussian integration by parts. -/
lemma gibp1 (v : NNReal) (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (C : ℝ) (hgb : ∀ x, |g x| ≤ C) (hg'b : ∀ x, |g' x| ≤ C) (hg'c : Continuous g') :
    ∫ x, x * g x ∂gaussianReal 0 v = v * ∫ x, g' x ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hpdf := integrable_gaussianPDFReal 0 v
  have hxp := integrable_x_mul_pdf v hv
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (u' := g')
    (v := gaussianPDFReal 0 v) (v' := fun x => -(x / v) * gaussianPDFReal 0 v x)
    (fun x _ => hg x) (fun x _ => hasDerivAt_pdf v hv x) ?_ ?_ ?_
  · simp only [smul_eq_mul]
    have e1 : (fun x => g x * (-(x / v) * gaussianPDFReal 0 v x))
        = fun x => (-(1 / (v:ℝ))) * (gaussianPDFReal 0 v x * (x * g x)) := by
      ext x; field_simp
    rw [e1, integral_const_mul] at key
    have e2 : (fun x => g' x * gaussianPDFReal 0 v x) = fun x => gaussianPDFReal 0 v x * g' x := by
      ext x; ring
    rw [e2] at key
    have e3 : ∫ (a : ℝ), gaussianPDFReal 0 v a * a * g a = ∫ (x : ℝ), gaussianPDFReal 0 v x * (x * g x) := by
      congr 1; ext x; ring
    field_simp at key
    linarith
  · -- g * v'
    have : Integrable (fun x => (-(1 / (v:ℝ))) * g x * (x * gaussianPDFReal 0 v x)) :=
      (hxp.bdd_mul (c := |1 / (v:ℝ)| * C) (hgc.const_mul _).aestronglyMeasurable
        (by filter_upwards with x; rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg _)))
    refine this.congr ?_
    filter_upwards with x; simp only [Pi.mul_apply]; ring
  · exact hpdf.bdd_mul (c := C) hg'c.aestronglyMeasurable
      (by filter_upwards with x; exact hg'b x) |>.congr (by filter_upwards with x; simp [mul_comm])
  · exact hpdf.bdd_mul (c := C) hgc.aestronglyMeasurable
      (by filter_upwards with x; exact hgb x) |>.congr (by filter_upwards with x; simp [mul_comm])


section multi
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma map_update_pi (v : NNReal) (k : κ) :
    ((gaussianReal 0 v).prod (Measure.pi fun _ : κ => gaussianReal 0 v)).map
      (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1)
      = Measure.pi fun _ : κ => gaussianReal 0 v := by
  have hmeas : Measurable (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1) := by
    fun_prop
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1) ⁻¹' Set.univ.pi s
      = s k ×ˢ Set.univ.pi (Function.update s k Set.univ) := by
    ext ⟨t, W⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h k, fun i => ?_⟩
      by_cases hi : i = k
      · subst hi; simp
      · have := h i; rw [Function.update_of_ne hi] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi; simpa using h1
      · have := h2 i; rw [Function.update_of_ne hi] at this ⊢; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have : ∀ i, (gaussianReal 0 v) (Function.update s k Set.univ i)
      = Function.update (fun i => (gaussianReal 0 v) (s i)) k 1 i := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  simp_rw [this]
  rw [Finset.prod_update_of_mem (Finset.mem_univ k), one_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]

lemma integrable_eval_pi (v : NNReal) (k : κ) :
    Integrable (fun W : κ → ℝ => W k) (Measure.pi fun _ : κ => gaussianReal 0 v) := by
  have h : Integrable id (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  exact (measurePreserving_eval (μ := fun _ : κ => gaussianReal 0 v) k).integrable_comp_of_integrable h

/-- Multi-dimensional Gaussian integration by parts. -/
lemma gibp (v : NNReal) (k : κ) (h hk : (κ → ℝ) → ℝ) (hc : Continuous h) (hkc : Continuous hk)
    (hd : ∀ W t, HasDerivAt (fun s => h (Function.update W k s)) (hk (Function.update W k t)) t)
    (C : ℝ) (hb : ∀ W, |h W| ≤ C) (hkb : ∀ W, |hk W| ≤ C) :
    ∫ W, W k * h W ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      = v * ∫ W, hk W ∂(Measure.pi fun _ : κ => gaussianReal 0 v) := by
  set γ := gaussianReal 0 v
  set P := Measure.pi fun _ : κ => γ
  have hmeas : Measurable (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1) := by fun_prop
  have hmap : (γ.prod P).map (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1) = P :=
    map_update_pi v k
  have e1 : ∫ W, W k * h W ∂P = ∫ p, p.1 * h (Function.update p.2 k p.1) ∂(γ.prod P) := by
    have := integral_map (μ := γ.prod P) hmeas.aemeasurable (f := fun W => W k * h W)
      (by rw [hmap]; exact (continuous_apply k |>.mul hc).aestronglyMeasurable)
    rw [hmap] at this
    rw [this]; simp
  have e2 : ∫ W, hk W ∂P = ∫ p, hk (Function.update p.2 k p.1) ∂(γ.prod P) := by
    have := integral_map (μ := γ.prod P) hmeas.aemeasurable (f := hk)
      (by rw [hmap]; exact hkc.aestronglyMeasurable)
    rw [hmap] at this
    exact this
  have hupc : Continuous (fun p : ℝ × (κ → ℝ) => Function.update p.2 k p.1) := by fun_prop
  have hγ : Integrable id γ := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  have i1 : Integrable (fun p : ℝ × (κ → ℝ) => p.1 * h (Function.update p.2 k p.1)) (γ.prod P) := by
    have : Integrable (fun p : ℝ × (κ → ℝ) => p.1) (γ.prod P) := hγ.comp_fst (ν := P)
    refine (this.bdd_mul (c := C) (hc.comp hupc).aestronglyMeasurable
      (by filter_upwards with p; exact hb _)).congr ?_
    filter_upwards with p; simp only [Function.comp]; ring
  have i2 : Integrable (fun p : ℝ × (κ → ℝ) => hk (Function.update p.2 k p.1)) (γ.prod P) := by
    refine Integrable.of_bound (C := C) (hkc.comp hupc).aestronglyMeasurable ?_
    filter_upwards with p; exact hkb _
  rw [e1, e2, integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_const_mul]
  congr 1; ext W
  exact gibp1 v (fun t => h (Function.update W k t)) (fun t => hk (Function.update W k t))
    (hd W) C (fun _ => hb _) (fun _ => hkb _) (hkc.comp (by fun_prop))

end multi


section softmax
variable {ι : Type*} [Fintype ι]

noncomputable def ssum (β : ℝ) (x : ι → ℝ) : ℝ := ∑ t, Real.exp (β * x t)
noncomputable def smax (β : ℝ) (x : ι → ℝ) : ℝ := Real.log (ssum β x) / β
noncomputable def sprob (β : ℝ) (x : ι → ℝ) (t : ι) : ℝ := Real.exp (β * x t) / ssum β x

lemma ssum_pos [Nonempty ι] (β : ℝ) (x : ι → ℝ) : 0 < ssum β x :=
  Finset.sum_pos (fun t _ => Real.exp_pos _) Finset.univ_nonempty

lemma sprob_nonneg [Nonempty ι] (β : ℝ) (x : ι → ℝ) (t : ι) : 0 ≤ sprob β x t :=
  div_nonneg (Real.exp_pos _).le (ssum_pos β x).le

lemma sum_sprob [Nonempty ι] (β : ℝ) (x : ι → ℝ) : ∑ t, sprob β x t = 1 := by
  unfold sprob
  rw [← Finset.sum_div]
  exact div_self (ssum_pos β x).ne'

lemma sprob_le_one [Nonempty ι] (β : ℝ) (x : ι → ℝ) (t : ι) : sprob β x t ≤ 1 := by
  rw [← sum_sprob β x]
  exact Finset.single_le_sum (fun s _ => sprob_nonneg β x s) (Finset.mem_univ t)

lemma hasDerivAt_ssum (β : ℝ) (Z Z' : ι → ℝ → ℝ) (θ : ℝ)
    (hZ : ∀ t, HasDerivAt (Z t) (Z' t θ) θ) :
    HasDerivAt (fun θ => ssum β (fun t => Z t θ))
      (∑ t, Real.exp (β * Z t θ) * (β * Z' t θ)) θ := by
  unfold ssum
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun t _ => ((hZ t).const_mul β).exp)

lemma hasDerivAt_smax [Nonempty ι] (β : ℝ) (hβ : β ≠ 0) (Z Z' : ι → ℝ → ℝ) (θ : ℝ)
    (hZ : ∀ t, HasDerivAt (Z t) (Z' t θ) θ) :
    HasDerivAt (fun θ => smax β (fun t => Z t θ))
      (∑ t, sprob β (fun t => Z t θ) t * Z' t θ) θ := by
  have h := ((hasDerivAt_ssum β Z Z' θ hZ).log (ssum_pos β _).ne').div_const β
  unfold smax
  refine h.congr_deriv ?_
  have hS := (ssum_pos β (fun t => Z t θ)).ne'
  unfold sprob
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp

lemma hasDerivAt_sprob [Nonempty ι] (β : ℝ) (Z Z' : ι → ℝ → ℝ) (θ : ℝ)
    (hZ : ∀ t, HasDerivAt (Z t) (Z' t θ) θ) (t : ι) :
    HasDerivAt (fun θ => sprob β (fun t => Z t θ) t)
      (sprob β (fun t => Z t θ) t * (β * Z' t θ -
        β * ∑ s, sprob β (fun t => Z t θ) s * Z' s θ)) θ := by
  have h := (((hZ t).const_mul β).exp).div (hasDerivAt_ssum β Z Z' θ hZ) (ssum_pos β _).ne'
  unfold sprob
  refine h.congr_deriv ?_
  have hS := (ssum_pos β (fun t => Z t θ)).ne'
  set S := ssum β (fun t => Z t θ)
  have : ∑ s, Real.exp (β * Z s θ) / S * Z' s θ = (∑ s, Real.exp (β * Z s θ) * Z' s θ) / S := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [this]
  have : ∑ s, Real.exp (β * Z s θ) * (β * Z' s θ) = β * ∑ s, Real.exp (β * Z s θ) * Z' s θ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [this]
  field_simp

lemma le_smax [Nonempty ι] (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) (t : ι) : x t ≤ smax β x := by
  unfold smax
  rw [le_div_iff₀ hβ]
  have : Real.exp (β * x t) ≤ ssum β x :=
    Finset.single_le_sum (f := fun s => Real.exp (β * x s)) (fun s _ => (Real.exp_pos _).le)
      (Finset.mem_univ t)
  have := Real.log_le_log (Real.exp_pos _) this
  rw [Real.log_exp] at this
  linarith

lemma smax_le [Nonempty ι] (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) (M : ℝ) (hM : ∀ t, x t ≤ M) :
    smax β x ≤ M + Real.log (Fintype.card ι) / β := by
  unfold smax
  rw [div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : ssum β x ≤ Fintype.card ι * Real.exp (β * M) := by
    unfold ssum
    calc ∑ t, Real.exp (β * x t) ≤ ∑ _t : ι, Real.exp (β * M) :=
          Finset.sum_le_sum fun t _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM t) hβ.le)
      _ = _ := by simp
  have := Real.log_le_log (ssum_pos β x) this
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

lemma continuous_ssum (β : ℝ) : Continuous (ssum (ι := ι) β) := by
  unfold ssum; fun_prop

lemma continuous_smax [Nonempty ι] (β : ℝ) : Continuous (smax (ι := ι) β) := by
  unfold smax
  exact ((continuous_ssum β).log fun x => (ssum_pos β x).ne').div_const β

lemma continuous_sprob [Nonempty ι] (β : ℝ) (t : ι) : Continuous (fun x => sprob (ι := ι) β x t) := by
  unfold sprob
  exact (by fun_prop : Continuous fun x : ι → ℝ => Real.exp (β * x t)).div (continuous_ssum β)
    fun x => (ssum_pos β x).ne'

end softmax


section interp
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} [Fintype ι]

def lin (c : ι → κ → ℝ) (ξ : κ → ℝ) : ι → ℝ := fun t => ∑ k, c t k * ξ k

noncomputable def cth (a b : ι → κ → ℝ) (θ : ℝ) : ι → κ → ℝ :=
  fun t k => Real.cos θ * a t k + Real.sin θ * b t k

noncomputable def cth' (a b : ι → κ → ℝ) (θ : ℝ) : ι → κ → ℝ :=
  fun t k => -Real.sin θ * a t k + Real.cos θ * b t k

lemma continuous_lin (c : ι → κ → ℝ) : Continuous (lin c) := by
  unfold lin; fun_prop

lemma abs_lin_le (c : ι → κ → ℝ) (ξ : κ → ℝ) (t : ι) :
    |lin c ξ t| ≤ ∑ k, |c t k| * |ξ k| := by
  unfold lin
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

lemma integrable_abs_lin (v : NNReal) (C : κ → ℝ) :
    Integrable (fun ξ : κ → ℝ => ∑ k, C k * |ξ k|) (Measure.pi fun _ : κ => gaussianReal 0 v) :=
  integrable_finset_sum _ fun k _ => ((integrable_eval_pi v k).abs).const_mul (C k)

lemma abs_smax_le [Nonempty ι] (β : ℝ) (hβ : 0 < β) (x : ι → ℝ) :
    |smax β x| ≤ ∑ t, |x t| + |Real.log (Fintype.card ι) / β| := by
  have hS : ∀ t, |x t| ≤ ∑ t, |x t| := fun t =>
    Finset.single_le_sum (f := fun t => |x t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  obtain ⟨t0⟩ := ‹Nonempty ι›
  have h1 := le_smax β hβ x t0
  have h2 := smax_le β hβ x (∑ t, |x t|) fun t => (le_abs_self _).trans (hS t)
  have h3 := neg_abs_le (x t0)
  have h4 := le_abs_self (Real.log (Fintype.card ι) / β)
  have h5 := neg_abs_le (Real.log (Fintype.card ι) / β)
  have h6 := hS t0
  have h7 : 0 ≤ |Real.log (Fintype.card ι) / β| := abs_nonneg _
  rw [abs_le]; constructor <;> linarith

lemma hasDerivAt_lin_cth (a b : ι → κ → ℝ) (ξ : κ → ℝ) (t : ι) (θ : ℝ) :
    HasDerivAt (fun θ => lin (cth a b θ) ξ t) (lin (cth' a b θ) ξ t) θ := by
  unfold lin cth cth'
  refine HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ?_
  have h := (((Real.hasDerivAt_cos θ).mul_const (a t k)).add
    ((Real.hasDerivAt_sin θ).mul_const (b t k))).mul_const (ξ k)
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_lin_update (c : ι → κ → ℝ) (W : κ → ℝ) (k : κ) (s : ι) (r : ℝ) :
    HasDerivAt (fun r => lin c (Function.update W k r) s) (c s k) r := by
  unfold lin
  have : ∀ j ∈ (Finset.univ : Finset κ), HasDerivAt (fun r => c s j * Function.update W k r j)
      (if j = k then c s j else 0) r := by
    intro j _
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self, if_true]
      simpa using (hasDerivAt_id r).const_mul (c s j)
    · simp only [Function.update_of_ne hj, hj, if_false]
      exact hasDerivAt_const _ _
  have h := HasDerivAt.fun_sum this
  refine h.congr_deriv ?_
  simp


lemma abs_sum_sprob_mul_le [Nonempty ι] (β : ℝ) (x : ι → ℝ) (d : ι → ℝ) :
    |∑ s, sprob β x s * d s| ≤ ∑ s, |d s| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (sprob_nonneg β x s)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sprob_le_one β x s)

lemma ibp_sprob [Nonempty ι] (v : NNReal) (β : ℝ) (hβ : 0 < β) (c : ι → κ → ℝ) (t : ι) (k : κ) :
    ∫ ξ, ξ k * sprob β (lin c ξ) t ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      = v * ∫ ξ, sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k)
          ∂(Measure.pi fun _ : κ => gaussianReal 0 v) := by
  have hlc := continuous_lin (κ := κ) c
  refine gibp v k (fun ξ => sprob β (lin c ξ) t)
    (fun ξ => sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k))
    ((continuous_sprob β t).comp hlc) ?_ ?_ (1 + β * (|c t k| + ∑ s, |c s k|)) ?_ ?_
  · have h1 := (continuous_sprob β t).comp hlc
    have h2 : Continuous fun ξ => ∑ s, sprob β (lin c ξ) s * c s k :=
      continuous_finset_sum _ fun s _ => ((continuous_sprob β s).comp hlc).mul continuous_const
    exact h1.mul (continuous_const.sub (continuous_const.mul h2))
  · intro W r
    exact hasDerivAt_sprob β (fun s r => lin c (Function.update W k r) s) (fun s _ => c s k) r
      (fun s => hasDerivAt_lin_update c W k s r) t
  · intro W
    have := sprob_le_one β (lin c W) t
    have := sprob_nonneg β (lin c W) t
    rw [abs_le]; constructor <;> nlinarith [abs_nonneg (c t k),
      Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => abs_nonneg (c s k))]
  · intro W
    have hp1 := sprob_le_one β (lin c W) t
    have hp0 := sprob_nonneg β (lin c W) t
    have hA := abs_sum_sprob_mul_le β (lin c W) (fun s => c s k)
    have hB : |β * c t k - β * ∑ s, sprob β (lin c W) s * c s k| ≤ β * (|c t k| + ∑ s, |c s k|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hβ, mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hβ.le)
    rw [abs_mul, abs_of_nonneg hp0]
    have : 0 ≤ β * (|c t k| + ∑ s, |c s k|) := by positivity
    calc _ ≤ 1 * (β * (|c t k| + ∑ s, |c s k|)) :=
          mul_le_mul hp1 hB (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith

lemma quad_nonneg (p : ι → ℝ) (hp : ∀ t, 0 ≤ p t) (h1 : ∑ t, p t = 1) (D : ι → ι → ℝ)
    (hD : ∀ t s, 0 ≤ D t t + D s s - 2 * D t s) :
    0 ≤ ∑ t, p t * (D t t - ∑ s, p s * D t s) := by
  have e1 : ∑ t, p t * D t t = ∑ t, ∑ s, p t * p s * D t t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1]; ring
  have e2 : ∑ t, p t * D t t = ∑ t, ∑ s, p t * p s * D s s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, h1]; ring
  have e3 : ∑ t, p t * (D t t - ∑ s, p s * D t s)
      = (1/2) * ∑ t, ∑ s, p t * p s * (D t t + D s s - 2 * D t s) := by
    have : ∑ t, p t * (D t t - ∑ s, p s * D t s)
        = ∑ t, p t * D t t - ∑ t, ∑ s, p t * p s * D t s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ => ?_; ring
    rw [this]
    have : ∑ t, ∑ s, p t * p s * (D t t + D s s - 2 * D t s)
        = ∑ t, ∑ s, p t * p s * D t t + ∑ t, ∑ s, p t * p s * D s s
          - 2 * ∑ t, ∑ s, p t * p s * D t s := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_; ring
    rw [this, ← e1, ← e2]; ring
  rw [e3]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => ?_)
  exact mul_nonneg (mul_nonneg (hp t) (hp s)) (hD t s)


def Dab (a b : ι → κ → ℝ) (t s : ι) : ℝ := ∑ k, (b t k * b s k - a t k * a s k)

lemma M_eq (a b : ι → κ → ℝ) (hcross : ∀ t s, ∑ k, a t k * b s k = 0) (θ : ℝ) (t s : ι) :
    ∑ k, cth' a b θ t k * cth a b θ s k = Real.sin θ * Real.cos θ * Dab a b t s := by
  unfold cth cth' Dab
  have : ∀ k, (-Real.sin θ * a t k + Real.cos θ * b t k) * (Real.cos θ * a s k + Real.sin θ * b s k)
      = Real.sin θ * Real.cos θ * (b t k * b s k - a t k * a s k)
        + Real.cos θ ^ 2 * (a s k * b t k) - Real.sin θ ^ 2 * (a t k * b s k) := by
    intro k; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hcross t s, hcross s t]
  ring

lemma integrand_nonneg [Nonempty ι] (β : ℝ) (hβ : 0 < β) (a b : ι → κ → ℝ)
    (hcross : ∀ t s, ∑ k, a t k * b s k = 0)
    (hD : ∀ t s, 0 ≤ Dab a b t t + Dab a b s s - 2 * Dab a b t s)
    (θ : ℝ) (hθ : 0 ≤ Real.sin θ * Real.cos θ) (x : ι → ℝ) :
    0 ≤ ∑ t, ∑ k, cth' a b θ t k * (sprob β x t * (β * cth a b θ t k
        - β * ∑ s, sprob β x s * cth a b θ s k)) := by
  set p := sprob β x
  have e : ∀ t, ∑ k, cth' a b θ t k * (p t * (β * cth a b θ t k
        - β * ∑ s, p s * cth a b θ s k))
      = β * (Real.sin θ * Real.cos θ) * (p t * (Dab a b t t - ∑ s, p s * Dab a b t s)) := by
    intro t
    have : ∀ k, cth' a b θ t k * (p t * (β * cth a b θ t k - β * ∑ s, p s * cth a b θ s k))
        = β * p t * (cth' a b θ t k * cth a b θ t k)
          - β * p t * ∑ s, p s * (cth' a b θ t k * cth a b θ s k) := by
      intro k
      have h3 : ∑ s, p s * (cth' a b θ t k * cth a b θ s k)
          = cth' a b θ t k * ∑ s, p s * cth a b θ s k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [h3]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M_eq a b hcross]
    have h2 : ∑ k, ∑ s, p s * (cth' a b θ t k * cth a b θ s k)
        = ∑ s, p s * (Real.sin θ * Real.cos θ * Dab a b t s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, M_eq a b hcross]
    rw [h2, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun s _ => ?_; ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg hβ.le hθ)
    (quad_nonneg p (sprob_nonneg β x) (sum_sprob β x) _ hD)


lemma hk_bound [Nonempty ι] (β : ℝ) (hβ : 0 < β) (c : ι → κ → ℝ) (t : ι) (k : κ) (x : ι → ℝ) :
    |sprob β x t * (β * c t k - β * ∑ s, sprob β x s * c s k)|
      ≤ β * (|c t k| + ∑ s, |c s k|) := by
  have hp1 := sprob_le_one β x t
  have hp0 := sprob_nonneg β x t
  have hA := abs_sum_sprob_mul_le β x (fun s => c s k)
  have hB : |β * c t k - β * ∑ s, sprob β x s * c s k| ≤ β * (|c t k| + ∑ s, |c s k|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hβ, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA hβ.le)
  rw [abs_mul, abs_of_nonneg hp0]
  calc _ ≤ 1 * (β * (|c t k| + ∑ s, |c s k|)) :=
        mul_le_mul hp1 hB (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma continuous_hk [Nonempty ι] (β : ℝ) (c : ι → κ → ℝ) (t : ι) (k : κ) :
    Continuous (fun ξ : κ → ℝ => sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k)) := by
  have hlc := continuous_lin (κ := κ) c
  have h1 := (continuous_sprob β t).comp hlc
  have h2 : Continuous fun ξ => ∑ s, sprob β (lin c ξ) s * c s k :=
    continuous_finset_sum _ fun s _ => ((continuous_sprob β s).comp hlc).mul continuous_const
  exact h1.mul (continuous_const.sub (continuous_const.mul h2))

lemma integrable_smax_lin [Nonempty ι] (v : NNReal) (β : ℝ) (hβ : 0 < β) (c : ι → κ → ℝ) :
    Integrable (fun ξ => smax β (lin c ξ)) (Measure.pi fun _ : κ => gaussianReal 0 v) := by
  refine Integrable.mono' (g := fun ξ => ∑ t, ∑ k, |c t k| * |ξ k| + |Real.log (Fintype.card ι) / β|)
    ((integrable_finset_sum _ fun t _ => integrable_abs_lin v _).add (integrable_const _))
    ((continuous_smax β).comp (continuous_lin c)).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs]
  refine (abs_smax_le β hβ _).trans ?_
  gcongr with t
  exact abs_lin_le c ξ t

lemma interp_le [Nonempty ι] (v : NNReal) (β : ℝ) (hβ : 0 < β) (a b : ι → κ → ℝ)
    (hcross : ∀ t s, ∑ k, a t k * b s k = 0)
    (hD : ∀ t s, 0 ≤ Dab a b t t + Dab a b s s - 2 * Dab a b t s) :
    ∫ ξ, smax β (lin a ξ) ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      ≤ ∫ ξ, smax β (lin b ξ) ∂(Measure.pi fun _ : κ => gaussianReal 0 v) := by
  set μπ := Measure.pi fun _ : κ => gaussianReal 0 v with hμπ
  set φ : ℝ → ℝ := fun θ => ∫ ξ, smax β (lin (cth a b θ) ξ) ∂μπ with hφ
  set F' : ℝ → (κ → ℝ) → ℝ := fun θ ξ =>
    ∑ t, sprob β (lin (cth a b θ) ξ) t * lin (cth' a b θ) ξ t with hF'
  set bound : (κ → ℝ) → ℝ := fun ξ => ∑ t, ∑ k, (|a t k| + |b t k|) * |ξ k| with hbound
  have hderiv : ∀ θ, HasDerivAt φ (∫ ξ, F' θ ξ ∂μπ) θ := by
    intro θ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (bound := bound)
      Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards with θ'
      exact ((continuous_smax β).comp (continuous_lin _)).aestronglyMeasurable
    · exact integrable_smax_lin v β hβ _
    · refine Continuous.aestronglyMeasurable ?_
      exact continuous_finset_sum _ fun t _ =>
        ((continuous_sprob β t).comp (continuous_lin _)).mul
          ((continuous_apply t).comp (continuous_lin _))
    · filter_upwards with ξ θ' _
      rw [Real.norm_eq_abs]
      refine (abs_sum_sprob_mul_le β _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      refine (abs_lin_le _ ξ t).trans (Finset.sum_le_sum fun k _ => ?_)
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      unfold cth'
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg]
      gcongr
      · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ')
      · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ')
    · exact integrable_finset_sum _ fun t _ => integrable_abs_lin v _
    · filter_upwards with ξ θ' _
      exact hasDerivAt_smax β hβ.ne' (fun t θ => lin (cth a b θ) ξ t)
        (fun t θ => lin (cth' a b θ) ξ t) θ' (fun t => hasDerivAt_lin_cth a b ξ t θ')
  have hnonneg : ∀ θ, 0 ≤ Real.sin θ * Real.cos θ → 0 ≤ ∫ ξ, F' θ ξ ∂μπ := by
    intro θ hθ
    set c := cth a b θ
    set c' := cth' a b θ
    have hint : ∀ t k, Integrable (fun ξ : κ → ℝ => ξ k * sprob β (lin c ξ) t) μπ := by
      intro t k
      refine ((integrable_eval_pi v k).bdd_mul (c := 1)
        ((continuous_sprob β t).comp (continuous_lin c)).aestronglyMeasurable ?_).congr ?_
      · filter_upwards with ξ
        simp only [Function.comp, Real.norm_eq_abs]
        rw [abs_of_nonneg (sprob_nonneg β _ t)]
        exact sprob_le_one β _ t
      · filter_upwards with ξ; simp only [Function.comp]; ring
    have hint2 : ∀ t k, Integrable (fun ξ : κ → ℝ =>
        sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k)) μπ := by
      intro t k
      refine Integrable.of_bound (C := β * (|c t k| + ∑ s, |c s k|))
        (continuous_hk β c t k).aestronglyMeasurable ?_
      filter_upwards with ξ
      exact hk_bound β hβ c t k _
    have e1 : (fun ξ => F' θ ξ) = fun ξ => ∑ t, ∑ k, c' t k * (ξ k * sprob β (lin c ξ) t) := by
      ext ξ
      simp only [hF', lin]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have e2 : ∫ ξ, F' θ ξ ∂μπ = ∑ t, ∑ k, c' t k * (v * ∫ ξ,
        sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k) ∂μπ) := by
      rw [e1, integral_finset_sum _ fun t _ => integrable_finset_sum _ fun k _ =>
        (hint t k).const_mul _]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_finset_sum _ fun k _ => (hint t k).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, ibp_sprob v β hβ c t k]
    have e3 : ∑ t, ∑ k, c' t k * (v * ∫ ξ,
        sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k) ∂μπ)
        = v * ∫ ξ, ∑ t, ∑ k, c' t k *
          (sprob β (lin c ξ) t * (β * c t k - β * ∑ s, sprob β (lin c ξ) s * c s k)) ∂μπ := by
      rw [integral_finset_sum _ fun t _ => integrable_finset_sum _ fun k _ =>
        (hint2 t k).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_finset_sum _ fun k _ => (hint2 t k).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; ring
    rw [e2, e3]
    refine mul_nonneg v.2 (integral_nonneg fun ξ => ?_)
    exact integrand_nonneg β hβ a b hcross hD θ hθ _
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    apply hnonneg
    have h1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])
    have h2 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    exact mul_nonneg h1 h2
  have := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by linarith [Real.pi_pos] : (0:ℝ) ≤ Real.pi / 2)
  have c0 : cth a b 0 = a := by ext t k; simp [cth]
  have c1 : cth a b (Real.pi / 2) = b := by ext t k; simp [cth]
  simpa [hφ, c0, c1] using this


lemma compare [Nonempty ι] (v : NNReal) (a b : ι → κ → ℝ)
    (hcross : ∀ t s, ∑ k, a t k * b s k = 0)
    (hD : ∀ t s, 0 ≤ Dab a b t t + Dab a b s s - 2 * Dab a b t s)
    (f G : (κ → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : κ => gaussianReal 0 v))
    (hG : Integrable G (Measure.pi fun _ : κ => gaussianReal 0 v))
    (hfX : ∀ ξ, ∃ t, f ξ ≤ lin a ξ t) (hGY : ∀ ξ t, lin b ξ t ≤ G ξ) :
    ∫ ξ, f ξ ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      ≤ ∫ ξ, G ξ ∂(Measure.pi fun _ : κ => gaussianReal 0 v) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hL : 0 ≤ Real.log (Fintype.card ι) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  set β := (Real.log (Fintype.card ι) + 1) / δ
  have hβ : 0 < β := by positivity
  have h1 : ∫ ξ, f ξ ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      ≤ ∫ ξ, smax β (lin a ξ) ∂(Measure.pi fun _ : κ => gaussianReal 0 v) := by
    refine integral_mono hf (integrable_smax_lin v β hβ a) fun ξ => ?_
    obtain ⟨t, ht⟩ := hfX ξ
    exact ht.trans (le_smax β hβ _ t)
  have h2 := interp_le v β hβ a b hcross hD
  have h3 : ∫ ξ, smax β (lin b ξ) ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      ≤ ∫ ξ, (G ξ + Real.log (Fintype.card ι) / β) ∂(Measure.pi fun _ : κ => gaussianReal 0 v) :=
    integral_mono (integrable_smax_lin v β hβ b) (hG.add (integrable_const _))
      fun ξ => smax_le β hβ _ _ (hGY ξ)
  rw [integral_add hG (integrable_const _), integral_const] at h3
  simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at h3
  have h4 : Real.log (Fintype.card ι) / β ≤ δ := by
    rw [div_le_iff₀ hβ]
    simp only [β]
    rw [mul_div_assoc', le_div_iff₀ hδ]
    nlinarith
  linarith

end interp

section gauss
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma integral_sq_pi (v : NNReal) (k : κ) :
    ∫ ξ : κ → ℝ, ξ k ^ 2 ∂(Measure.pi fun _ : κ => gaussianReal 0 v) = v := by
  have hmp := measurePreserving_eval (μ := fun _ : κ => gaussianReal 0 v) k
  have := integral_map (μ := Measure.pi fun _ : κ => gaussianReal 0 v)
    (measurable_pi_apply k).aemeasurable (f := fun x : ℝ => x ^ 2)
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
  rw [hmp.map_eq] at this
  rw [← this]
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x : ℝ => x)
    aemeasurable_id (by simpa using integral_id_gaussianReal (μ := (0:ℝ)) (v := v))
  rw [← h, variance_fun_id_gaussianReal]

lemma integrable_sq_pi (v : NNReal) (k : κ) :
    Integrable (fun ξ : κ → ℝ => ξ k ^ 2) (Measure.pi fun _ : κ => gaussianReal 0 v) := by
  have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1
      (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  exact (measurePreserving_eval (μ := fun _ : κ => gaussianReal 0 v) k).integrable_comp_of_integrable h

lemma sqrt_sum_sq_le (J : Type*) [Fintype J] (f : J → ℝ) :
    Real.sqrt (∑ j, f j ^ 2) ≤ ∑ j, |f j| := by
  have h0 : 0 ≤ ∑ j, |f j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.sqrt_le_left h0]
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _)
  simpa [sq_abs] using this

lemma integrable_sqrt_sum {J : Type*} [Fintype J] (v : NNReal) (e : J → κ) :
    Integrable (fun ξ : κ → ℝ => Real.sqrt (∑ j, ξ (e j) ^ 2))
      (Measure.pi fun _ : κ => gaussianReal 0 v) := by
  refine Integrable.mono' (g := fun ξ => ∑ j, (1:ℝ) * |ξ (e j)|)
    (integrable_finset_sum _ fun j _ => ((integrable_eval_pi v (e j)).abs).const_mul 1)
    (by fun_prop : Continuous fun ξ : κ → ℝ => Real.sqrt (∑ j, ξ (e j) ^ 2)).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa using sqrt_sum_sq_le J (fun j => ξ (e j))

lemma integral_sqrt_le {J : Type*} [Fintype J] (v : NNReal) (e : J → κ) :
    ∫ ξ : κ → ℝ, Real.sqrt (∑ j, ξ (e j) ^ 2) ∂(Measure.pi fun _ : κ => gaussianReal 0 v)
      ≤ Real.sqrt (Fintype.card J * v) := by
  set μπ := Measure.pi fun _ : κ => gaussianReal 0 v
  have hint : Integrable (fun ξ : κ → ℝ => ∑ j, ξ (e j) ^ 2) μπ :=
    integrable_finset_sum _ fun j _ => integrable_sq_pi v (e j)
  have hval : ∫ ξ : κ → ℝ, ∑ j, ξ (e j) ^ 2 ∂μπ = Fintype.card J * v := by
    rw [integral_finset_sum _ fun j _ => integrable_sq_pi v (e j)]
    simp [integral_sq_pi]
  have hsq : Integrable (fun ξ : κ → ℝ => Real.sqrt (∑ j, ξ (e j) ^ 2)) μπ := by
    refine Integrable.mono' (g := fun ξ => ∑ j, (1:ℝ) * |ξ (e j)|)
      (integrable_finset_sum _ fun j _ => ((integrable_eval_pi v (e j)).abs).const_mul 1)
      (by fun_prop : Continuous fun ξ : κ → ℝ => Real.sqrt (∑ j, ξ (e j) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using sqrt_sum_sq_le J (fun j => ξ (e j))
  have := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral (μ := μπ)
    Real.continuous_sqrt.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ξ => (Finset.sum_nonneg fun j _ => sq_nonneg (ξ (e j)) :
      0 ≤ ∑ j, ξ (e j) ^ 2)) hint hsq
  rw [hval] at this
  exact this

end gauss

section gordon
variable {m n : ℕ} {ι : Type*} [Fintype ι]

abbrev KK (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n ⊕ Fin m)

def aM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) : ι → KK m n → ℝ :=
  fun t => Sum.elim (fun p => Wv t p.1 * U t p.2) (fun _ => 0)

def bM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) : ι → KK m n → ℝ :=
  fun t => Sum.elim (fun _ => 0) (Sum.elim (U t) (Wv t))

lemma lin_aM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) (ξ : KK m n → ℝ) (t : ι) :
    lin (aM U Wv) ξ t = ∑ p : Fin m × Fin n, Wv t p.1 * U t p.2 * ξ (Sum.inl p) := by
  simp [lin, aM, Fintype.sum_sum_type]

lemma lin_bM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) (ξ : KK m n → ℝ) (t : ι) :
    lin (bM U Wv) ξ t = ∑ j, U t j * ξ (Sum.inr (Sum.inl j))
      + ∑ i, Wv t i * ξ (Sum.inr (Sum.inr i)) := by
  simp [lin, bM, Fintype.sum_sum_type]

lemma cross_MM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) (t s : ι) :
    ∑ k, aM U Wv t k * bM U Wv s k = 0 := by
  simp [aM, bM, Fintype.sum_sum_type]

lemma Dab_MM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) (t s : ι) :
    Dab (aM U Wv) (bM U Wv) t s = ∑ j, U t j * U s j + ∑ i, Wv t i * Wv s i
      - (∑ i, Wv t i * Wv s i) * (∑ j, U t j * U s j) := by
  simp only [Dab, aM, bM, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib,
    mul_zero, zero_sub, Finset.sum_neg_distrib, sub_zero, Fintype.sum_prod_type, Finset.sum_mul_sum]
  have : ∑ x : Fin m, ∑ y : Fin n, Wv t x * U t y * (Wv s x * U s y)
      = ∑ i : Fin m, ∑ j : Fin n, Wv t i * Wv s i * (U t j * U s j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this]; simp only [Finset.sum_const_zero, Finset.mul_sum]; ring_nf

lemma inner_le_one {J : Type*} [Fintype J] (x y : J → ℝ) (hx : ∑ j, x j ^ 2 = 1)
    (hy : ∑ j, y j ^ 2 = 1) : ∑ j, x j * y j ≤ 1 := by
  have : ∑ j, 2 * (x j * y j) ≤ ∑ j, (x j ^ 2 + y j ^ 2) :=
    Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (x j - y j)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hx, hy] at this
  linarith

lemma hD_MM (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ) (hU : ∀ t, ∑ j, U t j ^ 2 = 1)
    (hW : ∀ t, ∑ i, Wv t i ^ 2 = 1) (t s : ι) :
    0 ≤ Dab (aM U Wv) (bM U Wv) t t + Dab (aM U Wv) (bM U Wv) s s
      - 2 * Dab (aM U Wv) (bM U Wv) t s := by
  rw [Dab_MM, Dab_MM, Dab_MM]
  have e1 : ∀ t, ∑ j, U t j * U t j = 1 := fun t => by simpa [sq] using hU t
  have e2 : ∀ t, ∑ i, Wv t i * Wv t i = 1 := fun t => by simpa [sq] using hW t
  rw [e1, e1, e2, e2]
  have hα := inner_le_one (U t) (U s) (hU t) (hU s)
  have hγ := inner_le_one (Wv t) (Wv s) (hW t) (hW s)
  nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hγ)]

lemma gordon_finite [Nonempty ι] (v : NNReal) (U : ι → Fin n → ℝ) (Wv : ι → Fin m → ℝ)
    (hU : ∀ t, ∑ j, U t j ^ 2 = 1) (hW : ∀ t, ∑ i, Wv t i ^ 2 = 1)
    (f : (KK m n → ℝ) → ℝ) (hf : Integrable f (Measure.pi fun _ : KK m n => gaussianReal 0 v))
    (hfX : ∀ ξ, ∃ t, f ξ ≤ ∑ p : Fin m × Fin n, Wv t p.1 * U t p.2 * ξ (Sum.inl p)) :
    ∫ ξ, f ξ ∂(Measure.pi fun _ : KK m n => gaussianReal 0 v)
      ≤ Real.sqrt (n * v) + Real.sqrt (m * v) := by
  set G : (KK m n → ℝ) → ℝ := fun ξ => Real.sqrt (∑ j, ξ (Sum.inr (Sum.inl j)) ^ 2)
    + Real.sqrt (∑ i, ξ (Sum.inr (Sum.inr i)) ^ 2)
  have hG : Integrable G (Measure.pi fun _ : KK m n => gaussianReal 0 v) :=
    (integrable_sqrt_sum v _).add (integrable_sqrt_sum v _)
  have h := compare v (aM U Wv) (bM U Wv) (cross_MM U Wv) (hD_MM U Wv hU hW) f G hf hG
    (fun ξ => by obtain ⟨t, ht⟩ := hfX ξ; exact ⟨t, by rw [lin_aM]; exact ht⟩)
    (fun ξ t => by
      rw [lin_bM]
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (U t) (fun j => ξ (Sum.inr (Sum.inl j)))
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (Wv t) (fun i => ξ (Sum.inr (Sum.inr i)))
      rw [hU t, Real.sqrt_one, one_mul] at h1
      rw [hW t, Real.sqrt_one, one_mul] at h2
      exact add_le_add h1 h2)
  refine h.trans ?_
  rw [integral_add (integrable_sqrt_sum v _) (integrable_sqrt_sum v _)]
  have h1 := integral_sqrt_le v (fun j : Fin n => (Sum.inr (Sum.inl j) : KK m n))
  have h2 := integral_sqrt_le v (fun i : Fin m => (Sum.inr (Sum.inr i) : KK m n))
  simp only [Fintype.card_fin] at h1 h2
  exact add_le_add h1 h2

end gordon

section opnorm
variable {m n : ℕ}

noncomputable def opN (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

lemma inner_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ w (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) u)
      = ∑ p : Fin m × Fin n, w p.1 * u p.2 * A p.1 p.2 := by
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
    PiLp.inner_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

lemma exists_net (hn : 0 < n) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ T, ‖t.1‖ = 1 ∧ ‖t.2‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 →
        ∃ t ∈ T, ‖x - t.1‖ < ε ∧ ‖y - t.2‖ < ε := by
  have hc : IsCompact ((Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) :=
    (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hc hε
  refine ⟨htf.toFinset, fun p hp => ?_, fun x hx y hy => ?_⟩
  · have := hts (htf.mem_toFinset.1 hp)
    simpa using this
  · have hxy : (x, y) ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by simp [hx, hy]
    obtain ⟨p, hp, hpb⟩ := Set.mem_iUnion₂.1 (hcov hxy)
    have hd : dist (x, y) p < ε := Metric.mem_ball.1 hpb
    rw [Prod.dist_eq] at hd
    refine ⟨p, htf.mem_toFinset.2 hp, ?_, ?_⟩
    · rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hd
    · rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_right _ _) hd


lemma opN_le_net (hn : 0 < n) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (T : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hT1 : ∀ t ∈ T, ‖t.1‖ = 1 ∧ ‖t.2‖ = 1)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 →
        ∃ t ∈ T, ‖x - t.1‖ < ε ∧ ‖y - t.2‖ < ε)
    (hTne : T.Nonempty) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ t ∈ T, (1 - 2 * ε) * ‖L‖ ≤ inner ℝ t.2 (L t.1) := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = T.sup' hTne (fun t => inner ℝ t.2 (L t.1)) := ⟨_, rfl⟩
  have hunit_m : ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩
  have hunit_n : ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have key : ∀ x, ‖x‖ = 1 → ‖L x‖ ≤ M + 2 * ε * ‖L‖ := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ : ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 ∧ inner ℝ y (L x) = ‖L x‖ := by
      by_cases h0 : L x = 0
      · obtain ⟨y, hy⟩ := hunit_m
        exact ⟨y, hy, by simp [h0]⟩
      · refine ⟨‖L x‖⁻¹ • L x, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [norm_ne_zero_iff.2 h0]
    obtain ⟨t, ht, h1, h2⟩ := hcov x hx y hy
    have ht1 := (hT1 t ht).1
    have ht2 := (hT1 t ht).2
    have hM : inner ℝ t.2 (L t.1) ≤ M := by
      rw [hMdef]; exact Finset.le_sup' (fun t => inner ℝ t.2 (L t.1)) ht
    have e : inner ℝ y (L x) = inner ℝ t.2 (L t.1) + inner ℝ (y - t.2) (L x)
        + inner ℝ t.2 (L (x - t.1)) := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have b1 : inner ℝ (y - t.2) (L x) ≤ ε * ‖L‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      have := L.le_opNorm x
      rw [hx, mul_one] at this
      exact mul_le_mul h2.le this (norm_nonneg _) hε.le
    have b2 : inner ℝ t.2 (L (x - t.1)) ≤ ε * ‖L‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [ht2, one_mul]
      refine (L.le_opNorm _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
    rw [← hyx, e]
    linarith
  have hC : 0 ≤ M + 2 * ε * ‖L‖ := by
    obtain ⟨x, hx⟩ := hunit_n
    exact (norm_nonneg _).trans (key x hx)
  have hL := ContinuousLinearMap.opNorm_le_of_unit_norm hC key
  obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' hTne (fun t => inner ℝ t.2 (L t.1))
  refine ⟨t, ht, ?_⟩
  have : M = inner ℝ t.2 (L t.1) := hMdef.trans hteq
  rw [← this]
  linarith


def Mat (W : Fin m × Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => W (i, j)

noncomputable def Phi : (Fin m × Fin n → ℝ) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun W := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Mat W))
  map_add' W W' := by
    have : Mat (W + W') = Mat W + Mat W' := by ext i j; simp [Mat]
    rw [this, map_add, map_add]
  map_smul' c W := by
    have : Mat (c • W) = c • Mat W := by ext i j; simp [Mat]
    rw [this, map_smul, map_smul]; rfl

lemma continuous_opN_Mat : Continuous (fun W : Fin m × Fin n → ℝ => opN (Mat W)) :=
  continuous_norm.comp (Phi (m := m) (n := n)).continuous_of_finiteDimensional

lemma measurePreserving_inl (v : NNReal) :
    MeasurePreserving (fun ξ : KK m n → ℝ => fun p : Fin m × Fin n => ξ (Sum.inl p))
      (Measure.pi fun _ : KK m n => gaussianReal 0 v)
      (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v) := by
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : KK m n => gaussianReal 0 v)
  have h2 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v)
    (ν := Measure.pi fun _ : Fin n ⊕ Fin m => gaussianReal 0 v)).comp h1
  exact h2


lemma opN_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opN A := norm_nonneg _

lemma abs_coord_le_one {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) (hx : ‖x‖ = 1) (i : J) :
    |x i| ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx] at h
  have : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_le_one_iff_abs_le_one]
  linarith

lemma opN_net (hn : 0 < n) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (T : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hT1 : ∀ t ∈ T, ‖t.1‖ = 1 ∧ ‖t.2‖ = 1)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 →
        ∃ t ∈ T, ‖x - t.1‖ < ε ∧ ‖y - t.2‖ < ε)
    (hTne : T.Nonempty) (W : Fin m × Fin n → ℝ) :
    ∃ t ∈ T, (1 - 2 * ε) * opN (Mat W) ≤ ∑ p : Fin m × Fin n, t.2 p.1 * t.1 p.2 * W p := by
  obtain ⟨t, ht, h⟩ := opN_le_net hn hm hε T hT1 hcov hTne (Phi W)
  refine ⟨t, ht, ?_⟩
  have e := inner_toEuclideanLin (Mat W) t.1 t.2
  simp only [Mat, Matrix.of_apply] at e
  unfold opN
  have : Phi W = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Mat W)) := rfl
  rw [← this, ← e]
  exact h

lemma opN_le_sum (hn : 0 < n) (hm : 0 < m) (W : Fin m × Fin n → ℝ) :
    opN (Mat W) ≤ 2 * ∑ p, |W p| := by
  obtain ⟨T, hT1, hcov⟩ := exists_net hn hm (by norm_num : (0:ℝ) < 1/4)
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, _⟩ := hcov (EuclideanSpace.single ⟨0, hn⟩ 1) (by simp)
      (EuclideanSpace.single ⟨0, hm⟩ 1) (by simp)
    exact ⟨t, ht⟩
  obtain ⟨t, ht, h⟩ := opN_net hn hm (by norm_num) T hT1 hcov hTne W
  have : ∑ p : Fin m × Fin n, t.2 p.1 * t.1 p.2 * W p ≤ ∑ p, |W p| := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := abs_coord_le_one t.2 (hT1 t ht).2 p.1
    have h2 := abs_coord_le_one t.1 (hT1 t ht).1 p.2
    have : |t.2 p.1| * |t.1 p.2| ≤ 1 :=
      mul_le_one₀ h1 (abs_nonneg _) h2
    exact mul_le_of_le_one_left (abs_nonneg _) this
  linarith

end opnorm

section gordon2
variable {m n : ℕ}

lemma integrable_opN_comp {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) (hn : 0 < n) (hm : 0 < m)
    (g : α → Fin m × Fin n → ℝ) (hg : Continuous g)
    (hint : ∀ p, Integrable (fun a => g a p) μ) :
    Integrable (fun a => opN (Mat (g a))) μ := by
  refine Integrable.mono' (g := fun a => 2 * ∑ p, |g a p|)
    ((integrable_finset_sum _ fun p _ => (hint p).abs).const_mul 2)
    (continuous_opN_Mat.comp hg).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (opN_nonneg _)]
  exact opN_le_sum hn hm (g a)

lemma gordon_opN (v : NNReal) (hn : 0 < n) (hm : 0 < m) :
    ∫ W, opN (Mat W) ∂(Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v)
      ≤ Real.sqrt v * (Real.sqrt m + Real.sqrt n) := by
  set X := ∫ W, opN (Mat W) ∂(Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v)
  set R := Real.sqrt v * (Real.sqrt m + Real.sqrt n)
  have hR : Real.sqrt (n * v) + Real.sqrt (m * v) = R := by
    simp only [R]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  have hX0 : 0 ≤ X := integral_nonneg fun W => opN_nonneg _
  have hmp := measurePreserving_inl (m := m) (n := n) v
  have hXeq : ∫ ξ, opN (Mat (fun p => ξ (Sum.inl p))) ∂(Measure.pi fun _ : KK m n => gaussianReal 0 v)
      = X := by
    have := integral_map (μ := Measure.pi fun _ : KK m n => gaussianReal 0 v)
      hmp.measurable.aemeasurable (f := fun W => opN (Mat W))
      (by rw [hmp.map_eq]; exact continuous_opN_Mat.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this.symm
  have key : ∀ ε, 0 < ε → (1 - 2 * ε) * X ≤ R := by
    intro ε hε
    obtain ⟨T, hT1, hcov⟩ := exists_net hn hm hε
    have hTne : T.Nonempty := by
      obtain ⟨t, ht, _⟩ := hcov (EuclideanSpace.single ⟨0, hn⟩ 1) (by simp)
        (EuclideanSpace.single ⟨0, hm⟩ 1) (by simp)
      exact ⟨t, ht⟩
    haveI : Nonempty T := hTne.to_subtype
    have hint : Integrable (fun ξ : KK m n → ℝ => (1 - 2 * ε) * opN (Mat (fun p => ξ (Sum.inl p))))
        (Measure.pi fun _ : KK m n => gaussianReal 0 v) :=
      (integrable_opN_comp _ hn hm (fun ξ : KK m n → ℝ => fun p => ξ (Sum.inl p)) (by fun_prop)
        (fun p => integrable_eval_pi v (Sum.inl p))).const_mul _
    have h := gordon_finite (ι := T) v (fun t j => (t.1.1 : EuclideanSpace ℝ (Fin n)) j)
      (fun t i => (t.1.2 : EuclideanSpace ℝ (Fin m)) i)
      (fun t => by rw [← EuclideanSpace.real_norm_sq_eq, (hT1 t.1 t.2).1]; norm_num)
      (fun t => by rw [← EuclideanSpace.real_norm_sq_eq, (hT1 t.1 t.2).2]; norm_num)
      _ hint (fun ξ => by
        obtain ⟨t, ht, h⟩ := opN_net hn hm hε T hT1 hcov hTne (fun p => ξ (Sum.inl p))
        exact ⟨⟨t, ht⟩, h⟩)
    rw [integral_const_mul, hXeq, hR] at h
    exact h
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < X + 2 * δ := by linarith
  have := key (δ / (2 * (X + 2 * δ))) (by positivity)
  have e : 2 * (δ / (2 * (X + 2 * δ))) * X = δ * (X / (X + 2 * δ)) := by
    field_simp
  have hle : X / (X + 2 * δ) ≤ 1 := (div_le_one hpos).2 (by linarith)
  have : δ * (X / (X + 2 * δ)) ≤ δ := mul_le_of_le_one_right hδ.le hle
  nlinarith

end gordon2

section weyl
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma normT_sq (T : E →ₗ[ℝ] F) {n : ℕ} (hn : Module.finrank ℝ E = n) (x : E) :
    ‖T x‖ ^ 2 = ∑ k, T.isSymmetric_adjoint_comp_self.eigenvalues hn k *
      ((T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr x k) ^ 2 := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
  have : inner ℝ ((LinearMap.adjoint T) (T x)) x = inner ℝ ((LinearMap.adjoint T ∘ₗ T) x) x := rfl
  rw [this, ← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS.eigenvectorBasis_apply_self_apply hn]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id]
  ring

lemma norm_sq_repr {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ k, (b.repr x k) ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]

lemma sv_upper (T : E →ₗ[ℝ] F) {n : ℕ} (hn : Module.finrank ℝ E = n) (i : ℕ) (hi : i < n)
    (φ : (Fin (i+1) → ℝ) →ₗ[ℝ] E) (hφ : Function.Injective φ) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ y, s * ‖φ y‖ ≤ ‖T (φ y)‖) : s ≤ T.singularValues i := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn
  rw [LinearMap.singularValues_of_lt T hn hi]
  let ψ : (Fin (i+1) → ℝ) →ₗ[ℝ] (Fin i → ℝ) :=
    LinearMap.pi fun j : Fin i => (innerₛₗ ℝ (b ⟨j, by omega⟩)) ∘ₗ φ
  have hker : LinearMap.ker ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hker
  set x := φ y
  have hx0 : x ≠ 0 := fun h0 => hy0 (hφ (by rw [map_zero]; exact h0))
  have hc : ∀ k : Fin n, k.val < i → b.repr x k = 0 := by
    intro k hk
    have := congrFun (LinearMap.mem_ker.1 hy) ⟨k, hk⟩
    simpa [ψ, b.repr_apply_apply] using this
  have h1 := normT_sq T hn x
  have h2 := norm_sq_repr b x
  have hle : ‖T x‖ ^ 2 ≤ hS.eigenvalues hn ⟨i, hi⟩ * ‖x‖ ^ 2 := by
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k.val < i
    · rw [hc k hk]; simp
    · have : hS.eigenvalues hn k ≤ hS.eigenvalues hn ⟨i, hi⟩ :=
        hS.eigenvalues_antitone hn (show (⟨i, hi⟩ : Fin n) ≤ k from by
          rw [Fin.le_def]; simp; omega)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsx := h y
  have : (s * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hsx 2
  have : s ^ 2 * ‖x‖ ^ 2 ≤ hS.eigenvalues hn ⟨i, hi⟩ * ‖x‖ ^ 2 := by nlinarith
  have h3 := le_of_mul_le_mul_right this (by positivity)
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ _ := Real.sqrt_le_sqrt h3


lemma sv_lower (T : E →ₗ[ℝ] F) {n : ℕ} (hn : Module.finrank ℝ E = n) (i : ℕ) (hi : i < n) :
    ∃ φ : (Fin (i+1) → ℝ) →ₗ[ℝ] E, Function.Injective φ ∧
      ∀ y, T.singularValues i * ‖φ y‖ ≤ ‖T (φ y)‖ := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn
  let ext : (Fin (i+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun k : Fin n => if h : k.val < i + 1 then LinearMap.proj ⟨k, h⟩ else 0
  let φ := b.toBasis.equivFun.symm.toLinearMap ∘ₗ ext
  have hc : ∀ y k, b.repr (φ y) k = ext y k := by
    intro y k
    rw [← OrthonormalBasis.coe_toBasis_repr_apply]
    simp [φ]
  have hext : ∀ y (k : Fin n), ext y k = if h : k.val < i + 1 then y ⟨k, h⟩ else 0 := by
    intro y k; simp only [ext, LinearMap.pi_apply]; split_ifs <;> simp
  refine ⟨φ, fun y y' hyy => ?_, fun y => ?_⟩
  · funext j
    have := hc y ⟨j, by omega⟩
    rw [hyy, hc y' ⟨j, by omega⟩, hext, hext] at this
    simpa [j.2] using this.symm
  · set x := φ y
    rw [LinearMap.singularValues_of_lt T hn hi]
    have h1 := normT_sq T hn x
    have h2 := norm_sq_repr b x
    have hge : hS.eigenvalues hn ⟨i, hi⟩ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k.val < i + 1
      · have : hS.eigenvalues hn ⟨i, hi⟩ ≤ hS.eigenvalues hn k :=
          hS.eigenvalues_antitone hn (show k ≤ (⟨i, hi⟩ : Fin n) from by
            rw [Fin.le_def]; simp; omega)
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      · have : b.repr x k = 0 := by rw [hc, hext]; simp [hk]
        rw [this]; simp
    by_cases hl : hS.eigenvalues hn ⟨i, hi⟩ < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hl.le, zero_mul]; exact norm_nonneg _
    · push_neg at hl
      calc Real.sqrt (hS.eigenvalues hn ⟨i, hi⟩) * ‖x‖
          = Real.sqrt (hS.eigenvalues hn ⟨i, hi⟩ * ‖x‖ ^ 2) := by
            rw [Real.sqrt_mul hl, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt (‖T x‖ ^ 2) := Real.sqrt_le_sqrt hge
        _ = ‖T x‖ := Real.sqrt_sq (norm_nonneg _)

end weyl

section weylM
variable {m n : ℕ}

lemma norm_apply_le_opN (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin B x‖ ≤ opN B * ‖x‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)).le_opNorm x

lemma weyl_one (A B : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    OMA.S_mo_111827.sv A i - opN B ≤ OMA.S_mo_111827.sv (A + B) i := by
  unfold OMA.S_mo_111827.sv
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  by_cases hi : i < n
  · obtain ⟨φ, hφ, h⟩ := sv_lower (Matrix.toEuclideanLin A) hn i hi
    by_cases hs : (Matrix.toEuclideanLin A).singularValues i - opN B < 0
    · exact hs.le.trans (LinearMap.singularValues_nonneg _ _)
    push_neg at hs
    refine sv_upper (Matrix.toEuclideanLin (A + B)) hn i hi φ hφ _ hs fun y => ?_
    rw [map_add, LinearMap.add_apply]
    have h1 := h y
    have h2 := norm_apply_le_opN B (φ y)
    have h3 : ‖Matrix.toEuclideanLin A (φ y)‖ ≤
        ‖Matrix.toEuclideanLin A (φ y) + Matrix.toEuclideanLin B (φ y)‖
          + ‖Matrix.toEuclideanLin B (φ y)‖ := by
      simpa using norm_add_le (Matrix.toEuclideanLin A (φ y) + Matrix.toEuclideanLin B (φ y))
        (-Matrix.toEuclideanLin B (φ y))
    nlinarith
  · push_neg at hi
    have hi' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ i := by rw [hn]; exact hi
    rw [LinearMap.singularValues_of_finrank_le _ hi',
      LinearMap.singularValues_of_finrank_le _ hi']
    simp [opN_nonneg]

lemma opN_neg (B : Matrix (Fin m) (Fin n) ℝ) : opN (-B) = opN B := by
  unfold opN; rw [map_neg, map_neg, norm_neg]

lemma weyl (A B : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    |OMA.S_mo_111827.sv (A + B) i - OMA.S_mo_111827.sv A i| ≤ opN B := by
  have h1 := weyl_one A B i
  have h2 := weyl_one (A + B) (-B) i
  rw [add_neg_cancel_right, opN_neg] at h2
  rw [abs_le]; constructor <;> linarith

lemma opN_zero_of (B : Matrix (Fin m) (Fin n) ℝ) (h : n = 0 ∨ m = 0) : opN B = 0 := by
  refine le_antisymm ?_ (opN_nonneg B)
  unfold opN
  refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_
  rcases h with h | h
  · subst h
    have : x = 0 := Subsingleton.elim _ _
    simp [this]
  · subst h
    have : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x = 0 :=
      Subsingleton.elim _ _
    simp [this]

end weylM
end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_111827.main := by
  intro Ω _ P _ m n U v E hmeas hlaw hind i
  open OMA.Aux in
  have hw : ∀ ω, |OMA.S_mo_111827.sv (U + E ω) i - OMA.S_mo_111827.sv U i| ≤ opN (E ω) :=
    fun ω => weyl U (E ω) i
  have hR : 0 ≤ Real.sqrt v * (Real.sqrt m + Real.sqrt n) := by positivity
  by_cases hnm : n = 0 ∨ m = 0
  · have : ∫ ω, |OMA.S_mo_111827.sv (U + E ω) i - OMA.S_mo_111827.sv U i| ∂P ≤ ∫ _ω, (0:ℝ) ∂P :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun ω => by
          have := hw ω; rw [OMA.Aux.opN_zero_of _ hnm] at this; exact this)
    simp at this
    linarith
  push_neg at hnm
  have hn : 0 < n := Nat.pos_of_ne_zero hnm.1
  have hm : 0 < m := Nat.pos_of_ne_zero hnm.2
  set E' : Ω → (Fin m × Fin n → ℝ) := fun ω (p : Fin m × Fin n) => E ω p.1 p.2
  have hE'm : Measurable E' := measurable_pi_lambda _ fun p => hmeas p.1 p.2
  have hmap : P.map E' = Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v := by
    have := hind.map_fun_eq_pi_map (fun (p : Fin m × Fin n) => (hmeas p.1 p.2).aemeasurable)
    rw [this]
    congr 1; funext p; exact hlaw p.1 p.2
  have hMat : ∀ ω, OMA.Aux.Mat (E' ω) = E ω := fun ω => by ext i j; rfl
  have hintπ : Integrable (fun W => OMA.Aux.opN (OMA.Aux.Mat W)) (P.map E') := by
    rw [hmap]
    exact OMA.Aux.integrable_opN_comp _ hn hm id continuous_id
      (fun p => OMA.Aux.integrable_eval_pi v p)
  have hint : Integrable (fun ω => OMA.Aux.opN (E ω)) P := by
    have := (integrable_map_measure
      (OMA.Aux.continuous_opN_Mat.aestronglyMeasurable) hE'm.aemeasurable).1 hintπ
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, hMat]
  have h1 : ∫ ω, |OMA.S_mo_111827.sv (U + E ω) i - OMA.S_mo_111827.sv U i| ∂P
      ≤ ∫ ω, OMA.Aux.opN (E ω) ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hint
      (Filter.Eventually.of_forall hw)
  have h2 : ∫ ω, OMA.Aux.opN (E ω) ∂P
      = ∫ W, OMA.Aux.opN (OMA.Aux.Mat W) ∂(Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 v) := by
    rw [← hmap, integral_map hE'm.aemeasurable
      (OMA.Aux.continuous_opN_Mat.aestronglyMeasurable)]
    simp only [hMat]
  rw [h2] at h1
  exact h1.trans (OMA.Aux.gordon_opN v hn hm)
