import OMAStatements.S_mo_364549
open OMA.S_mo_364549
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

noncomputable def mixTheta (a : ℝ) (ha : 0 < a) : Set.Ioo (0 : ℝ) 1 × ℝ :=
  (⟨1 / (a + 1), by
    constructor
    · positivity
    · exact (div_lt_iff₀ (by positivity)).2 (by linarith)⟩, 0)

noncomputable def mixD (a t : ℝ) : ℝ :=
  (1 / (a + 1) * gaussianPDFReal 0 1 t) * (a + Real.exp (t - 1 / 2))

lemma mixD_pos (a t : ℝ) (ha : 0 < a) : 0 < mixD a t := by
  have := gaussianPDFReal_pos 0 1 t one_ne_zero
  have := Real.exp_pos (t - 1 / 2)
  unfold mixD
  positivity

lemma mixD_cont (a : ℝ) : Continuous (mixD a) := by
  unfold mixD
  rw [gaussianPDFReal_def]
  fun_prop

lemma mix_shift (t : ℝ) :
    gaussianPDFReal 1 1 t = gaussianPDFReal 0 1 t * Real.exp (t - 1 / 2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

lemma mix_law (a : ℝ) (ha : 0 < a) :
    sumLaw (mixTheta a ha) = volume.withDensity (fun t => ENNReal.ofReal (mixD a t)) := by
  let p : ℝ := 1 / (a + 1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : 0 ≤ 1 - p := sub_nonneg.mpr (le_of_lt (mixTheta a ha).1.2.2)
  have hs : Measurable (fun xy : ℝ × ℝ => xy.1 + xy.2) := by fun_prop
  have hmk (x : ℝ) : Measurable (Prod.mk x : ℝ → ℝ × ℝ) :=
    measurable_const.prodMk measurable_id
  change Measure.map _ ((ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal p • Measure.dirac (1 : ℝ)).prod (gaussianReal 0 1)) = _
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ hs,
    Measure.map_smul, Measure.map_smul,
    Measure.map_map hs (hmk 0), Measure.map_map hs (hmk 1)]
  change ENNReal.ofReal (1 - p) • Measure.map (fun x => 0 + x) (gaussianReal 0 1) +
    ENNReal.ofReal p • Measure.map (fun x => 1 + x) (gaussianReal 0 1) = _
  rw [gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero 1 one_ne_zero,
    ← withDensity_smul _ (measurable_gaussianPDF 0 1),
    ← withDensity_smul _ (measurable_gaussianPDF 1 1)]
  have hm : Measurable (ENNReal.ofReal (1 - p) • gaussianPDF 0 1) :=
    measurable_const.mul (measurable_gaussianPDF 0 1)
  rw [← withDensity_add_left hm]
  congr 1
  funext t
  change ENNReal.ofReal (1 - p) * gaussianPDF 0 1 t +
    ENNReal.ofReal p * gaussianPDF 1 1 t = _
  have h0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).le
  have h1 := (gaussianPDFReal_pos 1 1 t one_ne_zero).le
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul hp', ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_add (mul_nonneg hp' h0) (mul_nonneg hp.le h1)]
  congr 1
  rw [mix_shift]
  have hpa : 1 - p = p * a := by
    dsimp [p]
    field_simp
    <;> ring
  change (1 - p) * gaussianPDFReal 0 1 t + p *
    (gaussianPDFReal 0 1 t * Real.exp (t - 1 / 2)) =
    (p * gaussianPDFReal 0 1 t) * (a + Real.exp (t - 1 / 2))
  rw [hpa]
  ring

lemma mix_law_finite (a : ℝ) (ha : 0 < a) :
    sumLaw (mixTheta a ha) Set.univ ≠ ∞ := by
  unfold sumLaw bernoulliReal
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]
  simp [Measure.add_apply, Measure.smul_apply]

lemma mix_transfer (ν : Measure ℝ) (h f g L M : ℝ → ℝ)
    (hh : Measurable h) (hh₀ : ∀ t, 0 ≤ h t)
    (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ t, 0 < f t) (hg₀ : ∀ t, 0 < g t)
    (hL : Measurable L) (hM : Measurable M)
    (hfin : (volume.withDensity (fun t => ENNReal.ofReal (f t))) Set.univ ≠ ∞)
    (e₁ : volume.withDensity (fun t => ENNReal.ofReal (f t)) =
      ν.withDensity (fun t => ENNReal.ofReal (h t * Real.exp (L t))))
    (e₂ : volume.withDensity (fun t => ENNReal.ofReal (g t)) =
      ν.withDensity (fun t => ENNReal.ofReal (h t * Real.exp (M t)))) :
    ∀ᵐ t ∂(volume : Measure ℝ), Real.log (f t) - Real.log (g t) = L t - M t := by
  let q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (L t - M t))
  have hq : Measurable q := ENNReal.measurable_ofReal.comp ((hL.sub hM).exp)
  have he : volume.withDensity (fun t => ENNReal.ofReal (f t)) =
      volume.withDensity ((fun t => ENNReal.ofReal (g t)) * q) := by
    rw [withDensity_mul (f := fun t => ENNReal.ofReal (g t)) _
      (ENNReal.measurable_ofReal.comp hg) hq, e₁, e₂,
      ← withDensity_mul (f := fun t => ENNReal.ofReal (h t * Real.exp (M t))) _
        (ENNReal.measurable_ofReal.comp (hh.mul hM.exp)) hq]
    congr 1
    funext t
    change ENNReal.ofReal (h t * Real.exp (L t)) =
      ENNReal.ofReal (h t * Real.exp (M t)) * ENNReal.ofReal (Real.exp (L t - M t))
    rw [← ENNReal.ofReal_mul (mul_nonneg (hh₀ t) (Real.exp_pos _).le), mul_assoc,
      ← Real.exp_add]
    congr 3
    ring
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
  have hae := (withDensity_eq_iff (ENNReal.measurable_ofReal.comp hf).aemeasurable
    ((ENNReal.measurable_ofReal.comp hg).mul hq).aemeasurable hfin).1 he
  filter_upwards [hae] with t ht
  change ENNReal.ofReal (f t) =
    ENNReal.ofReal (g t) * ENNReal.ofReal (Real.exp (L t - M t)) at ht
  rw [← ENNReal.ofReal_mul (hg₀ t).le] at ht
  have hr := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_ofReal (hf₀ t).le,
    ENNReal.toReal_ofReal (mul_nonneg (hg₀ t).le (Real.exp_pos _).le)] at hr
  rw [hr, Real.log_mul (hg₀ t).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma mix_log_independent {n : ℕ} (a c : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hai : Function.Injective a) (b : ℝ)
    (h : ∀ u > 0, (∑ i, c i * Real.log (a i + u)) = b) :
    ∀ i, c i = 0 := by
  classical
  have hd (u : ℝ) (hu : 0 < u) : (∑ i, c i / (a i + u)) = 0 := by
    have d (i : Fin n) : HasDerivAt (fun x => c i * Real.log (a i + x))
        (c i / (a i + u)) u := by
      simpa [div_eq_mul_inv] using
        ((((hasDerivAt_id u).const_add (a i)).log ((add_pos (ha i) hu).ne')).const_mul (c i))
    have ds := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
    have he : (fun _ : ℝ => b) =ᶠ[𝓝 u] (fun x => ∑ i, c i * Real.log (a i + x)) :=
      (show ∀ᶠ x in 𝓝 u, x ∈ Ioi (0 : ℝ) from Ioi_mem_nhds hu).mono (fun x hx => (h x hx).symm)
    exact (ds.congr_of_eventuallyEq he).unique (hasDerivAt_const u b)
  let P : Polynomial ℝ := ∑ i, Polynomial.C (c i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) + Polynomial.X)
  have heval (u : ℝ) : P.eval u =
      ∑ i, c i * ∏ j ∈ Finset.univ.erase i, (a j + u) := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hp : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro u hu
    change 0 < u at hu
    change P.eval u = 0
    rw [heval, ← zero_mul (∏ j, (a j + u)), ← hd u hu, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.prod_erase_mul Finset.univ (fun j => a j + u) hi]
    have hn : a i + u ≠ 0 := by have := ha i; positivity
    field_simp
  intro i
  have hz : (∑ j, c j * ∏ l ∈ Finset.univ.erase j, (a l + -a i)) = 0 := by
    rw [← heval, hp, Polynomial.eval_zero]
  rw [Finset.sum_eq_single i] at hz
  · apply (mul_eq_zero.mp hz).resolve_right
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hjz
    have he : a j = a i := by linarith
    exact (Finset.mem_erase.mp hj).1 (hai he)
  · intro j _ hj
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩)
    ring
  · simp

lemma mix_log_split (a t : ℝ) (ha : 0 < a) :
    Real.log (mixD a t) = Real.log (1 / (a + 1)) +
      Real.log (gaussianPDFReal 0 1 t) + Real.log (a + Real.exp (t - 1 / 2)) := by
  have hp : 0 < 1 / (a + 1) := by positivity
  have hg := gaussianPDFReal_pos 0 1 t one_ne_zero
  have he := add_pos ha (Real.exp_pos (t - 1 / 2))
  unfold mixD
  rw [Real.log_mul (mul_pos hp hg).ne' he.ne', Real.log_mul hp.ne' hg.ne']

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_364549.main := by
  classical
  rintro ⟨k, ν, h, T, η, A, hh, hT, hh₀, hlaw⟩
  let a : Fin (k + 2) → ℝ := fun i => (i.val : ℝ) + 1
  have ha (i : Fin (k + 2)) : 0 < a i := by dsimp [a]; positivity
  have hai : Function.Injective a := by
    intro i j hij
    apply Fin.val_injective
    have e : (i.val : ℝ) = (j.val : ℝ) := by dsimp [a] at hij; linarith
    exact_mod_cast e
  let θ (i : Fin (k + 2)) := mixTheta (a i) (ha i)
  let L (i : Fin (k + 2)) (t : ℝ) := (∑ r, η (θ i) r * T r t) - A (θ i)
  have hL (i : Fin (k + 2)) : Measurable (L i) := by
    unfold L
    fun_prop
  let v (i : Fin (k + 2)) : Fin (k + 1) → ℝ := Fin.cons 1 (η (θ i))
  have hn : ¬ LinearIndependent ℝ v := by
    intro hv
    have hc := hv.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at hc
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c, hc, i₀, hi₀⟩ := hn
  have hcoord (r : Fin (k + 1)) : (∑ i, c i * v i r) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrArg (fun f : Fin (k + 1) → ℝ => f r) hc
  have hc0 : (∑ i, c i) = 0 := by simpa [v] using hcoord 0
  have hcη (r : Fin k) : (∑ i, c i * η (θ i) r) = 0 := by
    simpa [v] using hcoord r.succ
  have he (i : Fin (k + 2)) :
      volume.withDensity (fun t => ENNReal.ofReal (mixD (a i) t)) =
      ν.withDensity (fun t => ENNReal.ofReal (h t * Real.exp (L i t))) := by
    rw [← mix_law (a i) (ha i)]
    exact hlaw (θ i)
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i : Fin (k + 2),
      Real.log (mixD (a i) t) - Real.log (mixD (a 0) t) = L i t - L 0 t := by
    apply ae_all_iff.mpr
    intro i
    apply mix_transfer ν h _ _ _ _ hh hh₀ (mixD_cont _).measurable (mixD_cont _).measurable
      (fun t => mixD_pos _ t (ha i)) (fun t => mixD_pos _ t (ha 0)) (hL i) (hL 0)
    · rw [← mix_law (a i) (ha i)]
      exact mix_law_finite _ (ha i)
    · exact he i
    · exact he 0
  let b : ℝ := -(∑ i, c i * A (θ i))
  have hae : (fun t => ∑ i, c i * Real.log (mixD (a i) t)) =ᵐ[volume] (fun _ => b) := by
    filter_upwards [hdiff] with t ht
    calc
      (∑ i, c i * Real.log (mixD (a i) t)) =
          ∑ i, c i * (Real.log (mixD (a i) t) - Real.log (mixD (a 0) t)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc0, zero_mul, sub_zero]
      _ = ∑ i, c i * (L i t - L 0 t) := Finset.sum_congr rfl fun i _ => by rw [ht i]
      _ = b := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc0, zero_mul, sub_zero]
        dsimp [L, b]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, hcη, zero_mul, Finset.sum_const_zero, zero_sub]
  have hcont : Continuous (fun t => ∑ i, c i * Real.log (mixD (a i) t)) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_const.mul
    exact (mixD_cont _).log (fun t => (mixD_pos _ t (ha i)).ne')
  have hall := Measure.eq_of_ae_eq hae hcont continuous_const
  have hlogs (u : ℝ) (hu : 0 < u) :
      (∑ i, c i * Real.log (a i + u)) = b - ∑ i, c i * Real.log (1 / (a i + 1)) := by
    have eq := congrFun hall (Real.log u + 1 / 2)
    change (∑ i, c i * Real.log (mixD (a i) (Real.log u + 1 / 2))) = b at eq
    simp_rw [mix_log_split _ _ (ha _), add_sub_cancel_right, Real.exp_log hu,
      mul_add, Finset.sum_add_distrib] at eq
    rw [← Finset.sum_mul, hc0, zero_mul, add_zero] at eq
    linarith
  exact hi₀ (mix_log_independent a c ha hai _ hlogs i₀)
