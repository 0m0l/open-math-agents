import OMAStatements.S_arxiv_2410_18880

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMAAux
open OMA.S_arxiv_2410_18880

instance g1_noAtoms : NullSingletonClass (gaussianReal 0 1) :=
  ⟨fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)⟩

lemma g1_Iio_eq_Ioi : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
  have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
  simp only [neg_zero] at h
  conv_lhs => rw [← h]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x; simp

lemma g1_Ici_eq_Ioi : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) :=
  measure_congr Ioi_ae_eq_Ici.symm

lemma g1_Ici_half : (gaussianReal 0 1).real (Set.Ici 0) = 1/2 := by
  have h := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Ici (a := (0:ℝ)))
  rw [Set.compl_Ici, measureReal_def, measureReal_def (s := Set.Iio 0), g1_Iio_eq_Ioi,
    ← g1_Ici_eq_Ioi, ← measureReal_def] at h
  simp at h; linarith

lemma g1_Iio_half : (gaussianReal 0 1).real (Set.Iio 0) = 1/2 := by
  rw [measureReal_def, g1_Iio_eq_Ioi, ← g1_Ici_eq_Ioi, ← measureReal_def, g1_Ici_half]

lemma integrable_abs_g1 : Integrable (fun u : ℝ => |u|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

lemma integrable_id_g1 : Integrable (fun u : ℝ => u) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)

lemma integral_abs_pos : 0 < ∫ u, |u| ∂(gaussianReal 0 1) := by
  have h0 : 0 ≤ ∫ u, |u| ∂(gaussianReal 0 1) := integral_nonneg (fun _ => abs_nonneg _)
  rcases h0.lt_or_eq with h | h
  · exact h
  exfalso
  rw [eq_comm, integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) integrable_abs_g1] at h
  have h1 : gaussianReal 0 1 {u | |u| ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at h; simpa using h
  have h2 : (Set.univ : Set ℝ) ⊆ {u | |u| ≠ 0} ∪ {0} := by
    intro u _; by_cases hu : u = 0 <;> simp [hu]
  have := (measure_mono (μ := gaussianReal 0 1) h2).trans (measure_union_le _ _)
  have h1' : gaussianReal 0 1 {u | ¬ u = 0} = 0 := by simpa using h1
  simp [h1'] at this


instance gauss_prob (n : ℕ) : IsProbabilityMeasure (gauss n) := by
  unfold gauss; infer_instance

noncomputable def K : ℝ := ∫ u, |u| ∂(gaussianReal 0 1)

def half (b : Bool) : Set ℝ := if b then Set.Ici 0 else Set.Iio 0
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma half_meas (b : Bool) : MeasurableSet (half b) := by
  cases b <;> simp [half, measurableSet_Ici, measurableSet_Iio]

lemma mem_half (b : Bool) (u : ℝ) : u ∈ half b ↔ decide (0 ≤ u) = b := by
  cases b <;> simp [half]

lemma int_half_one (b : Bool) : ∫ u, (half b).indicator (1 : ℝ → ℝ) u ∂(gaussianReal 0 1) = 1/2 := by
  rw [integral_indicator_one (half_meas b)]
  cases b
  · simpa [half] using g1_Iio_half
  · simpa [half] using g1_Ici_half

lemma int_half_id (b : Bool) :
    ∫ u, (half b).indicator (fun u => u) u ∂(gaussianReal 0 1) = sgn b * (K / 2) := by
  have iA := integrable_id_g1.indicator (measurableSet_Ici (a := (0:ℝ)))
  have iB := integrable_id_g1.indicator (measurableSet_Iio (a := (0:ℝ)))
  have h1 : ∫ u, (Set.Ici (0:ℝ)).indicator (fun u => u) u ∂(gaussianReal 0 1)
      + ∫ u, (Set.Iio (0:ℝ)).indicator (fun u => u) u ∂(gaussianReal 0 1) = 0 := by
    rw [← integral_add iA iB]
    have : (fun u : ℝ => (Set.Ici (0:ℝ)).indicator (fun u => u) u
        + (Set.Iio (0:ℝ)).indicator (fun u => u) u) = fun u => u := by
      funext u; by_cases hu : 0 ≤ u
      · simp [Set.indicator, hu, not_lt.mpr hu]
      · simp [Set.indicator, hu, lt_of_not_ge hu]
    rw [this]; exact integral_id_gaussianReal
  have h2 : ∫ u, (Set.Ici (0:ℝ)).indicator (fun u => u) u ∂(gaussianReal 0 1)
      - ∫ u, (Set.Iio (0:ℝ)).indicator (fun u => u) u ∂(gaussianReal 0 1) = K := by
    rw [← integral_sub iA iB]
    have : (fun u : ℝ => (Set.Ici (0:ℝ)).indicator (fun u => u) u
        - (Set.Iio (0:ℝ)).indicator (fun u => u) u) = fun u => |u| := by
      funext u; by_cases hu : 0 ≤ u
      · simp [Set.indicator, hu, not_lt.mpr hu, abs_of_nonneg hu]
      · simp [Set.indicator, hu, lt_of_not_ge hu, abs_of_neg (lt_of_not_ge hu)]
    rw [this]; rfl
  cases b
  · simp only [half, sgn]; simp; linarith
  · simp only [half, sgn]; simp; linarith

noncomputable def fpart {n : ℕ} (b : Fin n → Bool) (i j : Fin n) : ℝ → ℝ :=
  (half (b j)).indicator (fun u => if j = i then u else 1)

lemma int_fpart {n : ℕ} (b : Fin n → Bool) (i j : Fin n) :
    ∫ u, fpart b i j u ∂(gaussianReal 0 1) = if j = i then sgn (b i) * (K / 2) else 1/2 := by
  by_cases hji : j = i
  · subst hji; simp only [fpart, if_true]; exact int_half_id _
  · simp only [fpart, hji, if_false]; exact int_half_one _

lemma integrable_fpart {n : ℕ} (b : Fin n → Bool) (i j : Fin n) :
    Integrable (fpart b i j) (gaussianReal 0 1) := by
  by_cases hji : j = i
  · simp only [fpart, hji, if_true]; exact integrable_id_g1.indicator (half_meas _)
  · simp only [fpart, hji, if_false]
    exact (integrable_const (1:ℝ)).indicator (half_meas _)

lemma prod_fpart {n : ℕ} (b : Fin n → Bool) (i : Fin n) (x : Vec n) :
    ∏ j, fpart b i j (x j) = if (fun j => decide (0 ≤ x j)) = b then x i else 0 := by
  split_ifs with h
  · have : ∀ j, fpart b i j (x j) = if j = i then x i else 1 := by
      intro j
      have hm : x j ∈ half (b j) := (mem_half _ _).2 (congrFun h j)
      simp only [fpart, Set.indicator_of_mem hm]
      split_ifs with hj <;> simp [hj]
    simp [this]
  · obtain ⟨j, hj⟩ : ∃ j, decide (0 ≤ x j) ≠ b j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hm : x j ∉ half (b j) := fun hm => hj ((mem_half _ _).1 hm)
    simp [fpart, Set.indicator_of_notMem hm]

lemma prod_half_const {n : ℕ} (i : Fin n) (a : ℝ) :
    ∏ j : Fin n, (if j = i then a else (1/2 : ℝ)) = a * (1/2) ^ (n - 1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => (1/2:ℝ))]
  · simp [Finset.card_erase_of_mem]
  · intro j hj; simp [Finset.ne_of_mem_erase hj]

def cube (n : ℕ) : Set (Vec n) := {t | ∀ i, t i = 1 ∨ t i = -1}

lemma cube_symm (n : ℕ) : Symmetric (cube n) := by
  intro t ht i
  rcases ht i with h | h <;> simp [h]

lemma fw_cube (n : ℕ) (hn : 1 ≤ n) : ENNReal.ofReal K ≤ focusedWidth (cube n) := by
  unfold focusedWidth
  refine le_iInf fun ⟨S, _, hS⟩ => ?_
  have tv_mem : ∀ b : Fin n → Bool, (fun i => sgn (b i)) ∈ cube n := by
    intro b i; cases h : b i <;> simp [sgn, h]
  choose sf hsfS hsf using fun b : Fin n → Bool => hS _ (tv_mem b)
  let F : Vec n → ℝ := fun x => ∑ b, ∑ i, sf b i * ∏ j, fpart b i j (x j)
  have hF : ∀ x, F x = dot x (sf (fun j => decide (0 ≤ x j))) := by
    intro x
    simp only [F, prod_fpart, dot]
    rw [Finset.sum_eq_single (fun j => decide (0 ≤ x j))]
    · simp [mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hFi : Integrable F (gauss n) := by
    refine integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ => ?_
    exact (Integrable.fintype_prod (fun j => integrable_fpart b i j)).const_mul _
  have hint : ∫ x, F x ∂(gauss n) = K / 2 * (1/2) ^ (n - 1) *
      ∑ b : Fin n → Bool, dot (fun i => sgn (b i)) (sf b) := by
    simp only [F, gauss]
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (fun j => integrable_fpart b i j)).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (fun j => integrable_fpart b i j)).const_mul _]
    simp only [dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
    simp only [int_fpart]
    rw [prod_half_const]; ring
  have hsum : (2:ℝ) ^ n ≤ ∑ b : Fin n → Bool, dot (fun i => sgn (b i)) (sf b) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsf b)
    simpa using this
  have hK : 0 ≤ K := integral_nonneg (fun _ => abs_nonneg _)
  have hval : K ≤ ∫ x, F x ∂(gauss n) := by
    rw [hint]
    have h2 : (1/2:ℝ) ^ (n-1) * 2 ^ n = 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
    calc K = K / 2 * ((1/2:ℝ) ^ (n-1) * 2 ^ n) := by rw [h2]; ring
      _ ≤ K / 2 * ((1/2:ℝ) ^ (n-1) * ∑ b : Fin n → Bool, dot (fun i => sgn (b i)) (sf b)) := by
          gcongr
      _ = _ := by ring
  calc ENNReal.ofReal K ≤ ENNReal.ofReal (∫ x, |F x| ∂(gauss n)) := by
        apply ENNReal.ofReal_le_ofReal
        exact hval.trans (integral_mono hFi hFi.abs (fun x => le_abs_self _))
    _ = ∫⁻ x, ENNReal.ofReal |F x| ∂(gauss n) :=
        ofReal_integral_eq_lintegral_ofReal hFi.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ width S := by
        unfold width
        refine lintegral_mono fun x => ?_
        rw [hF x]
        exact le_iSup_of_le (⟨_, hsfS _⟩ : S) le_rfl

lemma bdd_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (p : ℝ≥0∞) : MemLp f p μ :=
  (memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using hC x)).mono_exponent le_top

lemma mean_cos (a : ℝ) :
    ∫ u, Real.cos (a * u) ∂(gaussianReal 0 1) = Real.exp (-(a^2/2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (a * x * Complex.I)) (gaussianReal 0 1) := by
    refine (memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)).integrable le_top
    rw [show (a:ℂ) * x * Complex.I = ((a * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 := integral_re hi
  rw [h] at h2
  have h3 : ∀ x : ℝ, RCLike.re (Complex.exp (a * x * Complex.I)) = Real.cos (a * x) := by
    intro x
    rw [show (a:ℂ) * x * Complex.I = ((a * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  simp only [h3] at h2
  rw [h2]
  rw [show (a:ℂ) * (0:ℝ) * Complex.I - ((1:NNReal):ℝ) * (a:ℂ) ^ 2 / 2 = ((-(a^2/2) : ℝ) : ℂ) by
    push_cast; ring]
  exact Complex.exp_ofReal_re _

lemma cos_shift (θ t : ℝ) (ht : t = 1 ∨ t = -1) :
    Real.cos (θ + Real.pi * t) = - Real.cos θ := by
  rcases ht with rfl | rfl
  · simp [Real.cos_add_pi]
  · simp [← sub_eq_add_neg, Real.cos_sub_pi]

lemma detect (n : ℕ) (hn1 : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (hn : 40 ≤ n * Real.exp (-(Real.pi^2/r^2))) : detectable (cube n) r := by
  set a := Real.pi / r with ha
  let Y : Fin n → Vec n → ℝ := fun i x => Real.cos (a * x i)
  let S : Vec n → ℝ := fun x => ∑ i, Y i x
  set E := Real.exp (-(a^2/2)) with hE
  set m := (n:ℝ) * E with hm_def
  have hEpos : 0 < E := Real.exp_pos _
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hm : 0 < m := mul_pos hnpos hEpos
  have hE2 : E ^ 2 = Real.exp (-(Real.pi^2/r^2)) := by
    rw [hE, ← Real.exp_nat_mul, ha, div_pow]; congr 1; push_cast; ring
  have hmeas : ∀ i, Measurable (Y i) := fun i => by fun_prop
  have hmemY : ∀ i, MemLp (Y i) 2 (gauss n) := fun i =>
    bdd_memLp (hmeas i) 1 (fun x => Real.abs_cos_le_one _) 2
  have hSmeas : Measurable S := by fun_prop
  have hmemS : MemLp S 2 (gauss n) := by
    refine bdd_memLp hSmeas n (fun x => ?_) 2
    calc |S x| ≤ ∑ i, |Y i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
      _ = n := by simp
  have hEY : ∀ i, ∫ x, Y i x ∂(gauss n) = E := by
    intro i
    have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
      (f := fun u => Real.cos (a*u)) (by fun_prop)
    simp only [gauss, Y]; rw [this, mean_cos]
  have hES : ∫ x, S x ∂(gauss n) = m := by
    simp only [S]
    rw [integral_finsetSum _ (fun i _ => (hmemY i).integrable one_le_two)]
    simp [hEY, hm_def]
  have hvar : variance S (gauss n) ≤ n := by
    have hind : iIndepFun Y (gauss n) :=
      iIndepFun_pi (X := fun _ u => Real.cos (a*u)) (fun _ => by fun_prop)
    have : S = fun x => ∑ i, Y i x := rfl
    rw [this, variance_fun_sum hmemY]
    calc ∑ i, ∑ j, cov[Y i, Y j; gauss n] = ∑ i, Var[Y i; gauss n] := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · exact covariance_self (hmeas i).aemeasurable
          · intro j _ hji
            exact (hind.indepFun (Ne.symm hji)).covariance_eq_zero (hmemY i) (hmemY j)
          · simp
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := variance_le_sq_of_bounded (μ := gauss n) (a := -1) (b := 1) (X := Y i)
            (ae_of_all _ fun x => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
            (hmeas i).aemeasurable
          norm_num at this; exact this
      _ = n := by simp
  have hcheb := meas_ge_le_variance_div_sq hmemS (c := m/2) (by positivity)
  rw [hES] at hcheb
  have hbound : variance S (gauss n) / (m/2)^2 ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]
    have : (m/2)^2 = n * (n * E^2) / 4 := by rw [hm_def]; ring
    rw [this, hE2]
    have h40 : (n:ℝ) * 40 ≤ n * (n * Real.exp (-(Real.pi^2/r^2))) :=
      mul_le_mul_of_nonneg_left hn hnpos.le
    nlinarith
  have hcheb' : gauss n {x | m/2 ≤ |S x - m|} ≤ ENNReal.ofReal (1/10) :=
    hcheb.trans (ENNReal.ofReal_le_ofReal hbound)
  let A : Set (Vec n) := {x | m/2 ≤ S x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hSmeas
  refine ⟨A, hA, ?_, ?_⟩
  · have hc : gauss n Aᶜ ≤ ENNReal.ofReal (1/10) := by
      refine (measure_mono fun x hx => ?_).trans hcheb'
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      rw [abs_sub_comm]; exact le_abs.mpr (Or.inl (by linarith))
    have h1 := measure_add_measure_compl (μ := gauss n) hA
    rw [measure_univ] at h1
    have h2 : ENNReal.ofReal (9/10) + ENNReal.ofReal (1/10) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h3 : ENNReal.ofReal (9/10) + ENNReal.ofReal (1/10) ≤ gauss n A + ENNReal.ofReal (1/10) := by
      rw [h2, ← h1]; gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  · refine (measure_mono fun x hx => ?_).trans hcheb'
    obtain ⟨t, ht, hx⟩ := hx
    simp only [A, Set.mem_ofPred_eq, S, Y] at hx ⊢
    have : ∀ i, Real.cos (a * (x + r • t) i) = - Real.cos (a * x i) := by
      intro i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
        show a * r = Real.pi by rw [ha]; field_simp]
      exact cos_shift _ _ (ht i)
    simp only [this, Finset.sum_neg_distrib] at hx
    exact le_abs.mpr (Or.inr (by linarith))

lemma radius_cube_le (n : ℕ) (hn1 : 1 ≤ n) (R : ℝ) (hR : 0 < R)
    (hn : 40 ≤ n * Real.exp (-(Real.pi^2/R^2))) :
    radius (cube n) ≤ ENNReal.ofReal R := by
  unfold radius
  refine iSup_le fun ⟨r, hr0, hnd⟩ => ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra h
  push Not at h
  apply hnd
  apply detect n hn1 r hr0
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have : Real.pi^2/r^2 ≤ Real.pi^2/R^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  linarith

end OMAAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_18880.main) := by
  rintro ⟨c, hc, h⟩
  have hK : 0 < OMAAux.K := OMAAux.integral_abs_pos
  set R := c * OMAAux.K / 2 with hR
  have hRpos : 0 < R := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (40 * Real.exp (Real.pi^2/R^2) + 1)
  have hn1 : 1 ≤ n := by
    have : (0:ℝ) < 40 * Real.exp (Real.pi^2/R^2) := by positivity
    exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have h40 : 40 ≤ (n:ℝ) * Real.exp (-(Real.pi^2/R^2)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
  have h1 := h n (OMAAux.cube n) (OMAAux.cube_symm n)
  have h2 := OMAAux.fw_cube n hn1
  have h3 := OMAAux.radius_cube_le n hn1 R hRpos h40
  have h4 : ENNReal.ofReal c * ENNReal.ofReal OMAAux.K ≤ ENNReal.ofReal R :=
    (mul_le_mul_right h2 _).trans (h1.trans h3)
  rw [← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff hRpos.le] at h4
  have : 0 < c * OMAAux.K := mul_pos hc hK
  linarith
