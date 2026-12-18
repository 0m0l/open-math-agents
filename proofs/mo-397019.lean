import OMAStatements.S_mo_397019
import Mathlib

noncomputable section

namespace OMA.P_mo_397019

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_397019

theorem weight_sum (m : ℕ) (δ : ℝ) : ∑ S : Mask m, weight δ S = 1 := by
  have := Finset.sum_pow_mul_eq_add_pow δ (1 - δ) (univ : Finset (Fin m))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  simpa [weight] using this

theorem weight_super (m : ℕ) (δ : ℝ) (T : Mask m) :
    ∑ S : Mask m, (if T ⊆ S then weight δ S else 0) = δ ^ T.card := by
  rw [← sum_filter]
  have hbij : ∑ S ∈ univ.filter (fun S : Mask m => T ⊆ S), weight δ S =
      ∑ U ∈ (univ \ T).powerset, δ ^ T.card * (δ ^ U.card * (1 - δ) ^ ((univ \ T).card - U.card)) := by
    refine Finset.sum_nbij' (fun S => S \ T) (fun U => T ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_powerset]
      exact sdiff_subset_sdiff (subset_univ _) le_rfl
    · intro U hU
      simp
    · intro S hS
      have := (mem_filter.1 hS).2
      simp [union_sdiff_of_subset this]
    · intro U hU
      have hU' : U ⊆ univ \ T := mem_powerset.1 hU
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro hx
        exact ⟨Or.inr hx, (mem_sdiff.1 (hU' hx)).2⟩
    · intro S hS
      have hTS := (mem_filter.1 hS).2
      have hc : (S \ T).card = S.card - T.card := card_sdiff_of_subset hTS
      have hc2 : (univ \ T).card = m - T.card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h1 : T.card ≤ S.card := card_le_card hTS
      have h2 : S.card ≤ m := by
        have := card_le_univ S; rwa [Fintype.card_fin] at this
      rw [hc, hc2, weight, ← mul_assoc, ← pow_add]
      congr 2 <;> omega
  rw [hbij, ← mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp


theorem weight_nonneg {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (S : Mask m) :
    0 ≤ weight δ S := by
  unfold weight
  have : 0 ≤ 1 - δ := by linarith
  positivity

theorem exists_B {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ B : Measure (Mask m), IsProbabilityMeasure B ∧ ∀ S, B.real {S} = weight δ S := by
  refine ⟨∑ S : Mask m, ENNReal.ofReal (weight δ S) • Measure.dirac S, ⟨?_⟩, ?_⟩
  · simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => weight_nonneg hδ hδ1 S), weight_sum]
    simp
  · intro S
    rw [measureReal_def]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton S)]
    rw [Finset.sum_eq_single S]
    · simp [weight_nonneg hδ hδ1 S]
    · intro T _ hT
      simp [Set.indicator_of_notMem (show T ∉ ({S} : Set (Mask m)) from hT)]
    · simp

theorem integral_B {m : ℕ} {δ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S)
    (g : Mask m → E) : ∫ S, g S ∂B = ∑ S, weight δ S • g S := by
  rw [integral_fintype Integrable.of_finite]
  simp [hB]

theorem integral_BP {m : ℕ} {δ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S)
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (F : Row m → E)
    (hFm : StronglyMeasurable F) (hF : ∀ S, Integrable (fun x => F (S, x)) P) :
    ∫ r, F r ∂(B.prod P) = ∑ S, weight δ S • ∫ x, F (S, x) ∂P := by
  have hint : Integrable F (B.prod P) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    exact ⟨ae_of_all _ hF, Integrable.of_finite⟩
  rw [integral_prod F hint, integral_B B hB]

theorem entry_eq {m : ℕ} (δ : ℝ) (S : Mask m) (x : Vec m) (i j : Fin m) :
    entry δ (S, x) i j = (if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0) * (x i * x j) :=
  rfl

theorem entry_cont {m : ℕ} (δ : ℝ) (S : Mask m) (i j : Fin m) :
    Continuous (fun x : Vec m => entry δ (S, x) i j) := by
  unfold entry
  dsimp only
  by_cases h : coords i j ⊆ S
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false, zero_mul]; fun_prop

theorem meas_row {m : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (F : Row m → E) (hF : ∀ S, Continuous (fun x => F (S, x))) : Measurable F :=
  measurable_from_prod_countable_right (fun S => (hF S).measurable)


theorem probe_estimate {m n : ℕ} (δ : ℝ) (H : Mat m) (r : Fin n → Row m) :
    probe H (estimate δ r) = ∑ t, probe H (entry δ (r t)) / (n : ℝ) := by
  unfold probe estimate
  simp only [Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

theorem phase_sum {n : ℕ} (a : Fin n → ℝ) : phase (∑ t, a t) = ∏ t, phase (a t) := by
  unfold phase
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]

theorem probe_cont {m : ℕ} (δ : ℝ) (H : Mat m) (S : Mask m) (c : ℝ) :
    Continuous (fun x : Vec m => phase (probe H (entry δ (S, x)) / c)) := by
  unfold phase probe
  have h : Continuous (fun x : Vec m => ∑ i, ∑ j, H i j * entry δ (S, x) i j) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (entry_cont δ S i j)))
  fun_prop

theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I s

theorem part2 {m n : ℕ} (δ : ℝ) (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (hB : ∀ S, B.real {S} = weight δ S) (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (H : Mat m) :
    (∫ r, phase (probe H (estimate δ r)) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (∑ S : Mask m, (weight δ S : ℂ) * ∫ x, phase (probe H (entry δ (S, x)) / (n : ℝ)) ∂P) ^ n := by
  simp_rw [probe_estimate, phase_sum]
  rw [integral_fintype_prod_eq_prod (fun _ (r : Row m) => phase (probe H (entry δ r) / (n : ℝ)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [integral_BP B hB P _ ?_ ?_]
  · simp [Complex.real_smul]
  · exact (meas_row _ (fun S => probe_cont δ H S _)).stronglyMeasurable
  · intro S
    exact Integrable.of_bound (probe_cont δ H S _).aestronglyMeasurable 1
      (ae_of_all _ (fun x => (norm_phase _).le))


theorem coef_sum {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (T : Mask m) :
    ∑ S : Mask m, weight δ S * (if T ⊆ S then (δ ^ T.card)⁻¹ else 0) = 1 := by
  have e : ∀ S : Mask m, weight δ S * (if T ⊆ S then (δ ^ T.card)⁻¹ else 0) =
      (if T ⊆ S then weight δ S else 0) * (δ ^ T.card)⁻¹ := by
    intro S; split_ifs <;> simp
  simp_rw [e]
  rw [← sum_mul, weight_super, mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')]

theorem integral_eval_comp {m n : ℕ} (μ : Measure (Row m)) [IsProbabilityMeasure μ] (t : Fin n)
    (g : Row m → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ r, g (r t) ∂(Measure.pi fun _ : Fin n => μ) = ∫ r, g r ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n => μ) t
  have := integral_map (μ := Measure.pi fun _ : Fin n => μ) hmp.measurable.aemeasurable
    (f := g) (by rw [hmp.map_eq]; exact hg)
  rw [hmp.map_eq] at this
  exact this.symm

theorem entry_meas {m : ℕ} (δ : ℝ) (i j : Fin m) :
    StronglyMeasurable (fun r : Row m => entry δ r i j) :=
  (meas_row _ (fun S => entry_cont δ S i j)).stronglyMeasurable

theorem part3 {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S) (P : Measure (Vec m))
    [IsProbabilityMeasure P] (i j : Fin m)
    (hij : Integrable (fun x : Vec m => x i * x j) P) :
    (∫ r, estimate δ r i j ∂(Measure.pi fun _ : Fin n => B.prod P)) = ∫ x, x i * x j ∂P := by
  have hslice : ∀ S, Integrable (fun x => entry δ (S, x) i j) P := fun S => by
    simp_rw [entry_eq]; exact hij.const_mul _
  have hint : Integrable (fun r : Row m => entry δ r i j) (B.prod P) :=
    (integrable_prod_iff (entry_meas δ i j).aestronglyMeasurable).2
      ⟨ae_of_all _ hslice, Integrable.of_finite⟩
  have hmean : ∫ r, entry δ r i j ∂(B.prod P) = ∫ x, x i * x j ∂P := by
    rw [integral_BP B hB P _ (entry_meas δ i j) hslice]
    have e : ∀ S : Mask m, weight δ S • ∫ x, entry δ (S, x) i j ∂P =
        (weight δ S * (if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0)) *
          ∫ x, x i * x j ∂P := by
      intro S
      simp_rw [entry_eq]
      rw [integral_const_mul, smul_eq_mul, mul_assoc]
    simp_rw [e]
    rw [← sum_mul, coef_sum hδ, one_mul]
  have hmp := measurePreserving_eval (fun _ : Fin n => B.prod P)
  unfold estimate
  have hint_t : ∀ t, Integrable (fun a : Fin n → Row m => entry δ (a t) i j)
      (Measure.pi fun _ : Fin n => B.prod P) :=
    fun t => ((hmp t).integrable_comp (entry_meas δ i j).aestronglyMeasurable).2 hint
  rw [integral_div, integral_finsetSum _ (fun t _ => hint_t t)]
  simp_rw [integral_eval_comp (B.prod P) _ (fun r => entry δ r i j)
    (entry_meas δ i j).aestronglyMeasurable]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmean]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem gauss_laplace (v : NNReal) (a : ℝ) (ha : 0 ≤ a) :
    ∫ y, Real.exp (-a * y ^ 2) ∂(gaussianReal 0 v) = (Real.sqrt (1 + 2 * (v : ℝ) * a))⁻¹ := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, integral_dirac]
    simp
  · rw [integral_gaussianReal_eq_integral_smul hv]
    have hvpos : (0 : ℝ) < v := by
      have := pos_iff_ne_zero.2 hv
      exact_mod_cast this
    have e : ∀ x : ℝ, gaussianPDFReal 0 v x • Real.exp (-a * x ^ 2) =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(a + 1 / (2 * v)) * x ^ 2) := by
      intro x
      rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_gaussian]
    have hb : 0 < a + 1 / (2 * (v : ℝ)) := by positivity
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
    ring


theorem entry_jj {m : ℕ} (δ : ℝ) (S : Mask m) (x : Vec m) (j : Fin m) :
    entry δ (S, x) j j = if j ∈ S then δ⁻¹ * x j ^ 2 else 0 := by
  rw [entry_eq]
  have hc : coords j j = {j} := by simp [coords]
  simp only [hc, card_singleton, pow_one, singleton_subset_iff]
  split_ifs <;> ring

theorem part5 {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S) (P : Measure (Vec m))
    [IsProbabilityMeasure P] (j : Fin m) (v : NNReal)
    (hv : P.map (fun x => x j) = gaussianReal 0 v) (t : ℝ) (ht : 0 ≤ t) :
    (∫ r, Real.exp (-t * estimate δ r j j) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (1 - δ + δ * (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ∀ r : Fin n → Row m, Real.exp (-t * estimate δ r j j) =
      ∏ s, Real.exp (-t * entry δ (r s) j j / n) := by
    intro r
    rw [← Real.exp_sum]
    congr 1
    unfold estimate
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (fun _ (r : Row m) => Real.exp (-t * entry δ r j j / n))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hcont : ∀ S : Mask m, Continuous (fun x : Vec m => Real.exp (-t * entry δ (S, x) j j / n)) := by
    intro S
    have := entry_cont δ S j j
    fun_prop
  have hmeas : StronglyMeasurable (fun r : Row m => Real.exp (-t * entry δ r j j / n)) :=
    (meas_row _ hcont).stronglyMeasurable
  have hbound : ∀ S x, ‖Real.exp (-t * entry δ (S, x) j j / n)‖ ≤ 1 := by
    intro S x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have he : 0 ≤ entry δ (S, x) j j := by
      rw [entry_jj]
      split_ifs
      · positivity
      · exact le_rfl
    have : 0 ≤ t * entry δ (S, x) j j / n := by positivity
    have e2 : -t * entry δ (S, x) j j / n = -(t * entry δ (S, x) j j / n) := by ring
    rw [e2]; linarith
  rw [integral_BP B hB P _ hmeas (fun S => Integrable.of_bound (hcont S).aestronglyMeasurable 1
    (ae_of_all _ (hbound S)))]
  set G := (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹ with hG
  have hS : ∀ S : Mask m, ∫ x, Real.exp (-t * entry δ (S, x) j j / n) ∂P =
      if j ∈ S then G else 1 := by
    intro S
    simp_rw [entry_jj]
    split_ifs with hj
    · have e3 : ∀ x : Vec m, Real.exp (-t * (δ⁻¹ * x j ^ 2) / n) =
          Real.exp (-(t / (δ * n)) * (x j) ^ 2) := by
        intro x; congr 1; field_simp
      simp_rw [e3]
      have hmj : AEMeasurable (fun x : Vec m => x j) P := (measurable_pi_apply j).aemeasurable
      rw [← integral_map hmj (f := fun y => Real.exp (-(t / (δ * n)) * y ^ 2))
        (by fun_prop), hv, gauss_laplace v _ (by positivity), hG]
      congr 2
      ring
    · simp
  simp_rw [hS, smul_eq_mul]
  have e4 : ∀ S : Mask m, weight δ S * (if j ∈ S then G else 1) =
      (if {j} ⊆ S then weight δ S else 0) * G + (weight δ S - (if {j} ⊆ S then weight δ S else 0)) := by
    intro S
    simp only [singleton_subset_iff]
    split_ifs <;> ring
  simp_rw [e4]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, weight_super, weight_sum, card_singleton, pow_one]
  ring


theorem mean_entry {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S) (P : Measure (Vec m))
    [IsProbabilityMeasure P] (i j : Fin m)
    (hij : Integrable (fun x : Vec m => x i * x j) P) :
    ∫ r, entry δ r i j ∂(B.prod P) = ∫ x, x i * x j ∂P := by
  have hslice : ∀ S, Integrable (fun x => entry δ (S, x) i j) P := fun S => by
    simp_rw [entry_eq]; exact hij.const_mul _
  rw [integral_BP B hB P _ (entry_meas δ i j) hslice]
  have e : ∀ S : Mask m, weight δ S • ∫ x, entry δ (S, x) i j ∂P =
      (weight δ S * (if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0)) *
        ∫ x, x i * x j ∂P := by
    intro S
    simp_rw [entry_eq]
    rw [integral_const_mul, smul_eq_mul, mul_assoc]
  simp_rw [e]
  rw [← sum_mul, coef_sum hδ, one_mul]

theorem coef_le {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (S : Mask m) (i j : Fin m) :
    |(if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0)| ≤ (δ ^ (coords i j).card)⁻¹ := by
  split_ifs
  · rw [abs_of_pos (by positivity)]
  · simp only [abs_zero]; positivity

theorem entry_memLp {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P] (i j : Fin m)
    (h : MemLp (fun x : Vec m => x i * x j) 2 P) :
    MemLp (fun r : Row m => entry δ r i j) 2 (B.prod P) := by
  have hg : MemLp (fun r : Row m => (δ ^ (coords i j).card)⁻¹ * (r.2 i * r.2 j)) 2 (B.prod P) :=
    (h.comp_snd B).const_mul _
  refine hg.of_le (entry_meas δ i j).aestronglyMeasurable (ae_of_all _ (fun r => ?_))
  obtain ⟨S, x⟩ := r
  show ‖(if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0) * (x i * x j)‖ ≤
    ‖(δ ^ (coords i j).card)⁻¹ * (x i * x j)‖
  simp only [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (coef_le hδ S i j).trans (le_abs_self _)

theorem coef_prod {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (A C : Mask m) :
    ∑ S : Mask m, weight δ S * ((if A ⊆ S then (δ ^ A.card)⁻¹ else 0) *
      (if C ⊆ S then (δ ^ C.card)⁻¹ else 0)) = (δ ^ (A ∩ C).card)⁻¹ := by
  have e : ∀ S : Mask m, weight δ S * ((if A ⊆ S then (δ ^ A.card)⁻¹ else 0) *
      (if C ⊆ S then (δ ^ C.card)⁻¹ else 0)) =
      (if A ∪ C ⊆ S then weight δ S else 0) * ((δ ^ A.card)⁻¹ * (δ ^ C.card)⁻¹) := by
    intro S
    by_cases hA : A ⊆ S <;> by_cases hC : C ⊆ S <;> simp [hA, hC, union_subset_iff]
  simp_rw [e]
  rw [← sum_mul, weight_super]
  have hu := card_union_add_card_inter A C
  have hδ0 : δ ≠ 0 := hδ.ne'
  rw [← mul_inv, ← pow_add, ← hu, pow_add]
  field_simp

theorem part4 {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (B : Measure (Mask m))
    [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S) (P : Measure (Vec m))
    [IsProbabilityMeasure P] (i j k l : Fin m)
    (h1 : MemLp (fun x : Vec m => x i * x j) 2 P) (h2 : MemLp (fun x : Vec m => x k * x l) 2 P) :
    covariance (fun r => estimate δ r i j) (fun r => estimate δ r k l)
        (Measure.pi fun _ : Fin n => B.prod P) =
      ((δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i * x j) * (x k * x l) ∂P) -
        (∫ x, x i * x j ∂P) * (∫ x, x k * x l ∂P)) / (n : ℝ) := by
  have hmp := measurePreserving_eval (fun _ : Fin n => B.prod P)
  have m1 := entry_memLp hδ B P i j h1
  have m2 := entry_memLp hδ B P k l h2
  have M1 : ∀ t, MemLp (fun a : Fin n → Row m => entry δ (a t) i j) 2
      (Measure.pi fun _ : Fin n => B.prod P) := fun t => m1.comp_measurePreserving (hmp t)
  have M2 : ∀ t, MemLp (fun a : Fin n → Row m => entry δ (a t) k l) 2
      (Measure.pi fun _ : Fin n => B.prod P) := fun t => m2.comp_measurePreserving (hmp t)
  have hest : ∀ i j : Fin m, (fun r : Fin n → Row m => estimate δ r i j) =
      fun r => (∑ t, entry δ (r t) i j) * (n : ℝ)⁻¹ := by
    intro i j; funext r; unfold estimate; rw [div_eq_mul_inv]
  rw [hest i j, hest k l, covariance_mul_const_left, covariance_mul_const_right,
    covariance_fun_sum_fun_sum M1 M2]
  have hind : iIndepFun (fun t (a : Fin n → Row m) => a t) (Measure.pi fun _ : Fin n => B.prod P) :=
    iIndepFun_pi (μ := fun _ : Fin n => B.prod P) (X := fun _ (r : Row m) => r)
      (fun _ => aemeasurable_id)
  have hoff : ∀ t s : Fin n, t ≠ s →
      cov[fun a : Fin n → Row m => entry δ (a t) i j, fun a => entry δ (a s) k l;
        Measure.pi fun _ : Fin n => B.prod P] = 0 := by
    intro t s hts
    have hi := (hind.indepFun hts).comp (entry_meas δ i j).measurable (entry_meas δ k l).measurable
    exact hi.covariance_eq_zero (M1 t) (M2 s)
  have hdiag : ∀ t : Fin n,
      cov[fun a : Fin n → Row m => entry δ (a t) i j, fun a => entry δ (a t) k l;
        Measure.pi fun _ : Fin n => B.prod P] =
      cov[fun r => entry δ r i j, fun r => entry δ r k l; B.prod P] := by
    intro t
    have := covariance_map_fun (μ := Measure.pi fun _ : Fin n => B.prod P) (Z := Function.eval t)
      (X := fun r : Row m => entry δ r i j) (Y := fun r : Row m => entry δ r k l)
      (by rw [(hmp t).map_eq]; exact (entry_meas δ i j).aestronglyMeasurable)
      (by rw [(hmp t).map_eq]; exact (entry_meas δ k l).aestronglyMeasurable)
      (hmp t).measurable.aemeasurable
    rw [(hmp t).map_eq] at this
    exact this.symm
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_eq_single t
    (fun s _ hst => hoff t s (Ne.symm hst)) (by simp))]
  rw [Finset.sum_congr rfl (fun t _ => hdiag t), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [covariance_eq_sub m1 m2, mean_entry hδ B hB P i j (h1.integrable one_le_two),
    mean_entry hδ B hB P k l (h2.integrable one_le_two)]
  have hprod : Integrable (fun x : Vec m => (x i * x j) * (x k * x l)) P := h1.integrable_mul h2
  have hslice : ∀ S, Integrable (fun x => entry δ (S, x) i j * entry δ (S, x) k l) P := by
    intro S
    simp_rw [entry_eq]
    have := hprod.const_mul ((if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0) *
      (if coords k l ⊆ S then (δ ^ (coords k l).card)⁻¹ else 0))
    refine this.congr (ae_of_all _ (fun x => ?_))
    simp only
    ring
  have hm : StronglyMeasurable (fun r : Row m => entry δ r i j * entry δ r k l) :=
    (entry_meas δ i j).mul (entry_meas δ k l)
  have hEprod : ∫ r, ((fun r => entry δ r i j) * (fun r => entry δ r k l)) r ∂(B.prod P) =
      (δ ^ (coords i j ∩ coords k l).card)⁻¹ * ∫ x, (x i * x j) * (x k * x l) ∂P := by
    simp only [Pi.mul_apply]
    rw [integral_BP B hB P _ hm hslice]
    have e : ∀ S : Mask m, weight δ S • ∫ x, entry δ (S, x) i j * entry δ (S, x) k l ∂P =
        (weight δ S * ((if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0) *
          (if coords k l ⊆ S then (δ ^ (coords k l).card)⁻¹ else 0))) *
          ∫ x, (x i * x j) * (x k * x l) ∂P := by
      intro S
      simp_rw [entry_eq]
      rw [← integral_const_mul, smul_eq_mul, ← integral_const_mul]
      congr 1
      funext x
      ring
    simp_rw [e]
    rw [← sum_mul, coef_prod hδ]
  rw [hEprod]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end OMA.P_mo_397019

end

open MeasureTheory ProbabilityTheory OMA.P_mo_397019 in
theorem OMA.solution : type_of% @OMA.S_mo_397019.main := by
  intro m n hn δ hδ hδ₁
  refine ⟨exists_B hδ hδ₁, ?_⟩
  intro B _ P _ hB
  exact ⟨fun H => part2 δ B hB P H,
    fun i j hij => part3 hn hδ B hB P i j hij,
    fun i j k l h1 h2 => part4 hn hδ B hB P i j k l h1 h2,
    fun j v hv t ht => part5 hn hδ B hB P j v hv t ht⟩
