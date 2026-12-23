import OMAStatements.S_mo_383125

open OMA.S_mo_383125 MeasureTheory Matrix

namespace OMA.P_mo_383125

noncomputable def pair {X : Type*} [MeasurableSpace X] [Neg X] (a : X) : Measure X :=
  Measure.dirac a + Measure.dirac (-a)

lemma int_pair {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Neg X]
    (a : X) (f : X → ℝ) : (∫ x, f x ∂pair a) = f a + f (-a) := by
  rw [pair, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

lemma rad_int (f : ℝ → ℝ) : (∫ x, f x ∂rad) = (f 1 + f (-1)) / 2 := by
  change (∫ x, f x ∂(2⁻¹ : ENNReal) • pair (1 : ℝ)) = _
  rw [integral_smul_measure, int_pair]
  norm_num [smul_eq_mul, ENNReal.toReal_inv]
  <;> ring

lemma moment {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i : Fin n)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x i) ∂μ) = (f 1 + f (-1)) / 2 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    h.2 i, rad_int]

lemma corr_prod {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i j : Fin n) :
    corr μ i j = ∫ x, x i * x j ∂μ := by
  have m (k : Fin n) : (∫ x, x k ∂μ) = 0 := by
    simpa using moment h k id measurable_id
  have q (k : Fin n) : (∫ x, x k ^ 2 ∂μ) = 1 := by
    rw [moment h k (fun y => y ^ 2) (by fun_prop)]
    norm_num
  simp [corr, m, q]

lemma ae_sign {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i : Fin n) :
    ∀ᵐ x ∂μ, x i = 1 ∨ x i = -1 := by
  apply ae_of_ae_map (μ := μ) (p := fun y : ℝ => y = 1 ∨ y = -1) (measurable_pi_apply i).aemeasurable
  rw [h.2 i, rad]
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  constructor <;> rw [ae_dirac_iff (by measurability)] <;> simp

lemma triple_bound {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i j k : Fin n) :
    -1 ≤ corr μ i j + corr μ i k + corr μ j k := by
  letI := h.1
  have hi (a b : Fin n) : Integrable (fun x : Fin n → ℝ => x a * x b) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [ae_sign h a, ae_sign h b] with x ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hh : ∀ᵐ x ∂μ, (-1 : ℝ) ≤ x i * x j + x i * x k + x j * x k := by
    filter_upwards [ae_sign h i, ae_sign h j, ae_sign h k] with x ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      norm_num [ha, hb, hc]
  have := integral_mono_ae (integrable_const (-1 : ℝ)) ((hi i j).add (hi i k) |>.add (hi j k)) hh
  simpa [corr_prod h, integral_add, hi, (hi i j).add (hi i k)] using this

lemma fail_large (n : ℕ) (hn : 3 ≤ n) :
    ¬ (∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R → ∃ μ ∈ Pn n rad, corr μ = R) := by
  let A : Matrix (Fin 2) (Fin n) ℝ := fun i j =>
    if i = 0 then (if j.val = 0 then 1 else -1/2)
    else if j.val = 0 then 0 else if j.val = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2
  let R := Aᴴ * A
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hR (p q : Fin n) : R p q = A 0 p * A 0 q + A 1 p * A 1 q := by
    change (Aᴴ * A) p q = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hd : IsCorrMatrix R := by
    refine ⟨posSemidef_conjTranspose_mul_self A, fun j => ?_⟩
    rw [hR]
    by_cases h0 : j.val = 0 <;> by_cases h1 : j.val = 1 <;> simp [A, h0, h1] <;> nlinarith
  intro h
  obtain ⟨μ, hm, he⟩ := h R hd
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hb := triple_bound hm i j k
  rw [he] at hb
  simp only [hR] at hb
  norm_num [A, i, j, k] at hb
  nlinarith

lemma pair_map {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (h : a i = 1 ∨ a i = -1) :
    (pair a).map (fun x => x i) = pair (1 : ℝ) := by
  rw [pair, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_dirac, Measure.map_dirac]
  rcases h with h | h <;> simp [pair, h, add_comm]

noncomputable def mix {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal ((1+r)/4) • pair a + ENNReal.ofReal ((1-r)/4) • pair b

lemma weights (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1) :
    ENNReal.ofReal ((1+r)/4) + ENNReal.ofReal ((1-r)/4) = 2⁻¹ := by
  rw [← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.2])]
  have : (1+r)/4 + (1-r)/4 = (2:ℝ)⁻¹ := by ring
  rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

lemma mix_mem {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) :
    mix a b r ∈ Pn n rad := by
  refine ⟨⟨?_⟩, fun i => ?_⟩
  · simp [mix, pair]
    calc
      _ = (ENNReal.ofReal ((1+r)/4) + ENNReal.ofReal ((1-r)/4)) +
          (ENNReal.ofReal ((1+r)/4) + ENNReal.ofReal ((1-r)/4)) := by ac_rfl
      _ = 1 := by rw [weights r hr]; exact ENNReal.inv_two_add_inv_two
  · rw [mix, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_smul,
      Measure.map_smul, pair_map a i (ha i), pair_map b i (hb i), ← add_smul, weights r hr]
    rfl

lemma int_mix {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ x, f x ∂mix a b r) =
      (1+r)/4 * (f a + f (-a)) + (1-r)/4 * (f b + f (-b)) := by
  have h (c : Fin n → ℝ) : Integrable f (pair c) :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  rw [mix, integral_add_measure ((h a).smul_measure (by simp)) ((h b).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, int_pair, int_pair]
  rw [ENNReal.toReal_ofReal (by linarith [hr.1]), ENNReal.toReal_ofReal (by linarith [hr.2])]
  rfl

lemma small_one (R : Matrix (Fin 1) (Fin 1) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 1 rad, corr μ = R := by
  let a : Fin 1 → ℝ := fun _ => 1
  have hr : (-1 : ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 := by norm_num
  have hm := mix_mem a a 0 hr (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  refine ⟨_, hm, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  rw [corr_prod hm, int_mix a a 0 hr, hR.2]
  norm_num [a]

lemma small_two (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 2 rad, corr μ = R := by
  have hs : R 1 0 = R 0 1 := by simpa using hR.1.1.apply 0 1
  have hp := hR.1.dotProduct_mulVec_nonneg (![1,1] : Fin 2 → ℝ)
  have hn := hR.1.dotProduct_mulVec_nonneg (![1,-1] : Fin 2 → ℝ)
  simp [dotProduct, mulVec, Fin.sum_univ_two, hR.2, hs] at hp hn
  have hr : -1 ≤ R 0 1 ∧ R 0 1 ≤ 1 := by constructor <;> linarith
  let a : Fin 2 → ℝ := ![1,1]
  let b : Fin 2 → ℝ := ![1,-1]
  have hm := mix_mem a b (R 0 1) hr (by intro i; fin_cases i <;> simp [a])
    (by intro i; fin_cases i <;> simp [b])
  refine ⟨_, hm, ?_⟩
  ext i j
  rw [corr_prod hm, int_mix a b (R 0 1) hr]
  fin_cases i <;> fin_cases j <;> simp [a, b, hR.2, hs] <;> ring

end OMA.P_mo_383125

open OMA.P_mo_383125

theorem OMA.solution : type_of% @OMA.S_mo_383125.main := by
  intro n hn
  constructor
  · intro h
    by_contra h'
    exact fail_large n (by omega) h
  · intro h
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · exact small_one
    · exact small_two
