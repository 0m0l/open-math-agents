import OMAStatements.S_mo_486182
import Mathlib
-- Credit: @LordMike

open MeasureTheory ProbabilityTheory

namespace OMA.P486182

/-- The real-coordinate version of the softmax quantity. -/
noncomputable def G {n : ℕ} (y : Fin (n + 1) → ℝ) : ℝ :=
  (Real.exp (y 0 * y 0) * y 0 / ∑ i, Real.exp (y 0 * y i)) ^ 2

lemma G_measurable {n : ℕ} : Measurable (G (n := n)) := by
  unfold G; fun_prop

lemma G_nonneg {n : ℕ} (y : Fin (n + 1) → ℝ) : 0 ≤ G y := by
  unfold G; positivity

lemma G_le {n : ℕ} (y : Fin (n + 1) → ℝ) : G y ≤ y 0 ^ 2 := by
  unfold G
  have hS : Real.exp (y 0 * y 0) ≤ ∑ i, Real.exp (y 0 * y i) :=
    Finset.single_le_sum (f := fun i => Real.exp (y 0 * y i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ 0)
  have hpos : 0 < ∑ i, Real.exp (y 0 * y i) := lt_of_lt_of_le (Real.exp_pos _) hS
  rw [div_pow, div_le_iff₀ (by positivity), mul_pow]
  have h1 : Real.exp (y 0 * y 0) ^ 2 ≤ (∑ i, Real.exp (y 0 * y i)) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hS 2
  nlinarith [sq_nonneg (y 0)]

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma int_single {n : ℕ} (f : ℝ → ℝ) (hf : Integrable f γ) :
    Integrable (fun y : Fin (n + 1) → ℝ => f (y 0)) (Measure.pi fun _ => γ) ∧
    ∫ y, f (y 0) ∂(Measure.pi fun _ : Fin (n + 1) => γ) = ∫ x, f x ∂γ := by
  let F : Fin (n + 1) → ℝ → ℝ := fun l x => if l = 0 then f x else 1
  have hprod : ∀ y : Fin (n + 1) → ℝ, ∏ l, F l (y l) = f (y 0) := by
    intro y
    rw [Fintype.prod_eq_single 0]
    · simp [F]
    · intro l hl; simp [F, hl]
  have hint : ∀ l, Integrable (F l) γ := by
    intro l; by_cases hl : l = 0
    · simpa [F, hl] using hf
    · simp only [F, hl, if_false]; exact integrable_const 1
  refine ⟨?_, ?_⟩
  · have := Integrable.fintype_prod (μ := fun _ => γ) hint
    simpa only [hprod] using this
  · have := integral_fintype_prod_eq_prod (μ := fun _ : Fin (n + 1) => γ) F
    simp only [hprod] at this
    rw [this, Fintype.prod_eq_single 0]
    · simp [F]
    · intro l hl; simp [F, hl]

lemma int_pair {n : ℕ} (f g : ℝ → ℝ) (j : Fin (n + 1)) (hj : j ≠ 0)
    (hf : Integrable f γ) (hg : Integrable g γ) :
    Integrable (fun y : Fin (n + 1) → ℝ => f (y 0) * g (y j)) (Measure.pi fun _ => γ) ∧
    ∫ y, f (y 0) * g (y j) ∂(Measure.pi fun _ : Fin (n + 1) => γ) =
      (∫ x, f x ∂γ) * ∫ x, g x ∂γ := by
  let F : Fin (n + 1) → ℝ → ℝ := fun l x => if l = 0 then f x else if l = j then g x else 1
  have hprod : ∀ y : Fin (n + 1) → ℝ, ∏ l, F l (y l) = f (y 0) * g (y j) := by
    intro y
    rw [Fintype.prod_eq_mul 0 j (Ne.symm hj)]
    · simp [F, hj]
    · intro l hl; simp [F, hl.1, hl.2]
  have hint : ∀ l, Integrable (F l) γ := by
    intro l; by_cases hl : l = 0
    · simpa [F, hl] using hf
    · by_cases hl' : l = j
      · subst hl'; simpa [F, hj] using hg
      · simp only [F, hl, hl', if_false]; exact integrable_const 1
  refine ⟨?_, ?_⟩
  · have := Integrable.fintype_prod (μ := fun _ => γ) hint
    simpa only [hprod] using this
  · have := integral_fintype_prod_eq_prod (μ := fun _ : Fin (n + 1) => γ) F
    simp only [hprod] at this
    rw [this, Fintype.prod_eq_mul 0 j (Ne.symm hj)]
    · simp [F, hj]
    · intro l hl; simp [F, hl.1, hl.2]


/-- The truncated second moment integrand. -/
noncomputable def h0 (a : ℝ) : ℝ → ℝ := (Set.Icc a (a + 1)).indicator (fun t => t ^ 2)

/-- The exponential majorant. -/
noncomputable def kf (a : ℝ) (s : ℝ) : ℝ := Real.exp ((a + 1) * s) + 1

lemma h0_int (a : ℝ) : Integrable (h0 a) γ :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).indicator measurableSet_Icc

lemma kf_int (a : ℝ) : Integrable (kf a) γ :=
  (integrable_exp_mul_gaussianReal (a + 1)).add (integrable_const 1)

lemma kf_integral (a : ℝ) : ∫ x, kf a x ∂γ = Real.exp ((a + 1) ^ 2 / 2) + 1 := by
  unfold kf
  rw [integral_add (integrable_exp_mul_gaussianReal (a + 1)) (integrable_const 1)]
  have : ∫ x, Real.exp ((a + 1) * x) ∂γ = mgf id γ (a + 1) := rfl
  rw [this, mgf_id_gaussianReal]
  simp

lemma pointwise {n : ℕ} (a : ℝ) (ha : 1 ≤ a) (y : Fin (n + 1) → ℝ) :
    h0 a (y 0) - 2 * Real.exp (-a ^ 2) *
      ∑ i : Fin n, h0 a (y 0) * kf a (y i.succ) ≤ G y := by
  by_cases hx : y 0 ∈ Set.Icc a (a + 1)
  · have hh : h0 a (y 0) = y 0 ^ 2 := by simp [h0, Set.indicator_of_mem hx]
    rw [hh, ← Finset.mul_sum]
    unfold G
    rw [Fin.sum_univ_succ]
    set x := y 0 with hxdef
    set u := Real.exp (x * x) with hudef
    set T := ∑ i : Fin n, Real.exp (x * y i.succ) with hTdef
    set K := ∑ i : Fin n, kf a (y i.succ) with hKdef
    set c := Real.exp (-a ^ 2) with hcdef
    have hu : 0 < u := Real.exp_pos _
    have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
    have hx0 : 0 ≤ x := le_trans (by linarith) hx.1
    have huc : 1 ≤ u * c := by
      rw [hudef, hcdef, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [hx.1]
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by unfold kf; positivity
    have hTK : T ≤ K := by
      apply Finset.sum_le_sum
      intro i _
      unfold kf
      rcases le_total 0 (y i.succ) with h | h
      · have : x * y i.succ ≤ (a + 1) * y i.succ := mul_le_mul_of_nonneg_right hx.2 h
        have := Real.exp_le_exp.mpr this
        linarith
      · have : x * y i.succ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 h
        have := Real.exp_le_exp.mpr this
        rw [Real.exp_zero] at this
        have := Real.exp_pos ((a + 1) * y i.succ)
        linarith
    have hTb : T ≤ u * (c * K) := by nlinarith
    have e1 : u * (1 - 2 * c * K) ≤ u - 2 * T := by nlinarith
    have e2 : (u - 2 * T) * (u + T) ^ 2 ≤ u ^ 3 := by
      nlinarith [mul_nonneg hu.le (sq_nonneg T), pow_nonneg hT 3]
    have e3 : u * ((1 - 2 * c * K) * (u + T) ^ 2) ≤ u * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg (u + T))]
    have e4 : (1 - 2 * c * K) * (u + T) ^ 2 ≤ u ^ 2 := le_of_mul_le_mul_left e3 hu
    have hpos : 0 < u + T := by linarith
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e4 (sq_nonneg x)]
  · have hh : h0 a (y 0) = 0 := by simp [h0, Set.indicator_of_notMem hx]
    simp only [hh, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
    exact G_nonneg y

lemma lower (n : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    (∫ x, h0 a x ∂γ) - 2 * Real.exp (-a ^ 2) * (n * ((∫ x, h0 a x ∂γ) * ∫ x, kf a x ∂γ)) ≤
      ∫ y, G y ∂(Measure.pi fun _ : Fin (n + 1) => γ) := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hG : Integrable (G (n := n)) (Measure.pi fun _ : Fin (n + 1) => γ) := by
    refine Integrable.mono' (int_single (n := n) (fun t => t ^ 2) hsq).1
      G_measurable.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg y)]
    exact G_le y
  have hP : ∀ i : Fin n, Integrable (fun y : Fin (n + 1) → ℝ => h0 a (y 0) * kf a (y i.succ))
      (Measure.pi fun _ => γ) ∧
      ∫ y, h0 a (y 0) * kf a (y i.succ) ∂(Measure.pi fun _ : Fin (n + 1) => γ) =
        (∫ x, h0 a x ∂γ) * ∫ x, kf a x ∂γ := fun i =>
    int_pair (h0 a) (kf a) i.succ (Fin.succ_ne_zero i) (h0_int a) (kf_int a)
  have hS := int_single (n := n) (h0 a) (h0_int a)
  have hL : Integrable (fun y : Fin (n + 1) → ℝ => h0 a (y 0) - 2 * Real.exp (-a ^ 2) *
      ∑ i : Fin n, h0 a (y 0) * kf a (y i.succ)) (Measure.pi fun _ => γ) :=
    hS.1.sub ((integrable_finsetSum _ fun i _ => (hP i).1).const_mul _)
  have := integral_mono hL hG (fun y => pointwise a ha y)
  refine le_trans (le_of_eq ?_) this
  rw [integral_sub hS.1 ((integrable_finsetSum _ fun i _ => (hP i).1).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => (hP i).1, hS.2]
  simp only [fun i : Fin n => (hP i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma H_ge (a : ℝ) (ha : 0 ≤ a) :
    a ^ 2 * gaussianPDFReal 0 1 (a + 1) ≤ ∫ x, h0 a x ∂γ := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  unfold h0
  rw [integral_indicator measurableSet_Icc]
  have hmeas : γ.real (Set.Icc a (a + 1)) = ∫ x in Set.Icc a (a + 1), gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _
  have hpdf : gaussianPDFReal 0 1 (a + 1) ≤ γ.real (Set.Icc a (a + 1)) := by
    rw [hmeas]
    have h1 : ∫ x in Set.Icc a (a + 1), gaussianPDFReal 0 1 (a + 1) =
        gaussianPDFReal 0 1 (a + 1) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp
    rw [← h1]
    refine setIntegral_mono_on continuous_const.integrableOn_Icc
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun x hx => ?_
    simp only [gaussianPDFReal_def, NNReal.coe_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := hx.1; have := hx.2
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  calc a ^ 2 * gaussianPDFReal 0 1 (a + 1) ≤ a ^ 2 * γ.real (Set.Icc a (a + 1)) :=
        mul_le_mul_of_nonneg_left hpdf (sq_nonneg a)
    _ = ∫ x in Set.Icc a (a + 1), a ^ 2 ∂γ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Set.Icc a (a + 1), x ^ 2 ∂γ :=
        setIntegral_mono_on (integrable_const _).integrableOn hsq.integrableOn
          measurableSet_Icc fun x hx => by nlinarith [hx.1]

lemma reduce (n : ℕ) :
    ∫ x, OMA.S_mo_486182.softmaxSq (n := n) (1 : Matrix (Fin 1) (Fin 1) ℝ) x
      ∂(Measure.pi fun _ : Fin (n + 1) => multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ∫ y, G y ∂(Measure.pi fun _ : Fin (n + 1) => γ) := by
  have hmp1 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) γ := by
    have := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := 0)
    simpa using this
  have hmp := measurePreserving_pi _ (fun _ : Fin (n + 1) => γ) (fun _ => hmp1)
  have hfun : (fun x => OMA.S_mo_486182.softmaxSq (n := n) (1 : Matrix (Fin 1) (Fin 1) ℝ) x) =
      fun x => G (fun i => x i 0) := by
    funext x
    simp [OMA.S_mo_486182.softmaxSq, G]
  rw [hfun, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    G_measurable.aestronglyMeasurable]

end OMA.P486182

open OMA.P486182 in
theorem OMA.solution : type_of% @OMA.S_mo_486182.main := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos 1 1 Matrix.PosDef.one
  set a : ℝ := 7 + 400 * |C| with ha
  have ha7 : 7 ≤ a := by have := abs_nonneg C; linarith
  set E := Real.exp (a ^ 2 / 2 - a - 1 / 2) with hE
  set n := ⌊E / 8⌋₊ with hn
  have hn1 : (n : ℝ) ≤ E / 8 := Nat.floor_le (by positivity)
  have hn2 : E / 8 ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hlow := lower n a (by linarith)
  have hH := H_ge a (by linarith)
  rw [kf_integral] at hlow
  have hC' := hC n
  rw [reduce] at hC'
  set I := ∫ y, G y ∂(Measure.pi fun _ : Fin (n + 1) => γ) with hI
  set H := ∫ x, h0 a x ∂γ with hHdef
  set c := Real.exp (-a ^ 2) with hc
  set B := Real.exp ((a + 1) ^ 2 / 2) with hB
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hcpos : 0 < c := Real.exp_pos _
  have hcEB : c * E * B = 1 := by
    rw [hc, hE, hB, ← Real.exp_add, ← Real.exp_add,
      show -a ^ 2 + (a ^ 2 / 2 - a - 1 / 2) + (a + 1) ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hcK : 2 * c * n * (B + 1) ≤ 1 / 2 := by
    have h1 : 2 * c * n * (B + 1) ≤ 2 * c * (E / 8) * (2 * B) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * (B + 1) ≤ (E / 8) * (2 * B) :=
        mul_le_mul hn1 (by linarith) (by linarith) (by positivity)
      nlinarith
    nlinarith
  have hp : gaussianPDFReal 0 1 (a + 1) = (√(2 * Real.pi))⁻¹ * Real.exp (-(a + 1) ^ 2 / 2) := by
    simp [gaussianPDFReal_def]
  set Q := Real.exp (-(a + 1) ^ 2 / 2) with hQ
  set s := √(2 * Real.pi) with hs
  have hspos : 0 < s := by positivity
  have hs3 : s ≤ 3 := by
    rw [hs, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith [Real.pi_lt_d2]
  have hEQ : 1 ≤ E ^ 2 * Q := by
    rw [hE, hQ, sq, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  rw [hp] at hH
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hIH : H / 2 ≤ I := by
    have : H * (2 * c * n * (B + 1)) ≤ H * (1 / 2) := mul_le_mul_of_nonneg_left hcK hH0
    nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hup : ((n : ℝ) + 1) ^ 2 * I ≤ C := by
    rw [le_div_iff₀ (by positivity)] at hC'
    linarith
  have hlowI : a ^ 2 / (128 * 3) ≤ ((n : ℝ) + 1) ^ 2 * I := by
    have hsq : (E / 8) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hn2 2
    have step1 : ((n : ℝ) + 1) ^ 2 * (a ^ 2 * (s⁻¹ * Q) / 2) ≤ ((n : ℝ) + 1) ^ 2 * I :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have step2 : (E / 8) ^ 2 * (a ^ 2 * (s⁻¹ * Q) / 2) ≤
        ((n : ℝ) + 1) ^ 2 * (a ^ 2 * (s⁻¹ * Q) / 2) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have step3 : (E / 8) ^ 2 * (a ^ 2 * (s⁻¹ * Q) / 2) = a ^ 2 * (E ^ 2 * Q) / (128 * s) := by
      field_simp
      ring
    have step4 : a ^ 2 / (128 * 3) ≤ a ^ 2 * (E ^ 2 * Q) / (128 * s) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : a ^ 2 * (128 * s) ≤ a ^ 2 * (E ^ 2 * Q) * (128 * 3) := by
        have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith [mul_le_mul_of_nonneg_left hEQ ha2]
      linarith
    linarith
  have hfin : C < a ^ 2 / (128 * 3) := by
    have := le_abs_self C
    have h1 : 7 * a ≤ a ^ 2 := by nlinarith [ha7]
    have : 0 ≤ |C| := abs_nonneg C
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  linarith
