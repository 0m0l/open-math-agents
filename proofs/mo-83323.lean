import OMAStatements.S_mo_83323

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace OMAH

lemma K_even (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) * exp (-b * y ^ 2)
      = b ^ (-((2 * k : ℝ) + 1) / 2) * Gamma (((2 * k : ℝ) + 1) / 2) := by
  have h1 : (fun y : ℝ => y ^ (2 * k) * exp (-b * y ^ 2))
      = fun y => (fun z : ℝ => z ^ ((2 * k : ℕ) : ℝ) * exp (-b * z ^ (2:ℝ))) |y| := by
    funext y
    simp only [rpow_natCast]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, pow_abs, sq_abs, pow_mul]
    rw [abs_of_nonneg (by positivity)]
  rw [h1, integral_comp_abs (f := fun z : ℝ => z ^ ((2 * k : ℕ) : ℝ) * exp (-b * z ^ (2:ℝ))), integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have : (0:ℝ) ≤ ((2*k:ℕ):ℝ) := by positivity
        linarith) hb]
  push_cast
  ring

lemma K_odd (b : ℝ) (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k + 1) * exp (-b * y ^ 2) = 0 := by
  have h := Measure.integral_comp_mul_left (fun y : ℝ => y ^ (2 * k + 1) * exp (-b * y ^ 2)) (-1)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  have : (fun y : ℝ => (-y) ^ (2 * k + 1) * exp (-(b * (-y) ^ 2)))
      = fun y => -(y ^ (2 * k + 1) * exp (-(b * y ^ 2))) := by
    funext y; rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]; ring
  rw [this, integral_neg] at h
  simp only [neg_mul]
  linarith


noncomputable def w (t : ℝ) (n : ℕ) : ℝ := ∫ y, y ^ n * exp (-t * y ^ 2) ∂(gaussianReal 0 1)

lemma w_eq (t : ℝ) (n : ℕ) :
    w t n = (√(2 * π))⁻¹ * ∫ y : ℝ, y ^ n * exp (-(1/2 + t) * y ^ 2) := by
  unfold w
  rw [integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
  congr 1
  funext y
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have : rexp (-y ^ 2 / 2) * rexp (-t * y ^ 2) = rexp (-(1/2 + t) * y ^ 2) := by
    rw [← exp_add]; ring_nf
  rw [← this]; ring

lemma w_odd (t : ℝ) (k : ℕ) : w t (2 * k + 1) = 0 := by
  rw [w_eq, K_odd, mul_zero]

lemma w_even (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    w t (2 * k) = (√(1 + 2 * t))⁻¹ * ((2 * k - 1 : ℕ).doubleFactorial : ℝ) / (1 + 2 * t) ^ k := by
  have hb : (0:ℝ) < 1/2 + t := by linarith
  rw [w_eq, K_even _ hb]
  have e1 : (1/2 + t) ^ (-((2 * k : ℝ) + 1) / 2) = (√(1/2 + t))⁻¹ * ((1/2 + t) ^ k)⁻¹ := by
    rw [show -((2 * k : ℝ) + 1) / 2 = -(1/2) + -(k:ℝ) by ring, rpow_add hb, rpow_neg hb.le,
      rpow_neg hb.le, rpow_natCast, sqrt_eq_rpow]
  have e2 : Gamma (((2 * k : ℝ) + 1) / 2) = ((2 * k - 1 : ℕ).doubleFactorial : ℝ) * √π / (2 ^ k) := by
    rw [← Real.Gamma_nat_add_half]; congr 1; ring
  rw [e1, e2]
  have e3 : √(2 * π) = √2 * √π := by rw [sqrt_mul (by norm_num)]
  have e4 : √(1 + 2 * t) = √2 * √(1/2 + t) := by
    rw [← sqrt_mul (by norm_num)]; congr 1; ring
  have e5 : (1 + 2 * t) ^ k = 2 ^ k * (1/2 + t) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [e3, e4, e5]
  have : 0 < √π := sqrt_pos.mpr pi_pos
  have : 0 < √(1/2 + t) := sqrt_pos.mpr hb
  have : (0:ℝ) < √2 := by positivity
  field_simp

def cnt {d : ℕ} (i j k l m : Fin d) : ℕ :=
  (if i = m then 1 else 0) + (if j = m then 1 else 0) + (if k = m then 1 else 0) +
    (if l = m then 1 else 0)

def ν (u : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else if n = 2 then u else if n = 4 then 3 * u ^ 2 else 0

def δ {d : ℕ} (i j : Fin d) : ℝ := if i = j then 1 else 0

lemma mono_eq {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (i j k l : Fin d) :
    x i * x j * x k * x l * exp (-t * (x ⬝ᵥ x))
      = ∏ m, (x m ^ cnt i j k l m * exp (-t * x m ^ 2)) := by
  rw [Finset.prod_mul_distrib, ← exp_sum]
  congr 1
  · simp only [cnt, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · congr 1
    simp [dotProduct, Finset.mul_sum, sq]

lemma prod_nu {d : ℕ} (u : ℝ) (i j k l : Fin d) :
    ∏ m, ν u (cnt i j k l m) = u ^ 2 * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j, k, l})]
  swap
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    simp [cnt, ν, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    simp_all [Finset.prod_insert, cnt, ν, δ, eq_comm] <;> ring

lemma cnt_le {d : ℕ} (i j k l m : Fin d) : cnt i j k l m ≤ 4 := by
  unfold cnt; split_ifs <;> omega

lemma w_nu (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ 4) :
    w t n = (√(1 + 2 * t))⁻¹ * ν (1 + 2 * t)⁻¹ n := by
  interval_cases n
  · have := w_even t ht 0; norm_num at this; rw [this]; simp [ν]
  · have := w_odd t 0; norm_num at this; rw [this]; simp [ν]
  · have := w_even t ht 1; norm_num at this; rw [this]; simp [ν]; ring
  · have := w_odd t 1; norm_num at this; rw [this]; simp [ν]
  · have := w_even t ht 2; norm_num at this; rw [this]; simp [ν, Nat.doubleFactorial]; ring

lemma mono_int {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (i j k l : Fin d) :
    ∫ x, x i * x j * x k * x l * exp (-t * (x ⬝ᵥ x)) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = ((√(1 + 2 * t))⁻¹) ^ d * ((1 + 2 * t)⁻¹) ^ 2 *
          (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) := by
  simp_rw [mono_eq]
  rw [integral_fintype_prod_eq_prod (f := fun m y => y ^ cnt i j k l m * exp (-t * y ^ 2))]
  have : ∀ m, ∫ y, y ^ cnt i j k l m * exp (-t * y ^ 2) ∂(gaussianReal 0 1)
      = (√(1 + 2 * t))⁻¹ * ν (1 + 2 * t)⁻¹ (cnt i j k l m) := fun m => w_nu t ht _ (cnt_le ..)
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_nu]
  ring

lemma mono_integrable {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (i j k l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x i * x j * x k * x l * exp (-t * (x ⬝ᵥ x)))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  simp_rw [mono_eq]
  apply Integrable.fintype_prod (f := fun m y => y ^ cnt i j k l m * exp (-t * y ^ 2))
  intro m
  have h1 : Integrable (fun y : ℝ => y ^ cnt i j k l m) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((cnt i j k l m : ℕ) : ENNReal)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    refine this.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simp [norm_pow]
  refine h1.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  have : 0 ≤ t * y ^ 2 := by positivity
  linarith

lemma sum_id {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k)
      = A.trace * B.trace + 2 * (A * B).trace := by
  have hB' : ∀ i j, B i j = B j i := fun i j => by
    conv_lhs => rw [← hB]
    rfl
  simp only [δ, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Finset.sum_mul_sum]
  have h1 : ∀ x : Fin d, (∑ x_1, ∑ x_2, if x = x_1 then A x x_1 * B x_2 x_2 else 0)
      = ∑ j, A x x * B j j := fun x => by
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
  have h3 : ∀ x x_1 : Fin d, (∑ x_2, ∑ x_3, if x_1 = x_2 then if x = x_3 then A x x_1 * B x_2 x_3 else 0 else 0)
      = A x x_1 * B x_1 x := fun x x_1 => by
    simp [Finset.sum_ite_eq]
  simp only [h1, h3]
  have h4 : ∑ i : Fin d, ∑ j, A i j * B i j = ∑ i : Fin d, ∑ j, A i j * B j i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB' i j]
  rw [h4]; ring

lemma quad_expand {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (E : ℝ) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * E
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (x i * x j * x k * x l * E) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma exp_int (c : ℝ) (hc : 0 < c) : ∫ t in Ioi (0:ℝ), exp (-t * c) = c⁻¹ := by
  have := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [mul_zero, exp_zero] at this
  rw [show (fun t : ℝ => exp (-t * c)) = fun t => exp (-c * t) by funext t; ring_nf, this]
  field_simp

lemma exp_integrable (c : ℝ) (hc : 0 < c) : IntegrableOn (fun t : ℝ => exp (-t * c)) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  convert this using 3; ring

lemma r_int (r c : ℝ) (hc : 0 ≤ c) (h : c = 0 → r = 0) :
    ∫ t in Ioi (0:ℝ), r * exp (-t * c) = r / c := by
  rcases hc.lt_or_eq with hc | hc
  · rw [integral_const_mul, exp_int c hc, div_eq_mul_inv]
  · subst hc; simp [h rfl]

lemma r_integrable (r c : ℝ) (hc : 0 ≤ c) (h : c = 0 → r = 0) :
    IntegrableOn (fun t : ℝ => r * exp (-t * c)) (Ioi 0) := by
  rcases hc.lt_or_eq with hc | hc
  · exact (exp_integrable c hc).const_mul r
  · subst hc; simp [h rfl]

lemma quad_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ A *ᵥ x| ≤ (∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x) := by
  have hc : ∀ i, x i ^ 2 ≤ x ⬝ᵥ x := fun i => by
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  have hxy : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    have := hc i; have := hc j
    rw [abs_mul]
    nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
  have e : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxy i j) (abs_nonneg _)

lemma sq_integrable {d : ℕ} :
    Integrable (fun x : Fin d → ℝ => x ⬝ᵥ x) (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  simp only [dotProduct]
  refine integrable_finset_sum _ fun i _ => ?_
  have h : Integrable (fun y : ℝ => y * y) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((2 : ℕ) : ENNReal)
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    refine this.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simp [abs_mul, sq]
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i) (f := fun y : ℝ => y * y) h

lemma num_zero {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (h : x ⬝ᵥ x = 0) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) = 0 := by
  rw [dotProduct_self_eq_zero.mp h]; simp

lemma cont_quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ => x ⬝ᵥ A *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]; fun_prop

lemma cont_self {d : ℕ} : Continuous (fun x : Fin d → ℝ => x ⬝ᵥ x) := by
  simp only [dotProduct]; fun_prop

lemma f_integrable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : Fin d → ℝ => |(x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x)| / (x ⬝ᵥ x))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  refine ((sq_integrable (d := d)).const_mul ((∑ i, ∑ j, |A i j|) * (∑ i, ∑ j, |B i j|))).mono'
    (((cont_quad A).mul (cont_quad B)).abs.measurable.div
      (cont_self (d := d)).measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hc : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have ha := quad_bound A x
  have hb := quad_bound B x
  rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg hc]
  rcases hc.lt_or_eq with hc | hc
  · rw [div_le_iff₀ hc, abs_mul]
    have : |x ⬝ᵥ A *ᵥ x| * |x ⬝ᵥ B *ᵥ x| ≤
        ((∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x)) * ((∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x)) :=
      mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    nlinarith
  · rw [← hc]; simp

lemma inner_int {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * exp (-t * (x ⬝ᵥ x))
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = ((√(1 + 2 * t))⁻¹) ^ d * ((1 + 2 * t)⁻¹) ^ 2 *
          (A.trace * B.trace + 2 * (A * B).trace) := by
  have hint : ∀ i j k l : Fin d, Integrable (fun x : Fin d → ℝ =>
      A i j * B k l * (x i * x j * x k * x l * exp (-t * (x ⬝ᵥ x))))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    fun i j k l => (mono_integrable t ht i j k l).const_mul _
  simp_rw [quad_expand]
  rw [← sum_id A B hB, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint i j k l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, integral_finset_sum _ (fun j _ =>
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint i j k l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, integral_finset_sum _ (fun k _ => integrable_finset_sum _ fun l _ => hint i j k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, integral_finset_sum _ (fun l _ => hint i j k l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, mono_int t ht]
  ring

lemma t_int (d : ℕ) :
    ∫ t in Ioi (0:ℝ), ((√(1 + 2 * t))⁻¹) ^ d * ((1 + 2 * t)⁻¹) ^ 2 = 1 / ((d:ℝ) + 2) := by
  have e : EqOn (fun t : ℝ => ((√(1 + 2 * t))⁻¹) ^ d * ((1 + 2 * t)⁻¹) ^ 2)
      (fun t => (1 + 2 * t) ^ (-((d:ℝ) / 2 + 2))) (Ioi 0) := by
    intro t ht
    have hp : (0:ℝ) < 1 + 2 * t := by simp only [mem_Ioi] at ht; linarith
    simp only
    rw [neg_add, rpow_add hp, rpow_neg hp.le, rpow_neg hp.le,
      show (d:ℝ) / 2 = (1/2) * d by ring, rpow_mul hp.le, rpow_natCast, ← sqrt_eq_rpow,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, inv_pow, inv_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi e]
  have hd : (0:ℝ) < (d:ℝ) / 2 + 1 := by positivity
  have key := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t : ℝ => -(1 + 2 * t) ^ (-((d:ℝ) / 2 + 1)) / (2 * ((d:ℝ) / 2 + 1)))
    (g' := fun t : ℝ => (1 + 2 * t) ^ (-((d:ℝ) / 2 + 2))) (a := 0) (l := 0) ?_ ?_ ?_
  · rw [key]; simp; field_simp
  · intro t ht
    have hp : (0:ℝ) < 1 + 2 * t := by simp only [mem_Ici] at ht; linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have h2 := (h1.rpow_const (p := -((d:ℝ) / 2 + 1)) (Or.inl hp.ne')).neg.div_const
      (2 * ((d:ℝ) / 2 + 1))
    refine h2.congr_deriv ?_
    rw [show -((d:ℝ) / 2 + 1) - 1 = -((d:ℝ) / 2 + 2) by ring]
    field_simp
  · intro t ht
    have hp : (0:ℝ) < 1 + 2 * t := by simp only [mem_Ioi] at ht; linarith
    positivity
  · have h1 : Filter.Tendsto (fun t : ℝ => 1 + 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
    have h2 := ((tendsto_rpow_neg_atTop hd).comp h1).neg.div_const (2 * ((d:ℝ) / 2 + 1))
    simpa using h2

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := by
  intro d A B hA hB
  have hc : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hpt : ∀ x : Fin d → ℝ, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x)
      = ∫ t in Ioi (0:ℝ), (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * exp (-t * (x ⬝ᵥ x)) :=
    fun x => (OMAH.r_int _ _ (hc x) (OMAH.num_zero A B x)).symm
  simp_rw [hpt]
  rw [integral_integral_swap ?_]
  · rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => OMAH.inner_int A B hB t (le_of_lt ht)), integral_mul_const, OMAH.t_int]
    ring
  · rw [integrable_prod_iff ?_]
    · refine ⟨ae_of_all _ fun x => OMAH.r_integrable _ _ (hc x) (OMAH.num_zero A B x), ?_⟩
      refine (OMAH.f_integrable A B).congr (ae_of_all _ fun x => ?_)
      simp only [Function.uncurry_apply_pair]
      rw [← OMAH.r_int _ _ (hc x) (fun h => by rw [OMAH.num_zero A B x h, abs_zero])]
      congr 1; funext t
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    · exact Continuous.aestronglyMeasurable
        ((((OMAH.cont_quad A).comp continuous_fst).mul ((OMAH.cont_quad B).comp continuous_fst)).mul
          (Real.continuous_exp.comp ((continuous_snd.neg).mul (OMAH.cont_self.comp continuous_fst))))
