import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical

namespace LargeValUS

/-! ## Part 2: Weighted L² MVT (`mvt_l2`) -/


noncomputable def f0 : ℝ → ℂ := fun x => ((Real.exp (-|x|) : ℝ) : ℂ)

lemma f0_cont : Continuous f0 := by unfold f0; fun_prop

lemma f0_Ioi (x : ℝ) (hx : 0 < x) : f0 x = Complex.exp ((-1 : ℂ) * x) := by
  simp [f0, abs_of_pos hx, Complex.ofReal_exp]

lemma f0_Iic (x : ℝ) (hx : x ≤ 0) : f0 x = Complex.exp ((1 : ℂ) * x) := by
  simp [f0, abs_of_nonpos hx, Complex.ofReal_exp]

lemma f0_integrable : Integrable f0 := by
  have h1 : IntegrableOn f0 (Ioi 0) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Ioi x hx).symm) measurableSet_Ioi
  have h2 : IntegrableOn f0 (Iic 0) := by
    have := integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Iic x hx).symm) measurableSet_Iic
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma one_add_ne (c : ℝ) : (1 : ℂ) + c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_ne (c : ℝ) : (1 : ℂ) - c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma f0_fourier (ξ : ℝ) : 𝓕 f0 ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f0 v with hg
  have hg_int : Integrable g := by
    refine f0_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Continuous.smul (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) f0_cont).aestronglyMeasurable
    · simp only [hg, smul_eq_mul, norm_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int, compl_Ioi]
  set c : ℝ := 2 * Real.pi * ξ with hc
  have e1 : ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), Complex.exp ((-1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Ioi v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  have e2 : ∫ v in Iic (0 : ℝ), g v = ∫ v in Iic (0 : ℝ), Complex.exp ((1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Iic v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  rw [e1, e2, integral_exp_mul_complex_Ioi (by simp) 0, integral_exp_mul_complex_Iic (by simp) 0]
  have h1 := one_add_ne c
  have h2 := one_sub_ne c
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by intro h; apply h1; linear_combination -h
  have hden : ((1 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)
  have hden' : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have hcc : ((2 / (1 + c ^ 2) : ℝ) : ℂ) = 2 / (1 + (c : ℂ) ^ 2) := by push_cast; ring
  rw [hcc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (c : ℂ) ^ 2) * Complex.I_sq

lemma f0_fourier_integrable : Integrable (𝓕 f0) := by
  have h : Integrable fun ξ : ℝ => ((2 * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0))
    exact (this.const_mul 2).ofReal
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  rw [f0_fourier]; push_cast; ring

theorem cauchy_integral (x : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ = Real.pi * Real.exp (-|x|) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [f0_fourier, smul_eq_mul] at hinv
  set G : ℝ → ℂ := fun t => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ with hG
  have hsub : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * -x) * I) *
      ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) = fun v => 2 * G (2 * Real.pi * v) := by
    funext v; simp only [hG]; push_cast; ring_nf
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left G (2 * Real.pi)] at hinv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi))] at hinv
  have hf0 : f0 x = ((Real.exp (-|x|) : ℝ) : ℂ) := rfl
  rw [hf0, Complex.real_smul] at hinv
  have : (2 : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  calc ∫ t, G t = (Real.pi : ℂ) * (2 * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, G t)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ), this,
          mul_inv_cancel₀ (by exact_mod_cast hpi.ne'), one_mul]
    _ = _ := by rw [hinv]

lemma cauchy_integral_scaled (T x : ℝ) (hT : 0 < T) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ =
      (T : ℂ) * Real.pi * Real.exp (-(T * |x|)) := by
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => Complex.exp (↑(u * (T * x)) * I) * ((1 + u ^ 2 : ℝ) : ℂ)⁻¹) T⁻¹
  have hsimp : (fun t : ℝ => Complex.exp (↑(T⁻¹ * t * (T * x)) * I) *
      ((1 + (T⁻¹ * t) ^ 2 : ℝ) : ℂ)⁻¹) =
      fun t : ℝ => Complex.exp (↑(t * x) * I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ := by
    funext t
    have h1 : T⁻¹ * t * (T * x) = t * x := by field_simp
    have h2 : T⁻¹ * t = t / T := by ring
    rw [h1, h2]
  rw [hsimp] at hsub
  rw [hsub, inv_inv, abs_of_pos hT, cauchy_integral (T * x), abs_mul, abs_of_pos hT,
    Complex.real_smul]
  push_cast; ring

lemma cpow_conv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hmp.le]
  have he : (Real.log m : ℂ) * -(1 + Complex.I * t) =
      (-(Real.log m : ℝ) : ℂ) + ↑(-(t * Real.log m)) * I := by push_cast; ring
  rw [he, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hmp, Complex.ofReal_inv]

lemma log_dist_ge {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {m n : ℕ}
    (hm1 : A ≤ m) (hm2 : (m : ℝ) ≤ B) (hn1 : A ≤ n) (hn2 : (n : ℝ) ≤ B) :
    |(n : ℝ) - m| / B ≤ |Real.log n - Real.log m| := by
  wlog hmn : (m : ℝ) ≤ n generalizing m n
  · push_neg at hmn
    have := this hn1 hn2 hm1 hm2 hmn.le
    rwa [abs_sub_comm (m : ℝ) n, abs_sub_comm (Real.log m) (Real.log n)] at this
  rw [abs_of_nonneg (sub_nonneg.2 hmn)]
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_le : Real.log m ≤ Real.log n := Real.log_le_log hm0 hmn
  rw [abs_of_nonneg (sub_nonneg.2 hlog_le)]
  have h1 : ((n : ℝ) - m) / (n : ℝ) ≤ Real.log ((n : ℝ) / m) := by
    have hinv := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / n by positivity)
    have hneg : -Real.log ((m : ℝ) / n) = Real.log ((n : ℝ) / m) := by
      rw [Real.log_div hm0.ne' hn0.ne', Real.log_div hn0.ne' hm0.ne']; ring
    have hsub : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
    linarith
  rw [Real.log_div hn0.ne' hm0.ne'] at h1
  calc ((n : ℝ) - m) / B
      ≤ ((n : ℝ) - m) / (n : ℝ) := by gcongr
    _ ≤ Real.log n - Real.log m := h1

lemma geom_exp_sum (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(α * k)) ≤ 1 + 1 / α := by
  have hr_nn : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hterm : ∀ k ∈ Finset.range N, Real.exp (-(α * k)) = (Real.exp (-α)) ^ k := by
    intro k _; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hr_lt.ne]
  have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
  have hle : ((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1) ≤ 1 / (1 - Real.exp (-α)) := by
    have heq : ((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1) =
        (1 - (Real.exp (-α)) ^ N) / (1 - Real.exp (-α)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    have : 0 ≤ (Real.exp (-α)) ^ N := pow_nonneg hr_nn N
    gcongr; linarith
  refine hle.trans ?_
  have hexp : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hinv : Real.exp (-α) ≤ 1 / (1 + α) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp
  have h1sub : α / (1 + α) ≤ 1 - Real.exp (-α) := by
    have : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-α))
      ≤ 1 / (α / (1 + α)) := one_div_le_one_div_of_le (by positivity) h1sub
    _ = 1 + 1 / α := by field_simp; ring

lemma exp_abs_sub_sum (I : Finset ℕ) (m : ℕ) (α : ℝ) (hα : 0 < α) :
    ∑ n ∈ I, Real.exp (-(α * |(n : ℝ) - m|)) ≤ 2 * (1 + 1 / α) := by
  set I1 := I.filter (fun n => m ≤ n)
  set I2 := I.filter (fun n => n < m)
  have hdisj : Disjoint I1 I2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => not_lt.2 h1 h2
  have hunion : I = I1 ∪ I2 := by
    ext n; simp only [I1, I2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn; rcases le_or_gt m n with h | h; exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  rw [hunion, Finset.sum_union hdisj]
  set N := (I.sup id) + m + 1
  have h1 : ∑ n ∈ I1, Real.exp (-(α * |(n : ℝ) - m|)) ≤ ∑ k ∈ Finset.range N, Real.exp (-(α * k)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := I1.image (fun n : ℕ => n - m))
      (t := Finset.range N) (f := fun k : ℕ => Real.exp (-(α * (k : ℝ)))) ?_ (fun _ _ _ => (Real.exp_pos _).le))
    · rw [Finset.sum_image]
      · refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
        have hmn : m ≤ n := (Finset.mem_filter.1 hn).2
        have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
        rw [abs_of_nonneg (sub_nonneg.2 hmnR), Nat.cast_sub hmn]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : m ≤ a := (Finset.mem_filter.1 ha).2
        have hb' : m ≤ b := (Finset.mem_filter.1 hb).2
        omega
    · intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) (Finset.mem_filter.1 hn).1
      omega
  have h2 : ∑ n ∈ I2, Real.exp (-(α * |(n : ℝ) - m|)) ≤ ∑ k ∈ Finset.range N, Real.exp (-(α * k)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := I2.image (fun n : ℕ => m - n))
      (t := Finset.range N) (f := fun k : ℕ => Real.exp (-(α * (k : ℝ)))) ?_ (fun _ _ _ => (Real.exp_pos _).le))
    · rw [Finset.sum_image]
      · refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
        have hnm : n < m := (Finset.mem_filter.1 hn).2
        have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hnmR), Nat.cast_sub hnm.le]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : a < m := (Finset.mem_filter.1 ha).2
        have hb' : b < m := (Finset.mem_filter.1 hb).2
        omega
    · intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]; omega
  linarith [geom_exp_sum α hα N]

/-- Weighted `L²` Mean Value Theorem for Dirichlet polynomials on `I ⊆ [A, B]`. -/
theorem mvt_l2 (J : Finset ℕ) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hI : ∀ m ∈ J, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) (c : ℕ → ℂ) :
    ∫ t in (-T)..T, ‖∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      16 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hIpos : ∀ m ∈ J, 0 < m := fun m hm => by
    have : (0 : ℝ) < m := lt_of_lt_of_le hA (hI m hm).1
    exact_mod_cast this
  set D : ℝ → ℂ := fun t => ∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hDdef
  set w : ℝ → ℝ := fun t => (1 + (t / T) ^ 2)⁻¹ with hwdef
  have hw_nn : ∀ t, 0 ≤ w t := fun t => by positivity
  have hw_ge : ∀ t ∈ Set.Ioc (-T) T, (1 : ℝ) / 2 ≤ w t := by
    intro t ht
    have ht2 : (t / T) ^ 2 ≤ 1 := by
      have : |t / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT, div_le_one hT, abs_le]; exact ⟨ht.1.le, ht.2⟩
      nlinarith [sq_abs (t / T), abs_nonneg (t / T)]
    rw [hwdef, one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have hD_cont : Continuous D := by
    apply continuous_finset_sum
    intro m hm
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := funext (cpow_conv m (hIpos m hm))
    rw [this]; fun_prop
  set Mbd : ℝ := ∑ n ∈ J, ‖c n‖ / (n : ℝ)
  have hD_bd : ∀ t : ℝ, ‖D t‖ ≤ Mbd := fun t => by
    calc ‖D t‖ ≤ ∑ n ∈ J, ‖c n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
      _ = Mbd := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [cpow_conv n (hIpos n hn), norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            norm_inv, Complex.norm_natCast, div_eq_mul_inv]
  have hw_cont : Continuous w :=
    Continuous.inv₀ (continuous_const.add ((continuous_id.div_const T).pow 2)) (fun t => by positivity)
  have hw_int : Integrable w := by
    simpa [hwdef, div_eq_inv_mul] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT.ne')
  have hwD_int : Integrable (fun t => w t * ‖D t‖ ^ 2) := by
    refine (hw_int.const_mul (Mbd ^ 2)).mono'
      ((hw_cont.mul (hD_cont.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (sq_nonneg _)), mul_comm (w t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD_bd t) 2) (hw_nn t)
  have hstep1 : ∫ t in (-T)..T, ‖D t‖ ^ 2 ≤ 2 * ∫ t : ℝ, w t * ‖D t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h1 : ∫ t in Set.Ioc (-T) T, ‖D t‖ ^ 2 ≤ ∫ t in Set.Ioc (-T) T, 2 * (w t * ‖D t‖ ^ 2) := by
      refine setIntegral_mono_on ((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hwD_int.const_mul 2).integrableOn) measurableSet_Ioc fun t ht => ?_
      have := hw_ge t ht; nlinarith [sq_nonneg ‖D t‖]
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact setIntegral_le_integral hwD_int (Filter.Eventually.of_forall fun t =>
      mul_nonneg (hw_nn t) (sq_nonneg _))
  have hexpand : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ J, ∑ n ∈ J, (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
        ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|))) := by
    have hofR : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) = ∫ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun t => w t * ‖D t‖ ^ 2)).symm
    rw [hofR]
    have hpt : ∀ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ J, ∑ n ∈ J, (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
          (Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by
      intro t
      have hD_eq : D t = ∑ m ∈ J, (c m * (m : ℂ)⁻¹) * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := by
        refine Finset.sum_congr rfl fun m hm => ?_; rw [cpow_conv m (hIpos m hm)]; ring
      have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = D t * starRingEnd ℂ (D t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm, hD_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_mul, map_inv₀, Complex.conj_natCast, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (↑(-(t * Real.log n)) * Complex.I) = ↑(t * Real.log n) * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj]
      have hexp_mul : Complex.exp (↑(-(t * Real.log m)) * Complex.I) * Complex.exp (↑(t * Real.log n) * Complex.I) =
          Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hwC : (w t : ℂ) = ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ := by simp [hwdef]
      rw [hwC]
      calc ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ *
            (c m * (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) *
              (starRingEnd ℂ (c n) * (n : ℂ)⁻¹ * Complex.exp (↑(t * Real.log n) * Complex.I)))
          = (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
              ((Complex.exp (↑(-(t * Real.log m)) * Complex.I) * Complex.exp (↑(t * Real.log n) * Complex.I)) *
                ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = _ := by rw [hexp_mul]
    simp_rw [hpt]
    have hterm_int : ∀ m ∈ J, ∀ n ∈ J,
        Integrable (fun t : ℝ => (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
          (Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹)) := by
      intro m _ n _
      refine Integrable.const_mul ?_ _
      have hce : Continuous (fun t : ℝ => Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I)) := by fun_prop
      have hinv_cont : Continuous (fun t : ℝ => ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) :=
        Continuous.inv₀ (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_id.div_const T).pow 2)))
          (fun t => by exact_mod_cast (by positivity : (1 + (t / T) ^ 2 : ℝ) ≠ 0))
      refine hw_int.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (hce.mul hinv_cont).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
    rw [integral_finset_sum J fun m hm => integrable_finset_sum J (hterm_int m hm)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum J (hterm_int m hm)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, cauchy_integral_scaled T (Real.log n - Real.log m) hT]
  -- AM-GM on |c m / m| * |c n / n| ≤ (1/2) (|c m|^2 / m^2 + |c n|^2 / n^2)
  have hstep2 : ∫ t : ℝ, w t * ‖D t‖ ^ 2 ≤
      Real.pi * T * ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * (2 * (1 + B / T)) := by
    have hnn : 0 ≤ ∫ t : ℝ, w t * ‖D t‖ ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hw_nn t) (sq_nonneg _)
    have hnorm_sum : ∫ t : ℝ, w t * ‖D t‖ ^ 2 ≤
        Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
          ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
            Real.exp (-(T / B * |(n : ℝ) - m|)) := by
      calc ∫ t : ℝ, w t * ‖D t‖ ^ 2
          = ‖((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ ≤ ∑ m ∈ J, ∑ n ∈ J,
              ‖(c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
                ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))‖ := by
            rw [hexpand]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
        _ ≤ ∑ m ∈ J, ∑ n ∈ J,
              Real.pi * T * (((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                Real.exp (-(T / B * |(n : ℝ) - m|))) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hm1, hm2⟩ := hI m hm
            obtain ⟨hn1, hn2⟩ := hI n hn
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hT.le, Real.norm_of_nonneg Real.pi_pos.le,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hamgm : ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) ≤
                (‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2 := by
              have hsq : 0 ≤ (‖c m‖ / (m : ℝ) - ‖c n‖ / (n : ℝ)) ^ 2 := sq_nonneg _
              have he1 : ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) = (‖c m‖ / (m : ℝ)) * (‖c n‖ / (n : ℝ)) := by ring
              have he2 : ‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2 =
                  (‖c m‖ / (m : ℝ)) ^ 2 + (‖c n‖ / (n : ℝ)) ^ 2 := by ring
              rw [he1, he2]; nlinarith
            have hexp_le : Real.exp (-(T * |Real.log n - Real.log m|)) ≤
                Real.exp (-(T / B * |(n : ℝ) - m|)) := by
              apply Real.exp_le_exp.2
              have hld := log_dist_ge hA hB hm1 hm2 hn1 hn2
              have : T / B * |(n : ℝ) - m| = T * (|(n : ℝ) - m| / B) := by ring
              rw [this]; nlinarith
            calc ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) *
                  (T * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))
                ≤ ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                    (T * Real.pi * Real.exp (-(T / B * |(n : ℝ) - m|))) := by gcongr
              _ = Real.pi * T * (((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                    Real.exp (-(T / B * |(n : ℝ) - m|))) := by ring
        _ = Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
              ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                Real.exp (-(T / B * |(n : ℝ) - m|)) := by simp_rw [← Finset.mul_sum]
    refine hnorm_sum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsym : ∑ m ∈ J, ∑ n ∈ J,
        ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
          Real.exp (-(T / B * |(n : ℝ) - m|)) =
        ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * ∑ n ∈ J, Real.exp (-(T / B * |(n : ℝ) - m|)) := by
      have hsp : ∀ m ∈ J, ∀ n ∈ J,
          ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
            Real.exp (-(T / B * |(n : ℝ) - m|)) =
          (1 / 2) * (‖c m‖ ^ 2 / (m : ℝ) ^ 2 * Real.exp (-(T / B * |(n : ℝ) - m|))) +
          (1 / 2) * (‖c n‖ ^ 2 / (n : ℝ) ^ 2 * Real.exp (-(T / B * |(m : ℝ) - n|))) := by
        intro m _ n _; rw [abs_sub_comm (m : ℝ) n]; ring
      rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hsp m hm n hn]
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := J) (t := J) (f := fun m n =>
        (1 / 2) * (‖c n‖ ^ 2 / (n : ℝ) ^ 2 * Real.exp (-(T / B * |(m : ℝ) - n|))))]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hsym]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := exp_abs_sub_sum J m (T / B) (by positivity)
    have h2 : 1 / (T / B) = B / T := by field_simp
    rwa [h2] at h1
  have hpi4 : Real.pi ≤ 4 := by have := Real.pi_lt_four; linarith
  have hsum_nn : 0 ≤ ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ∫ t in (-T)..T, ‖D t‖ ^ 2
      ≤ 2 * (Real.pi * T * ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * (2 * (1 + B / T))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
    _ = 4 * Real.pi * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_mul]; field_simp; ring
    _ ≤ 4 * 4 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by gcongr
    _ = 16 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by ring



lemma prime_tuple_card_le_factorial (P_sub : Finset ℕ) (hP : ∀ p ∈ P_sub, p.Prime)
    (ℓ d : ℕ) :
    (((Finset.univ : Finset (Fin ℓ → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d)).card : ℝ) ≤
      (ℓ.factorial : ℝ) := by
  classical
  set S := (Finset.univ : Finset (Fin ℓ → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d)
  by_cases hne : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hprod₀ : ∏ i, (π₀ i : ℕ) = d := (Finset.mem_filter.1 hπ₀).2
    -- Every π ∈ S has List.ofFn (fun i => (π i : ℕ)) ~ List.ofFn (fun i => (π₀ i : ℕ))
    -- hence ∃ σ : Equiv.Perm (Fin ℓ), π = π₀ ∘ σ
    have hex_perm : ∀ π ∈ S, ∃ σ : Equiv.Perm (Fin ℓ), π = π₀ ∘ σ := by
      intro π hπ
      have hprod : ∏ i, (π i : ℕ) = d := (Finset.mem_filter.1 hπ).2
      have hperm : List.Perm (List.ofFn (fun i => (π i : ℕ))) (List.ofFn (fun i => (π₀ i : ℕ))) := by
        have h1 : List.Perm (List.ofFn (fun i => (π i : ℕ))) d.primeFactorsList :=
          Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact hprod)
            (fun p hp => by rcases List.mem_ofFn.1 hp with ⟨i, rfl⟩; exact hP _ (π i).2)
        have h2 : List.Perm (List.ofFn (fun i => (π₀ i : ℕ))) d.primeFactorsList :=
          Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact hprod₀)
            (fun p hp => by rcases List.mem_ofFn.1 hp with ⟨i, rfl⟩; exact hP _ (π₀ i).2)
        exact h1.trans h2.symm
      -- Lift List.Perm on Fin ℓ → ℕ to Equiv.Perm (Fin ℓ)
      have hcount_sub : ∀ (x : P_sub) (l : List P_sub),
          List.count (x : ℕ) (l.map Subtype.val) = List.count x l := by
        intro x l
        induction l with
        | nil => simp
        | cons b t ih =>
          simp only [List.map_cons, List.count_cons, ih]
          by_cases h : b = x
          · subst h; simp
          · have hne : (b : ℕ) ≠ (x : ℕ) := fun heq => h (Subtype.ext heq)
            simp [h, hne]
      have hperm_sub : List.Perm (List.ofFn π) (List.ofFn π₀) := by
        rw [List.perm_iff_count]
        intro x
        have hc := List.perm_iff_count.1 hperm (x : ℕ)
        have hcnt : ∀ f : Fin ℓ → P_sub,
            List.count x (List.ofFn f) = List.count (x : ℕ) (List.ofFn (fun i => (f i : ℕ))) := by
          intro f
          rw [show List.ofFn (fun i => (f i : ℕ)) = (List.ofFn f).map Subtype.val by
                rw [List.map_ofFn]; rfl,
              hcount_sub x (List.ofFn f)]
        rw [hcnt π, hcnt π₀]; exact hc
      have hlift : ∀ {n : ℕ} (f g : Fin n → P_sub),
          List.Perm (List.ofFn f) (List.ofFn g) → ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
        intro n
        induction n with
        | zero => intro f g _; exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
        | succ n ih =>
          intro f g hp
          have hmem : f 0 ∈ List.ofFn g := hp.subset (by rw [List.ofFn_succ]; exact List.mem_cons_self ..)
          rcases List.mem_ofFn.1 hmem with ⟨j, hj⟩
          let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
          have hτ0 : g (τ 0) = f 0 := by simp [τ, hj]
          have hcount_τ : ∀ (a : Fin (n + 1)) (l : List (Fin (n + 1))),
              List.count (τ a) (l.map τ) = List.count a l := by
            intro a l
            induction l with
            | nil => simp
            | cons b t ih2 =>
              simp only [List.map_cons, List.count_cons, ih2]
              by_cases h : b = a
              · subst h; simp
              · have hne : τ b ≠ τ a := fun heq => h (τ.injective heq)
                simp [h, hne]
          have hperm_τ : List.Perm (List.ofFn (g ∘ τ)) (List.ofFn g) := by
            rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
            refine List.Perm.map g ?_
            rw [List.perm_iff_count]
            intro k
            have h1 : List.count k ((List.finRange (n + 1)).map τ) =
                List.count (τ.symm k) (List.finRange (n + 1)) := by
              have hinv : k = τ (τ.symm k) := (τ.apply_symm_apply k).symm
              conv_lhs => rw [hinv]
              exact hcount_τ (τ.symm k) (List.finRange (n + 1))
            rw [h1, List.count_finRange, List.count_finRange]
          have hp2 : List.Perm (List.ofFn f) (List.ofFn (g ∘ τ)) := hp.trans hperm_τ.symm
          rw [List.ofFn_succ, List.ofFn_succ] at hp2
          simp only [Function.comp_apply, hτ0] at hp2
          have htail : List.Perm (List.ofFn (fun i : Fin n => f i.succ))
              (List.ofFn (fun i : Fin n => g (τ i.succ))) := List.Perm.cons_inv hp2
          obtain ⟨σ', hσ'⟩ := ih _ _ htail
          let σ_ext : Equiv.Perm (Fin (n + 1)) :=
            { toFun := Fin.cases 0 (fun i => (σ' i).succ)
              invFun := Fin.cases 0 (fun i => (σ'.symm i).succ)
              left_inv := fun i => Fin.cases (by simp) (fun k => by simp) i
              right_inv := fun i => Fin.cases (by simp) (fun k => by simp) i }
          refine ⟨σ_ext.trans τ, fun i => ?_⟩
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [σ_ext, hτ0]
          · simp [σ_ext, hσ' k]
      obtain ⟨σ, hσ⟩ := hlift π π₀ hperm_sub
      exact ⟨σ, funext hσ⟩
    have hsub : S ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => π₀ ∘ σ) := by
      intro π hπ
      rcases hex_perm π hπ with ⟨σ, rfl⟩
      exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩
    have hcard : S.card ≤ ℓ.factorial := by
      calc S.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => π₀ ∘ σ)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin ℓ))).card := Finset.card_image_le
        _ = ℓ.factorial := by simp [Fintype.card_perm]
    exact_mod_cast hcard
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- 1D Sobolev–Gallagher inequality on a unit interval `[t - 1/2, t + 1/2]`. -/
lemma sobolev_unit {D D' : ℝ → ℂ} (hderiv : ∀ x : ℝ, HasDerivAt D (D' x) x)
    (hD_cont : Continuous D) (hD'_cont : Continuous D') (t : ℝ) :
    ‖D t‖ ^ 2 ≤
      2 * (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D u‖ ^ 2) +
      2 * (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D' u‖ ^ 2) := by
  set a := t - 1 / 2
  set b := t + 1 / 2
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hlen : b - a = 1 := by simp only [a, b]; ring
  have hcs : (∫ u in a..b, ‖D' u‖) ^ 2 ≤ ∫ u in a..b, ‖D' u‖ ^ 2 := by
    set m := ∫ u in a..b, ‖D' u‖
    have hnn : 0 ≤ ∫ u in a..b, (‖D' u‖ - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
    have hexp : ∫ u in a..b, (‖D' u‖ - m) ^ 2 =
        (∫ u in a..b, ‖D' u‖ ^ 2) - 2 * m * (∫ u in a..b, ‖D' u‖) + m ^ 2 * (b - a) := by
      have hi1 : IntervalIntegrable (fun u => ‖D' u‖ ^ 2) volume a b := (hD'_cont.norm.pow 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun u => 2 * m * ‖D' u‖) volume a b := (continuous_const.mul hD'_cont.norm).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun _ => m ^ 2) volume a b := intervalIntegrable_const
      have hsub : (fun u => (‖D' u‖ - m) ^ 2) = fun u => (‖D' u‖ ^ 2 - 2 * m * ‖D' u‖) + m ^ 2 := by
        funext u; ring
      rw [hsub, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
    rw [hexp, hlen, mul_one] at hnn
    nlinarith
  have hpt : ∀ u ∈ Set.Icc a b, ‖D t‖ ^ 2 ≤ 2 * ‖D u‖ ^ 2 + 2 * (∫ x in a..b, ‖D' x‖) ^ 2 := by
    intro u hu
    have hftc : ∫ x in u..t, D' x = D t - D u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hD'_cont.intervalIntegrable u t)
    have hdiff : ‖D t - D u‖ ≤ ∫ x in a..b, ‖D' x‖ := by
      rw [← hftc]
      rcases le_total u t with hut | htu
      · calc ‖∫ x in u..t, D' x‖ ≤ ∫ x in u..t, ‖D' x‖ :=
              intervalIntegral.norm_integral_le_integral_norm hut
          _ ≤ ∫ x in a..b, ‖D' x‖ := by
              rw [intervalIntegral.integral_of_le hut, intervalIntegral.integral_of_le hab]
              exact MeasureTheory.setIntegral_mono_set (hD'_cont.norm.integrableOn_Ioc)
                (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (Filter.Eventually.of_forall fun x hx => ⟨lt_of_le_of_lt hu.1 hx.1, hx.2.trans (by simp only [b]; linarith)⟩)
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ x in t..u, D' x‖ ≤ ∫ x in t..u, ‖D' x‖ :=
              intervalIntegral.norm_integral_le_integral_norm htu
          _ ≤ ∫ x in a..b, ‖D' x‖ := by
              rw [intervalIntegral.integral_of_le htu, intervalIntegral.integral_of_le hab]
              exact MeasureTheory.setIntegral_mono_set (hD'_cont.norm.integrableOn_Ioc)
                (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (Filter.Eventually.of_forall fun x hx => ⟨lt_of_le_of_lt (by simp only [a]; linarith) hx.1, hx.2.trans hu.2⟩)
    have htri : ‖D t‖ ≤ ‖D u‖ + ∫ x in a..b, ‖D' x‖ := by
      have := norm_le_norm_sub_add (D t) (D u); linarith
    nlinarith [sq_nonneg (‖D u‖ - ∫ x in a..b, ‖D' x‖), norm_nonneg (D t)]
  have hint_const : ∫ _u in a..b, ‖D t‖ ^ 2 = ‖D t‖ ^ 2 := by
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
  have hint_rhs : ∫ u in a..b, (2 * ‖D u‖ ^ 2 + 2 * (∫ x in a..b, ‖D' x‖) ^ 2) =
      2 * (∫ u in a..b, ‖D u‖ ^ 2) + 2 * (∫ x in a..b, ‖D' x‖) ^ 2 := by
    have hi1 : IntervalIntegrable (fun u => 2 * ‖D u‖ ^ 2) volume a b :=
      (continuous_const.mul (hD_cont.norm.pow 2)).intervalIntegrable a b
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
  have hi_rhs : IntervalIntegrable (fun u => 2 * ‖D u‖ ^ 2 + 2 * (∫ x in a..b, ‖D' x‖) ^ 2) volume a b :=
    ((continuous_const.mul (hD_cont.norm.pow 2)).add continuous_const).intervalIntegrable a b
  have hle := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume)) hi_rhs hpt
  rw [hint_const, hint_rhs] at hle
  linarith

/-- Discrete weighted `L²` MVT for 1-well-spaced `𝒯 ⊆ [-T, T]`. -/
lemma discrete_mvt_l2 (J : Finset ℕ) (A B T : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hI : ∀ m ∈ J, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) (c : ℕ → ℂ)
    (𝒯 : Finset ℝ) (h𝒯_sub : ∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T)
    (h𝒯_ws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯, ‖∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      32 * (T + 1 + B) * (1 + (Real.log B) ^ 2) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hIpos : ∀ m ∈ J, 0 < m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by linarith) (hI m hm).1
    exact_mod_cast this
  let D : ℝ → ℂ := fun t => ∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t))
  let D' : ℝ → ℂ := fun t => ∑ n ∈ J, (-Complex.I * Real.log (n : ℝ) * c n) * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hD_deriv : ∀ t : ℝ, HasDerivAt D (D' t) t := by
    intro t
    have hterm : ∀ n ∈ J, HasDerivAt (fun s : ℝ => c n * (n : ℂ) ^ (-(1 + Complex.I * s)))
        ((-Complex.I * Real.log (n : ℝ) * c n) * (n : ℂ) ^ (-(1 + Complex.I * t))) t := by
      intro n hn
      have hconv : (fun s : ℝ => c n * (n : ℂ) ^ (-(1 + Complex.I * s))) =
          fun s => c n * ((n : ℂ)⁻¹ * Complex.exp (↑(-(s * Real.log n)) * Complex.I)) := by
        funext s; rw [cpow_conv n (hIpos n hn)]
      rw [hconv]
      have h1 : HasDerivAt (fun s : ℝ => (↑(-(s * Real.log (n : ℝ))) : ℂ) * Complex.I)
          ((↑(-Real.log (n : ℝ)) : ℂ) * Complex.I) t := by
        have hr : HasDerivAt (fun s : ℝ => -(s * Real.log (n : ℝ))) (-Real.log (n : ℝ)) t := by
          rw [show (-Real.log (n : ℝ)) = -(1 * Real.log (n : ℝ)) by ring]
          exact ((hasDerivAt_id' t).mul_const (Real.log (n : ℝ))).neg
        exact (hr.ofReal_comp).mul_const Complex.I
      have h2 := (h1.cexp.const_mul (n : ℂ)⁻¹).const_mul (c n)
      have hval : c n * ((n : ℂ)⁻¹ * (Complex.exp ((↑(-(t * Real.log (n : ℝ))) : ℂ) * Complex.I) *
          ((↑(-Real.log (n : ℝ)) : ℂ) * Complex.I))) =
          -Complex.I * Real.log (n : ℝ) * c n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
        rw [cpow_conv n (hIpos n hn)]; push_cast; ring
      rw [← hval]; exact h2
    exact HasDerivAt.fun_sum hterm
  have hcont_dp : ∀ a : ℕ → ℂ, Continuous (fun t : ℝ => ∑ n ∈ J, a n * (n : ℂ) ^ (-(1 + Complex.I * t))) := by
    intro a; apply continuous_finset_sum; intro n hn
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (n : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (n : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log n)) * Complex.I) := funext (cpow_conv n (hIpos n hn))
    rw [this]; fun_prop
  have hD_cont : Continuous D := hcont_dp c
  have hD'_cont : Continuous D' := hcont_dp (fun n => -Complex.I * Real.log (n : ℝ) * c n)
  have hdisj : (𝒯 : Set ℝ).PairwiseDisjoint (fun t => Set.Ioo (t - 1 / 2) (t + 1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    have hgap := h𝒯_ws t₁ ht₁ t₂ ht₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hgap; linarith [hx1.2, hx2.1]
    · rw [abs_of_pos (sub_pos.2 hgt)] at hgap; linarith [hx2.2, hx1.1]
  have hsum_int : ∀ (g : ℝ → ℝ), Continuous g → (∀ x, 0 ≤ g x) →
      ∑ t ∈ 𝒯, ∫ u in (t - 1 / 2)..(t + 1 / 2), g u ≤ ∫ u in (-(T + 1))..(T + 1), g u := by
    intro g hg_cont hg_nn
    have h1 : ∑ t ∈ 𝒯, ∫ u in (t - 1 / 2)..(t + 1 / 2), g u =
        ∑ t ∈ 𝒯, ∫ u in Set.Ioo (t - 1 / 2) (t + 1 / 2), g u := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [h1, ← MeasureTheory.integral_biUnion_finset 𝒯 (fun _ _ => measurableSet_Ioo) hdisj
      (fun t _ => hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_mono_set hg_cont.continuousOn.integrableOn_Icc
      (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall ?_)
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨t, ht⟩
    rcases Set.mem_iUnion.1 ht with ⟨ht, hx1, hx2⟩
    have htT := h𝒯_sub t ht
    exact ⟨by linarith [htT.1], by linarith [htT.2]⟩
  have hsob_sum : ∑ t ∈ 𝒯, ‖D t‖ ^ 2 ≤
      2 * (∫ u in (-(T + 1))..(T + 1), ‖D u‖ ^ 2) + 2 * (∫ u in (-(T + 1))..(T + 1), ‖D' u‖ ^ 2) := by
    calc ∑ t ∈ 𝒯, ‖D t‖ ^ 2
        ≤ ∑ t ∈ 𝒯, (2 * (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D u‖ ^ 2) +
            2 * (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D' u‖ ^ 2)) :=
          Finset.sum_le_sum fun t _ => sobolev_unit hD_deriv hD_cont hD'_cont t
      _ = 2 * (∑ t ∈ 𝒯, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D u‖ ^ 2) +
          2 * (∑ t ∈ 𝒯, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖D' u‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∫ u in (-(T + 1))..(T + 1), ‖D u‖ ^ 2) +
          2 * (∫ u in (-(T + 1))..(T + 1), ‖D' u‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsum_int _ (hD_cont.norm.pow 2) fun _ => sq_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left (hsum_int _ (hD'_cont.norm.pow 2) fun _ => sq_nonneg _) (by norm_num))
  have hmvt1 := mvt_l2 J A B (T + 1) (by linarith) (by linarith) (by linarith) hI c
  have hmvt2 := mvt_l2 J A B (T + 1) (by linarith) (by linarith) (by linarith) hI
    (fun n => -Complex.I * Real.log (n : ℝ) * c n)
  have hsum_c' : ∑ n ∈ J, ‖-Complex.I * Real.log (n : ℝ) * c n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (Real.log B) ^ 2 * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hlog_le : Real.log (n : ℝ) ≤ Real.log B := Real.log_le_log (by exact_mod_cast hIpos n hn) (hI n hn).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (le_trans hA (hI n hn).1)
    have hnorm : ‖-Complex.I * Real.log (n : ℝ) * c n‖ = Real.log (n : ℝ) * ‖c n‖ := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    rw [hnorm, mul_pow, show (Real.log B) ^ 2 * (‖c n‖ ^ 2 / (n : ℝ) ^ 2) = (Real.log B) ^ 2 * ‖c n‖ ^ 2 / (n : ℝ) ^ 2 by ring]
    gcongr
  calc ∑ t ∈ 𝒯, ‖D t‖ ^ 2
      ≤ 2 * (16 * (T + 1 + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2) +
        2 * (16 * (T + 1 + B) * ((Real.log B) ^ 2 * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2)) := by
        have h2 : ∫ u in (-(T + 1))..(T + 1), ‖D' u‖ ^ 2 ≤
            16 * (T + 1 + B) * ((Real.log B) ^ 2 * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2) :=
          hmvt2.trans (mul_le_mul_of_nonneg_left hsum_c' (by positivity))
        linarith
    _ = 32 * (T + 1 + B) * (1 + (Real.log B) ^ 2) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by ring

/-- Discrete `2k`-th moment of a prime Dirichlet polynomial `Q(t)` supported on `P_sub ⊆ [Y₁, 2 Y₁]`. -/
lemma prime_pow_discrete_moment {T Y₁ : ℝ} (hT : 1 ≤ T) (hY₁ : 2 ≤ Y₁) {k : ℕ} (hk : 1 ≤ k)
    (P_sub : Finset ℕ) (hP_prime : ∀ p ∈ P_sub, p.Prime)
    (hP_range : ∀ p ∈ P_sub, Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁)
    (f : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (𝒯 : Finset ℝ) (h𝒯_sub : ∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T)
    (h𝒯_ws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    ∑ t ∈ 𝒯, ‖∑ p ∈ P_sub, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ^ (2 * k) ≤
      32 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (2 : ℝ) ^ k *
        ((T + 1) / Y₁ ^ k + (2 : ℝ) ^ k) := by
  set A : ℝ := Y₁ ^ k
  set B : ℝ := (2 * Y₁) ^ k
  set D := Finset.Icc ⌈A⌉₊ ⌊B⌋₊
  let a : ℕ → ℂ := fun d =>
    ∑ π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d),
      ∏ i, f (π i).1
  have hpi_mem : ∀ π : Fin k → P_sub, ∏ i, (π i : ℕ) ∈ D := by
    intro π; set d := ∏ i, (π i : ℕ)
    have hd_lo : A ≤ (d : ℝ) := by
      have : (d : ℝ) = ∏ i : Fin k, ((π i : ℕ) : ℝ) := by simp only [d, Nat.cast_prod]
      rw [this]; calc Y₁ ^ k = ∏ _i : Fin k, Y₁ := by simp
        _ ≤ ∏ i : Fin k, ((π i : ℕ) : ℝ) := Finset.prod_le_prod (fun _ _ => by linarith) (fun i _ => (hP_range _ (π i).2).1)
    have hd_hi : (d : ℝ) ≤ B := by
      have : (d : ℝ) = ∏ i : Fin k, ((π i : ℕ) : ℝ) := by simp only [d, Nat.cast_prod]
      rw [this]; calc ∏ i : Fin k, ((π i : ℕ) : ℝ) ≤ ∏ _i : Fin k, (2 * Y₁) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => (hP_range _ (π i).2).2)
        _ = (2 * Y₁) ^ k := by simp
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hd_lo, (Nat.le_floor_iff (by positivity)).2 hd_hi⟩
  have hQ_pow : ∀ t : ℝ,
      (∑ p ∈ P_sub, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ k =
      ∑ d ∈ D, a d * (d : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have h1 : (∑ p ∈ P_sub, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ k =
        ∏ _i : Fin k, ∑ p : P_sub, f p.1 * (p.1 : ℂ) ^ (-(1 + Complex.I * t)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_coe_sort P_sub]
    rw [h1, Fintype.prod_sum]
    have hterm : ∀ π : Fin k → P_sub,
        ∏ i : Fin k, (f (π i).1 * ((π i).1 : ℂ) ^ (-(1 + Complex.I * t))) =
        (∏ i : Fin k, f (π i).1) * ((∏ i : Fin k, (π i : ℕ) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      intro π; rw [Finset.prod_mul_distrib]; congr 1
      have hcp : ∀ s : Finset (Fin k),
          ∏ i ∈ s, ((π i : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
          ((∏ i ∈ s, (π i : ℕ) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih, Nat.cast_mul]
          have h1 : (((π i : ℕ) : ℂ)) = (((π i : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          have h2 : (((∏ x ∈ s, (π x : ℕ) : ℕ) : ℂ)) = (((∏ x ∈ s, (π x : ℕ) : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, h2, ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact hcp Finset.univ
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Fin k → P_sub => ∏ i, (π i : ℕ)) (fun π _ => hpi_mem π)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.1 hπ).2]
  have ha_le : ∀ d, ‖a d‖ ≤ (k.factorial : ℝ) := by
    intro d
    calc ‖a d‖ ≤ ∑ π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d),
            ‖∏ i, f (π i).1‖ := norm_sum_le _ _
      _ ≤ ∑ _π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d), (1 : ℝ) :=
            Finset.sum_le_sum fun π _ => by rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hf _)
      _ = (((Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d)).card : ℝ) := by simp
      _ ≤ (k.factorial : ℝ) := prime_tuple_card_le_factorial P_sub hP_prime k d
  have hsum_a : ∑ d ∈ D, ‖a d‖ ^ 2 / (d : ℝ) ^ 2 ≤ (k.factorial : ℝ) * (2 / Y₁) ^ k := by
    have h1 : ∑ d ∈ D, ‖a d‖ ^ 2 / (d : ℝ) ^ 2 ≤ (k.factorial : ℝ) * ∑ d ∈ D, ‖a d‖ / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ => ?_
      rw [sq, show (k.factorial : ℝ) * (‖a d‖ / (d : ℝ) ^ 2) = (k.factorial : ℝ) * ‖a d‖ / (d : ℝ) ^ 2 by ring]
      gcongr; exact ha_le d
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2' : ∑ d ∈ D, ‖a d‖ / (d : ℝ) ^ 2 ≤ (∑ p ∈ P_sub, (1 : ℝ) / (p : ℝ) ^ 2) ^ k := by
      have hprod : (∑ p ∈ P_sub, (1 : ℝ) / (p : ℝ) ^ 2) ^ k =
          ∑ π : Fin k → P_sub, (1 : ℝ) / ((∏ i, (π i : ℕ) : ℕ) : ℝ) ^ 2 := by
        rw [← Finset.sum_coe_sort P_sub,
          show (∑ p : P_sub, (1 : ℝ) / (p.1 : ℝ) ^ 2) ^ k =
            ∏ _i : Fin k, ∑ p : P_sub, (1 : ℝ) / (p.1 : ℝ) ^ 2 by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          Fintype.prod_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, Nat.cast_prod]
      rw [hprod, ← Finset.sum_fiberwise_of_maps_to (g := fun π : Fin k → P_sub => ∏ i, (π i : ℕ)) (fun π _ => hpi_mem π)]
      refine Finset.sum_le_sum fun d _ => ?_
      have hterm_eq : ∑ π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d),
          (1 : ℝ) / ((∏ i, (π i : ℕ) : ℕ) : ℝ) ^ 2 =
          ∑ _π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d), (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.1 hπ).2]
      rw [hterm_eq, ← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc ‖a d‖ ≤ ∑ π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d),
              ‖∏ i, f (π i).1‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ (Finset.univ : Finset (Fin k → P_sub)).filter (fun π => ∏ i, (π i : ℕ) = d), (1 : ℝ) :=
              Finset.sum_le_sum fun π _ => by rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hf _)
    have hP_sq : ∑ p ∈ P_sub, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / Y₁ := by
      have hsub : P_sub ⊆ Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊ := fun p hp =>
        Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hP_range p hp).1, (Nat.le_floor_iff (by linarith)).2 (hP_range p hp).2⟩
      calc ∑ p ∈ P_sub, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ _p ∈ P_sub, (1 : ℝ) / Y₁ ^ 2 :=
            Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
              (pow_le_pow_left₀ (by linarith) (hP_range p hp).1 2)
        _ = (P_sub.card : ℝ) / Y₁ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (2 * Y₁) / Y₁ ^ 2 := by
            gcongr
            have h1 : P_sub.card ≤ (Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊).card := Finset.card_le_card hsub
            have h2 : (Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊).card ≤ ⌊2 * Y₁⌋₊ := by
              rw [Nat.card_Icc]; have : 1 ≤ ⌈Y₁⌉₊ := Nat.ceil_pos.2 (by linarith); omega
            exact (Nat.cast_le.2 (le_trans h1 h2)).trans (Nat.floor_le (by linarith))
        _ = 2 / Y₁ := by field_simp
    exact h2'.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP_sq k)
  have hA1 : 1 ≤ A := one_le_pow₀ (by linarith)
  have hB1 : 1 ≤ B := one_le_pow₀ (by linarith)
  have hdmvt := discrete_mvt_l2 D A B T hA1 hB1 hT
    (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2⟩)
    a 𝒯 h𝒯_sub h𝒯_ws
  have hLHS_eq : ∑ t ∈ 𝒯, ‖∑ p ∈ P_sub, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ^ (2 * k) =
      ∑ t ∈ 𝒯, ‖∑ d ∈ D, a d * (d : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm 2 k, pow_mul, ← norm_pow, hQ_pow t]
  rw [hLHS_eq]
  have hlogB : Real.log B = (k : ℝ) * Real.log (2 * Y₁) := Real.log_pow (2 * Y₁) k
  calc ∑ t ∈ 𝒯, ‖∑ d ∈ D, a d * (d : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
      ≤ 32 * (T + 1 + B) * (1 + (Real.log B) ^ 2) * ((k.factorial : ℝ) * (2 / Y₁) ^ k) :=
        hdmvt.trans (mul_le_mul_of_nonneg_left hsum_a (by positivity))
    _ = 32 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (2 : ℝ) ^ k *
          ((T + 1) / Y₁ ^ k + (2 : ℝ) ^ k) := by
        rw [hlogB, div_pow]; simp only [B, mul_pow]; field_simp

set_option maxHeartbeats 2400000 in
theorem main_proof : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨1, Real.exp 10000, Real.exp (Real.exp 10000), by norm_num, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX Pj Qj Jset f hfb sm 𝒯 h𝒯 h𝒯_ws
  have hlogX_ge : Real.exp 10000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 10000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hllX_ge : (10000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 10000) hP₀
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlP : 10000 ≤ Real.log P₁ := by rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hP₀
  have hlQ : 10000 ≤ Real.log Q₁ := hlP.trans (Real.log_le_log hP0 hPQ)
  have hllQ : 480 * Real.log (Real.log Q₁) ≤ Real.log P₁ := by
    have h1 := Real.log_le_log (by positivity) hlogQ; rwa [Real.log_pow] at h1
  -- Jset is nonempty (contains 1)
  have h1_mem : 1 ∈ Jset := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ?_⟩, by simpa [Qj] using hQX⟩
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    have : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogX_pos.le]; norm_num; exact this
  set J : ℕ := Jset.max' ⟨1, h1_mem⟩
  have hJ_mem : J ∈ Jset := Finset.max'_mem Jset ⟨1, h1_mem⟩
  have hJ1 : 1 ≤ J := (Finset.mem_Icc.1 (Finset.mem_filter.1 hJ_mem).1).1
  have hQJ_le : Qj J ≤ Real.exp (Real.sqrt (Real.log X)) := (Finset.mem_filter.1 hJ_mem).2
  -- Show Qj (J + 1) > exp(√(log X))
  have hQJ1_gt : Real.exp (Real.sqrt (Real.log X)) < Qj (J + 1) := by
    by_contra hle; push_neg at hle
    have hJ1_mem : J + 1 ∈ Jset := by
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, hle⟩
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
      have hQ' : Real.exp (((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) * Real.log Q₁ ^ (J + 1)) ≤
          Real.exp (Real.sqrt (Real.log X)) := by
        simpa [Qj, if_neg (by omega : J + 1 ≠ 1)] using hle
      have hlog := Real.exp_le_exp.1 hQ'
      have h1 : ((J + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) := by
        calc ((J + 1 : ℕ) : ℝ) = ((J + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ J + 1)) (by omega)
      have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ (J + 1) := one_le_pow₀ (by linarith)
      nlinarith
    have hmax := Finset.le_max' Jset (J + 1) hJ1_mem
    omega
  -- Key lower bound: 100 * log log X ≤ log (Pj J)
  have hlPJ_ge : 100 * Real.log (Real.log X) ≤ Real.log (Pj J) := by
    have hlogQJ1 : Real.sqrt (Real.log X) < ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) * Real.log Q₁ ^ (J + 1) := by
      have h1 : Real.exp (Real.sqrt (Real.log X)) <
          Real.exp (((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) * Real.log Q₁ ^ (J + 1)) := by
        simpa [Qj, if_neg (by omega : J + 1 ≠ 1)] using hQJ1_gt
      exact Real.exp_lt_exp.1 h1
    have hll_gt : (1 / 2 : ℝ) * Real.log (Real.log X) <
        ((4 * (J + 1) + 2 : ℕ) : ℝ) * Real.log ((J + 1 : ℕ) : ℝ) + ((J + 1 : ℕ) : ℝ) * Real.log (Real.log Q₁) := by
      have h1 := Real.log_lt_log (Real.sqrt_pos.2 hlogX_pos) hlogQJ1
      rw [Real.log_sqrt hlogX_pos.le, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      linarith
    by_cases hJ_eq1 : J = 1
    · rw [hJ_eq1] at hll_gt ⊢
      simp only [Pj, ite_true]
      simp only [Nat.cast_ofNat, show (1 + 1 : ℕ) = 2 by omega, show (4 * 2 + 2 : ℕ) = 10 by omega] at hll_gt
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · have hJ2 : 2 ≤ J := by omega
      have hlPJ_eq : Real.log (Pj J) = (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁ := by
        simp only [Pj, if_neg hJ_eq1, Real.log_exp]
      rw [hlPJ_eq]
      have hQ1_ge : (1 : ℝ) ≤ Real.log Q₁ ^ (J - 1) := one_le_pow₀ (by linarith)
      have hJpow_ge : 10 * ((4 * (J + 1) + 2 : ℕ) : ℝ) * ((J + 1 : ℕ) : ℝ) ≤ (J : ℝ) ^ (4 * J) * 100 := by
        -- Even simpler: for J ≥ 2, (J+1)^2 ≤ 3 J^2 and J^(4J) ≥ J^8 ≥ 16 * J^4 ≥ 16 * J^2!
        have hJR : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
        have h1 : (J : ℝ) ^ 4 ≤ (J : ℝ) ^ (4 * J) := pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : ((4 * (J + 1) + 2 : ℕ) : ℝ) * ((J + 1 : ℕ) : ℝ) ≤ 15 * (J : ℝ) ^ 2 := by
          push_cast; nlinarith
        have hJ24 : 4 * (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 4 := by
          have hsq : (J : ℝ) ^ 4 = (J : ℝ) ^ 2 * (J : ℝ) ^ 2 := by ring
          have h4 : 4 ≤ (J : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (J : ℝ)]
        nlinarith
      have hlogJ1 : Real.log ((J + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
        have := Real.add_one_le_exp (Real.log ((J + 1 : ℕ) : ℝ))
        rw [Real.exp_log (by positivity)] at this; linarith
      have hJ_gt : ((J + 1 : ℕ) : ℝ) ≤ (J : ℝ) ^ (4 * J) := by
        have hJR : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
        have h1 : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ (4 * J) := pow_le_pow_right₀ (by linarith) (by omega)
        push_cast; nlinarith
      have hterm_J : (J : ℝ) ^ (4 * J) * Real.log P₁ ≤ (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁ := by
        have : (J : ℝ) ^ (4 * J) * 1 * Real.log P₁ ≤ (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁ := by gcongr
        linarith
      have hllQ_nn : 0 ≤ Real.log (Real.log Q₁) := Real.log_nonneg (by linarith)
      by_cases hcase : (1 / 4 : ℝ) * Real.log (Real.log X) ≤ ((J + 1 : ℕ) : ℝ) * Real.log (Real.log Q₁)
      · have : 480 * ((J + 1 : ℕ) : ℝ) * Real.log (Real.log Q₁) ≤ (J : ℝ) ^ (4 * J) * Real.log P₁ := by
          nlinarith
        linarith
      · push_neg at hcase
        have h1 : (1 / 4 : ℝ) * Real.log (Real.log X) ≤ ((4 * (J + 1) + 2 : ℕ) : ℝ) * ((J + 1 : ℕ) : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hlogJ1 (by positivity : (0 : ℝ) ≤ ((4 * (J + 1) + 2 : ℕ) : ℝ))]
        nlinarith
  -- Set HJ, IJ, αJ
  set HJ : ℝ := (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
  set αJ : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (J : ℝ)))
  set IJ : Finset ℕ := Finset.Icc ⌊HJ * Real.log (Pj J)⌋₊ ⌊HJ * Real.log (Qj J)⌋₊
  have hHJ_ge2 : 2 ≤ HJ := by
    have hJsq : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      nlinarith
    have hQ13 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
      have h1 : Real.log Q₁ ≤ P₁ ^ (1 / 480 : ℝ) := by
        calc Real.log Q₁ = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 480 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ P₁ ^ (1 / 480 : ℝ) := Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
      calc Real.log Q₁ ^ (1 / 3 : ℝ) ≤ (P₁ ^ (1 / 480 : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by linarith) h1 (by norm_num)
        _ = P₁ ^ (1 / 1440 : ℝ) := by rw [← Real.rpow_mul hP0.le]; norm_num
    have h2 : (2 : ℝ) ≤ P₁ ^ (1 / 24 : ℝ) := by
      have : Real.exp 2400 ≤ P₁ := (Real.exp_le_exp.2 (by norm_num)).trans hP₀
      have h1 : Real.exp 100 ≤ P₁ ^ (1 / 24 : ℝ) := by
        calc Real.exp 100 = (Real.exp 2400) ^ (1 / 24 : ℝ) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos 2400), Real.log_exp]; ring_nf
          _ ≤ P₁ ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le this (by norm_num)
      linarith [Real.add_one_le_exp (100 : ℝ)]
    have hP_rat : (2 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 24 : ℝ) * P₁ ^ (1 / 1440 : ℝ) := by gcongr
        _ = P₁ ^ ((1 / 24 : ℝ) + 1 / 1440) := (Real.rpow_add hP0 _ _).symm
        _ ≤ P₁ ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
    simp only [HJ]
    calc (2 : ℝ) ≤ 1 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ (J : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) := by gcongr
      _ = (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by ring
  have hHJ_pos : 0 < HJ := by linarith
  -- Partition 𝒯 by w ∈ IJ where ‖Q_{w, HJ}(t)‖ > exp(-αJ * w / HJ)
  let Qw : ℕ → ℝ → ℂ := fun w t =>
    ∑ p ∈ (Finset.Icc ⌈max (Pj J) (Real.exp ((w : ℝ) / HJ))⌉₊
      ⌊min (Qj J) (Real.exp (((w + 1 : ℕ) : ℝ) / HJ))⌋₊).filter Nat.Prime,
      f p * (p : ℂ) ^ (-(1 + Complex.I * t))
  let 𝒯w : ℕ → Finset ℝ := fun w => 𝒯.filter (fun t => Real.exp (-αJ * (w : ℝ) / HJ) < ‖Qw w t‖)
  have hcov : 𝒯 ⊆ IJ.biUnion 𝒯w := by
    intro t ht
    have hnot := (h𝒯 t ht).2 J hJ_mem
    simp only [sm, not_forall, not_le] at hnot
    rcases hnot with ⟨w, hw, hgt⟩
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨ht, hgt⟩⟩
  -- Bound each (𝒯w w).card ≤ X^(40/100)
  have hw_bd : ∀ w ∈ IJ, ((𝒯w w).card : ℝ) ≤ X ^ (40 / 100 : ℝ) := by
    intro w hw
    set Y₁ : ℝ := Real.exp ((w : ℝ) / HJ)
    have hw_lo : 50 * Real.log (Real.log X) ≤ (w : ℝ) / HJ := by
      have h1 : HJ * Real.log (Pj J) - 1 < (w : ℝ) := by
        have := Nat.lt_floor_add_one (HJ * Real.log (Pj J))
        have hw1 : (⌊HJ * Real.log (Pj J)⌋₊ : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).1
        linarith
      have h2 : Real.log (Pj J) - 1 / HJ ≤ (w : ℝ) / HJ := by
        rw [le_div_iff₀ hHJ_pos]; field_simp [hHJ_pos.ne']; linarith
      have : 1 / HJ ≤ 1 := (div_le_one hHJ_pos).2 (by linarith)
      linarith
    have hw_hi : (w : ℝ) / HJ ≤ Real.sqrt (Real.log X) := by
      rw [div_le_iff₀ hHJ_pos]
      have hw2 : (w : ℝ) ≤ (⌊HJ * Real.log (Qj J)⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).2
      have hlogQJ : Real.log (Qj J) ≤ Real.sqrt (Real.log X) := by
        rw [← Real.log_exp (Real.sqrt (Real.log X))]
        have hQJ_pos : 0 < Qj J := by
          by_cases h1 : J = 1
          · rw [h1]; simp [Qj]; exact hQ0
          · simp [Qj, h1, Real.exp_pos]
        exact Real.log_le_log hQJ_pos hQJ_le
      have hfl : (⌊HJ * Real.log (Qj J)⌋₊ : ℝ) ≤ HJ * Real.sqrt (Real.log X) := by
        by_cases hnn : 0 ≤ HJ * Real.log (Qj J)
        · exact (Nat.floor_le hnn).trans (mul_le_mul_of_nonneg_left hlogQJ hHJ_pos.le)
        · rw [Nat.floor_of_nonpos (le_of_not_ge hnn), Nat.cast_zero]; positivity
      have htr := hw2.trans hfl
      linarith
    have hY₁_ge2 : 2 ≤ Y₁ := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Y₁ := Real.exp_le_exp.2 (by linarith)
    set k : ℕ := ⌈Real.log (T + 1) / ((w : ℝ) / HJ)⌉₊
    have hwHJ_pos : 0 < (w : ℝ) / HJ := by linarith
    have hk1 : 1 ≤ k := Nat.ceil_pos.2 (div_pos (Real.log_pos (by linarith)) hwHJ_pos)
    have hYk_ge : T + 1 ≤ Y₁ ^ k := by
      have h1 : Real.log (T + 1) ≤ (k : ℝ) * ((w : ℝ) / HJ) := (div_le_iff₀ hwHJ_pos).1 (Nat.le_ceil _)
      calc T + 1 = Real.exp (Real.log (T + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((k : ℝ) * ((w : ℝ) / HJ)) := Real.exp_le_exp.2 h1
        _ = Y₁ ^ k := by simp only [Y₁, Real.exp_nat_mul]
    set P_sub := (Finset.Icc ⌈max (Pj J) (Real.exp ((w : ℝ) / HJ))⌉₊
      ⌊min (Qj J) (Real.exp (((w + 1 : ℕ) : ℝ) / HJ))⌋₊).filter Nat.Prime
    have hPsub_range : ∀ p ∈ P_sub, Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁ := by
      intro p hp
      have hIcc := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
      refine ⟨le_trans (le_max_right _ _) (Nat.ceil_le.1 hIcc.1), ?_⟩
      have h1 : (p : ℝ) ≤ Real.exp (((w + 1 : ℕ) : ℝ) / HJ) :=
        le_trans ((Nat.le_floor_iff (by positivity)).1 hIcc.2) (min_le_right _ _)
      have h2 : Real.exp (((w + 1 : ℕ) : ℝ) / HJ) = Y₁ * Real.exp (1 / HJ) := by
        simp only [Y₁, ← Real.exp_add]; congr 1; push_cast; ring
      have he2 : Real.exp (1 / HJ) ≤ 2 := by
        have h1' := Real.exp_bound (x := 1 / HJ) (n := 1) (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hHJ_pos).2 (by linarith)) (by norm_num)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.factorial_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / HJ)] at h1'
        rw [abs_le] at h1'
        have : 1 / HJ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hHJ_ge2
        linarith
      nlinarith [Real.exp_pos ((w : ℝ) / HJ)]
    have hmom := prime_pow_discrete_moment hT1 hY₁_ge2 hk1 P_sub (fun p hp => (Finset.mem_filter.1 hp).2)
      hPsub_range f hfb (𝒯w w)
      (fun t ht => (h𝒯 t (Finset.mem_filter.1 ht).1).1)
      (fun t₁ ht₁ t₂ ht₂ hne => h𝒯_ws t₁ (Finset.mem_filter.1 ht₁).1 t₂ (Finset.mem_filter.1 ht₂).1 hne)
    have hLHS_ge : ((𝒯w w).card : ℝ) * Real.exp (-2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) ≤
        ∑ t ∈ 𝒯w w, ‖Qw w t‖ ^ (2 * k) := by
      have hexp_eq : Real.exp (-2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) = (Real.exp (-αJ * (w : ℝ) / HJ)) ^ (2 * k) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp_eq]
      calc ((𝒯w w).card : ℝ) * (Real.exp (-αJ * (w : ℝ) / HJ)) ^ (2 * k)
          = ∑ _t ∈ 𝒯w w, (Real.exp (-αJ * (w : ℝ) / HJ)) ^ (2 * k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ 𝒯w w, ‖Qw w t‖ ^ (2 * k) :=
            Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le (Finset.mem_filter.1 ht).2.le (2 * k)
    have hcard_le : ((𝒯w w).card : ℝ) ≤
        64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (4 : ℝ) ^ k *
          Real.exp (2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) := by
      have hT_rat : (T + 1) / Y₁ ^ k + (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
        have h1 : (T + 1) / Y₁ ^ k ≤ 1 := (div_le_one (by positivity)).2 hYk_ge
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      have hstep1 : ((𝒯w w).card : ℝ) * Real.exp (-2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) ≤
          64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (4 : ℝ) ^ k := by
        calc _ ≤ 32 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ k) :=
              (hLHS_ge.trans hmom).trans (mul_le_mul_of_nonneg_left hT_rat (by positivity))
          _ = 64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * ((2 : ℝ) * 2) ^ k := by
              rw [show ((2 : ℝ) * 2) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k from mul_pow 2 2 k]; ring
          _ = 64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (4 : ℝ) ^ k := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (2 * (k : ℝ) * αJ * ((w : ℝ) / HJ))).le
      rw [mul_assoc, ← Real.exp_add] at hmul
      have h0 : -2 * (k : ℝ) * αJ * ((w : ℝ) / HJ) + 2 * (k : ℝ) * αJ * ((w : ℝ) / HJ) = 0 := by ring
      rwa [h0, Real.exp_zero, mul_one] at hmul
    refine hcard_le.trans ?_
    -- Bound the 3 factors:
    -- (1) exp(2 k αJ w / HJ) ≤ exp((1/3) log X + √(log X))
    have hα_le : 2 * αJ ≤ 1 / 3 := by
      simp only [αJ]
      have : (0 : ℝ) ≤ 1 / (2 * (J : ℝ)) := by positivity
      linarith
    have hk_le : (k : ℝ) ≤ Real.log X / (50 * Real.log (Real.log X)) + 1 := by
      have hlogT1 : Real.log (T + 1) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
      have h1 : Real.log (T + 1) / ((w : ℝ) / HJ) ≤ Real.log X / (50 * Real.log (Real.log X)) :=
        div_le_div₀ hlogX_pos.le hlogT1 (by positivity) hw_lo
      have hlogT1_nn : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 1)
      exact (Nat.ceil_lt_add_one (div_nonneg hlogT1_nn hwHJ_pos.le)).le.trans (by linarith)
    have hkw_le : (k : ℝ) * ((w : ℝ) / HJ) ≤ Real.log X + Real.sqrt (Real.log X) := by
      have h1 : (k : ℝ) * ((w : ℝ) / HJ) ≤ Real.log (T + 1) + (w : ℝ) / HJ := by
        have hlogT1_nn : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 1)
        have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hlogT1_nn hwHJ_pos.le)).le hwHJ_pos.le
        rwa [add_mul, div_mul_cancel₀ _ hwHJ_pos.ne', one_mul] at h
      have hlogT1 : Real.log (T + 1) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
      linarith
    have hexp1 : Real.exp (2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) ≤ Real.exp ((1 / 3 : ℝ) * Real.log X + Real.sqrt (Real.log X)) := by
      apply Real.exp_le_exp.2
      have hkw0 : 0 ≤ (k : ℝ) * ((w : ℝ) / HJ) := by positivity
      calc 2 * (k : ℝ) * αJ * ((w : ℝ) / HJ) = (2 * αJ) * ((k : ℝ) * ((w : ℝ) / HJ)) := by ring
        _ ≤ (1 / 3 : ℝ) * (Real.log X + Real.sqrt (Real.log X)) := by
            have h1 : (2 * αJ) * ((k : ℝ) * ((w : ℝ) / HJ)) ≤ (1 / 3 : ℝ) * ((k : ℝ) * ((w : ℝ) / HJ)) :=
              mul_le_mul_of_nonneg_right hα_le hkw0
            linarith
        _ ≤ (1 / 3 : ℝ) * Real.log X + Real.sqrt (Real.log X) := by linarith [Real.sqrt_nonneg (Real.log X)]
    -- (2) k! * 4^k ≤ (4 k)^k ≤ exp((1/20) log X)
    have hk_le_log : 4 * (k : ℝ) ≤ Real.log X := by
      have hlog_big : (1000 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
      have h1 : Real.log X / (50 * Real.log (Real.log X)) ≤ Real.log X / 50 :=
        div_le_div_of_nonneg_left hlogX_pos.le (by norm_num) (by linarith)
      linarith
    have hexp2 : (k.factorial : ℝ) * (4 : ℝ) ^ k ≤ Real.exp ((1 / 20 : ℝ) * Real.log X) := by
      have hkf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      calc (k.factorial : ℝ) * (4 : ℝ) ^ k ≤ (k : ℝ) ^ k * (4 : ℝ) ^ k := by gcongr
        _ = (4 * (k : ℝ)) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ (Real.log X) ^ k := pow_le_pow_left₀ (by positivity) hk_le_log k
        _ = Real.exp ((k : ℝ) * Real.log (Real.log X)) := by
            rw [← Real.exp_log (pow_pos hlogX_pos k), Real.log_pow]
        _ ≤ Real.exp ((1 / 20 : ℝ) * Real.log X) := by
            apply Real.exp_le_exp.2
            have h1 : (Real.log X / (50 * Real.log (Real.log X))) * Real.log (Real.log X) = (1 / 50 : ℝ) * Real.log X := by
              field_simp
            have h2 : Real.log (Real.log X) ≤ (1 / 100 : ℝ) * Real.log X := by
              have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log (Real.log X)) 3
              simp [Finset.sum_range_succ, Nat.factorial] at hsum
              rw [Real.exp_log hlogX_pos] at hsum
              nlinarith
            nlinarith
    -- (3) 64 * (1 + (k * log (2 Y₁))^2) ≤ exp((1/100) log X) and √(log X) ≤ (1/100) log X
    have hexp3 : 64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := by
      have hlog2Y : Real.log (2 * Y₁) ≤ 2 * Real.log X := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.sqrt (Real.log X) ≤ Real.log X := by
          rw [Real.sqrt_le_left hlogX_pos.le]; nlinarith [Real.add_one_le_exp (10000 : ℝ)]
        linarith [Real.add_one_le_exp (10000 : ℝ)]
      have hpoly : 64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) ≤ (Real.log X) ^ 5 := by
        have hlog_big : (1000 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        have hlog2Y_nn : 0 ≤ Real.log (2 * Y₁) := Real.log_nonneg (by linarith)
        have h2 : ((k : ℝ) * Real.log (2 * Y₁)) ^ 2 ≤ (2 * (Real.log X) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hlog2Y_nn) (by nlinarith) 2
        nlinarith [sq_nonneg (Real.log X), pow_nonneg hlogX_pos.le 3]
      have h5 : (Real.log X) ^ 5 ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * Real.log X) 7
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hlog_big : (10 ^ 16 : ℝ) ≤ Real.log X := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h60 : (10 ^ 16 : ℝ) ≤ Real.exp 10000 := by
            calc (10 ^ 16 : ℝ) ≤ (2 : ℝ) ^ 60 := by norm_num
              _ ≤ (2 : ℝ) ^ 10000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
              _ ≤ (Real.exp 1) ^ 10000 := pow_le_pow_left₀ (by norm_num) h2e 10000
              _ = Real.exp 10000 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have h6 : ((1 / 100 : ℝ) * Real.log X) ^ 6 / 720 ≥ (Real.log X) ^ 5 := by
          have : ((1 / 100 : ℝ) * Real.log X) ^ 6 / 720 = (Real.log X) ^ 5 * (Real.log X / (720 * 10 ^ 12)) := by ring
          rw [this]
          have : 1 ≤ Real.log X / (720 * 10 ^ 12) := (one_le_div (by norm_num)).2 (by linarith)
          nlinarith [pow_nonneg hlogX_pos.le 5]
        have hnn : ∀ i : ℕ, 0 ≤ ((1 / 100 : ℝ) * Real.log X) ^ i := fun i => by positivity
        nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
      exact hpoly.trans h5
    have hsqrt_le : Real.sqrt (Real.log X) ≤ (1 / 1000 : ℝ) * Real.log X := by
      rw [Real.sqrt_le_left (by positivity)]
      have hlog_big : (10 ^ 6 : ℝ) ≤ Real.log X := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h6 : (10 ^ 6 : ℝ) ≤ Real.exp 10000 := by
          calc (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
            _ ≤ (2 : ℝ) ^ 10000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ (Real.exp 1) ^ 10000 := pow_le_pow_left₀ (by norm_num) h2e 10000
            _ = Real.exp 10000 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      nlinarith
    calc 64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2) * (k.factorial : ℝ) * (4 : ℝ) ^ k *
            Real.exp (2 * (k : ℝ) * αJ * ((w : ℝ) / HJ))
        = (64 * (1 + ((k : ℝ) * Real.log (2 * Y₁)) ^ 2)) * ((k.factorial : ℝ) * (4 : ℝ) ^ k) *
            Real.exp (2 * (k : ℝ) * αJ * ((w : ℝ) / HJ)) := by ring
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) * Real.exp ((1 / 20 : ℝ) * Real.log X) *
            Real.exp ((1 / 3 : ℝ) * Real.log X + Real.sqrt (Real.log X)) := by gcongr
      _ = Real.exp ((1 / 100 + 1 / 20 + 1 / 3 : ℝ) * Real.log X + Real.sqrt (Real.log X)) := by
            simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((40 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.2 (by linarith)
      _ = X ^ (40 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  -- Sum over w ∈ IJ and bound |IJ| ≤ X^(8/100)
  have hIJ_card : (IJ.card : ℝ) ≤ X ^ (8 / 100 : ℝ) := by
    have h1 : IJ.card ≤ ⌊HJ * Real.log (Qj J)⌋₊ + 1 := by simp only [IJ, Nat.card_Icc]; omega
    have hJ_le : (J : ℝ) ≤ Real.sqrt (Real.log X) :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 (Finset.mem_filter.1 hJ_mem).1).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hHJ_le : HJ ≤ Real.log X * Real.exp (Real.sqrt (Real.log X)) := by
      simp only [HJ]
      have hden1 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hP12 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
        have := Real.rpow_le_rpow_of_exponent_le (x := P₁) (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num : (1 / 12 : ℝ) ≤ 1)
        simpa using this
      calc (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
          ≤ (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := div_le_self (by positivity) hden1
        _ ≤ (Real.sqrt (Real.log X)) ^ 2 * P₁ := by gcongr
        _ = Real.log X * P₁ := by rw [Real.sq_sqrt hlogX_pos.le]
        _ ≤ Real.log X * Real.exp (Real.sqrt (Real.log X)) := by gcongr; exact hPQ.trans hQX
    have hlogQJ : Real.log (Qj J) ≤ Real.sqrt (Real.log X) := by
      rw [← Real.log_exp (Real.sqrt (Real.log X))]
      have hQJ_pos : 0 < Qj J := by
        by_cases h1 : J = 1
        · rw [h1]; simp [Qj]; exact hQ0
        · simp [Qj, h1, Real.exp_pos]
      exact Real.log_le_log hQJ_pos hQJ_le
    have hfl : (⌊HJ * Real.log (Qj J)⌋₊ : ℝ) + 1 ≤ 2 * (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X)) := by
      have hsqrt_le_log : Real.sqrt (Real.log X) ≤ Real.log X := by
        rw [Real.sqrt_le_left hlogX_pos.le]; nlinarith [Real.add_one_le_exp (10000 : ℝ)]
      have h1 : (⌊HJ * Real.log (Qj J)⌋₊ : ℝ) ≤ HJ * Real.sqrt (Real.log X) := by
        by_cases hnn : 0 ≤ HJ * Real.log (Qj J)
        · exact (Nat.floor_le hnn).trans (mul_le_mul_of_nonneg_left hlogQJ hHJ_pos.le)
        · rw [Nat.floor_of_nonpos (le_of_not_ge hnn), Nat.cast_zero]; positivity
      have h2 : HJ * Real.sqrt (Real.log X) ≤ (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X)) := by
        calc HJ * Real.sqrt (Real.log X) ≤ (Real.log X * Real.exp (Real.sqrt (Real.log X))) * Real.log X := by gcongr
          _ = (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X)) := by ring
      have h3 : (1 : ℝ) ≤ (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X)) := by
        have : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        have : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := Real.one_le_exp (Real.sqrt_nonneg _)
        nlinarith
      linarith
    have hX8 : 2 * (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X)) ≤ X ^ (8 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log X)]
      have hsqrt : Real.sqrt (Real.log X) ≤ (4 / 100 : ℝ) * Real.log X := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (10000 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        nlinarith
      have h2log : 2 * (Real.log X) ^ 2 ≤ Real.exp ((4 / 100 : ℝ) * Real.log X) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (4 / 100 : ℝ) * Real.log X) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hlog_big : (10 ^ 6 : ℝ) ≤ Real.log X := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h6 : (10 ^ 6 : ℝ) ≤ Real.exp 10000 := by
            calc (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
              _ ≤ (2 : ℝ) ^ 10000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
              _ ≤ (Real.exp 1) ^ 10000 := pow_le_pow_left₀ (by norm_num) h2e 10000
              _ = Real.exp 10000 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        nlinarith [sq_nonneg (Real.log X)]
      calc 2 * (Real.log X) ^ 2 * Real.exp (Real.sqrt (Real.log X))
          ≤ Real.exp ((4 / 100 : ℝ) * Real.log X) * Real.exp ((4 / 100 : ℝ) * Real.log X) := by gcongr
        _ = Real.exp ((8 / 100 : ℝ) * Real.log X) := by rw [← Real.exp_add]; congr 1; ring
    exact ((Nat.cast_le.2 h1).trans (by push_cast; exact hfl)).trans hX8
  calc (𝒯.card : ℝ) ≤ ((IJ.biUnion 𝒯w).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ w ∈ IJ, ((𝒯w w).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ IJ, X ^ (40 / 100 : ℝ) := Finset.sum_le_sum hw_bd
    _ = (IJ.card : ℝ) * X ^ (40 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ X ^ (8 / 100 : ℝ) * X ^ (40 / 100 : ℝ) := by gcongr
    _ = 1 * X ^ (48 / 100 : ℝ) := by rw [one_mul, ← Real.rpow_add hX_pos]; norm_num

end LargeValUS

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  LargeValUS.main_proof
