import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`
(Matomäki–Radziwiłł Proposition 1, Section 8.2: mean square over `𝒯_j` for `j ≥ 2`)
-/

namespace MRT1

/-! ## Part 1: Weighted `L²` Mean Value Theorem for Dirichlet polynomials -/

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
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := J) (t := J) (f := fun m n =>
        ‖c n‖ ^ 2 / (n : ℝ) ^ 2 * Real.exp (-(T / B * |(m : ℝ) - n|)))]
      simp_rw [← Finset.mul_sum]; ring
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

/-! ## Part 2: Ramaré decomposition on `[P₁, Q₁]` and `𝒯_1` bound -/

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1


lemma sum_inv_sq_primes_ge {P₁ : ℝ} (hP : 2 ≤ P₁) (Q₁ : ℝ) :
    ∑ p ∈ (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P₁ := by
  have hP0 : 0 < P₁ := by linarith
  set PF := (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter Nat.Prime
  by_cases hne : PF.Nonempty
  · set M := PF.max' hne
    have hA2 : 2 ≤ ⌈P₁⌉₊ := by
      have : (2 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := le_trans hP (Nat.le_ceil P₁)
      exact_mod_cast this
    have hsub : PF ⊆ Finset.Icc ⌈P₁⌉₊ M := fun p hp =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1, Finset.le_max' _ _ hp⟩
    calc ∑ p ∈ PF, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc ⌈P₁⌉₊ M, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Finset.Icc ⌈P₁⌉₊ M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn2 : 2 ≤ n := le_trans hA2 hn.1
          have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hsub_eq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
              1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
            have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
            field_simp; linarith
          rw [hsub_eq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          nlinarith
      _ ≤ 1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) := by
          have hAM : ⌈P₁⌉₊ ≤ M := (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1).1
          have htel : ∀ n : ℕ, ⌈P₁⌉₊ ≤ n → ∑ k ∈ Finset.Icc ⌈P₁⌉₊ n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
              1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIcc : Finset.Icc ⌈P₁⌉₊ (k + 1) = insert (k + 1) (Finset.Icc ⌈P₁⌉₊ k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
          rw [htel M hAM]
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
      _ ≤ 2 / P₁ := by
          have h1 : P₁ / 2 ≤ ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) := by
            have hceil : (⌈P₁⌉₊ : ℝ) = ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ ⌈P₁⌉₊)).symm
            linarith [Nat.le_ceil P₁]
          calc 1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ)
              ≤ 1 / (P₁ / 2) := one_div_le_one_div_of_le (by positivity) h1
            _ = 2 / P₁ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]; positivity

lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at this
  have habs := abs_le.1 this
  nlinarith [abs_of_nonneg hu0]

lemma sq_add_three_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

lemma cpow_mul_nat (p m : ℕ) (hp : 0 < p) (hm : 0 < m) (t : ℝ) :
    ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
      (p : ℂ) ^ (-(1 + Complex.I * t)) * (m : ℂ) ^ (-(1 + Complex.I * t)) := by
  rw [cpow_conv (p * m) (Nat.mul_pos hp hm) t, cpow_conv p hp t, cpow_conv m hm t]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hp0.ne' hm0.ne', mul_inv]
  have he : Complex.exp (↑(-(t * (Real.log p + Real.log m))) * I) =
      Complex.exp (↑(-(t * Real.log p)) * I) * Complex.exp (↑(-(t * Real.log m)) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]; ring

end MRT1

namespace MRTj

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! ## Part 1: Elementary `∑_{n ∈ [X, N]} g(n)^2 / n^2 ≤ 2 exp(20) / X` -/

/-- Sum of `1 / k^2` for `k ≥ A` (`A ≥ 1`) is at most `2 / A`. -/
lemma sum_inv_sq_ge (A M : ℕ) (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (A : ℝ) := by
  by_cases hAM : A ≤ M
  · by_cases hA1 : A = 1
    · subst hA1
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
        exact sum_inv_sq_ge_two (Finset.Icc 2 M) fun j hj => (Finset.mem_Icc.1 hj).1
      rw [show (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 by norm_num, show (2 : ℝ) / ((1 : ℕ) : ℝ) = 2 by norm_num]
      linarith
    · have hA2 : 2 ≤ A := by omega
      have htel : ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
          1 / ((A - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
        calc ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.Icc A M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_Icc] at hk
              have hk2 : 2 ≤ k := le_trans hA2 hk.1
              have hk1 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
              have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              have hsub_eq : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
                  1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
                have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
                field_simp; linarith
              rw [hsub_eq]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              nlinarith
          _ = 1 / ((A - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
              induction M, hAM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
      have h1 : (A : ℝ) / 2 ≤ ((A - 1 : ℕ) : ℝ) := by
        have hA2R : (2 : ℝ) ≤ A := by exact_mod_cast hA2
        have hsub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
        linarith
      have hM0 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      calc ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ 1 / ((A - 1 : ℕ) : ℝ) := by linarith
        _ ≤ 1 / ((A : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) h1
        _ = 2 / (A : ℝ) := by ring
  · have : Finset.Icc A M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

/-- For any `L ≥ 1` and `X ≥ 1`, `∑_{n ∈ [X, N], L ∣ n} 1 / n^2 ≤ 2 / (X * L)`. -/
lemma sum_inv_sq_multiples (X : ℝ) (hX : 1 ≤ X) (N L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (X * (L : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set A := max 1 ⌈X / (L : ℝ)⌉₊
  have hsub : (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n) ⊆
      (Finset.Icc A (N / L)).image (fun k => L * k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · apply max_le
      · have hnpos : 0 < L * k := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) hn.1.1
        exact Nat.pos_of_mul_pos_left hnpos
      · apply Nat.ceil_le.2
        rw [div_le_iff₀ hL0]
        have : X ≤ ((L * k : ℕ) : ℝ) := Nat.ceil_le.1 hn.1.1
        push_cast at this; linarith
    · exact (Nat.le_div_iff_mul_le hL).2 (by linarith [hn.1.2])
  calc ∑ n ∈ (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n), (1 : ℝ) / (n : ℝ) ^ 2
      ≤ ∑ n ∈ (Finset.Icc A (N / L)).image (fun k => L * k), (1 : ℝ) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.Icc A (N / L), (1 : ℝ) / ((L * k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (by omega : L ≠ 0) hab)]
    _ = (1 / (L : ℝ) ^ 2) * ∑ k ∈ Finset.Icc A (N / L), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    _ ≤ (1 / (L : ℝ) ^ 2) * (2 / (A : ℝ)) := by
        gcongr; exact sum_inv_sq_ge A (N / L) (le_max_left _ _)
    _ ≤ 2 / (X * (L : ℝ)) := by
        have hA_ge : X / (L : ℝ) ≤ (A : ℝ) := by
          have : (⌈X / (L : ℝ)⌉₊ : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 1 ⌈X / (L : ℝ)⌉₊
          exact le_trans (Nat.le_ceil _) this
        have hA0 : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
        have hdiv : 2 / (A : ℝ) ≤ 2 / (X / (L : ℝ)) := by gcongr
        calc (1 / (L : ℝ) ^ 2) * (2 / (A : ℝ))
            ≤ (1 / (L : ℝ) ^ 2) * (2 / (X / (L : ℝ))) := by gcongr
          _ = 2 / (X * (L : ℝ)) := by field_simp

/-- Single-prime factor bound: `∑_{a < K} ∑_{b < K} p^{-max(a,b)} ≤ 1 + 12 / p` for `p ≥ 2`. -/
lemma prime_lcm_factor (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (1 : ℝ) / (p : ℝ) ^ (max a b) ≤ 1 + 12 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  -- Group by m = max a b ∈ range K: there are 2*m + 1 pairs (a, b) with max a b = m
  have hgroup : ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (1 : ℝ) / (p : ℝ) ^ (max a b) ≤
      ∑ m ∈ Finset.range K, ((2 * m + 1 : ℕ) : ℝ) / (p : ℝ) ^ m := by
    have hcard : ∀ m ∈ Finset.range K,
        (((Finset.range K ×ˢ Finset.range K).filter (fun ab => max ab.1 ab.2 = m)).card : ℝ) ≤
          ((2 * m + 1 : ℕ) : ℝ) := by
      intro m _
      have hsub : (Finset.range K ×ˢ Finset.range K).filter (fun ab => max ab.1 ab.2 = m) ⊆
          ((Finset.range (m + 1)).image (fun a => (a, m))) ∪
            ((Finset.range m).image (fun b => (m, b))) := by
        intro ab hab
        rw [Finset.mem_filter] at hab
        have hmax : max ab.1 ab.2 = m := hab.2
        rw [Finset.mem_union]
        by_cases h2 : ab.2 = m
        · left; refine Finset.mem_image.2 ⟨ab.1, Finset.mem_range.2 (by omega), Prod.ext rfl h2.symm⟩
        · right; have h1 : ab.1 = m := by omega
          refine Finset.mem_image.2 ⟨ab.2, Finset.mem_range.2 (by omega), Prod.ext h1.symm rfl⟩
      have hc : ((Finset.range K ×ˢ Finset.range K).filter (fun ab => max ab.1 ab.2 = m)).card ≤ 2 * m + 1 := by
        calc _ ≤ (((Finset.range (m + 1)).image (fun a => (a, m))) ∪ ((Finset.range m).image (fun b => (m, b)))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.range (m + 1)).image (fun a => (a, m))).card + ((Finset.range m).image (fun b => (m, b))).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.range (m + 1)).card + (Finset.range m).card := add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * m + 1 := by simp; omega
      exact_mod_cast hc
    rw [← Finset.sum_product']
    have hmaps : ∀ ab ∈ Finset.range K ×ˢ Finset.range K, max ab.1 ab.2 ∈ Finset.range K := by
      intro ab hab; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    have hcongr : ∑ ab ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ab => max ab.1 ab.2 = m),
        (1 : ℝ) / (p : ℝ) ^ (max ab.1 ab.2) =
        (((Finset.range K ×ˢ Finset.range K).filter (fun ab => max ab.1 ab.2 = m)).card : ℝ) *
          ((1 : ℝ) / (p : ℝ) ^ m) := by
      rw [Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.1 hab).2], Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    calc _ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ m) := by gcongr; exact_mod_cast hcard m hm
      _ = ((2 * m + 1 : ℕ) : ℝ) / (p : ℝ) ^ m := by ring
  refine hgroup.trans ?_
  -- Bound ∑_{m < K} (2m+1) / p^m ≤ 1 + 12 / p
  cases K with
  | zero => simp; positivity
  | succ K' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, pow_zero, div_one]
    have htail : ∑ m ∈ Finset.range K', ((2 * (m + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (m + 1) ≤ 12 / (p : ℝ) := by
      cases K' with
      | zero => simp; positivity
      | succ K'' =>
        rw [Finset.sum_range_succ']
        have hm0 : ((2 * (0 + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (0 + 1) = 3 / (p : ℝ) := by norm_num
        rw [hm0]
        have hterm : ∀ k : ℕ, ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1 + 1) ≤
            (5 / (p : ℝ) ^ 2) * ((7 / 10 : ℝ) ^ k) := by
          intro k
          have hlin : ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) ≤ 5 * ((7 / 5 : ℝ) ^ k) := by
            induction k with
            | zero => norm_num
            | succ n ih =>
              push_cast at ih ⊢
              have h1 : (1 : ℝ) ≤ (7 / 5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              have h2 : (7 / 5 : ℝ) ^ (n + 1) = (7 / 5 : ℝ) ^ n * (7 / 5 : ℝ) := pow_succ _ n
              rw [h2]; nlinarith
          have hpm : (7 / 5 : ℝ) ^ k / (p : ℝ) ^ k ≤ (7 / 10 : ℝ) ^ k := by
            rw [← div_pow]
            exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hp0]; linarith) k
          calc ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1 + 1)
              ≤ (5 * (7 / 5 : ℝ) ^ k) / ((p : ℝ) ^ 2 * (p : ℝ) ^ k) := by
                have hp2 : (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by ring
                rw [hp2]; gcongr
            _ = (5 / (p : ℝ) ^ 2) * ((7 / 5 : ℝ) ^ k / (p : ℝ) ^ k) := by ring
            _ ≤ (5 / (p : ℝ) ^ 2) * ((7 / 10 : ℝ) ^ k) := by gcongr
        have hrest : ∑ k ∈ Finset.range K'', ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1 + 1) ≤ 9 / (p : ℝ) := by
          calc ∑ k ∈ Finset.range K'', ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1 + 1)
              ≤ ∑ k ∈ Finset.range K'', (5 / (p : ℝ) ^ 2) * ((7 / 10 : ℝ) ^ k) :=
                Finset.sum_le_sum fun k _ => hterm k
            _ = (5 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range K'', (7 / 10 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
            _ ≤ (5 / (p : ℝ) ^ 2) * (10 / 3) := by
                gcongr
                rw [geom_sum_eq (by norm_num)]
                have hnn : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ K'' := by positivity
                have heq : ((7 / 10 : ℝ) ^ K'' - 1) / (7 / 10 - 1) = (10 / 3 : ℝ) * (1 - (7 / 10 : ℝ) ^ K'') := by ring
                linarith
            _ ≤ 9 / (p : ℝ) := by
                have : 5 / (p : ℝ) ^ 2 * (10 / 3) = (50 / 3 : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
                rw [this, div_le_div_iff₀ (by positivity) hp0]
                nlinarith
        have hsum12 : (9 : ℝ) / (p : ℝ) + 3 / (p : ℝ) = 12 / (p : ℝ) := by ring
        linarith
    linarith

lemma lcm_prod_prime_pow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℕ) :
    Nat.lcm (∏ p ∈ P, p ^ a p) (∏ p ∈ P, p ^ b p) = ∏ p ∈ P, p ^ max (a p) (b p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hq_prime : q.Prime := hP q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : ∀ e1 e2 : ℕ → ℕ, Nat.Coprime (q ^ e1 q) (∏ p ∈ s, p ^ e2 p) := by
      intro e1 e2
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hs_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime hp_prime).2 hne).pow _ _
    have h1 := hcop a a
    have h2 := hcop b b
    have h3 := hcop a b
    have h4 := hcop b a
    -- Use Nat.Coprime.lcm_mul_left / factorization!
    -- Even simpler: prove by prime factorization equality!
    have hlhs_pos : 0 < Nat.lcm (q ^ a q * ∏ p ∈ s, p ^ a p) (q ^ b q * ∏ p ∈ s, p ^ b p) := by
      apply Nat.lcm_pos
      · exact Nat.mul_pos (pow_pos hq_prime.pos _) (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _)
      · exact Nat.mul_pos (pow_pos hq_prime.pos _) (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _)
    have hrhs_pos : 0 < q ^ max (a q) (b q) * ∏ p ∈ s, p ^ max (a p) (b p) :=
      Nat.mul_pos (pow_pos hq_prime.pos _) (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _)
    apply Nat.eq_of_factorization_eq hlhs_pos.ne' hrhs_pos.ne'
    intro r
    have hfa : (q ^ a q * ∏ p ∈ s, p ^ a p).factorization r =
        (if r = q then a q else 0) + (if r ∈ s then a r else 0) := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos _).ne'
          (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _).ne',
        Finsupp.add_apply, hq_prime.factorization_pow, Finsupp.single_apply,
        Nat.factorization_prod (fun p hp => (pow_pos (hs_prime p hp).pos _).ne'),
        Finset.sum_apply']
      congr 1
      · by_cases hrq : r = q
        · subst hrq; simp
        · simp [hrq, Ne.symm hrq]
      · rw [Finset.sum_congr rfl fun p hp => by rw [(hs_prime p hp).factorization_pow]]
        by_cases hrs : r ∈ s
        · rw [Finset.sum_eq_single r]
          · simp [hrs]
          · intro p hp hpr; simp [Finsupp.single_apply, hpr]
          · intro h; exact absurd hrs h
        · rw [if_neg hrs]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpr : p ≠ r := fun h => hrs (h ▸ hp)
          simp [Finsupp.single_apply, hpr]
    have hfb : (q ^ b q * ∏ p ∈ s, p ^ b p).factorization r =
        (if r = q then b q else 0) + (if r ∈ s then b r else 0) := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos _).ne'
          (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _).ne',
        Finsupp.add_apply, hq_prime.factorization_pow, Finsupp.single_apply,
        Nat.factorization_prod (fun p hp => (pow_pos (hs_prime p hp).pos _).ne'),
        Finset.sum_apply']
      congr 1
      · by_cases hrq : r = q
        · subst hrq; simp
        · simp [hrq, Ne.symm hrq]
      · rw [Finset.sum_congr rfl fun p hp => by rw [(hs_prime p hp).factorization_pow]]
        by_cases hrs : r ∈ s
        · rw [Finset.sum_eq_single r]
          · simp [hrs]
          · intro p hp hpr; simp [Finsupp.single_apply, hpr]
          · intro h; exact absurd hrs h
        · rw [if_neg hrs]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpr : p ≠ r := fun h => hrs (h ▸ hp)
          simp [Finsupp.single_apply, hpr]
    have hfm : (q ^ max (a q) (b q) * ∏ p ∈ s, p ^ max (a p) (b p)).factorization r =
        (if r = q then max (a q) (b q) else 0) + (if r ∈ s then max (a r) (b r) else 0) := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos _).ne'
          (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _).ne',
        Finsupp.add_apply, hq_prime.factorization_pow, Finsupp.single_apply,
        Nat.factorization_prod (fun p hp => (pow_pos (hs_prime p hp).pos _).ne'),
        Finset.sum_apply']
      congr 1
      · by_cases hrq : r = q
        · subst hrq; simp
        · simp [hrq, Ne.symm hrq]
      · rw [Finset.sum_congr rfl fun p hp => by rw [(hs_prime p hp).factorization_pow]]
        by_cases hrs : r ∈ s
        · rw [Finset.sum_eq_single r]
          · simp [hrs]
          · intro p hp hpr; simp [Finsupp.single_apply, hpr]
          · intro h; exact absurd hrs h
        · rw [if_neg hrs]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpr : p ≠ r := fun h => hrs (h ▸ hp)
          simp [Finsupp.single_apply, hpr]
    rw [Nat.factorization_lcm
      (Nat.mul_pos (pow_pos hq_prime.pos _) (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _)).ne'
      (Nat.mul_pos (pow_pos hq_prime.pos _) (Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos _)).ne',
      Finsupp.sup_apply, hfa, hfb, hfm]
    by_cases hrq : r = q
    · subst hrq; simp [hq]
    · by_cases hrs : r ∈ s <;> simp [hrq, hrs]

/-- Euler-product bound on `∑_{d₁, d₂ ∈ D} 1 / lcm(d₁, d₂)` for `P`-smooth numbers `D ⊆ [1, N]`. -/
lemma sum_inv_lcm_smooth (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) :
    ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
      Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
  classical
  set K := D.sup id + 1
  -- Embed D into (P → Fin K) via d ↦ (fun p => ⟨d.factorization p, ...⟩)
  let phi : ℕ → (P → Fin K) := fun d p =>
    ⟨min (d.factorization p.1) (K - 1), by omega⟩
  have hphi_prod : ∀ d ∈ D, ∏ p : P, (p.1 : ℕ) ^ (phi d p).1 = d := by
    intro d hd
    have hd0 : 0 < d := (hD d hd).1
    have hfac_lt : ∀ p : P, d.factorization p.1 ≤ K - 1 := by
      intro p
      have h1 : d.factorization p.1 ≤ d :=
        le_trans (Nat.lt_pow_self (hP p.1 p.2).one_lt).le (Nat.le_of_dvd hd0 (Nat.ordProj_dvd d p.1))
      have h2 : d ≤ D.sup id := Finset.le_sup (f := id) hd
      omega
    have heq : ∏ p : P, (p.1 : ℕ) ^ (phi d p).1 = ∏ p ∈ P, p ^ d.factorization p := by
      rw [← Finset.prod_coe_sort P (fun p => p ^ d.factorization p)]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp [phi, Nat.min_eq_left (hfac_lt p)]
    rw [heq]
    have hsub : d.primeFactors ⊆ P := fun p hp =>
      (hD d hd).2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [← Finset.prod_subset hsub]
    · exact (Nat.prod_primeFactors_pow_factorization hd0.ne').symm
    · intro p hp hp'
      have h0 : d.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd => hp' (Nat.mem_primeFactors.mpr ⟨hP p hp, hdvd, hd0.ne'⟩)
      rw [h0, pow_zero]
  have hphi_inj : Set.InjOn phi D := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [← hphi_prod d₁ hd₁, ← hphi_prod d₂ hd₂, heq]
  have hlcm_eq : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      (Nat.lcm d₁ d₂ : ℝ) = ∏ p : P, (p.1 : ℝ) ^ max (phi d₁ p).1 (phi d₂ p).1 := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := lcm_prod_prime_pow P hP (fun p => if hp : p ∈ P then (phi d₁ ⟨p, hp⟩).1 else 0)
      (fun p => if hp : p ∈ P then (phi d₂ ⟨p, hp⟩).1 else 0)
    have hp1 : ∏ p ∈ P, p ^ (if hp : p ∈ P then (phi d₁ ⟨p, hp⟩).1 else 0) = d₁ := by
      conv_rhs => rw [← hphi_prod d₁ hd₁]
      rw [← Finset.prod_coe_sort P (fun p => p ^ (if hp : p ∈ P then (phi d₁ ⟨p, hp⟩).1 else 0))]
      refine Finset.prod_congr rfl fun p _ => by simp only [dif_pos p.2, Subtype.coe_eta]
    have hp2 : ∏ p ∈ P, p ^ (if hp : p ∈ P then (phi d₂ ⟨p, hp⟩).1 else 0) = d₂ := by
      conv_rhs => rw [← hphi_prod d₂ hd₂]
      rw [← Finset.prod_coe_sort P (fun p => p ^ (if hp : p ∈ P then (phi d₂ ⟨p, hp⟩).1 else 0))]
      refine Finset.prod_congr rfl fun p _ => by simp only [dif_pos p.2, Subtype.coe_eta]
    rw [hp1, hp2] at h1
    rw [h1, ← Finset.prod_coe_sort P]
    push_cast
    refine Finset.prod_congr rfl fun p _ => by simp only [dif_pos p.2, Subtype.coe_eta]
  -- Embed D ×ˢ D into (P → Fin K × Fin K) directly!
  let phi2 : ℕ × ℕ → (P → Fin K × Fin K) := fun dd p => (phi dd.1 p, phi dd.2 p)
  have hphi2_inj : Set.InjOn phi2 (D ×ˢ D : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_product] at hx hy
    have h1 : phi x.1 = phi y.1 := funext fun p => congrArg Prod.fst (congrFun hxy p)
    have h2 : phi x.2 = phi y.2 := funext fun p => congrArg Prod.snd (congrFun hxy p)
    exact Prod.ext (hphi_inj hx.1 hy.1 h1) (hphi_inj hx.2 hy.2 h2)
  have hstep1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
      ∑ ab : P → Fin K × Fin K, ∏ p : P, (1 : ℝ) / (p.1 : ℝ) ^ max (ab p).1.1 (ab p).2.1 := by
    rw [← Finset.sum_product']
    have hcongr : ∑ dd ∈ D ×ˢ D, (1 : ℝ) / (Nat.lcm dd.1 dd.2 : ℝ) =
        ∑ dd ∈ D ×ˢ D, ∏ p : P, (1 : ℝ) / (p.1 : ℝ) ^ max (phi2 dd p).1.1 (phi2 dd p).2.1 := by
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [Finset.mem_product] at hdd
      rw [hlcm_eq dd.1 hdd.1 dd.2 hdd.2, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by simp only [phi2, one_div]
    rw [hcongr, ← Finset.sum_image (f := fun ab : P → Fin K × Fin K =>
      ∏ p : P, (1 : ℝ) / (p.1 : ℝ) ^ max (ab p).1.1 (ab p).2.1) (g := phi2)
      (fun x hx y hy hxy => hphi2_inj hx hy hxy)]
    exact Finset.sum_le_univ_sum_of_nonneg fun ab => Finset.prod_nonneg fun p _ => by positivity
  have hfactor : ∑ ab : P → Fin K × Fin K, ∏ p : P, (1 : ℝ) / (p.1 : ℝ) ^ max (ab p).1.1 (ab p).2.1 =
      ∏ p : P, ∑ a : Fin K, ∑ b : Fin K, (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b.1 := by
    rw [(Fintype.prod_sum (fun (p : P) (x : Fin K × Fin K) => (1 : ℝ) / (p.1 : ℝ) ^ max x.1.1 x.2.1)).symm]
    refine Finset.prod_congr rfl fun p _ => Fintype.sum_prod_type _
  calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
      ≤ ∏ p : P, ∑ a : Fin K, ∑ b : Fin K, (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b.1 :=
        hstep1.trans (le_of_eq hfactor)
    _ ≤ ∏ p : P, Real.exp (12 / (p.1 : ℝ)) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun p _ => ?_
        have h1 : ∑ a : Fin K, ∑ b : Fin K, (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b.1 =
            ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, (1 : ℝ) / (p.1 : ℝ) ^ max a b := by
          have hin : ∀ a : Fin K, ∑ b : Fin K, (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b.1 =
              ∑ b ∈ Finset.range K, (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b := fun a =>
            Fin.sum_univ_eq_sum_range (fun b => (1 : ℝ) / (p.1 : ℝ) ^ max a.1 b) K
          simp_rw [hin]
          exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range K, (1 : ℝ) / (p.1 : ℝ) ^ max a b) K
        rw [h1]
        exact (prime_lcm_factor p.1 (hP p.1 p.2).two_le K).trans (by linarith [Real.add_one_le_exp (12 / (p.1 : ℝ))])
    _ = Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort P]
        congr 1; refine Finset.sum_congr rfl fun p _ => by ring


lemma card_prime_tuple_le_factorial (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (r d : ℕ), (Finset.univ.filter (fun g : Fin r → P => ∏ i : Fin r, (g i).1 = d)).card ≤ Nat.factorial r := by
  intro r
  induction r with
  | zero =>
    intro d
    calc (Finset.univ.filter (fun g : Fin 0 → P => ∏ i : Fin 0, (g i).1 = d)).card
        ≤ (Finset.univ : Finset (Fin 0 → P)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = Nat.factorial 0 := rfl
  | succ r ih =>
    intro d
    set S := Finset.univ.filter (fun g : Fin (r + 1) → P => ∏ i : Fin (r + 1), (g i).1 = d)
    by_cases hne : S.Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne
      have hg₀_prod : ∏ i : Fin (r + 1), (g₀ i).1 = d := (Finset.mem_filter.1 hg₀).2
      set p₀ : P := g₀ 0
      have hp₀_prime : p₀.1.Prime := hP p₀.1 p₀.2
      have hsub : S ⊆ Finset.univ.biUnion (fun k : Fin (r + 1) =>
          S.filter (fun g => g k = p₀)) := by
        intro g hg
        have hg_prod : ∏ i : Fin (r + 1), (g i).1 = d := (Finset.mem_filter.1 hg).2
        have hdvd : p₀.1 ∣ ∏ i : Fin (r + 1), (g i).1 := by
          rw [hg_prod, ← hg₀_prod]
          exact Finset.dvd_prod_of_mem (fun i => (g₀ i).1) (Finset.mem_univ (0 : Fin (r + 1)))
        obtain ⟨k, _, hk⟩ := hp₀_prime.prime.dvd_finset_prod_iff _ |>.1 hdvd
        have hgk_eq : (g k).1 = p₀.1 := ((Nat.prime_dvd_prime_iff_eq hp₀_prime (hP (g k).1 (g k).2)).1 hk).symm
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_filter.2 ⟨hg, Subtype.ext hgk_eq⟩⟩
      have hfib : ∀ k : Fin (r + 1), (S.filter (fun g => g k = p₀)).card ≤ Nat.factorial r := by
        intro k
        let f : (Fin (r + 1) → P) → (Fin r → P) := fun g j => g (k.succAbove j)
        have hinj : Set.InjOn f (S.filter (fun g => g k = p₀)) := by
          intro g₁ hg₁ g₂ hg₂ hfeq
          funext i
          by_cases hik : i = k
          · subst hik; rw [(Finset.mem_filter.1 hg₁).2, (Finset.mem_filter.1 hg₂).2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            exact congrFun hfeq j
        have himg : (S.filter (fun g => g k = p₀)).image f ⊆
            Finset.univ.filter (fun h : Fin r → P => ∏ j : Fin r, (h j).1 = d / p₀.1) := by
          intro h hh
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
          have hgk : g k = p₀ := (Finset.mem_filter.1 hg).2
          have hg_prod : ∏ i : Fin (r + 1), (g i).1 = d := (Finset.mem_filter.1 (Finset.mem_filter.1 hg).1).2
          have hsplit : p₀.1 * ∏ j : Fin r, (g (k.succAbove j)).1 = d := by
            rw [← hgk, ← Fin.prod_univ_succAbove (fun i => (g i).1) k, hg_prod]
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [← hsplit, Nat.mul_div_cancel_left _ hp₀_prime.pos]
        calc (S.filter (fun g => g k = p₀)).card
            = ((S.filter (fun g => g k = p₀)).image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter (fun h : Fin r → P => ∏ j : Fin r, (h j).1 = d / p₀.1)).card :=
              Finset.card_le_card himg
          _ ≤ Nat.factorial r := ih (d / p₀.1)
      calc S.card
          ≤ (Finset.univ.biUnion (fun k : Fin (r + 1) => S.filter (fun g => g k = p₀))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k : Fin (r + 1), (S.filter (fun g => g k = p₀)).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin (r + 1), Nat.factorial r := Finset.sum_le_sum fun k _ => hfib k
        _ = (r + 1) * Nat.factorial r := by simp
        _ = Nat.factorial (r + 1) := (Nat.factorial_succ r).symm
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

lemma cpow_finset_prod (ι : Type*) (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, 0 < g i) (t : ℝ) :
    ((∏ i ∈ s, g i : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
      ∏ i ∈ s, (g i : ℂ) ^ (-(1 + Complex.I * t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 < g a := hg a (Finset.mem_insert_self a s)
    have hs0 : 0 < ∏ i ∈ s, g i := Finset.prod_pos fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [MRT1.cpow_mul_nat (g a) (∏ i ∈ s, g i) ha0 hs0 t,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Weighted `L²` MVT for `R(1+it) * Q(1+it)^r` where `Q` is supported on primes `P ⊆ [p_lo, p_hi]`. -/
lemma mvt_prod_prime_pow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (p_lo p_hi : ℝ) (hp_lo : 0 < p_lo) (hp_le : p_lo ≤ p_hi) (hP_bnd : ∀ p ∈ P, p_lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ p_hi)
    (r : ℕ) (M T : ℝ) (hM : 0 < M) (hT : 0 < T) (hXlo : 1 ≤ M * p_lo ^ r)
    (b f : ℕ → ℂ) (hb : ∀ m, ‖b m‖ ≤ 1) (hf : ∀ p, ‖f p‖ ≤ 1) :
    ∫ t in (-T)..T,
      ‖(∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))) *
       (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ r‖ ^ 2 ≤
    32 * (T + 2 * M * p_hi ^ r) * ((Nat.factorial r : ℝ) ^ 2 / (M * p_lo ^ r)) *
      Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
  classical
  set Mset := Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊
  set X_lo := M * p_lo ^ r
  set X_hi := 2 * M * p_hi ^ r
  have hp_hi0 : 0 < p_hi := lt_of_lt_of_le hp_lo hp_le
  by_cases hP_empty : P = ∅
  · by_cases hr0 : r = 0
    · subst hr0
      simp only [X_lo, X_hi, hP_empty, pow_zero, mul_one, Finset.sum_empty, mul_zero, Real.exp_zero,
        Nat.factorial_zero, Nat.cast_one, one_pow, one_div]
      have hmvt := MRT1.mvt_l2 Mset M (2 * M) T hM (by linarith) hT
        (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2⟩) b
      have hsum : ∑ m ∈ Mset, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 ≤ 2 / M := by
        calc ∑ m ∈ Mset, ‖b m‖ ^ 2 / (m : ℝ) ^ 2
            ≤ ∑ _m ∈ Mset, (1 / M ^ 2) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmM : M ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
              have h1 : ‖b m‖ ^ 2 ≤ 1 := by nlinarith [hb m, norm_nonneg (b m)]
              calc ‖b m‖ ^ 2 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by gcongr
                _ ≤ 1 / M ^ 2 := by gcongr
          _ = (Mset.card : ℝ) * (1 / M ^ 2) := by simp
          _ ≤ (2 * M) * (1 / M ^ 2) := by
              have hsub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm =>
                Finset.mem_Icc.2 ⟨le_trans (Nat.ceil_pos.2 hM) (Finset.mem_Icc.1 hm).1, (Finset.mem_Icc.1 hm).2⟩
              have hc : (Mset.card : ℝ) ≤ 2 * M :=
                le_trans (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)) (Nat.floor_le (by linarith))
              gcongr
          _ = 2 / M := by field_simp
      calc ∫ t in (-T)..T, ‖∑ m ∈ Mset, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
          ≤ 16 * (T + 2 * M) * (2 / M) := hmvt.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = 32 * (T + 2 * M) * (M⁻¹) := by ring
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have h0 : ∀ t : ℝ, (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ r = 0 := fun t => by
        rw [hP_empty, Finset.sum_empty, zero_pow hr0]
      simp only [h0, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero]
      positivity
  · -- P is nonempty
    set D : Finset ℕ := (Finset.univ : Finset (Fin r → P)).image (fun g => ∏ i : Fin r, (g i).1)
    set c : ℕ → ℂ := fun d => ∑ g ∈ Finset.univ.filter (fun g : Fin r → P => ∏ i : Fin r, (g i).1 = d),
      ∏ i : Fin r, f (g i).1
    have hD_prop : ∀ d ∈ D, 0 < d ∧ (∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) ∧
        p_lo ^ r ≤ (d : ℝ) ∧ (d : ℝ) ≤ p_hi ^ r := by
      intro d hd
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hd
      refine ⟨Finset.prod_pos fun i _ => (hP (g i).1 (g i).2).pos, ?_, ?_, ?_⟩
      · intro p hp hpdvd
        obtain ⟨i, _, hpi⟩ := hp.prime.dvd_finset_prod_iff _ |>.1 hpdvd
        have heq : p = (g i).1 := (Nat.prime_dvd_prime_iff_eq hp (hP (g i).1 (g i).2)).1 hpi
        rw [heq]; exact (g i).2
      · push_cast
        calc p_lo ^ r = ∏ _i : Fin r, p_lo := by simp
          _ ≤ ∏ i : Fin r, ((g i).1 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => hp_lo.le) (fun i _ => (hP_bnd (g i).1 (g i).2).1)
      · push_cast
        calc ∏ i : Fin r, ((g i).1 : ℝ) ≤ ∏ _i : Fin r, p_hi :=
            Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hP_bnd (g i).1 (g i).2).2)
          _ = p_hi ^ r := by simp
    have hc_norm : ∀ d, ‖c d‖ ≤ (Nat.factorial r : ℝ) := fun d => by
      calc ‖c d‖ ≤ ∑ g ∈ Finset.univ.filter (fun g : Fin r → P => ∏ i : Fin r, (g i).1 = d),
            ‖∏ i : Fin r, f (g i).1‖ := norm_sum_le _ _
        _ ≤ ∑ _g ∈ Finset.univ.filter (fun g : Fin r → P => ∏ i : Fin r, (g i).1 = d), (1 : ℝ) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [norm_prod]
            calc ∏ i : Fin r, ‖f (g i).1‖ ≤ ∏ _i : Fin r, (1 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf (g i).1)
              _ = 1 := by simp
        _ = ((Finset.univ.filter (fun g : Fin r → P => ∏ i : Fin r, (g i).1 = d)).card : ℝ) := by simp
        _ ≤ (Nat.factorial r : ℝ) := by exact_mod_cast card_prime_tuple_le_factorial P hP r d
    have hQpow : ∀ t : ℝ, (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ r =
        ∑ d ∈ D, c d * (d : ℂ) ^ (-(1 + Complex.I * t)) := by
      intro t
      have h1 : (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ r =
          ∏ _i : Fin r, ∑ p : P, f p.1 * (p.1 : ℂ) ^ (-(1 + Complex.I * t)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_coe_sort P]
      rw [h1, Fintype.prod_sum]
      have hterm : ∀ g : Fin r → P,
          (∏ i : Fin r, f (g i).1 * ((g i).1 : ℂ) ^ (-(1 + Complex.I * t))) =
          (∏ i : Fin r, f (g i).1) * ((∏ i : Fin r, (g i).1 : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro g
        rw [Finset.prod_mul_distrib, cpow_finset_prod _ _ _ (fun i _ => (hP (g i).1 (g i).2).pos) t]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin r → P => ∏ i : Fin r, (g i).1)
        (fun g _ => Finset.mem_image.2 ⟨g, Finset.mem_univ g, rfl⟩)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.1 hg).2]
    set Nset := Finset.Icc ⌈X_lo⌉₊ ⌊X_hi⌋₊
    set a : ℕ → ℂ := fun n => ∑ d ∈ D.filter (fun d => d ∣ n ∧ n / d ∈ Mset), c d * b (n / d)
    have hprod_eq : ∀ t : ℝ,
        (∑ m ∈ Mset, b m * (m : ℂ) ^ (-(1 + Complex.I * t))) *
          (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ r =
        ∑ n ∈ Nset, a n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      intro t
      rw [hQpow t, Finset.sum_mul]
      have hswap : ∀ m ∈ Mset,
          b m * (m : ℂ) ^ (-(1 + Complex.I * t)) * (∑ d ∈ D, c d * (d : ℂ) ^ (-(1 + Complex.I * t))) =
          ∑ d ∈ D, (c d * b m) * ((m * d : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro m hm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 hM) (Finset.mem_Icc.1 hm).1
        have hd0 : 0 < d := (hD_prop d hd).1
        rw [MRT1.cpow_mul_nat m d hm0 hd0 t]; ring
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      have hinner : ∀ d ∈ D,
          ∑ m ∈ Mset, (c d * b m) * ((m * d : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
          ∑ n ∈ Nset, if d ∣ n ∧ n / d ∈ Mset then (c d * b (n / d)) * (n : ℂ) ^ (-(1 + Complex.I * t)) else 0 := by
        intro d hd
        have hd0 : 0 < d := (hD_prop d hd).1
        have himg : Mset.image (fun m => m * d) ⊆ Nset := by
          intro n hn; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
          rw [Finset.mem_Icc] at hm ⊢
          have hm1 : M ≤ (m : ℝ) := Nat.ceil_le.1 hm.1
          have hm2 : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by linarith)).1 hm.2
          have hd1 : p_lo ^ r ≤ (d : ℝ) := (hD_prop d hd).2.2.1
          have hd2 : (d : ℝ) ≤ p_hi ^ r := (hD_prop d hd).2.2.2
          refine ⟨Nat.ceil_le.2 (by push_cast; nlinarith [pow_pos hp_lo r]),
            (Nat.le_floor_iff (by positivity)).2 (by push_cast; nlinarith [pow_pos hp_hi0 r])⟩
        symm
        rw [← Finset.sum_subset himg]
        · rw [Finset.sum_image (fun x _ y _ hxy => mul_right_cancel₀ hd0.ne' hxy)]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp [dvd_mul_left, Nat.mul_div_cancel m hd0, hm]
        · intro n _ hn'
          by_cases hcond : d ∣ n ∧ n / d ∈ Mset
          · exfalso; apply hn'
            exact Finset.mem_image.2 ⟨n / d, hcond.2, Nat.div_mul_cancel hcond.1⟩
          · simp [hcond]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
    simp_rw [hprod_eq]
    have hmvt := MRT1.mvt_l2 Nset X_lo X_hi T (by positivity) (by positivity) hT
      (fun n hn => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2⟩) a
    have hsum_a : ∑ n ∈ Nset, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        2 * ((Nat.factorial r : ℝ) ^ 2 / X_lo) * Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      have ha_sq : ∀ n, ‖a n‖ ^ 2 ≤ (Nat.factorial r : ℝ) ^ 2 *
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then (1 : ℝ) else 0 := by
        intro n
        have ha1 : ‖a n‖ ≤ (Nat.factorial r : ℝ) * ∑ d ∈ D, if d ∣ n then (1 : ℝ) else 0 := by
          calc ‖a n‖ ≤ ∑ d ∈ D.filter (fun d => d ∣ n ∧ n / d ∈ Mset), ‖c d * b (n / d)‖ := norm_sum_le _ _
            _ ≤ ∑ _d ∈ D.filter (fun d => d ∣ n ∧ n / d ∈ Mset), (Nat.factorial r : ℝ) := by
                refine Finset.sum_le_sum fun d _ => ?_
                rw [norm_mul]
                nlinarith [hc_norm d, hb (n / d), norm_nonneg (c d), norm_nonneg (b (n / d))]
            _ ≤ ∑ _d ∈ D.filter (fun d => d ∣ n), (Nat.factorial r : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
                rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
            _ = (Nat.factorial r : ℝ) * ∑ d ∈ D, if d ∣ n then (1 : ℝ) else 0 := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]; ring
        have hsq1 : ‖a n‖ ^ 2 ≤ ((Nat.factorial r : ℝ) * ∑ d ∈ D, if d ∣ n then (1 : ℝ) else 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ha1 2
        have hsq2 : (∑ d ∈ D, if d ∣ n then (1 : ℝ) else 0) ^ 2 =
            ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then (1 : ℝ) else 0 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
        rw [mul_pow, hsq2] at hsq1; exact hsq1
      calc ∑ n ∈ Nset, ‖a n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Nset, ((Nat.factorial r : ℝ) ^ 2 *
              ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then (1 : ℝ) else 0) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (ha_sq n) (sq_nonneg _)
        _ = (Nat.factorial r : ℝ) ^ 2 * ∑ n ∈ Nset, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if Nat.lcm d₁ d₂ ∣ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_div_assoc, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d₂ _ => by split_ifs <;> ring
        _ = (Nat.factorial r : ℝ) ^ 2 * ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              ∑ n ∈ Nset.filter (fun n => Nat.lcm d₁ d₂ ∣ n), (1 : ℝ) / (n : ℝ) ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ => by rw [Finset.sum_filter]
        _ ≤ (Nat.factorial r : ℝ) ^ 2 * ∑ d₁ ∈ D, ∑ d₂ ∈ D, 2 / (X_lo * (Nat.lcm d₁ d₂ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_) (sq_nonneg _)
            have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hD_prop d₁ hd₁).1.ne' (hD_prop d₂ hd₂).1.ne')
            exact sum_inv_sq_multiples X_lo hXlo ⌊X_hi⌋₊ (Nat.lcm d₁ d₂) hlcm1
        _ = 2 * ((Nat.factorial r : ℝ) ^ 2 / X_lo) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
        _ ≤ 2 * ((Nat.factorial r : ℝ) ^ 2 / X_lo) * Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
            gcongr; exact sum_inv_lcm_smooth P hP D (fun d hd => ⟨(hD_prop d hd).1, (hD_prop d hd).2.1⟩)
    calc ∫ t in (-T)..T, ‖∑ n ∈ Nset, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ 16 * (T + X_hi) * (2 * ((Nat.factorial r : ℝ) ^ 2 / X_lo) * Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))) :=
          hmvt.trans (mul_le_mul_of_nonneg_left hsum_a (by positivity))
      _ = 32 * (T + 2 * M * p_hi ^ r) * ((Nat.factorial r : ℝ) ^ 2 / (M * p_lo ^ r)) *
            Real.exp (12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by ring


/-! ## Parameter bounds for `j ≥ 2` -/

lemma exp_ge_sq_div_two {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu 2
  simpa [Nat.factorial] using h

lemma factorial_le_pow (r : ℕ) : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by
  have h : Nat.factorial r ≤ r ^ r := Nat.factorial_le_pow r
  exact_mod_cast h

lemma one_add_inv_pow_le_exp (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m + 1 : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
  rw [h1]
  calc (1 + 1 / (m : ℝ)) ^ m
      ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp 1 := by congr 1; field_simp

lemma sum_inv_prime_interval_le_three {p_lo p_hi H : ℝ} (hp_lo : 1 ≤ p_lo) (hH : 1 ≤ H)
    (hp_hi : p_hi ≤ p_lo * Real.exp (1 / H)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p_lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ p_hi) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  have hp_lo0 : 0 < p_lo := by linarith
  have hsub : P ⊆ Finset.Icc ⌈p_lo⌉₊ ⌊p_hi⌋₊ := fun p hp =>
    Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hP p hp).1, (Nat.le_floor_iff (by linarith [(hP p hp).1, (hP p hp).2])).2 (hP p hp).2⟩
  have hcard : (P.card : ℝ) ≤ 3 * p_lo := by
    have h1 : (P.card : ℝ) ≤ ((Finset.Icc ⌈p_lo⌉₊ ⌊p_hi⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    by_cases hle : ⌈p_lo⌉₊ ≤ ⌊p_hi⌋₊ + 1
    · rw [Nat.cast_sub hle] at h1; push_cast at h1
      have ha : p_lo ≤ (⌈p_lo⌉₊ : ℝ) := Nat.le_ceil p_lo
      have hb : (⌊p_hi⌋₊ : ℝ) ≤ p_lo * Real.exp (1 / H) := by
        by_cases h0 : 0 ≤ p_hi
        · exact (Nat.floor_le h0).trans hp_hi
        · rw [Nat.floor_of_nonpos (by linarith)]; push_cast; positivity
      have he : Real.exp (1 / H) - 1 ≤ 2 * (1 / H) :=
        MRT1.exp_sub_one_le_two_mul (by positivity) (div_le_one_of_le₀ hH (by linarith))
      have he2 : Real.exp (1 / H) ≤ 3 := by
        have : (1 : ℝ) / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
        linarith
      have hH1 : (1 : ℝ) / H ≤ 1 := div_le_one_of_le₀ hH (by linarith)
      have hprod : p_lo * (Real.exp (1 / H) - 1) ≤ p_lo * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · have : ⌊p_hi⌋₊ + 1 - ⌈p_lo⌉₊ = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [this] at h1; push_cast at h1; linarith
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ P, (1 / p_lo) := Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le hp_lo0 (hP p hp).1
    _ = (P.card : ℝ) * (1 / p_lo) := by simp
    _ ≤ (3 * p_lo) * (1 / p_lo) := by gcongr
    _ = 3 := by field_simp

lemma exp_36_le : Real.exp 36 ≤ (10 : ℝ) ^ 18 := by
  have h1 : Real.exp 36 = (Real.exp 1) ^ 36 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc (Real.exp 1) ^ 36 ≤ (3 : ℝ) ^ 36 := pow_le_pow_left₀ (Real.exp_pos _).le he3 36
    _ ≤ (10 : ℝ) ^ 18 := by norm_num


lemma norm_cpow_sub_le (p : ℕ) (hp : 0 < p) (s t : ℝ) :
    ‖(p : ℂ) ^ (-(1 + Complex.I * s)) - (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
      |s - t| * Real.log (p : ℝ) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [MRT1.cpow_conv p hp s, MRT1.cpow_conv p hp t, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖Complex.exp (↑(-(s * Real.log (p : ℝ))) * Complex.I) -
      Complex.exp (↑(-(t * Real.log (p : ℝ))) * Complex.I)‖ ≤
      |-(s * Real.log (p : ℝ)) - -(t * Real.log (p : ℝ))| := by
    have key : ∀ a b : ℝ, ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
      intro a b
      have e : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
          Complex.exp (↑b * Complex.I) * (Complex.exp (Complex.I * ↑(a - b)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))
    exact key _ _
  have h2 : |-(s * Real.log (p : ℝ)) - -(t * Real.log (p : ℝ))| = |s - t| * Real.log (p : ℝ) := by
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    rw [show -(s * Real.log (p : ℝ)) - -(t * Real.log (p : ℝ)) = -((s - t) * Real.log (p : ℝ)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hlog]
  rw [h2] at h1
  calc (p : ℝ)⁻¹ * ‖Complex.exp (↑(-(s * Real.log (p : ℝ))) * Complex.I) -
        Complex.exp (↑(-(t * Real.log (p : ℝ))) * Complex.I)‖
      ≤ (p : ℝ)⁻¹ * (|s - t| * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |s - t| * Real.log (p : ℝ) / (p : ℝ) := by ring

lemma prime_poly_lipschitz (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hP_log : ∀ p ∈ P, Real.log (p : ℝ) ≤ B)
    (hsum : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 3) (s t : ℝ) :
    ‖(∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * s))) -
      (∑ p ∈ P, f p * (p : ℂ) ^ (-(1 + Complex.I * t)))‖ ≤ 3 * B * |s - t| := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ P, (f p * (p : ℂ) ^ (-(1 + Complex.I * s)) - f p * (p : ℂ) ^ (-(1 + Complex.I * t)))‖
      ≤ ∑ p ∈ P, ‖f p * (p : ℂ) ^ (-(1 + Complex.I * s)) - f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, (B * |s - t| * (1 / (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← mul_sub, norm_mul]
        have hp0 : 0 < p := (hP p hp).pos
        have h1 := norm_cpow_sub_le p hp0 s t
        have h2 : |s - t| * Real.log (p : ℝ) / (p : ℝ) ≤ B * |s - t| * (1 / (p : ℝ)) := by
          have := hP_log p hp
          have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (s - t)]) hpR.le
        calc ‖f p‖ * ‖(p : ℂ) ^ (-(1 + Complex.I * s)) - (p : ℂ) ^ (-(1 + Complex.I * t))‖
            ≤ 1 * (B * |s - t| * (1 / (p : ℝ))) :=
              mul_le_mul (hf p) (h1.trans h2) (norm_nonneg _) (by norm_num)
          _ = B * |s - t| * (1 / (p : ℝ)) := one_mul _
    _ = B * |s - t| * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ B * |s - t| * 3 := by gcongr
    _ = 3 * B * |s - t| := by ring

lemma exp_ge_cube_div_six {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu 3
  simpa [Nat.factorial] using h

set_option maxHeartbeats 2400000 in
theorem cover_proof :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  refine ⟨Real.exp 10000, Real.exp (Real.exp 10000), fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTle => ?_⟩
  intro Pj Qj Js f hfb sm S hS
  set L := Real.log X with hLdef
  set LL := Real.log L with hLLdef
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL_ge : Real.exp 10000 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 10000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hLL_ge : (10000 : ℝ) ≤ LL := by
    rw [hLLdef, ← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hL_ge
  have hL1 : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (10000 : ℝ)]) hL_ge
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 < LL := by linarith
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos _) hP₀
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlP : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hP₀
  have hlQ : 10000 ≤ Real.log Q₁ := le_trans hlP (Real.log_le_log hP0 hPQ)
  have hlP0 : 0 < Real.log P₁ := by linarith
  have hlQ0 : 0 < Real.log Q₁ := by linarith
  have hT0 : 0 < T := by linarith
  have hsqrtL_ge : (1000 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL0.le]
    have h1 := exp_ge_cube_div_six (u := (10000 : ℝ)) (by norm_num)
    linarith
  have h1_mem_Js : 1 ∈ Js := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, Nat.le_floor (by rw [Nat.cast_one, ← hLdef]; linarith [hsqrtL_ge])⟩, ?_⟩
    simpa [Qj] using hQX
  have hJs_ne : Js.Nonempty := ⟨1, h1_mem_Js⟩
  set j : ℕ := Js.max' hJs_ne with hjdef
  have hj_mem : j ∈ Js := Finset.max'_mem Js hJs_ne
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj_mem).1).1
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hQj_le : Qj j ≤ Real.exp (Real.sqrt L) := (Finset.mem_filter.1 hj_mem).2
  have hPj_log : ∀ k : ℕ, 1 ≤ k →
      Real.log (Pj k) = if k = 1 then Real.log P₁ else (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁ := by
    intro k _; by_cases hk : k = 1 <;> simp [Pj, hk]
  have hQj_log : ∀ k : ℕ, 1 ≤ k →
      Real.log (Qj k) = if k = 1 then Real.log Q₁ else (k : ℝ) ^ (4 * k + 2) * Real.log Q₁ ^ k := by
    intro k _; by_cases hk : k = 1 <;> simp [Qj, hk]
  have hPj_pos : ∀ k : ℕ, 1 ≤ k → 0 < Pj k := by intro k _; by_cases hk : k = 1 <;> simp [Pj, hk, hP0, Real.exp_pos]
  have hQj_pos : ∀ k : ℕ, 1 ≤ k → 0 < Qj k := by intro k _; by_cases hk : k = 1 <;> simp [Qj, hk, hQ0, Real.exp_pos]
  -- Show Real.sqrt L < Real.log (Qj (j + 1))
  have hQj_succ_gt : Real.sqrt L < Real.log (Qj (j + 1)) := by
    by_cases htop : j + 1 ≤ ⌊Real.sqrt L⌋₊
    · have hnot : j + 1 ∉ Js := fun h => by have := Finset.le_max' Js (j + 1) h; omega
      rw [Finset.mem_filter, Finset.mem_Icc] at hnot
      push Not at hnot
      have hgt : Real.exp (Real.sqrt L) < Qj (j + 1) := hnot ⟨by omega, htop⟩
      rw [← Real.log_exp (Real.sqrt L)]
      exact Real.log_lt_log (Real.exp_pos _) hgt
    · rw [hQj_log (j + 1) (by omega), if_neg (by omega)]
      have hlt : Real.sqrt L < (j + 1 : ℝ) := by
        have : ⌊Real.sqrt L⌋₊ < j + 1 := by omega
        have := Nat.lt_floor_add_one (Real.sqrt L)
        have hcast : ((⌊Real.sqrt L⌋₊ + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊Real.sqrt L⌋₊ + 1 ≤ j + 1)
        push_cast at hcast; linarith
      have h1 : (j + 1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1) + 2) := by
        push_cast
        calc (j : ℝ) + 1 = ((j : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((j : ℝ) + 1) ^ (4 * (j + 1) + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ (j + 1) := one_le_pow₀ (by linarith)
      nlinarith
  -- Key lower bound: 110 * LL ≤ Real.log (Pj j)
  have hlPj_ge : 110 * LL ≤ Real.log (Pj j) := by
    have hlogP_ge_480 : 480 * Real.log (Real.log Q₁) ≤ Real.log P₁ := by
      have h1 := Real.log_le_log (by positivity) hlogQ
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    by_cases hj_eq1 : j = 1
    · rw [hj_eq1] at hQj_succ_gt ⊢
      rw [hPj_log 1 le_rfl, if_pos rfl]
      rw [hQj_log 2 (by norm_num), if_neg (by norm_num)] at hQj_succ_gt
      have h1 : Real.log (Real.sqrt L) < Real.log ((2 : ℝ) ^ 10 * Real.log Q₁ ^ 2) :=
        Real.log_lt_log (by positivity) (by simpa using hQj_succ_gt)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL0, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast at h1; linarith
    · have hj2 : 2 ≤ j := by omega
      rw [hPj_log j hj1, if_neg hj_eq1]
      rw [hQj_log (j + 1) (by omega), if_neg (by omega)] at hQj_succ_gt
      -- Show Real.sqrt L ≤ 3 * exp 4 * (Real.log (Pj j))^4
      set A := (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁
      have hA_pos : 0 < A := by positivity
      have hratio : ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1) + 2) ≤ 3 * Real.exp 4 * ((j : ℝ) ^ (4 * j)) ^ 2 := by
        have h1 : ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1) + 2) = ((j + 1 : ℕ) : ℝ) ^ (4 * j) * ((j + 1 : ℕ) : ℝ) ^ 6 := by
          rw [← pow_add, show 4 * (j + 1) + 2 = 4 * j + 6 by omega]
        have h2 : ((j + 1 : ℕ) : ℝ) ^ (4 * j) ≤ Real.exp 4 * (j : ℝ) ^ (4 * j) := by
          have hd : (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ j ≤ Real.exp 1 := by
            push_cast; exact one_add_inv_pow_le_exp j hj1
          have hd4 : (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ (4 * j) ≤ Real.exp 4 := by
            rw [mul_comm, pow_mul]
            calc _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [div_pow, div_le_iff₀ (pow_pos hj_pos _)] at hd4; exact hd4
        have h3 : ((j + 1 : ℕ) : ℝ) ^ 6 ≤ 3 * (j : ℝ) ^ (4 * j) := by
          have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (j : ℝ) := by
            push_cast
            have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            linarith
          have hpow6 : ((j + 1 : ℕ) : ℝ) ^ 6 ≤ ((3 / 2 : ℝ) * (j : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hj1_le 6
          have h6_le : (j : ℝ) ^ 6 ≤ (j : ℝ) ^ (4 * j) / 4 := by
            have h1' : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ 6 * (j : ℝ) ^ (4 * j - 6) := by rw [← pow_add]; congr 1; omega
            have h2' : (4 : ℝ) ≤ (j : ℝ) ^ (4 * j - 6) := by
              calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                _ ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hj2) 2
                _ ≤ (j : ℝ) ^ (4 * j - 6) := pow_le_pow_right₀ (by exact_mod_cast hj1) (by omega)
            rw [h1', le_div_iff₀ (by norm_num)]; nlinarith [pow_nonneg hj_pos.le 6]
          calc ((j + 1 : ℕ) : ℝ) ^ 6 ≤ (3 / 2 : ℝ) ^ 6 * (j : ℝ) ^ 6 := by rw [mul_pow] at hpow6; exact hpow6
            _ ≤ (3 / 2 : ℝ) ^ 6 * ((j : ℝ) ^ (4 * j) / 4) := by gcongr
            _ ≤ 3 * (j : ℝ) ^ (4 * j) := by norm_num; nlinarith [pow_nonneg hj_pos.le (4 * j)]
        rw [h1]
        calc ((j + 1 : ℕ) : ℝ) ^ (4 * j) * ((j + 1 : ℕ) : ℝ) ^ 6
            ≤ (Real.exp 4 * (j : ℝ) ^ (4 * j)) * (3 * (j : ℝ) ^ (4 * j)) := by gcongr
          _ = 3 * Real.exp 4 * ((j : ℝ) ^ (4 * j)) ^ 2 := by ring
      have hqpow : Real.log Q₁ ^ (j + 1) ≤ (Real.log Q₁ ^ (j - 1)) ^ 3 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
      have hsqrt_le : Real.sqrt L ≤ 3 * Real.exp 4 * A ^ 4 := by
        have hA2 : ((j : ℝ) ^ (4 * j)) ^ 2 * (Real.log Q₁ ^ (j - 1)) ^ 3 ≤ A ^ 4 := by
          have h1 : ((j : ℝ) ^ (4 * j)) ^ 2 ≤ ((j : ℝ) ^ (4 * j)) ^ 4 :=
            pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hj1)) (by norm_num)
          have h2 : (Real.log Q₁ ^ (j - 1)) ^ 3 ≤ (Real.log Q₁ ^ (j - 1)) ^ 4 :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by norm_num)
          have h3 : (1 : ℝ) ≤ Real.log P₁ ^ 4 := one_le_pow₀ (by linarith)
          have h12 : ((j : ℝ) ^ (4 * j)) ^ 2 * (Real.log Q₁ ^ (j - 1)) ^ 3 ≤
              ((j : ℝ) ^ (4 * j)) ^ 4 * (Real.log Q₁ ^ (j - 1)) ^ 4 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          calc ((j : ℝ) ^ (4 * j)) ^ 2 * (Real.log Q₁ ^ (j - 1)) ^ 3
              ≤ ((j : ℝ) ^ (4 * j)) ^ 4 * (Real.log Q₁ ^ (j - 1)) ^ 4 * 1 := by linarith
            _ ≤ ((j : ℝ) ^ (4 * j)) ^ 4 * (Real.log Q₁ ^ (j - 1)) ^ 4 * Real.log P₁ ^ 4 :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = A ^ 4 := by simp only [A]; ring
        calc Real.sqrt L ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1) + 2) * Real.log Q₁ ^ (j + 1) := hQj_succ_gt.le
          _ ≤ (3 * Real.exp 4 * ((j : ℝ) ^ (4 * j)) ^ 2) * (Real.log Q₁ ^ (j - 1)) ^ 3 := by gcongr
          _ = 3 * Real.exp 4 * (((j : ℝ) ^ (4 * j)) ^ 2 * (Real.log Q₁ ^ (j - 1)) ^ 3) := by ring
          _ ≤ 3 * Real.exp 4 * A ^ 4 := by gcongr
      -- Take logs: (1/2) LL ≤ log(3) + 4 + 4 log A -> A ≥ 110 * LL
      have hlogA : (1 / 8 : ℝ) * LL - 2 ≤ Real.log A := by
        have h1 := Real.log_le_log (by positivity) hsqrt_le
        rw [Real.sqrt_eq_rpow, Real.log_rpow hL0, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h1
        have hl3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        push_cast at h1; linarith
      have hA_exp : Real.exp ((1 / 8 : ℝ) * LL - 2) ≤ A := by
        rw [← Real.exp_log hA_pos]; exact Real.exp_le_exp.2 hlogA
      have hcub : ((1 / 8 : ℝ) * LL - 2) ^ 3 / 6 ≤ Real.exp ((1 / 8 : ℝ) * LL - 2) := by
        have h := Real.pow_div_factorial_le_exp ((1 / 8 : ℝ) * LL - 2) (by linarith) 3
        simpa [Nat.factorial] using h
      have hu : (1000 : ℝ) ≤ (1 / 8 : ℝ) * LL - 2 := by linarith
      have hu2 : (1000000 : ℝ) ≤ ((1 / 8 : ℝ) * LL - 2) ^ 2 := by nlinarith only [hu]
      have hu3 : 1000000 * ((1 / 8 : ℝ) * LL - 2) ≤ ((1 / 8 : ℝ) * LL - 2) ^ 3 := by
        have hpow : ((1 / 8 : ℝ) * LL - 2) ^ 3 = ((1 / 8 : ℝ) * LL - 2) ^ 2 * ((1 / 8 : ℝ) * LL - 2) := by ring
        rw [hpow]; nlinarith only [hu, hu2]
      linarith only [hA_exp, hcub, hu3, hLL_ge]
  -- Now set up Hj, αj, Ij for this j = Js.max'
  set Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) with hHjdef
  set αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ))) with hαjdef
  set Ij : Finset ℕ := Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊ with hIjdef
  have hH1_ge : 100 ≤ P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
      have hr' : Real.log Q₁ ^ (1 / 3 : ℝ) = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlQ0.le]; norm_num
      rw [hr']; exact Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    have h2 : 100 * P₁ ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := by
      have h100 : (100 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
        rw [Real.rpow_def_of_pos hP0]; linarith [Real.add_one_le_exp (Real.log P₁ * (119 / 1440 : ℝ))]
      calc 100 * P₁ ^ (1 / 1440 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) * P₁ ^ (1 / 1440 : ℝ) := by gcongr
        _ = P₁ ^ ((119 / 1440 : ℝ) + 1 / 1440) := (Real.rpow_add hP0 _ _).symm
        _ = P₁ ^ (1 / 12 : ℝ) := by congr 1; norm_num
    nlinarith
  have hHj_ge : 100 ≤ Hj := by
    rw [hHjdef, mul_div_assoc]
    have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj1)
    nlinarith
  have hHj0 : 0 < Hj := by linarith
  have hαj_pos : 0 < αj := by
    simp only [hαjdef]
    have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have : 1 / (2 * (j : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h2αj_le : 2 * αj ≤ 1 / 3 := by
    simp only [hαjdef]
    have : (0 : ℝ) ≤ 1 / (2 * (j : ℝ)) := by positivity
    linarith
  -- For each k ∈ S, extract t_k ∈ [k, k+1] with |t_k| ≤ T and a witness w_k ∈ Ij
  have hkw_ex : ∀ k ∈ S, ∃ tk : ℝ, ∃ w ∈ Ij,
      (k : ℝ) ≤ tk ∧ tk ≤ (k : ℝ) + 1 ∧ |tk| ≤ T ∧
      Real.exp (-αj * (w : ℝ) / Hj) <
        ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((w : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((w + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * tk))‖ := by
    intro k hk
    obtain ⟨_, _, tk, hk1, hk2, htT, hU⟩ := hS k hk
    have hnot := hU j hj_mem
    simp only [sm, not_forall, not_le] at hnot
    obtain ⟨w, hw, hgt⟩ := hnot
    exact ⟨tk, w, hw, hk1, hk2, htT, hgt⟩
  choose tk wk hwk_mem htk_lo htk_hi htk_T htk_gt using hkw_ex
  -- Bound the fiber for each parity r ∈ {0, 1} and each w ∈ Ij
  have hfib_bd : ∀ (par : ℤ), ∀ w ∈ Ij,
      ((S.filter (fun k => k % 2 = par ∧ if hk : k ∈ S then wk k hk = w else False)).card : ℝ) ≤
        X ^ (355 / 1000 : ℝ) := by
    intro par w hw
    set F := S.filter (fun k => k % 2 = par ∧ if hk : k ∈ S then wk k hk = w else False)
    set u_w := (w : ℝ) / Hj
    have huw_lo : 108 * LL ≤ u_w := by
      have h1 : (⌊Hj * Real.log (Pj j)⌋₊ : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).1
      have h2 : Hj * Real.log (Pj j) - 1 ≤ (w : ℝ) := by linarith [Nat.lt_floor_add_one (Hj * Real.log (Pj j))]
      have h3 : Real.log (Pj j) - 1 / Hj ≤ u_w := by
        have : (Hj * Real.log (Pj j) - 1) / Hj ≤ u_w := div_le_div_of_nonneg_right h2 hHj0.le
        have hrew : (Hj * Real.log (Pj j) - 1) / Hj = Real.log (Pj j) - 1 / Hj := by field_simp
        linarith
      have hinv : 1 / Hj ≤ 1 := div_le_one_of_le₀ (by linarith) hHj0.le
      linarith
    have huw_pos : 0 < u_w := by linarith
    have huw_hi : u_w ≤ Real.sqrt L := by
      have h1 : (w : ℝ) ≤ (⌊Hj * Real.log (Qj j)⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).2
      have hlQj_nn : 0 ≤ Real.log (Qj j) := by rw [hQj_log j hj1]; split_ifs <;> positivity
      have h2 : (w : ℝ) ≤ Hj * Real.log (Qj j) := le_trans h1 (Nat.floor_le (mul_nonneg hHj0.le hlQj_nn))
      have h3 : u_w ≤ Real.log (Qj j) := (div_le_iff₀ hHj0).2 (by linarith)
      have h4 : Real.log (Qj j) ≤ Real.sqrt L := by
        rw [← Real.log_exp (Real.sqrt L)]; exact Real.log_le_log (hQj_pos j hj1) hQj_le
      linarith
    set P_w := (Finset.Icc ⌈max (Pj j) (Real.exp u_w)⌉₊
        ⌊min (Qj j) (Real.exp (((w + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime
    set p_lo := Real.exp u_w
    set p_hi := Real.exp (((w + 1 : ℕ) : ℝ) / Hj)
    have hp_hi_eq : p_hi = p_lo * Real.exp (1 / Hj) := by
      simp only [p_hi, p_lo, u_w, ← Real.exp_add]; congr 1; push_cast; ring
    have hp_le : p_lo ≤ p_hi := by rw [hp_hi_eq]; exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
    have hP_bnd : ∀ p ∈ P_w, p_lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ p_hi := fun p hp => by
      have hi := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
      exact ⟨le_trans (le_max_right _ _) (Nat.ceil_le.1 hi.1),
        le_trans ((Nat.le_floor_iff (le_min (hQj_pos j hj1).le (Real.exp_pos _).le)).1 hi.2) (min_le_right _ _)⟩
    have hP_log : ∀ p ∈ P_w, Real.log (p : ℝ) ≤ Real.sqrt L := fun p hp => by
      have hi := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
      have hp_leQ : (p : ℝ) ≤ Qj j := le_trans ((Nat.le_floor_iff (le_min (hQj_pos j hj1).le (Real.exp_pos _).le)).1 hi.2) (min_le_left _ _)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
      rw [← Real.log_exp (Real.sqrt L)]; exact Real.log_le_log hp0 (le_trans hp_leQ hQj_le)
    have hsum_P : ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ) ≤ 3 :=
      sum_inv_prime_interval_le_three (Real.one_le_exp huw_pos.le) (by linarith) hp_hi_eq.le P_w hP_bnd
    set Qw : ℝ → ℂ := fun s => ∑ p ∈ P_w, f p * (p : ℂ) ^ (-(1 + Complex.I * s))
    set V : ℝ := Real.exp (-αj * u_w)
    set δ : ℝ := V / (6 * Real.sqrt L)
    have hV_pos : 0 < V := Real.exp_pos _
    have hV_le1 : V ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 6 := by
      simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    set r : ℕ := ⌈L / u_w⌉₊
    have hr1 : 1 ≤ r := Nat.ceil_pos.2 (div_pos hL0 huw_pos)
    have hruw_ge : L ≤ (r : ℝ) * u_w := (div_le_iff₀ huw_pos).1 (Nat.le_ceil _)
    have hruw_le : (r : ℝ) * u_w ≤ L + u_w := by
      have h1 : (r : ℝ) < L / u_w + 1 := Nat.ceil_lt_add_one (div_nonneg hL0.le huw_pos.le)
      have h2 := mul_lt_mul_of_pos_right h1 huw_pos
      rw [add_mul, div_mul_cancel₀ _ huw_pos.ne', one_mul] at h2; exact h2.le
    -- Disjoint intervals [t_k - δ, t_k + δ] ⊆ [-(T + 1), T + 1]
    let Ik : ℤ → Set ℝ := fun k => if hk : k ∈ S then Set.Icc (tk k hk - δ) (tk k hk + δ) else ∅
    have hIk_meas : ∀ k ∈ F, MeasurableSet (Ik k) := fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.1 hk).1
      simp only [Ik, dif_pos hkS]; exact measurableSet_Icc
    have hIk_disj : (F : Set ℤ).PairwiseDisjoint Ik := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk1S : k₁ ∈ S := (Finset.mem_filter.1 hk₁).1
      have hk2S : k₂ ∈ S := (Finset.mem_filter.1 hk₂).1
      have hm1 : k₁ % 2 = par := (Finset.mem_filter.1 hk₁).2.1
      have hm2 : k₂ % 2 = par := (Finset.mem_filter.1 hk₂).2.1
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      simp only [Ik, dif_pos hk1S, dif_pos hk2S, Set.mem_Icc] at hs1 hs2
      have h1lo := htk_lo k₁ hk1S; have h1hi := htk_hi k₁ hk1S
      have h2lo := htk_lo k₂ hk2S; have h2hi := htk_hi k₂ hk2S
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 2 ≤ k₂)
        linarith
      · have : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₂ + 2 ≤ k₁)
        linarith
    have hIk_sub : (⋃ k ∈ F, Ik k) ⊆ Set.Icc (-(T + 1)) (T + 1) := by
      intro s hs; simp only [Set.mem_iUnion] at hs
      obtain ⟨k, hk, hsk⟩ := hs
      have hkS : k ∈ S := (Finset.mem_filter.1 hk).1
      simp only [Ik, dif_pos hkS, Set.mem_Icc] at hsk
      have hT := abs_le.1 (htk_T k hkS)
      exact ⟨by linarith, by linarith⟩
    have hQw_cont : Continuous Qw := by
      apply continuous_finset_sum; intro p hp
      have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
      have : (fun t : ℝ => f p * (p : ℂ) ^ (-(1 + Complex.I * t))) =
          fun t => f p * ((p : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log p)) * I)) :=
        funext fun t => by rw [MRT1.cpow_conv p hp0 t]
      rw [this]; fun_prop
    have hQw_int : IntegrableOn (fun s => ‖Qw s ^ r‖ ^ 2) (Set.Icc (-(T + 1)) (T + 1)) volume :=
      (((hQw_cont.pow r).norm).pow 2).continuousOn.integrableOn_Icc
    -- Lower bound on each interval Ik k
    have hIk_lb : ∀ k ∈ F, (2 * δ) * (V / 2) ^ (2 * r) ≤ ∫ s in Ik k, ‖Qw s ^ r‖ ^ 2 := by
      intro k hk
      have hkS : k ∈ S := (Finset.mem_filter.1 hk).1
      have hwk : wk k hkS = w := by simpa [dif_pos hkS] using (Finset.mem_filter.1 hk).2.2
      simp only [Ik, dif_pos hkS]
      have hpt : ∀ s ∈ Set.Icc (tk k hkS - δ) (tk k hkS + δ), (V / 2) ^ (2 * r) ≤ ‖Qw s ^ r‖ ^ 2 := by
        intro s hs
        have hdiff := prime_poly_lipschitz P_w (fun p hp => (Finset.mem_filter.1 hp).2) f hfb
          (Real.sqrt L) (Real.sqrt_nonneg _) hP_log hsum_P s (tk k hkS)
        have hst : |s - tk k hkS| ≤ δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlip : ‖Qw s - Qw (tk k hkS)‖ ≤ V / 2 := by
          calc ‖Qw s - Qw (tk k hkS)‖ ≤ 3 * Real.sqrt L * |s - tk k hkS| := hdiff
            _ ≤ 3 * Real.sqrt L * δ := by gcongr
            _ = V / 2 := by simp only [δ]; field_simp; ring
        have hgt : V < ‖Qw (tk k hkS)‖ := by
          have h0 := htk_gt k hkS; rw [hwk] at h0
          have hVeq : V = Real.exp (-αj * (w : ℝ) / Hj) := by simp only [V, u_w]; congr 1; ring
          rw [hVeq]; exact h0
        have htri : ‖Qw (tk k hkS)‖ ≤ ‖Qw s‖ + ‖Qw s - Qw (tk k hkS)‖ := by
          have := norm_sub_le (Qw s) (Qw s - Qw (tk k hkS)); simpa using this
        have hlb : V / 2 ≤ ‖Qw s‖ := by linarith
        rw [norm_pow, ← pow_mul, mul_comm r 2]
        exact pow_le_pow_left₀ (by positivity) hlb (2 * r)
      calc (2 * δ) * (V / 2) ^ (2 * r)
          = ∫ _s in Set.Icc (tk k hkS - δ) (tk k hkS + δ), (V / 2) ^ (2 * r) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
        _ ≤ ∫ s in Set.Icc (tk k hkS - δ) (tk k hkS + δ), ‖Qw s ^ r‖ ^ 2 :=
              MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
                (hQw_int.mono_set (fun s hs => hIk_sub (Set.mem_biUnion hk (by simpa [Ik, dif_pos hkS] using hs))))
                measurableSet_Icc hpt
    -- Upper bound via mvt_prod_prime_pow with M = 1, b = fun m => if m = 1 then 1 else 0
    have hupper : ∫ s in (-(T + 1))..(T + 1), ‖Qw s ^ r‖ ^ 2 ≤
        96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hj) := by
      have hMp_ge_X : X ≤ 1 * p_lo ^ r := by
        rw [one_mul, show p_lo ^ r = Real.exp ((r : ℝ) * u_w) from (Real.exp_nat_mul u_w r).symm, ← Real.exp_log hX0]
        exact Real.exp_le_exp.2 hruw_ge
      have hXlo1 : 1 ≤ 1 * p_lo ^ r := le_trans (by linarith [Real.add_one_le_exp (Real.exp 10000)]) hMp_ge_X
      have hmvt := mvt_prod_prime_pow P_w (fun p hp => (Finset.mem_filter.1 hp).2) p_lo p_hi
        (Real.exp_pos _) hp_le hP_bnd r 1 (T + 1) (by norm_num) (by linarith) hXlo1
        (fun m => if m = 1 then (1 : ℂ) else 0) f
        (fun m => by split_ifs <;> simp) hfb
      have h1sum : ∀ s : ℝ, (∑ m ∈ Finset.Icc ⌈(1 : ℝ)⌉₊ ⌊2 * (1 : ℝ)⌋₊,
          (if m = 1 then (1 : ℂ) else 0) * (m : ℂ) ^ (-(1 + Complex.I * s))) = 1 := by
        intro s
        have hI : Finset.Icc ⌈(1 : ℝ)⌉₊ ⌊2 * (1 : ℝ)⌋₊ = {1, 2} := by
          have h1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
          have h2 : ⌊2 * (1 : ℝ)⌋₊ = 2 := by norm_num
          rw [h1, h2]; decide
        rw [hI]; simp
      simp_rw [h1sum, one_mul] at hmvt
      have hexp12 : Real.exp (12 * ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ)) ≤ (10 : ℝ) ^ 18 :=
        (Real.exp_le_exp.2 (by linarith)).trans exp_36_le
      have hT_hi : (T + 1) + 2 * 1 * p_hi ^ r ≤ 3 * (1 * p_lo ^ r) * Real.exp ((r : ℝ) / Hj) := by
        have hpr : p_hi ^ r = p_lo ^ r * Real.exp ((r : ℝ) / Hj) := by
          rw [hp_hi_eq, mul_pow]; congr 1; rw [← Real.exp_nat_mul, mul_one_div]
        rw [hpr]
        have h1 : 1 ≤ Real.exp ((r : ℝ) / Hj) := Real.one_le_exp (by positivity)
        have h2 : T + 1 ≤ 1 * p_lo ^ r := by linarith [Real.add_one_le_exp (Real.exp 10000)]
        nlinarith [pow_pos (Real.exp_pos u_w) r]
      calc ∫ s in (-(T + 1))..(T + 1), ‖Qw s ^ r‖ ^ 2
          ≤ 32 * ((T + 1) + 2 * 1 * p_hi ^ r) * ((Nat.factorial r : ℝ) ^ 2 / (1 * p_lo ^ r)) *
              Real.exp (12 * ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ)) := by simpa only [one_mul] using hmvt
        _ ≤ 32 * (3 * (1 * p_lo ^ r) * Real.exp ((r : ℝ) / Hj)) *
              ((Nat.factorial r : ℝ) ^ 2 / (1 * p_lo ^ r)) * (10 : ℝ) ^ 18 := by gcongr
        _ = 96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hj) := by
            have hplo0 : p_lo ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hplo0]; ring
    have hF_ineq : (F.card : ℝ) * (2 * δ) * (V / 2) ^ (2 * r) ≤
        96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hj) := by
      have h1 : (F.card : ℝ) * ((2 * δ) * (V / 2) ^ (2 * r)) ≤ ∑ k ∈ F, ∫ s in Ik k, ‖Qw s ^ r‖ ^ 2 := by
        calc (F.card : ℝ) * ((2 * δ) * (V / 2) ^ (2 * r))
            = ∑ _k ∈ F, ((2 * δ) * (V / 2) ^ (2 * r)) := by simp
          _ ≤ ∑ k ∈ F, ∫ s in Ik k, ‖Qw s ^ r‖ ^ 2 := Finset.sum_le_sum hIk_lb
      have h2 : ∑ k ∈ F, ∫ s in Ik k, ‖Qw s ^ r‖ ^ 2 = ∫ s in (⋃ k ∈ F, Ik k), ‖Qw s ^ r‖ ^ 2 :=
        (MeasureTheory.integral_biUnion_finset F hIk_meas hIk_disj
          (fun k hk => hQw_int.mono_set (fun s hs => hIk_sub (Set.mem_biUnion hk hs)))).symm
      have h3 : ∫ s in (⋃ k ∈ F, Ik k), ‖Qw s ^ r‖ ^ 2 ≤ ∫ s in (-(T + 1))..(T + 1), ‖Qw s ^ r‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set hQw_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hIk_sub)
      linarith [h1, h2, h3, hupper]
    -- Solve for F.card ≤ X^(355/1000) via log bound!
    have hF_le : (F.card : ℝ) ≤
        (96 * (10 : ℝ) ^ 18 / (2 * δ)) * (4 : ℝ) ^ r * Real.exp (2 * αj * (r : ℝ) * u_w) *
          ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hj) := by
      have hV2 : (V / 2) ^ (2 * r) = Real.exp (-2 * αj * (r : ℝ) * u_w) / (4 : ℝ) ^ r := by
        rw [div_pow, show V ^ (2 * r) = Real.exp (-2 * αj * (r : ℝ) * u_w) by
            simp only [V, ← Real.exp_nat_mul]; push_cast; congr 1; ring,
          show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
      rw [hV2] at hF_ineq
      have hpos : 0 < 2 * δ * (Real.exp (-2 * αj * (r : ℝ) * u_w) / (4 : ℝ) ^ r) := by positivity
      have hdiv : (F.card : ℝ) ≤
          (96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hj)) /
            (2 * δ * (Real.exp (-2 * αj * (r : ℝ) * u_w) / (4 : ℝ) ^ r)) :=
        (le_div_iff₀ hpos).2 (by linarith [hF_ineq])
      refine hdiv.trans (le_of_eq ?_)
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      have hexp0 : Real.exp (-2 * αj * (r : ℝ) * u_w) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hδ0, hexp0]
      rw [← Real.exp_add]
      symm
      rw [Real.exp_eq_one_iff]
      ring
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hfac_exp : ((Nat.factorial r : ℝ) ^ 2) ≤ Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) := by
      have h1 : (Nat.factorial r : ℝ) ^ 2 ≤ ((r : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) (factorial_le_pow r) 2
      have h2 : ((r : ℝ) ^ r) ^ 2 = Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]; congr 1; push_cast; ring
      rw [← h2]; exact h1
    have hr_le : (r : ℝ) ≤ L / (105 * LL) := by
      have h1 : (r : ℝ) ≤ L / u_w + 1 := (Nat.ceil_lt_add_one (div_nonneg hL0.le huw_pos.le)).le
      have h2 : L / u_w ≤ L / (108 * LL) := div_le_div_of_nonneg_left hL0.le (by positivity) huw_lo
      have h3 : (1 : ℝ) ≤ L / (5000 * LL) := by
        rw [one_le_div (by positivity)]
        have : LL ^ 2 / 2 ≤ L := by rw [← Real.exp_log hL0]; exact exp_ge_sq_div_two hLL0.le
        nlinarith only [this, hLL_ge]
      calc (r : ℝ) ≤ L / u_w + 1 := h1
        _ ≤ L / (108 * LL) + L / (5000 * LL) := add_le_add h2 h3
        _ ≤ L / (105 * LL) := by
          have ha : L / (108 * LL) + L / (5000 * LL) = (1 / 108 + 1 / 5000 : ℝ) * (L / LL) := by ring
          have hb : L / (105 * LL) = (1 / 105 : ℝ) * (L / LL) := by ring
          nlinarith [div_pos hL0 hLL0]
    have hlogr_le : Real.log (r : ℝ) ≤ LL := by
      have h1 : (r : ℝ) ≤ L := le_trans hr_le (div_le_self hL0.le (by linarith))
      exact Real.log_le_log hr_pos h1
    have h4r : (4 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 4) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; ring_nf
    have hdelta_inv : 96 * (10 : ℝ) ^ 18 / (2 * δ) ≤ Real.exp (2 * Real.sqrt L) := by
      have h1 : 96 * (10 : ℝ) ^ 18 / (2 * δ) = 288 * (10 : ℝ) ^ 18 * Real.sqrt L * Real.exp (αj * u_w) := by
        simp only [δ, V, neg_mul, Real.exp_neg]; field_simp; ring
      rw [h1]
      have h2 : 288 * (10 : ℝ) ^ 18 * Real.sqrt L ≤ Real.exp (Real.sqrt L) := by
        have hcb := exp_ge_cube_div_six (u := Real.sqrt L) (Real.sqrt_nonneg _)
        have hsq := Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hL0.le
        -- Wait: sqrt L ≥ exp(5000) ≥ 10^100, so (sqrt L)^3 / 6 ≥ 10^24 * sqrt L!
        have hs_big : (10 : ℝ) ^ 12 ≤ Real.sqrt L := by
          rw [Real.le_sqrt (by norm_num) hL0.le]
          have h10 := Real.pow_div_factorial_le_exp (10000 : ℝ) (by norm_num) 10
          have h10' : (10 : ℝ) ^ 24 ≤ Real.exp 10000 := by
            have : (10000 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) ≥ (10 : ℝ) ^ 24 := by norm_num [Nat.factorial]
            linarith
          linarith
        nlinarith [sq_nonneg (Real.sqrt L)]
      have h3 : Real.exp (αj * u_w) ≤ Real.exp (Real.sqrt L) := Real.exp_le_exp.2 (by nlinarith)
      calc 288 * (10 : ℝ) ^ 18 * Real.sqrt L * Real.exp (αj * u_w)
          ≤ Real.exp (Real.sqrt L) * Real.exp (Real.sqrt L) := by gcongr
        _ = Real.exp (2 * Real.sqrt L) := by rw [← Real.exp_add]; congr 1; ring
    have hsqrt_small : Real.sqrt L ≤ L / 10000 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : (10 : ℝ) ^ 8 ≤ L := by
        have := exp_ge_cube_div_six (u := (10000 : ℝ)) (by norm_num); linarith
      nlinarith
    calc (F.card : ℝ)
        ≤ Real.exp (2 * Real.sqrt L) * Real.exp ((r : ℝ) * Real.log 4) * Real.exp (2 * αj * (r : ℝ) * u_w) *
            Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) * Real.exp ((r : ℝ) / Hj) :=
          hF_le.trans (by rw [← h4r]; gcongr)
      _ = Real.exp (2 * Real.sqrt L + (r : ℝ) * Real.log 4 + 2 * αj * ((r : ℝ) * u_w) +
            2 * (r : ℝ) * Real.log (r : ℝ) + (r : ℝ) / Hj) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((355 / 1000 : ℝ) * L) := by
          apply Real.exp_le_exp.2
          have hl4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hr_ll : (r : ℝ) * LL ≤ L / 105 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 105 * LL)).1 hr_le
            rw [le_div_iff₀ (by norm_num)]; linarith
          have hr_logr : 2 * (r : ℝ) * Real.log (r : ℝ) ≤ 2 * L / 105 := by
            have := mul_le_mul_of_nonneg_left hlogr_le (by positivity : 0 ≤ (r : ℝ))
            linarith
          have hr_4 : (r : ℝ) * Real.log 4 ≤ L / 10000 := by nlinarith
          have hr_H : (r : ℝ) / Hj ≤ L / 10000 := by
            have : (r : ℝ) / Hj ≤ (r : ℝ) := div_le_self hr_pos.le (by linarith)
            nlinarith
          have h2a : 2 * αj * ((r : ℝ) * u_w) ≤ (1 / 3 : ℝ) * (L + Real.sqrt L) := by
            have h1 : (r : ℝ) * u_w ≤ L + Real.sqrt L := by linarith
            nlinarith
          linarith only [hsqrt_small, hr_logr, hr_4, hr_H, h2a, hL0]
      _ = X ^ (355 / 1000 : ℝ) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
  -- Sum over par ∈ {0, 1} and w ∈ Ij!
  have hS_sub : S ⊆ (({0, 1} : Finset ℤ).product Ij).biUnion (fun pw =>
      S.filter (fun k => k % 2 = pw.1 ∧ if hk : k ∈ S then wk k hk = pw.2 else False)) := by
    intro k hk
    refine Finset.mem_biUnion.2 ⟨(k % 2, wk k hk), Finset.mem_product.2 ⟨?_, hwk_mem k hk⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp [hk]
  have hIj_card : (Ij.card : ℝ) ≤ X ^ (4 / 1000 : ℝ) := by
    rw [hIjdef, Nat.card_Icc]
    have h1 : ((⌊Hj * Real.log (Qj j)⌋₊ + 1 - ⌊Hj * Real.log (Pj j)⌋₊ : ℕ) : ℝ) ≤ Hj * Real.log (Qj j) + 1 := by
      have hle : ⌊Hj * Real.log (Qj j)⌋₊ + 1 - ⌊Hj * Real.log (Pj j)⌋₊ ≤ ⌊Hj * Real.log (Qj j)⌋₊ + 1 := Nat.sub_le _ _
      have h2 : ((⌊Hj * Real.log (Qj j)⌋₊ + 1 : ℕ) : ℝ) ≤ Hj * Real.log (Qj j) + 1 := by
        push_cast; linarith [Nat.floor_le (by rw [hQj_log j hj1]; split_ifs <;> positivity : (0 : ℝ) ≤ Hj * Real.log (Qj j))]
      exact le_trans (by exact_mod_cast hle) h2
    have hHj_le : Hj ≤ L * Real.exp (Real.sqrt L) := by
      have hP_le : P₁ ^ (1 / 12 : ℝ) ≤ Real.exp (Real.sqrt L) := by
        have h1' : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
          calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
            _ = P₁ := Real.rpow_one _
        exact le_trans h1' (le_trans hPQ hQX)
      have hj2_le : (j : ℝ) ^ 2 ≤ L := by
        have h1' : (j : ℝ) ≤ Real.sqrt L := le_trans (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hj_mem).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
        have h2' := mul_le_mul h1' h1' hj_pos.le (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hL0.le] at h2'; nlinarith
      have hQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      rw [hHjdef]
      calc (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
          ≤ (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := div_le_self (by positivity) hQ1
        _ ≤ L * Real.exp (Real.sqrt L) := by gcongr
    have hlQj_le : Real.log (Qj j) ≤ Real.sqrt L := by
      rw [← Real.log_exp (Real.sqrt L)]; exact Real.log_le_log (hQj_pos j hj1) hQj_le
    have hprod_le : Hj * Real.log (Qj j) + 1 ≤ Real.exp (3 * Real.sqrt L) := by
      have hL_le : L * Real.sqrt L + 1 ≤ Real.exp (2 * Real.sqrt L) := by
        have hcb := exp_ge_cube_div_six (u := Real.sqrt L) (Real.sqrt_nonneg _)
        have h2 := Real.pow_div_factorial_le_exp (2 * Real.sqrt L) (by positivity) 4
        norm_num [Nat.factorial] at h2
        have hpow4 : (2 * Real.sqrt L) ^ 4 = 16 * L ^ 2 := by
          rw [mul_pow, show (Real.sqrt L) ^ 4 = ((Real.sqrt L) ^ 2) ^ 2 by ring, Real.sq_sqrt hL0.le]; ring
        rw [hpow4] at h2
        have hL100 : (100 : ℝ) ≤ L := by linarith [Real.add_one_le_exp (10000 : ℝ)]
        have hsqrt_le_L10 : Real.sqrt L ≤ L / 10 := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith only [h2, hsqrt_le_L10, hL100]
      have hlQj_nn : 0 ≤ Real.log (Qj j) := by rw [hQj_log j hj1]; split_ifs <;> positivity
      calc Hj * Real.log (Qj j) + 1 ≤ (L * Real.exp (Real.sqrt L)) * Real.sqrt L + 1 := by
            linarith [mul_le_mul hHj_le hlQj_le hlQj_nn (by positivity)]
        _ ≤ (L * Real.sqrt L + 1) * Real.exp (Real.sqrt L) := by
            have := Real.one_le_exp (Real.sqrt_nonneg L); nlinarith
        _ ≤ Real.exp (2 * Real.sqrt L) * Real.exp (Real.sqrt L) := by gcongr
        _ = Real.exp (3 * Real.sqrt L) := by rw [← Real.exp_add]; congr 1; ring
    have hsqrt_small : 3 * Real.sqrt L ≤ (4 / 1000 : ℝ) * L := by
      have : Real.sqrt L ≤ L / 1000 := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (10 : ℝ) ^ 6 ≤ L := by have := exp_ge_cube_div_six (u := (10000 : ℝ)) (by norm_num); linarith
        nlinarith
      linarith
    calc ((⌊Hj * Real.log (Qj j)⌋₊ + 1 - ⌊Hj * Real.log (Pj j)⌋₊ : ℕ) : ℝ)
        ≤ Real.exp (3 * Real.sqrt L) := h1.trans hprod_le
      _ ≤ Real.exp ((4 / 1000 : ℝ) * L) := Real.exp_le_exp.2 hsqrt_small
      _ = X ^ (4 / 1000 : ℝ) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
  have h2_le : (2 : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos hX0]
    have : (2 : ℝ) ≤ L * (1 / 1000 : ℝ) := by linarith [Real.add_one_le_exp (10000 : ℝ)]
    linarith [Real.add_one_le_exp (L * (1 / 1000 : ℝ))]
  calc (S.card : ℝ)
      ≤ ((({0, 1} : Finset ℤ).product Ij).biUnion (fun pw =>
          S.filter (fun k => k % 2 = pw.1 ∧ if hk : k ∈ S then wk k hk = pw.2 else False))).card := by
        exact_mod_cast Finset.card_le_card hS_sub
    _ ≤ ∑ pw ∈ ({0, 1} : Finset ℤ).product Ij,
          ((S.filter (fun k => k % 2 = pw.1 ∧ if hk : k ∈ S then wk k hk = pw.2 else False)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _pw ∈ ({0, 1} : Finset ℤ).product Ij, X ^ (355 / 1000 : ℝ) :=
        Finset.sum_le_sum fun pw hpw => hfib_bd pw.1 pw.2 (Finset.mem_product.1 hpw).2
    _ = 2 * (Ij.card : ℝ) * X ^ (355 / 1000 : ℝ) := by
        simp [Finset.card_product]
    _ ≤ X ^ (1 / 1000 : ℝ) * X ^ (4 / 1000 : ℝ) * X ^ (355 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2_le hIj_card (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = X ^ (9 / 25 : ℝ) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; norm_num

end MRTj

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  MRTj.cover_proof
