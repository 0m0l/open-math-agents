import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`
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

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1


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

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

set_option maxHeartbeats 2000000 in
lemma r_exp_bound {P₁ Q₁ : ℝ} (hP₀ : Real.exp 10000 ≤ P₁) (hlogQ : Real.log Q₁ ^ (480 : ℕ) ≤ P₁)
    (hPQ : P₁ ≤ Q₁) {j : ℕ} (hj2 : 2 ≤ j)
    {u_v u_w : ℝ}
    (hPj_def : ∀ k : ℕ, 1 ≤ k → Real.log (if k = 1 then P₁ else Real.exp ((k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁)) =
      if k = 1 then Real.log P₁ else (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁)
    (huv_lo : (99 / 100 : ℝ) * ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ≤ u_v)
    (huv_hi : u_v ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    (huw_lo : (99 / 100 : ℝ) * (if j - 1 = 1 then Real.log P₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁) ≤ u_w)
    (huw_hi : u_w ≤ if j - 1 = 1 then Real.log Q₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * Real.log Q₁ ^ (j - 1)) :
    let Hjm1 : ℝ := ((j - 1 : ℕ) : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
    let αjm1 : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ)))
    let r : ℕ := ⌈u_v / u_w⌉₊
    1 ≤ r ∧ u_v ≤ (r : ℝ) * u_w ∧
    Real.exp (-2 * αj * u_v) * Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
      ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1) ≤
    Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
  intro Hjm1 αj αjm1 r
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos _) hP₀
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlP : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hP₀
  have hlQ : 10000 ≤ Real.log Q₁ := le_trans hlP (Real.log_le_log hP0 hPQ)
  have hlP0 : 0 < Real.log P₁ := by linarith
  have hlQ0 : 0 < Real.log Q₁ := by linarith
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjm1_pos : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hjm1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ j)
    linarith
  have hlogP_ge_480 : 480 * Real.log (Real.log Q₁) ≤ Real.log P₁ := by
    have h1 := Real.log_le_log (by positivity) hlogQ
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  -- Lower bound on Pj_log and upper bound on Qjm1_log
  set lPj := (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁
  set lQj := (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j
  set lPjm1 := if j - 1 = 1 then Real.log P₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁
  set lQjm1 := if j - 1 = 1 then Real.log Q₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * Real.log Q₁ ^ (j - 1)
  have hlPjm1_ge : 10000 ≤ lPjm1 := by
    by_cases h2 : j - 1 = 1
    · simp only [lPjm1, if_pos h2]; linarith
    · simp only [lPjm1, if_neg h2]
      have h1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j - 1))
      have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 2) := one_le_pow₀ (by linarith)
      calc (10000 : ℝ) = 1 * 1 * 10000 := by ring
        _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁ := by gcongr
  have huw_pos : 0 < u_w := by linarith
  -- Show lQjm1 ≤ u_v / (1000 * j * (j - 1))
  have hlQjm1_small : lQjm1 ≤ u_v / (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    by_cases h2 : j = 2
    · subst h2; simp only [lPj, lQjm1, show 2 - 1 = 1 by rfl, ite_true] at huv_lo ⊢
      norm_num at huv_lo ⊢
      nlinarith
    · have hj3 : 3 ≤ j := by omega
      have hne1 : j - 1 ≠ 1 := by omega
      simp only [lQjm1, if_neg hne1]
      have hpow_le : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j - 2) := by
        have h1 : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
        have h2 : 4 * (j - 1) + 2 = 4 * j - 2 := by omega
        rw [h2]; exact pow_le_pow_left₀ hjm1_pos.le h1 _
      have hjpow : (j : ℝ) ^ (4 * j - 2) * (j : ℝ) ^ 2 = (j : ℝ) ^ (4 * j) := by
        rw [← pow_add]; congr 1; omega
      have hjm1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      have h1 : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) ≤
          1000 * (j : ℝ) ^ (4 * j) := by
        calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))
            ≤ (j : ℝ) ^ (4 * j - 2) * (1000 * (j : ℝ) * (j : ℝ)) := by gcongr
          _ = 1000 * ((j : ℝ) ^ (4 * j - 2) * (j : ℝ) ^ 2) := by ring
          _ = 1000 * (j : ℝ) ^ (4 * j) := by rw [hjpow]
      have h2 : 1000 * (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) ≤ (99 / 100 : ℝ) * lPj := by
        simp only [lPj]
        have hnn : 0 ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by positivity
        nlinarith
      calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * Real.log Q₁ ^ (j - 1) * (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))
          = ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) * Real.log Q₁ ^ (j - 1) := by ring
        _ ≤ 1000 * (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by gcongr
        _ ≤ (99 / 100 : ℝ) * lPj := h2
        _ ≤ u_v := huv_lo
  have huw_small : u_w ≤ u_v / (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := le_trans huw_hi hlQjm1_small
  have huv_ge_1000uw : 1000 * u_w ≤ u_v := by
    have hjj : (1 : ℝ) ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have h2 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      nlinarith
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))).1 huw_small
    nlinarith
  have huv_pos : 0 < u_v := by linarith
  have hr1 : 1 ≤ r := Nat.ceil_pos.2 (div_pos (by linarith) huw_pos)
  have hruw_ge : u_v ≤ (r : ℝ) * u_w := (div_le_iff₀ huw_pos).1 (Nat.le_ceil _)
  have hruw_le : (r : ℝ) * u_w ≤ u_v + u_w := by
    have h1 : (r : ℝ) < u_v / u_w + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) huw_pos.le)
    have h2 : (r : ℝ) * u_w < (u_v / u_w + 1) * u_w := mul_lt_mul_of_pos_right h1 huw_pos
    rw [add_mul, div_mul_cancel₀ _ huw_pos.ne', one_mul] at h2
    exact h2.le
  refine ⟨hr1, hruw_ge, ?_⟩
  -- Now prove the exponential bound by bounding the sum of exponents!
  have hH1_ge : 100 ≤ P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
      have hr' : Real.log Q₁ ^ (1 / 3 : ℝ) = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlQ0.le]; norm_num
      rw [hr']; exact Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    have h2 : 100 * P₁ ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := by
      have h100 : (100 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
        rw [Real.rpow_def_of_pos hP0]
        have : (100 : ℝ) ≤ Real.log P₁ * (119 / 1440 : ℝ) := by linarith
        linarith [Real.add_one_le_exp (Real.log P₁ * (119 / 1440 : ℝ))]
      calc 100 * P₁ ^ (1 / 1440 : ℝ)
          ≤ P₁ ^ (119 / 1440 : ℝ) * P₁ ^ (1 / 1440 : ℝ) := by gcongr
        _ = P₁ ^ ((119 / 1440 : ℝ) + 1 / 1440) := (Real.rpow_add hP0 _ _).symm
        _ = P₁ ^ (1 / 12 : ℝ) := by congr 1; norm_num
    nlinarith
  have hHjm1_ge : 100 * ((j - 1 : ℕ) : ℝ) ^ 2 ≤ Hjm1 := by
    show 100 * ((j - 1 : ℕ) : ℝ) ^ 2 ≤ ((j - 1 : ℕ) : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    rw [mul_div_assoc]
    have hnn : 0 ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hHjm1_pos : 0 < Hjm1 := by positivity
  -- Bound (r!)^2 ≤ exp(2 * r * log r)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hfac_exp : ((Nat.factorial r : ℝ) ^ 2) ≤ Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) := by
    have h1 : (Nat.factorial r : ℝ) ^ 2 ≤ ((r : ℝ) ^ r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (factorial_le_pow r) 2
    have h2 : ((r : ℝ) ^ r) ^ 2 = Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
      congr 1; push_cast; ring
    rw [← h2]; exact h1
  -- Bound 2 * αjm1 * (r * u_w) - 2 * αj * u_v
  have hα_diff : 2 * αj - 2 * αjm1 = 1 / (12 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    simp only [αj, αjm1]
    have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ j)
      linarith
    field_simp; linarith
  have hαjm1_le : 2 * αjm1 ≤ 1 / 2 := by
    simp only [αjm1]
    have : (0 : ℝ) ≤ 1 / (2 * ((j - 1 : ℕ) : ℝ)) := by positivity
    linarith
  -- Bound 1: overshoot 2 * αjm1 * u_w ≤ u_v / (200 * j * (j - 1))
  have hb_over : 2 * αjm1 * u_w ≤ u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    calc 2 * αjm1 * u_w ≤ (1 / 2) * (u_v / (1000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
          refine mul_le_mul hαjm1_le huw_small huw_pos.le (by norm_num)
      _ = u_v / (2000 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by ring
      _ ≤ u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          have huv_pos : 0 < u_v := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hj_pos hjm1_pos, huv_pos]
  -- Bound 2: r / Hjm1 ≤ u_v / (200 * j * (j - 1))
  have hr_le : (r : ℝ) * u_w ≤ (1001 / 1000 : ℝ) * u_v := by linarith
  have hb_width : (r : ℝ) / Hjm1 ≤ u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    have hj_le_2jm1 : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by
      have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ j)
      have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      linarith
    have hprod : 400 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ u_w * Hjm1 := by
      have huw1 : (9900 : ℝ) ≤ u_w := by linarith
      nlinarith [sq_nonneg ((j - 1 : ℕ) : ℝ)]
    have h1 : (r : ℝ) / Hjm1 ≤ ((1001 / 1000 : ℝ) * u_v) / (u_w * Hjm1) := by
      rw [div_le_div_iff₀ hHjm1_pos (by positivity)]
      have : (r : ℝ) * u_w ≤ (1001 / 1000 : ℝ) * u_v := by linarith
      nlinarith
    calc (r : ℝ) / Hjm1 ≤ ((1001 / 1000 : ℝ) * u_v) / (u_w * Hjm1) := h1
      _ ≤ ((1001 / 1000 : ℝ) * u_v) / (400 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hj_pos hjm1_pos, huv_pos]
  -- Bound 3: 2 * r * log r ≤ u_v / (30 * j * (j - 1))
  have hb_fac : 2 * (r : ℝ) * Real.log (r : ℝ) ≤ u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    have hr_ub : (r : ℝ) ≤ 2 * lQj / lPjm1 := by
      have h1 : (r : ℝ) * u_w ≤ (1001 / 1000 : ℝ) * u_v := by linarith
      have h2 : (99 / 100 : ℝ) * lPjm1 ≤ u_w := huw_lo
      have hlPjm1_pos : 0 < lPjm1 := by linarith
      rw [le_div_iff₀ hlPjm1_pos]
      nlinarith
    -- Prove 65 * j * (j - 1) * log r ≤ u_w
    have hlogr_le : 65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * Real.log (r : ℝ) ≤ u_w := by
      by_cases h2 : j = 2
      · subst h2
        simp only [lQj, lPjm1, show 2 - 1 = 1 by rfl, ite_true] at hr_ub huw_lo ⊢
        have hr_ub2 : (r : ℝ) ≤ 2048 * Real.log Q₁ ^ 2 := by
          have : 2 * ((2 : ℝ) ^ (4 * 2 + 2) * Real.log Q₁ ^ 2) / Real.log P₁ ≤ 2048 * Real.log Q₁ ^ 2 := by
            rw [div_le_iff₀ hlP0]; norm_num; nlinarith [sq_nonneg (Real.log Q₁)]
          exact le_trans hr_ub this
        have hlogr : Real.log (r : ℝ) ≤ 8 + 2 * Real.log (Real.log Q₁) := by
          have h1 : Real.log (r : ℝ) ≤ Real.log (2048 * Real.log Q₁ ^ 2) := Real.log_le_log hr_pos hr_ub2
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
          have h2048 : Real.log 2048 ≤ 8 := by
            have he8 : (2048 : ℝ) ≤ Real.exp 8 := by
              have h1' : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
                have := Real.add_one_le_exp (1 : ℝ)
                calc (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
                  _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
              have h2' : (2048 : ℝ) ≤ (27 / 10 : ℝ) ^ 8 := by norm_num
              have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
                have := Real.exp_one_gt_d9; linarith
              calc (2048 : ℝ) ≤ (27 / 10 : ℝ) ^ 8 := h2'
                _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he27 8
                _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
            rw [← Real.log_exp 8]; exact Real.log_le_log (by norm_num) he8
          push_cast at h1; linarith
        norm_num at huw_lo ⊢
        nlinarith
      · have hj3 : 3 ≤ j := by omega
        have hne1 : j - 1 ≠ 1 := by omega
        simp only [lQj, lPjm1, if_neg hne1] at hr_ub huw_lo ⊢
        have hratio : (j : ℝ) ^ (4 * j + 2) / ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) ≤ Real.exp 4 * (j : ℝ) ^ 6 := by
          have h1 : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * (j - 1)) * (j : ℝ) ^ 6 := by
            rw [← pow_add]; congr 1; omega
          rw [h1, mul_div_right_comm, ← div_pow]
          have h2 : ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ (4 * (j - 1)) =
              (((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ (j - 1)) ^ 4 := by rw [mul_comm, pow_mul]
          rw [h2]
          have h3 : ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ (j - 1) ≤ Real.exp 1 := by
            have hcast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm
            rw [hcast]; exact one_add_inv_pow_le_exp (j - 1) (by omega)
          have h4 : (((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ (j - 1)) ^ 4 ≤ Real.exp 4 := by
            calc _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          gcongr
        have hr_ub3 : (r : ℝ) ≤ 2 * Real.exp 4 * (j : ℝ) ^ 6 * Real.log Q₁ ^ 2 := by
          have hqpow : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 2) * Real.log Q₁ ^ 2 := by
            rw [← pow_add]; congr 1; omega
          have hrew : 2 * ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) /
              (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁) =
              2 * ((j : ℝ) ^ (4 * j + 2) / ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) * (Real.log Q₁ ^ 2 / Real.log P₁) := by
            rw [hqpow]; field_simp
          rw [hrew] at hr_ub
          have hlp : Real.log Q₁ ^ 2 / Real.log P₁ ≤ Real.log Q₁ ^ 2 := div_le_self (by positivity) (by linarith)
          calc (r : ℝ) ≤ 2 * ((j : ℝ) ^ (4 * j + 2) / ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1))) * (Real.log Q₁ ^ 2 / Real.log P₁) := hr_ub
            _ ≤ 2 * (Real.exp 4 * (j : ℝ) ^ 6) * Real.log Q₁ ^ 2 := by gcongr
            _ = 2 * Real.exp 4 * (j : ℝ) ^ 6 * Real.log Q₁ ^ 2 := by ring
        have hlogr : Real.log (r : ℝ) ≤ 5 + 6 * Real.log (j : ℝ) + 2 * Real.log (Real.log Q₁) := by
          have h1 := Real.log_le_log hr_pos hr_ub3
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, Real.log_pow] at h1
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast at h1; linarith
        have hlj : Real.log (j : ℝ) ≤ (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
        have hllQ : Real.log (Real.log Q₁) ≤ Real.log Q₁ := by linarith [Real.log_le_sub_one_of_pos hlQ0]
        have hjm1_ge2 : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - 1)
        have hj_le : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by
          have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ j)
          linarith
        have hjm1_pow : ((j - 1 : ℕ) : ℝ) ^ 8 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hlQ_pow : Real.log Q₁ ≤ Real.log Q₁ ^ (j - 2) := by
          calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
            _ ≤ Real.log Q₁ ^ (j - 2) := pow_le_pow_right₀ (by linarith) (by omega)
        have huw_big : 9900 * ((j - 1 : ℕ) : ℝ) ^ 8 * Real.log Q₁ ≤ u_w := by
          calc 9900 * ((j - 1 : ℕ) : ℝ) ^ 8 * Real.log Q₁
              = (99 / 100 : ℝ) * (((j - 1 : ℕ) : ℝ) ^ 8 * Real.log Q₁ * 10000) := by ring
            _ ≤ (99 / 100 : ℝ) * (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁) := by gcongr
            _ ≤ u_w := huw_lo
        have hterm_le : 65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (5 + 6 * (j : ℝ) + 2 * Real.log Q₁) ≤
            9900 * ((j - 1 : ℕ) : ℝ) ^ 8 * Real.log Q₁ := by
          have hjm1_3 : ((j - 1 : ℕ) : ℝ) ^ 3 ≤ ((j - 1 : ℕ) : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith only [hjm1_ge2]) (by norm_num)
          have h1 : 65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 130 * ((j - 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hj_le, hjm1_pos]
          have h2 : 5 + 6 * (j : ℝ) + 2 * Real.log Q₁ ≤ 15 * ((j - 1 : ℕ) : ℝ) * Real.log Q₁ := by
            nlinarith only [hj_le, hjm1_ge2, hlQ]
          calc 65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (5 + 6 * (j : ℝ) + 2 * Real.log Q₁)
              ≤ (130 * ((j - 1 : ℕ) : ℝ) ^ 2) * (15 * ((j - 1 : ℕ) : ℝ) * Real.log Q₁) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 1950 * ((j - 1 : ℕ) : ℝ) ^ 3 * Real.log Q₁ := by ring
            _ ≤ 9900 * ((j - 1 : ℕ) : ℝ) ^ 8 * Real.log Q₁ := by nlinarith only [hjm1_3, hlQ0, pow_nonneg hjm1_pos.le 3]
        have hnonneg : 0 ≤ 65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by positivity
        nlinarith only [hlogr, hlj, hllQ, hterm_le, huw_big, hnonneg]
    have h1 : 2 * (r : ℝ) * Real.log (r : ℝ) ≤ (2002 / 1000 : ℝ) * u_v * (Real.log (r : ℝ) / u_w) := by
      have hru : (r : ℝ) * u_w ≤ (1001 / 1000 : ℝ) * u_v := hr_le
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
      have hre : (2002 / 1000 : ℝ) * u_v * (Real.log (r : ℝ) / u_w) =
          ((2002 / 1000 : ℝ) * u_v * Real.log (r : ℝ)) / u_w := by ring
      rw [hre, le_div_iff₀ huw_pos]
      nlinarith only [hru, hlogr_nn]
    have h2 : Real.log (r : ℝ) / u_w ≤ 1 / (65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ huw_pos (by positivity), one_mul]; linarith
    calc 2 * (r : ℝ) * Real.log (r : ℝ)
        ≤ (2002 / 1000 : ℝ) * u_v * (1 / (65 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hj_pos hjm1_pos, huv_pos]
  -- Combine all 3 bounds in the exponent!
  calc Real.exp (-2 * αj * u_v) * Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
        ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1)
      ≤ Real.exp (-2 * αj * u_v) * Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
        Real.exp (2 * (r : ℝ) * Real.log (r : ℝ)) * Real.exp ((r : ℝ) / Hjm1) := by gcongr
    _ = Real.exp (-2 * αj * u_v + 2 * αjm1 * ((r : ℝ) * u_w) +
          2 * (r : ℝ) * Real.log (r : ℝ) + (r : ℝ) / Hjm1) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
        apply Real.exp_le_exp.2
        have hαjm1_nn : 0 ≤ 2 * αjm1 := by
          simp only [αjm1]
          have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
          have : 1 / (2 * ((j - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hstep : 2 * αjm1 * ((r : ℝ) * u_w) ≤ 2 * αjm1 * u_v + 2 * αjm1 * u_w := by nlinarith
        have hdiff_mul : -2 * αj * u_v + 2 * αjm1 * u_v = -u_v / (12 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          have : -2 * αj * u_v + 2 * αjm1 * u_v = -(2 * αj - 2 * αjm1) * u_v := by ring
          rw [this, hα_diff]; ring
        have hfrac : -u_v / (12 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) +
            u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) +
            u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) +
            u_v / (200 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) =
            -(1 / 12 - 1 / 200 - 1 / 30 - 1 / 200) * (u_v / ((j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by ring
        have htarget : -u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) =
            -(1 / 30) * (u_v / ((j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by ring
        have huv_nn : 0 ≤ u_v / ((j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by positivity
        linarith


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

set_option maxHeartbeats 600000 in
lemma kill_bound (P₁ Q₁ Hj : ℝ) (j v : ℕ) (Pj Qj : ℕ → ℝ)
    (hP₀ : Real.exp 10000 ≤ P₁) (hPQ : P₁ ≤ Q₁) (hj2 : 2 ≤ j)
    (hHjdef : Hj = (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))
    (hHj_ge1 : 1 ≤ Hj)
    (hPj_log : Real.log (Pj j) = (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    (hQj_log : Real.log (Qj j) = (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    (hv : v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊) :
    (2 * Hj * Real.log (Qj j)) ^ 3 * Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) ≤
      (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos _) hP₀
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlP : 10000 ≤ Real.log P₁ := by
    have := Real.log_le_log (Real.exp_pos _) hP₀; rwa [Real.log_exp] at this
  have hlQ : 10000 ≤ Real.log Q₁ := le_trans hlP (Real.log_le_log hP0 hPQ)
  have hlP0 : 0 < Real.log P₁ := by linarith
  have hlQ0 : 0 < Real.log Q₁ := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hHj0 : 0 < Hj := by linarith
  have huv_lo : (99 / 100 : ℝ) * ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ≤ (v : ℝ) / Hj := by
    have h1 : (⌊Hj * Real.log (Pj j)⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).1
    have h2 : Hj * Real.log (Pj j) - 1 ≤ (v : ℝ) := by linarith [Nat.lt_floor_add_one (Hj * Real.log (Pj j))]
    have h3 : Real.log (Pj j) - 1 / Hj ≤ (v : ℝ) / Hj := by
      have : (Hj * Real.log (Pj j) - 1) / Hj ≤ (v : ℝ) / Hj := div_le_div_of_nonneg_right h2 hHj0.le
      have hrew : (Hj * Real.log (Pj j) - 1) / Hj = Real.log (Pj j) - 1 / Hj := by field_simp
      linarith
    rw [hPj_log] at h3
    have hbig : (100 : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
      have h1' : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
      have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
      calc (100 : ℝ) ≤ 1 * 1 * 10000 := by norm_num
        _ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by gcongr
    have hinv : 1 / Hj ≤ 1 := div_le_one_of_le₀ hHj_ge1 hHj0.le
    linarith
  have hlQj_pos : 0 < Real.log (Qj j) := by rw [hQj_log]; positivity
  have hlog_lhs : Real.log ((2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2)) ≤
      ((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
    have hHj_le : Hj ≤ (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := by
      rw [hHjdef]; exact div_le_self (by positivity) (Real.one_le_rpow (by linarith) (by norm_num))
    have h1 : (2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) ≤
        8 * (j : ℝ) ^ 8 * P₁ ^ (1 / 3 : ℝ) * Real.log (Qj j) ^ 3 := by
      have hp : (P₁ ^ (1 / 12 : ℝ)) ^ 3 * P₁ ^ (1 / 12 : ℝ) = P₁ ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0]; congr 1; norm_num
      calc (2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2)
          ≤ (2 * ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) := by
            gcongr
        _ = 8 * (j : ℝ) ^ 8 * ((P₁ ^ (1 / 12 : ℝ)) ^ 3 * P₁ ^ (1 / 12 : ℝ)) * Real.log (Qj j) ^ 3 := by ring
        _ = 8 * (j : ℝ) ^ 8 * P₁ ^ (1 / 3 : ℝ) * Real.log (Qj j) ^ 3 := by rw [hp]
    have hlog1 : Real.log ((2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2)) ≤
        Real.log 8 + 8 * Real.log (j : ℝ) + (1 / 3 : ℝ) * Real.log P₁ + 3 * Real.log (Real.log (Qj j)) := by
      calc Real.log ((2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2))
          ≤ Real.log (8 * (j : ℝ) ^ 8 * P₁ ^ (1 / 3 : ℝ) * Real.log (Qj j) ^ 3) := Real.log_le_log (by positivity) h1
        _ = Real.log 8 + 8 * Real.log (j : ℝ) + (1 / 3 : ℝ) * Real.log P₁ + 3 * Real.log (Real.log (Qj j)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hP0, Real.log_pow]
            push_cast; ring
    have hlog_lQj : Real.log (Real.log (Qj j)) ≤ (4 * (j : ℝ) + 2) * Real.log (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁) := by
      rw [hQj_log, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; linarith
    have hl8 : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlj : Real.log (j : ℝ) ≤ (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
    have hllQ : Real.log (Real.log Q₁) ≤ Real.log Q₁ := by linarith [Real.log_le_sub_one_of_pos hlQ0]
    have hlhs_ub : Real.log ((2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2)) ≤
        8 + (12 * (j : ℝ) + 14) * (j : ℝ) + (1 / 3 : ℝ) * Real.log P₁ + 3 * (j : ℝ) * Real.log Q₁ := by
      nlinarith
    have hrhs_lb : (1 / 2 : ℝ) * (j : ℝ) ^ 2 * Real.log Q₁ * Real.log P₁ ≤
        ((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hjm1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
      have hj4_ge : 16 * (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) := by
        have h1' : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ 4 * (j : ℝ) ^ (4 * j - 4) := by rw [← pow_add]; congr 1; omega
        have h2' : (16 : ℝ) ≤ (j : ℝ) ^ (4 * j - 4) := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (j : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hj2) 4
            _ ≤ (j : ℝ) ^ (4 * j - 4) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j)) (by omega)
        rw [h1']; nlinarith [pow_nonneg hj_pos.le 4]
      have hlQ_pow : Real.log Q₁ ≤ Real.log Q₁ ^ (j - 1) := by
        calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
          _ ≤ Real.log Q₁ ^ (j - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      calc (1 / 2 : ℝ) * (j : ℝ) ^ 2 * Real.log Q₁ * Real.log P₁ * (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))
          = 15 * ((j : ℝ) ^ 3 * ((j - 1 : ℕ) : ℝ)) * Real.log Q₁ * Real.log P₁ := by ring
        _ ≤ 15 * (j : ℝ) ^ 4 * Real.log Q₁ * Real.log P₁ := by
            have : (j : ℝ) ^ 3 * ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) ^ 4 := by nlinarith [pow_nonneg hj_pos.le 3]
            gcongr
        _ ≤ (99 / 100 : ℝ) * (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
            have h15 : 15 * (j : ℝ) ^ 4 ≤ (99 / 100 : ℝ) * (j : ℝ) ^ (4 * j) := by
              nlinarith only [hj4_ge, pow_nonneg hj_pos.le 4]
            gcongr
        _ = (99 / 100 : ℝ) * ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) := by ring
        _ ≤ (v : ℝ) / Hj := huv_lo
    have hj2_ge4 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith only [this]
    have hdom : 8 + (12 * (j : ℝ) + 14) * (j : ℝ) + (1 / 3 : ℝ) * Real.log P₁ + 3 * (j : ℝ) * Real.log Q₁ ≤
        (1 / 2 : ℝ) * (j : ℝ) ^ 2 * Real.log Q₁ * Real.log P₁ := by
      have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        nlinarith only [this]
      have h2 : 10000 * (j : ℝ) ^ 2 * Real.log Q₁ ≤ (j : ℝ) ^ 2 * Real.log Q₁ * Real.log P₁ := by
        nlinarith only [hlP, mul_pos (pow_pos hj_pos 2) hlQ0]
      have h3 : 10000 * (j : ℝ) ^ 2 * Real.log P₁ ≤ (j : ℝ) ^ 2 * Real.log Q₁ * Real.log P₁ := by
        nlinarith only [hlQ, mul_pos (pow_pos hj_pos 2) hlP0]
      have h4 : 10000 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 * Real.log Q₁ := by
        nlinarith only [hlQ, pow_pos hj_pos 2]
      have h5 : (j : ℝ) * Real.log Q₁ ≤ (j : ℝ) ^ 2 * Real.log Q₁ := mul_le_mul_of_nonneg_right h1 hlQ0.le
      have h6 : Real.log P₁ ≤ (j : ℝ) ^ 2 * Real.log P₁ := by nlinarith only [hj2_ge4, hlP0]
      linarith only [h1, h2, h3, h4, h5, h6, hj2_ge4,
        show (12 * (j : ℝ) + 14) * (j : ℝ) = 12 * (j : ℝ) ^ 2 + 14 * (j : ℝ) by ring]
    linarith only [hlhs_ub, hrhs_lb, hdom]
  have h1 : (2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) ≤
      Real.exp (((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2))]
    exact Real.exp_le_exp.2 hlog_lhs
  have h2 : (2 * Hj * Real.log (Qj j)) ^ 3 * Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) ≤
      1 / (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) := by
    rw [neg_div, Real.exp_neg, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith [show (2 * Hj * Real.log (Qj j)) ^ 3 * (Real.exp (((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))))⁻¹ *
        (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) =
        (2 * Hj * Real.log (Qj j)) ^ 3 * (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) *
        Real.exp (-(((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) by rw [Real.exp_neg]; ring]
  have hQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc _ ≤ 1 / (P₁ ^ (1 / 12 : ℝ) * (j : ℝ) ^ 2) := h2
    _ = (1 / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by ring
    _ ≤ (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by gcongr

set_option maxHeartbeats 8000000 in
theorem main_proof :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨(10 : ℝ) ^ 24, Real.exp 10000, Real.exp (Real.exp 1000), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTle => ?_⟩
  intro Pj Qj Jset S f hf1 hfm hfb T₁ hT₁_meas hT₁_sub isSmall j hj_mem hj2
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos _) hP₀
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hT0 : 0 < T := by linarith
  have hlX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hlP : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hP₀
  have hlQ : 10000 ≤ Real.log Q₁ := le_trans hlP (Real.log_le_log hP0 hPQ)
  have hlP0 : 0 < Real.log P₁ := by linarith
  have hlQ0 : 0 < Real.log Q₁ := by linarith
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjm1_pos : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hjne1 : j ≠ 1 := by omega
  -- Basic properties of Pj, Qj
  have hPj_log : ∀ k : ℕ, 1 ≤ k →
      Real.log (Pj k) = if k = 1 then Real.log P₁ else (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁ := by
    intro k _; by_cases hk : k = 1 <;> simp [Pj, hk]
  have hQj_log : ∀ k : ℕ, 1 ≤ k →
      Real.log (Qj k) = if k = 1 then Real.log Q₁ else (k : ℝ) ^ (4 * k + 2) * Real.log Q₁ ^ k := by
    intro k _; by_cases hk : k = 1 <;> simp [Qj, hk]
  have hPj_pos : ∀ k : ℕ, 1 ≤ k → 0 < Pj k := by
    intro k _; by_cases hk : k = 1 <;> simp [Pj, hk, hP0, Real.exp_pos]
  have hQj_pos : ∀ k : ℕ, 1 ≤ k → 0 < Qj k := by
    intro k _; by_cases hk : k = 1 <;> simp [Qj, hk, hQ0, Real.exp_pos]
  have hPj_le_Qj : ∀ k : ℕ, 1 ≤ k → Pj k ≤ Qj k := by
    intro k hk
    by_cases hk1 : k = 1
    · simp [Pj, Qj, hk1, hPQ]
    · simp only [Pj, Qj, if_neg hk1]
      apply Real.exp_le_exp.2
      have hk2 : 2 ≤ k := by omega
      have h1 : (k : ℝ) ^ (4 * k) ≤ (k : ℝ) ^ (4 * k + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)
      have h2 : Real.log Q₁ ^ (k - 1) * Real.log P₁ ≤ Real.log Q₁ ^ k := by
        have hpow : Real.log Q₁ ^ k = Real.log Q₁ ^ (k - 1) * Real.log Q₁ := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow]; gcongr <;> exact Real.log_le_log hP0 hPQ
      calc (k : ℝ) ^ (4 * k) * Real.log Q₁ ^ (k - 1) * Real.log P₁
          = (k : ℝ) ^ (4 * k) * (Real.log Q₁ ^ (k - 1) * Real.log P₁) := by ring
        _ ≤ (k : ℝ) ^ (4 * k + 2) * Real.log Q₁ ^ k := by gcongr
  have hQj_lt_Pj_succ : ∀ k : ℕ, 1 ≤ k → Qj k < Pj (k + 1) := by
    intro k hk
    have hlt_log : Real.log (Qj k) < Real.log (Pj (k + 1)) := by
      rw [hQj_log k hk, hPj_log (k + 1) (by omega), if_neg (show ¬ (k + 1 = 1) by omega), Nat.add_sub_cancel]
      by_cases hk1 : k = 1
      · subst hk1; rw [if_pos rfl]; norm_num; nlinarith [mul_pos hlQ0 hlP0, hlP, hlQ0]
      · simp only [if_neg hk1]
        have h1 : (k : ℝ) ^ (4 * k + 2) ≤ ((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)) := by
          calc (k : ℝ) ^ (4 * k + 2) ≤ ((k + 1 : ℕ) : ℝ) ^ (4 * k + 2) :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ k) _
            _ ≤ ((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by omega)
        have hLk : 0 < Real.log Q₁ ^ k := pow_pos hlQ0 k
        have hpos : 0 < ((k + 1 : ℕ) : ℝ) ^ (4 * (k + 1)) * Real.log Q₁ ^ k := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 hLk.le,
          mul_lt_mul_of_pos_left (show (1 : ℝ) < Real.log P₁ by linarith) hpos]
    rw [← Real.exp_log (hQj_pos k hk), ← Real.exp_log (hPj_pos (k + 1) (by omega))]
    exact Real.exp_lt_exp.2 hlt_log
  have hPj_strict_mono : ∀ a b : ℕ, 1 ≤ a → a < b → Qj a < Pj b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact hQj_lt_Pj_succ a ha
    | succ k hk ih =>
      exact lt_trans ih (lt_of_le_of_lt (hPj_le_Qj k (by omega)) (hQj_lt_Pj_succ k (by omega)))
  -- j - 1 ∈ Jset
  have hjm1_mem : j - 1 ∈ Jset := by
    rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem ⊢
    refine ⟨⟨by omega, le_trans (Nat.sub_le j 1) hj_mem.1.2⟩, ?_⟩
    exact le_trans (le_trans (hPj_strict_mono (j - 1) j (by omega) (by omega)).le (hPj_le_Qj j (by omega))) hj_mem.2
  have hQj_le_exp : Qj j ≤ Real.exp (Real.sqrt (Real.log X)) := (Finset.mem_filter.1 hj_mem).2
  have hQj_le_X4 : Qj j ≤ X / 4 := by
    have hsq : Real.sqrt (Real.log X) ≤ Real.log X / 10 := by
      rw [Real.sqrt_le_left (by linarith [Real.add_one_le_exp (1000 : ℝ)])]
      have : (100 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      nlinarith
    have hle : Real.exp (Real.sqrt (Real.log X)) ≤ Real.exp (Real.log X - Real.log 4) := by
      apply Real.exp_le_exp.2
      have hl4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : (100 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      linarith
    rw [Real.exp_sub, Real.exp_log hX0, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hle
    exact le_trans hQj_le_exp hle
  -- Define Hj, Hjm1, αj, αjm1, Ij, Ijm1, TjSet
  set H₁ : ℝ := P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) with hH1def
  have hH1_ge : 100 ≤ H₁ := by
    rw [hH1def, le_div_iff₀ (by positivity)]
    have h1 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
      have hr' : Real.log Q₁ ^ (1 / 3 : ℝ) = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlQ0.le]; norm_num
      rw [hr']; exact Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    have h2 : 100 * P₁ ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := by
      have h100 : (100 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
        rw [Real.rpow_def_of_pos hP0]
        have : (100 : ℝ) ≤ Real.log P₁ * (119 / 1440 : ℝ) := by linarith
        linarith [Real.add_one_le_exp (Real.log P₁ * (119 / 1440 : ℝ))]
      calc 100 * P₁ ^ (1 / 1440 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) * P₁ ^ (1 / 1440 : ℝ) := by gcongr
        _ = P₁ ^ ((119 / 1440 : ℝ) + 1 / 1440) := (Real.rpow_add hP0 _ _).symm
        _ = P₁ ^ (1 / 12 : ℝ) := by congr 1; norm_num
    nlinarith
  set Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) with hHjdef
  set Hjm1 : ℝ := ((j - 1 : ℕ) : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) with hHjm1def
  have hHj_eq : Hj = (j : ℝ) ^ 2 * H₁ := by rw [hHjdef, hH1def, mul_div_assoc]
  have hHjm1_eq : Hjm1 = ((j - 1 : ℕ) : ℝ) ^ 2 * H₁ := by rw [hHjm1def, hH1def, mul_div_assoc]
  have hHj_ge : 100 ≤ Hj := by
    have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
    rw [hHj_eq]; nlinarith
  have hHjm1_ge : 100 ≤ Hjm1 := by
    have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j - 1))
    rw [hHjm1_eq]; nlinarith
  have hHj0 : 0 < Hj := by linarith
  have hHjm10 : 0 < Hjm1 := by linarith
  set αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ))) with hαjdef
  set αjm1 : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ))) with hαjm1def
  set Ij : Finset ℕ := Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊ with hIjdef
  set Ijm1 : Finset ℕ := Finset.Icc ⌊Hjm1 * Real.log (Pj (j - 1))⌋₊ ⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ with hIjm1def
  set TjSet : Set ℝ := {t ∈ T₁ | isSmall j t ∧ ∀ i ∈ Jset, i < j → ¬ isSmall i t} with hTjSetdef
  have hTj_sub : TjSet ⊆ Set.Icc (-T) T := fun t ht => hT₁_sub ht.1
  -- Measurability of TjSet
  have hprime_cont : ∀ (a b : ℕ), Continuous (fun t : ℝ =>
      ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖) := by
    intro a b; apply Continuous.norm; apply continuous_finset_sum; intro p hp
    have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
    have : (fun t : ℝ => f p * (p : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => f p * ((p : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log p)) * I)) :=
      funext fun t => by rw [MRT1.cpow_conv p hp0 t]
    rw [this]; fun_prop
  have hisSmall_meas : ∀ k : ℕ, MeasurableSet {t : ℝ | isSmall k t} := by
    intro k
    let Hk : ℝ := (k : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let αk : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (k : ℝ)))
    have heq : {t : ℝ | isSmall k t} =
        ⋂ v ∈ Finset.Icc ⌊Hk * Real.log (Pj k)⌋₊ ⌊Hk * Real.log (Qj k)⌋₊,
          {t : ℝ | ‖∑ p ∈ (Finset.Icc ⌈max (Pj k) (Real.exp ((v : ℝ) / Hk))⌉₊
            ⌊min (Qj k) (Real.exp (((v + 1 : ℕ) : ℝ) / Hk))⌋₊).filter Nat.Prime,
            f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αk * (v : ℝ) / Hk)} := by
      ext t; simp [isSmall, Hk, αk]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun v _ => measurableSet_le (hprime_cont _ _).measurable measurable_const
  have hTj_meas : MeasurableSet TjSet := by
    have heq : TjSet = T₁ ∩ {t | isSmall j t} ∩ ⋂ i ∈ Jset.filter (· < j), ({t | isSmall i t})ᶜ := by
      ext t; simp [TjSet]; tauto
    rw [heq]
    exact (hT₁_meas.inter (hisSmall_meas j)).inter (Finset.measurableSet_biInter _ fun i _ => (hisSmall_meas i).compl)
  -- Prime set PjFin and remaining condition Snotj
  set PjFin : Finset ℕ := (Finset.Icc ⌈Pj j⌉₊ ⌊Qj j⌋₊).filter Nat.Prime with hPjFin
  set omj : ℕ → ℕ := fun m => (PjFin.filter (fun p => p ∣ m)).card with homjdef
  set Snotj : Set ℕ := {m | ∀ i : ℕ, 1 ≤ i → i ≠ j → Qj i ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ Pj i ≤ (q : ℝ) ∧ (q : ℝ) ≤ Qj i} with hSnotjdef
  have hSnotj_inv : ∀ p ∈ PjFin, ∀ m : ℕ, p * m ∈ Snotj ↔ m ∈ Snotj := by
    intro p hp m
    have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
    have hp_icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
    have hp_lo : Pj j ≤ (p : ℝ) := Nat.ceil_le.1 hp_icc.1
    have hp_hi : (p : ℝ) ≤ Qj j := (Nat.le_floor_iff (hQj_pos j (by omega)).le).1 hp_icc.2
    simp only [hSnotjdef, Set.mem_setOf_eq]
    constructor
    · intro h i hi1 hine hQi
      obtain ⟨q, hq, hqpm, hq1, hq2⟩ := h i hi1 hine hQi
      have hqne : q ≠ p := by
        intro heq; subst heq
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · linarith [hPj_strict_mono i j hi1 hlt]
        · linarith [hPj_strict_mono j i (by omega) hgt]
      rcases hq.dvd_mul.1 hqpm with hqp | hqm
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp_prime).1 hqp) hqne
      · exact ⟨q, hq, hqm, hq1, hq2⟩
    · intro h i hi1 hine hQi
      obtain ⟨q, hq, hqm, hq1, hq2⟩ := h i hi1 hine hQi
      exact ⟨q, hq, dvd_mul_of_dvd_right hqm p, hq1, hq2⟩
  have homj_mul : ∀ {p m : ℕ}, p ∈ PjFin → ¬ p ∣ m → omj (p * m) = omj m + 1 := by
    intro p m hp hndvd
    have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
    have hfilt : PjFin.filter (fun q => q ∣ p * m) = insert p (PjFin.filter (fun q => q ∣ m)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hqP, hqpm⟩
        have hq_prime : q.Prime := (Finset.mem_filter.1 hqP).2
        rcases hq_prime.dvd_mul.1 hqpm with hqp | hqm
        · left; exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp
        · right; exact ⟨hqP, hqm⟩
      · rintro (hqeq | ⟨hqP, hqm⟩)
        · rw [hqeq]; exact ⟨hp, dvd_mul_right p m⟩
        · exact ⟨hqP, dvd_mul_of_dvd_right hqm p⟩
    simp only [homjdef]; rw [hfilt, Finset.card_insert_of_notMem]
    intro hmem; exact hndvd (Finset.mem_filter.1 hmem).2
  have homj_dvd : ∀ {p m : ℕ}, p ∈ PjFin → p ∣ m → omj (p * m) = omj m := by
    intro p m hp hdvd
    have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
    have hfilt : PjFin.filter (fun q => q ∣ p * m) = PjFin.filter (fun q => q ∣ m) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqP, hqpm⟩
        have hq_prime : q.Prime := (Finset.mem_filter.1 hqP).2
        rcases hq_prime.dvd_mul.1 hqpm with hqp | hqm
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp
          subst this; exact ⟨hqP, hdvd⟩
        · exact ⟨hqP, hqm⟩
      · rintro ⟨hqP, hqm⟩; exact ⟨hqP, dvd_mul_of_dvd_right hqm p⟩
    simp only [homjdef]; rw [hfilt]
  -- Define Ffun, Qhalf, Rpoly, MainSum, ESq, EBd
  set Ffun : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hFfun
  set Qhalf : ℕ → ℝ → ℂ := fun v t =>
    ∑ p ∈ PjFin.filter (fun (p : ℕ) => ⌊Hj * Real.log (p : ℝ)⌋₊ = v),
      f p * (p : ℂ) ^ (-(1 + Complex.I * t)) with hQhalf
  set Rpoly : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / Hj)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / Hj)⌋₊,
      (Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)) with hRpoly
  set MainSum : ℝ → ℂ := fun t => ∑ v ∈ Ij, Qhalf v t * Rpoly v t with hMainSum
  set eSq : ℕ → ℂ := fun n =>
    ∑ p ∈ PjFin.filter (fun p => p ^ 2 ∣ n),
      (S.indicator f n / ((omj n : ℕ) : ℂ) -
        f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ)) with heSq
  set Bset : Finset ℕ :=
    Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hj)⌋₊ ∪ Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hj)⌋₊ with hBset
  set eBd : ℕ → ℂ := fun n =>
    ∑ p ∈ PjFin.filter (fun p => p ∣ n),
      let m := n / p
      let v := ⌊Hj * Real.log (p : ℝ)⌋₊
      let inX := X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X
      let inM := X * Real.exp (-(v : ℝ) / Hj) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj)
      ((if inX then (1 : ℂ) else 0) - (if inM then (1 : ℂ) else 0)) *
        (f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) with heBd
  set ESq : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, eSq n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hESq
  set EBd : ℝ → ℂ := fun t => ∑ n ∈ Bset, eBd n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hEBd
  -- Step 1: Pointwise Ramaré decomposition Ffun t = MainSum t + ESq t + EBd t
  have hdecomp : ∀ t : ℝ, Ffun t = MainSum t + ESq t + EBd t := by
    intro t
    set Nmax := ⌊2 * X * Real.exp (1 / Hj)⌋₊
    set Uset := Finset.Icc ⌈X⌉₊ Nmax
    have hF_U : Ffun t = ∑ n ∈ Uset,
        (if (n : ℝ) ≤ 2 * X then S.indicator f n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      have hsub : Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ ⊆ Uset := fun n hn => by
        rw [Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / Hj)]))⟩
      rw [← Finset.sum_subset hsub (fun n hn hn' => by
        rw [Finset.mem_Icc] at hn hn'
        have hgt : ¬ (n : ℝ) ≤ 2 * X := fun hle => hn' ⟨hn.1, (Nat.le_floor_iff (by linarith)).2 hle⟩
        simp [hgt])]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2
      rw [if_pos hle]
    have hEsq_U : ESq t = ∑ n ∈ Uset,
        (if (n : ℝ) ≤ 2 * X then eSq n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      have hsub : Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ ⊆ Uset := fun n hn => by
        rw [Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / Hj)]))⟩
      rw [← Finset.sum_subset hsub (fun n hn hn' => by
        rw [Finset.mem_Icc] at hn hn'
        have hgt : ¬ (n : ℝ) ≤ 2 * X := fun hle => hn' ⟨hn.1, (Nat.le_floor_iff (by linarith)).2 hle⟩
        simp [hgt])]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2
      rw [if_pos hle]
    have hEbd_U : EBd t = ∑ n ∈ Uset, eBd n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
      · rw [hBset, Finset.mem_union] at hn; rw [Finset.mem_Icc]
        rcases hn with h1 | h2
        · rw [Finset.mem_Icc] at h1
          exact ⟨h1.1, le_trans h1.2 (Nat.floor_mono (by nlinarith [Real.exp_pos (1 / Hj)]))⟩
        · rw [Finset.mem_Icc] at h2
          exact ⟨le_trans (Nat.ceil_mono (by linarith)) h2.1, h2.2⟩
      · suffices he0 : eBd n = 0 by simp [he0]
        rw [heBd]; refine Finset.sum_eq_zero fun p hp => ?_
        have hpP : p ∈ PjFin := (Finset.mem_filter.1 hp).1
        have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hpP).2.pos
        have hn_lo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
        have hpm : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hpdvd
        set v := ⌊Hj * Real.log (p : ℝ)⌋₊
        have hp_lo : Real.exp ((v : ℝ) / Hj) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_pos]; apply Real.exp_le_exp.2; rw [div_le_iff₀ hHj0, mul_comm]
          exact Nat.floor_le (mul_nonneg hHj0.le (Real.log_nonneg
            (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Finset.mem_filter.1 hpP).2.one_lt.le)))
        have hp_hi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / Hj) := by
          rw [← Real.exp_log hp_pos]; apply Real.exp_lt_exp.2; rw [lt_div_iff₀ hHj0, mul_comm]; exact Nat.lt_floor_add_one _
        have hnotB1 : ¬ (n : ℝ) ≤ X * Real.exp (1 / Hj) := by
          intro hle; apply hn'; rw [hBset, Finset.mem_union]; left
          exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by positivity)).2 hle⟩
        have hnotB2 : ¬ 2 * X ≤ (n : ℝ) := by
          intro hge; apply hn'; rw [hBset, Finset.mem_union]; right
          exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hge, (Finset.mem_Icc.1 hn).2⟩
        push Not at hnotB1 hnotB2
        have hinX : X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := ⟨hn_lo, hnotB2.le⟩
        have hinM : X * Real.exp (-(v : ℝ) / Hj) ≤ ((n / p : ℕ) : ℝ) ∧
            ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj) := by
          constructor
          · have hpe : Real.exp (-(v : ℝ) / Hj) * (p : ℝ) ≤ Real.exp (1 / Hj) := by
              have heq : Real.exp (-(v : ℝ) / Hj) * Real.exp (((v : ℝ) + 1) / Hj) = Real.exp (1 / Hj) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ ≤ Real.exp (-(v : ℝ) / Hj) * Real.exp (((v : ℝ) + 1) / Hj) := by gcongr
                _ = Real.exp (1 / Hj) := heq
            nlinarith
          · have hpe : (1 : ℝ) ≤ Real.exp (-(v : ℝ) / Hj) * (p : ℝ) := by
              have heq : Real.exp (-(v : ℝ) / Hj) * Real.exp ((v : ℝ) / Hj) = 1 := by
                rw [← Real.exp_add]; simp [neg_div]
              calc (1 : ℝ) = Real.exp (-(v : ℝ) / Hj) * Real.exp ((v : ℝ) / Hj) := heq.symm
                _ ≤ Real.exp (-(v : ℝ) / Hj) * (p : ℝ) := by gcongr
            nlinarith
        simp [hinX, hinM]
    have hMain_U : MainSum t = ∑ n ∈ Uset,
        (∑ p ∈ PjFin.filter (fun p => p ∣ n),
          let m := n / p
          let v := ⌊Hj * Real.log (p : ℝ)⌋₊
          (if X * Real.exp (-(v : ℝ) / Hj) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj)
           then f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ) else 0)) *
        (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      have hpart_p : ∀ p ∈ PjFin, ⌊Hj * Real.log (p : ℝ)⌋₊ ∈ Ij := by
        intro p hp
        have hpm := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
        have hp1 : Pj j ≤ (p : ℝ) := Nat.ceil_le.1 hpm.1
        have hp2 : (p : ℝ) ≤ Qj j := (Nat.le_floor_iff (hQj_pos j (by omega)).le).1 hpm.2
        rw [hIjdef, Finset.mem_Icc]
        exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (hPj_pos j (by omega)) hp1) hHj0.le),
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hPj_pos j (by omega)]) hp2) hHj0.le)⟩
      have hM1 : MainSum t = ∑ p ∈ PjFin,
          let v := ⌊Hj * Real.log (p : ℝ)⌋₊
          ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / Hj)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / Hj)⌋₊,
            (f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        rw [hMainSum]; beta_reduce
        have hstep : ∀ v ∈ Ij, Qhalf v t * Rpoly v t =
            ∑ p ∈ PjFin.filter (fun (p : ℕ) => ⌊Hj * Real.log (p : ℝ)⌋₊ = v),
              ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / Hj)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / Hj)⌋₊,
                (f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
          intro v _; rw [hQhalf, Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp => ?_
          rw [hRpoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
          have hp0 : 0 < p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.pos
          have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
          rw [MRT1.cpow_mul_nat p m hp0 hm0 t]; ring
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_fiberwise_of_maps_to hpart_p]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
        have hv : ⌊Hj * Real.log (p : ℝ)⌋₊ = v := (Finset.mem_filter.1 hp).2; simp only [hv]
      rw [hM1]
      have hswap : ∀ p ∈ PjFin,
          let v := ⌊Hj * Real.log (p : ℝ)⌋₊
          (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / Hj)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / Hj)⌋₊,
            (f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) =
          ∑ n ∈ Uset, if p ∣ n then
            let m := n / p
            (if X * Real.exp (-(v : ℝ) / Hj) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj)
             then f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ) else 0) * (n : ℂ) ^ (-(1 + Complex.I * t))
          else 0 := by
        intro p hp; dsimp only; set v := ⌊Hj * Real.log (p : ℝ)⌋₊
        have hp_pos : 0 < p := (Finset.mem_filter.1 hp).2.pos
        have hp_posR : (0 : ℝ) < p := by exact_mod_cast hp_pos
        have hp_lo : Real.exp ((v : ℝ) / Hj) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_le_exp.2; rw [div_le_iff₀ hHj0, mul_comm]
          exact Nat.floor_le (mul_nonneg hHj0.le (Real.log_nonneg
            (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le)))
        have hp_hi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / Hj) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_lt_exp.2; rw [lt_div_iff₀ hHj0, mul_comm]; exact Nat.lt_floor_add_one _
        set Mset := Finset.Icc ⌈X * Real.exp (-(v : ℝ) / Hj)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / Hj)⌋₊
        have himg_sub : Mset.image (fun m => p * m) ⊆ Uset := by
          intro n hn; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
          rw [Finset.mem_Icc] at hm ⊢
          have hm1 : X * Real.exp (-(v : ℝ) / Hj) ≤ (m : ℝ) := Nat.ceil_le.1 hm.1
          have hm2 : (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj) := (Nat.le_floor_iff (by positivity)).1 hm.2
          constructor
          · apply Nat.ceil_le.2; push_cast
            have h1 : (1 : ℝ) ≤ (p : ℝ) * Real.exp (-(v : ℝ) / Hj) := by
              have heq : Real.exp ((v : ℝ) / Hj) * Real.exp (-(v : ℝ) / Hj) = 1 := by rw [← Real.exp_add]; simp [neg_div]
              calc (1 : ℝ) = Real.exp ((v : ℝ) / Hj) * Real.exp (-(v : ℝ) / Hj) := heq.symm
                _ ≤ (p : ℝ) * Real.exp (-(v : ℝ) / Hj) := by gcongr
            nlinarith
          · apply (Nat.le_floor_iff (by positivity)).2; push_cast
            have h2 : (p : ℝ) * Real.exp (-(v : ℝ) / Hj) ≤ Real.exp (1 / Hj) := by
              have heq : Real.exp (((v : ℝ) + 1) / Hj) * Real.exp (-(v : ℝ) / Hj) = Real.exp (1 / Hj) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ ≤ Real.exp (((v : ℝ) + 1) / Hj) * Real.exp (-(v : ℝ) / Hj) := by gcongr
                _ = Real.exp (1 / Hj) := heq
            nlinarith
        symm; rw [← Finset.sum_subset himg_sub]
        · rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp_pos.ne' hab)]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          simp [dvd_mul_right, Nat.mul_div_cancel_left m hp_pos, Nat.ceil_le.1 hm.1,
            (Nat.le_floor_iff (by positivity)).1 hm.2]
        · intro n _ hn'
          by_cases hpdvd : p ∣ n
          · rw [if_pos hpdvd]
            have hnotm : ¬ (X * Real.exp (-(v : ℝ) / Hj) ≤ ((n / p : ℕ) : ℝ) ∧
                ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj)) := by
              rintro ⟨h1, h2⟩; apply hn'
              exact Finset.mem_image.2 ⟨n / p, Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by positivity)).2 h2⟩,
                Nat.mul_div_cancel' hpdvd⟩
            simp [hnotm]
          · simp [hpdvd]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter (fun p => p ∣ n)]
    rw [hF_U, hMain_U, hEsq_U, hEbd_U, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← add_mul, ← add_mul]; congr 1
    have hn_lo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
    by_cases hn_hi : (n : ℝ) ≤ 2 * X
    · simp only [if_pos hn_hi]
      by_cases hom0 : omj n = 0
      · have hfilt_empty : PjFin.filter (fun p => p ∣ n) = ∅ := Finset.card_eq_zero.1 hom0
        have hsq_empty : PjFin.filter (fun p => p ^ 2 ∣ n) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
          have : p ∈ PjFin.filter (fun p => p ∣ n) :=
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, dvd_trans (dvd_pow_self p (by norm_num)) (Finset.mem_filter.1 hp).2⟩
          rw [hfilt_empty] at this; exact Finset.notMem_empty p this
        have hn_notS : n ∉ S := by
          intro hS; obtain ⟨p, hp, hpd, hp1, hp2⟩ := hS.2.2 j (by omega) hQj_le_exp
          have hmem : p ∈ PjFin.filter (fun p => p ∣ n) := Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hp1, (Nat.le_floor_iff (hQj_pos j (by omega)).le).2 hp2⟩, hp⟩, hpd⟩
          rw [hfilt_empty] at hmem; exact Finset.notMem_empty p hmem
        simp [Set.indicator_of_notMem hn_notS, heSq, heBd, hfilt_empty, hsq_empty]
      · have hmb : (∑ p ∈ PjFin.filter (fun p => p ∣ n),
              let m := n / p
              let v := ⌊Hj * Real.log (p : ℝ)⌋₊
              if X * Real.exp (-(v : ℝ) / Hj) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / Hj)
              then f p * Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ) else 0) + eBd n =
            ∑ p ∈ PjFin.filter (fun p => p ∣ n),
              f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ) := by
          rw [heBd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only; simp only [hn_lo, hn_hi, and_self, ite_true]; split_ifs <;> ring
        have heSq_rew : eSq n = ∑ p ∈ PjFin.filter (fun p => p ∣ n),
            if p ^ 2 ∣ n then S.indicator f n / ((omj n : ℕ) : ℂ) -
              f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ) else 0 := by
          rw [heSq]; beta_reduce; rw [← Finset.sum_filter]; congr 1; ext p; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, dvd_trans (dvd_pow_self p (by norm_num)) h2⟩, h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        rw [add_right_comm, hmb, heSq_rew, ← Finset.sum_add_distrib]
        have hterm_eq : ∀ p ∈ PjFin.filter (fun p => p ∣ n),
            f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ) +
              (if p ^ 2 ∣ n then S.indicator f n / ((omj n : ℕ) : ℂ) -
                f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ) else 0) =
            S.indicator f n / ((omj n : ℕ) : ℂ) := by
          intro p hp
          by_cases hsq : p ^ 2 ∣ n
          · rw [if_pos hsq]; ring
          · rw [if_neg hsq, add_zero]
            have hpP : p ∈ PjFin := (Finset.mem_filter.1 hp).1
            have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
            have hp_prime : p.Prime := (Finset.mem_filter.1 hpP).2
            have hp_icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1
            have hndvd : ¬ p ∣ n / p := by
              intro h; apply hsq; rcases h with ⟨k, hk⟩
              exact ⟨k, by rw [← Nat.mul_div_cancel' hpdvd, hk]; ring⟩
            have hom_eq : omj n = omj (n / p) + 1 := by
              conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]; exact homj_mul hpP hndvd
            have hS_iff : n ∈ S ↔ n / p ∈ Snotj := by
              constructor
              · intro hS
                have hn_notj : n ∈ Snotj := fun i hi1 _ hQi => hS.2.2 i hi1 hQi
                exact (hSnotj_inv p hpP (n / p)).1 (by rwa [Nat.mul_div_cancel' hpdvd])
              · intro hmS
                have hn_notj : n ∈ Snotj := by
                  rw [← Nat.mul_div_cancel' hpdvd]; exact (hSnotj_inv p hpP (n / p)).2 hmS
                refine ⟨hn_lo, hn_hi, fun i hi1 hQi => ?_⟩
                by_cases hij : i = j
                · subst hij
                  exact ⟨p, hp_prime, hpdvd, Nat.ceil_le.1 hp_icc.1,
                    (Nat.le_floor_iff (hQj_pos i (by omega)).le).1 hp_icc.2⟩
                · exact hn_notj i hi1 hij hQi
            rw [hom_eq]
            by_cases hmS : n / p ∈ Snotj
            · rw [Set.indicator_of_mem hmS, Set.indicator_of_mem (hS_iff.2 hmS)]
              rw [← hfm p (n / p), Nat.mul_div_cancel' hpdvd]
            · rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem (fun h => hmS (hS_iff.1 h))]; simp
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
        have hom_ne : ((omj n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hom0
        change S.indicator f n = ((omj n : ℕ) : ℂ) * (S.indicator f n / ((omj n : ℕ) : ℂ))
        field_simp
    · simp only [if_neg hn_hi, zero_add, add_zero]
      rw [heBd, ← Finset.sum_add_distrib]; symm
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only; simp only [hn_hi, and_false, ite_false]; split_ifs <;> ring
  -- Step 2: Split integral into 3 terms
  have hdir_cont : ∀ (J : Finset ℕ) (c : ℕ → ℂ), (∀ m ∈ J, 0 < m) →
      Continuous (fun t : ℝ => ‖∑ m ∈ J, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
    intro J c hJ; apply Continuous.pow; apply Continuous.norm; apply continuous_finset_sum
    intro m hm
    have : (fun t : ℝ => c m * (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => c m * ((m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * I)) :=
      funext fun t => by rw [MRT1.cpow_conv m (hJ m hm) t]
    rw [this]; fun_prop
  have hF_int : IntegrableOn (fun t => ‖Ffun t‖ ^ 2) TjSet volume :=
    (hdir_cont _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).continuousOn.integrableOn_Icc.mono_set hTj_sub
  have hESq_int : IntegrableOn (fun t => ‖ESq t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hdir_cont _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).continuousOn.integrableOn_Icc
  have hEBd_int : IntegrableOn (fun t => ‖EBd t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hdir_cont _ _ fun m hm => by
      rw [hBset, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 h1).1
      · exact lt_of_lt_of_le (Nat.ceil_pos.2 (by linarith)) (Finset.mem_Icc.1 h2).1).continuousOn.integrableOn_Icc
  have hRpoly_cont : ∀ v, Continuous (Rpoly v) := fun v => by
    apply continuous_finset_sum; intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
    have : (fun t : ℝ => (Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * ((m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * I)) :=
      funext fun t => by rw [MRT1.cpow_conv m hm0 t]
    rw [this]; fun_prop
  have hQhalf_cont : ∀ v, Continuous (Qhalf v) := fun v => by
    apply continuous_finset_sum; intro p hp
    have hp0 : 0 < p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.pos
    have : (fun t : ℝ => f p * (p : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => f p * ((p : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log p)) * I)) :=
      funext fun t => by rw [MRT1.cpow_conv p hp0 t]
    rw [this]; fun_prop
  have hMain_int : IntegrableOn (fun t => ‖MainSum t‖ ^ 2) TjSet volume := by
    have hc : Continuous (fun t => ‖MainSum t‖ ^ 2) := by
      apply Continuous.pow; apply Continuous.norm; apply continuous_finset_sum
      intro v _; exact (hQhalf_cont v).mul (hRpoly_cont v)
    exact hc.continuousOn.integrableOn_Icc.mono_set hTj_sub
  have hsplit3 : ∫ t in TjSet, ‖Ffun t‖ ^ 2 ≤
      3 * (∫ t in TjSet, ‖MainSum t‖ ^ 2) + 3 * (∫ t in (-T)..T, ‖ESq t‖ ^ 2) +
        3 * (∫ t in (-T)..T, ‖EBd t‖ ^ 2) := by
    have hpt : ∀ t ∈ TjSet, ‖Ffun t‖ ^ 2 ≤ 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2 + 3 * ‖EBd t‖ ^ 2 := by
      intro t _; rw [hdecomp t]; exact MRT1.sq_add_three_le _ _ _
    have hA3 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2) TjSet volume := hMain_int.const_mul 3
    have hB3 : IntegrableOn (fun t => 3 * ‖ESq t‖ ^ 2) TjSet volume := (hESq_int.mono_set hTj_sub).const_mul 3
    have hC3 : IntegrableOn (fun t => 3 * ‖EBd t‖ ^ 2) TjSet volume := (hEBd_int.mono_set hTj_sub).const_mul 3
    have hAB3 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2) TjSet volume := hA3.add hB3
    have hABC3 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2 + 3 * ‖EBd t‖ ^ 2) TjSet volume :=
      hAB3.add hC3
    have h1 := MeasureTheory.setIntegral_mono_on hF_int hABC3 hTj_meas hpt
    rw [MeasureTheory.integral_add hAB3 hC3, MeasureTheory.integral_add hA3 hB3,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
    have hE1 : ∫ t in TjSet, ‖ESq t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖ESq t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set hESq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hTj_sub)
    have hE2 : ∫ t in TjSet, ‖EBd t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖EBd t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set hEBd_int (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hTj_sub)
    linarith
  have hTX_le : T / X + 1 ≤ T / (X / Q₁) + 1 := by
    have : T / X ≤ T / (X / Q₁) := by
      rw [div_le_div_iff₀ hX0 (by positivity)]
      have hQ1_ge1 : (1 : ℝ) ≤ Q₁ := by linarith [Real.add_one_le_exp (10000 : ℝ)]
      have : X / Q₁ ≤ X := div_le_self hX0.le hQ1_ge1
      nlinarith
    linarith
  have hInvHj : 1 / Hj = (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
    rw [hHjdef]; field_simp
  -- Step 3: Bound ESq
  have hESq_bd : ∫ t in (-T)..T, ‖ESq t‖ ^ 2 ≤
      1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
    have hmvt := MRT1.mvt_l2 (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) X (2 * X) T hX0 (by linarith) hT0
      (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2⟩) eSq
    have heSq_norm : ∀ n, ‖eSq n‖ ≤ 2 := fun n => by
      by_cases hne : (PjFin.filter (fun p => p ^ 2 ∣ n)).Nonempty
      · have hsub : PjFin.filter (fun p => p ^ 2 ∣ n) ⊆ PjFin.filter (fun p => p ∣ n) := fun p hp =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, dvd_trans (dvd_pow_self p (by norm_num)) (Finset.mem_filter.1 hp).2⟩
        have hcard_le : (PjFin.filter (fun p => p ^ 2 ∣ n)).card ≤ omj n := Finset.card_le_card hsub
        have hom_pos : (0 : ℝ) < omj n := by exact_mod_cast lt_of_lt_of_le (Finset.card_pos.2 hne) hcard_le
        calc ‖eSq n‖
            ≤ ∑ p ∈ PjFin.filter (fun p => p ^ 2 ∣ n),
                ‖S.indicator f n / ((omj n : ℕ) : ℂ) -
                  f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ PjFin.filter (fun p => p ^ 2 ∣ n), (2 / (omj n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP : p ∈ PjFin := (Finset.mem_filter.1 hp).1
              have hsq : p ^ 2 ∣ n := (Finset.mem_filter.1 hp).2
              have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hsq
              have hpdvd' : p ∣ n / p := by
                rcases hsq with ⟨k, hk⟩
                exact ⟨k, mul_left_cancel₀ (Finset.mem_filter.1 hpP).2.pos.ne' (by rw [Nat.mul_div_cancel' hpdvd, hk]; ring)⟩
              have hom_eq : omj n = omj (n / p) := by conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]; exact homj_dvd hpP hpdvd'
              have h1 : ‖S.indicator f n / ((omj n : ℕ) : ℂ)‖ ≤ 1 / (omj n : ℝ) := by
                rw [norm_div, Complex.norm_natCast]
                have hnf : ‖S.indicator f n‖ ≤ 1 := by
                  by_cases h : n ∈ S
                  · rw [Set.indicator_of_mem h]; exact hfb n
                  · rw [Set.indicator_of_notMem h, norm_zero]; norm_num
                exact div_le_div_of_nonneg_right hnf hom_pos.le
              have h2 : ‖f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ)‖ ≤ 1 / (omj n : ℝ) := by
                rw [norm_div, norm_mul, Complex.norm_natCast]
                have hnf1 : ‖f p‖ * ‖Snotj.indicator f (n / p)‖ ≤ 1 := by
                  have ha : ‖Snotj.indicator f (n / p)‖ ≤ 1 := by
                    by_cases h : n / p ∈ Snotj
                    · rw [Set.indicator_of_mem h]; exact hfb _
                    · rw [Set.indicator_of_notMem h, norm_zero]; norm_num
                  nlinarith [hfb p, norm_nonneg (f p), norm_nonneg (Snotj.indicator f (n / p))]
                have hle : (omj n : ℝ) ≤ ((omj (n / p) + 1 : ℕ) : ℝ) := by rw [hom_eq]; push_cast; linarith
                calc _ ≤ 1 / ((omj (n / p) + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnf1 (Nat.cast_nonneg _)
                  _ ≤ 1 / (omj n : ℝ) := one_div_le_one_div_of_le hom_pos hle
              have h12 : 1 / (omj n : ℝ) + 1 / (omj n : ℝ) = 2 / (omj n : ℝ) := by ring
              exact (norm_sub_le _ _).trans (by linarith)
          _ = ((PjFin.filter (fun p => p ^ 2 ∣ n)).card : ℝ) * (2 / (omj n : ℝ)) := by simp
          _ ≤ (omj n : ℝ) * (2 / (omj n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (div_nonneg (by norm_num) hom_pos.le)
          _ = 2 := by field_simp
      · rw [heSq]; beta_reduce; rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; norm_num
    have hPj_ge_Hj : Hj ≤ Pj j := by
      have hlog : Real.log Hj ≤ Real.log (Pj j) := by
        rw [hPj_log j (by omega), if_neg hjne1, hHjdef]
        have h1 : Real.log ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) ≤
            Real.log ((j : ℝ) ^ 2 * P₁) := by
          apply Real.log_le_log (by positivity)
          have hP1 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
            calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
              _ = P₁ := Real.rpow_one _
          have hQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          calc (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
              ≤ (j : ℝ) ^ 2 * P₁ / 1 := div_le_div₀ (by positivity) (by gcongr) (by norm_num) hQ1
            _ = (j : ℝ) ^ 2 * P₁ := div_one _
        rw [Real.log_mul (by positivity) hP0.ne', Real.log_pow] at h1
        have hlj : Real.log (j : ℝ) ≤ (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
        have hj4 : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j)) (by omega)
        have hlQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
        push_cast at h1
        have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hjsq : 2 * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have hj4' : 2 * (j : ℝ) + 1 ≤ (j : ℝ) ^ 4 := by
          nlinarith [mul_le_mul hjsq hjsq (by positivity) (by positivity)]
        have hA : (j : ℝ) ^ 4 * Real.log P₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
          have hm : (j : ℝ) ^ 4 * 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
            mul_le_mul hj4 hlQ1 zero_le_one (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hm hlP0.le]
        nlinarith [mul_le_mul_of_nonneg_right hj4' hlP0.le,
          mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log P₁ by linarith) (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity)]
      rw [← Real.exp_log hHj0, ← Real.exp_log (hPj_pos j (by omega))]; exact Real.exp_le_exp.2 hlog
    have hsum_sq : ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 16 / (X * Pj j) := by
      have hterm : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ ∑ p ∈ PjFin, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := by
        intro n hn
        by_cases hex : ∃ p ∈ PjFin, p ^ 2 ∣ n
        · rcases hex with ⟨p₀, hp₀, hsq₀⟩
          have h1 : (4 : ℝ) / X ^ 2 ≤ ∑ p ∈ PjFin, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := by
            have hsl := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0)
              (fun p _ => by split_ifs <;> positivity) hp₀
            rw [if_pos hsq₀] at hsl; exact hsl
          have hnX : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
          have h2 : ‖eSq n‖ ^ 2 ≤ 4 := by nlinarith [heSq_norm n, norm_nonneg (eSq n)]
          exact le_trans (calc ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by gcongr
            _ ≤ 4 / X ^ 2 := by gcongr) h1
        · push Not at hex
          have h0 : eSq n = 0 := by rw [heSq]; exact Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 (hex p (Finset.mem_filter.1 hp).1)
          rw [h0, norm_zero, zero_pow (by norm_num), zero_div]; exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
      calc ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∑ p ∈ PjFin, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := Finset.sum_le_sum hterm
        _ = ∑ p ∈ PjFin, ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ p ∈ PjFin, (2 * X / (p : ℝ) ^ 2) * (4 / X ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hp0 : 0 < p ^ 2 := pow_pos (Finset.mem_filter.1 hp).2.pos 2
            have hsub : (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n) ⊆
                (Finset.Icc 1 (⌊2 * X⌋₊ / p ^ 2)).image (fun k => p ^ 2 * k) := by
              intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn; rcases hn.2 with ⟨k, rfl⟩
              exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.ceil_pos.2 hX0) hn.1.1),
                (Nat.le_div_iff_mul_le hp0).2 (by linarith [hn.1.2])⟩, rfl⟩
            have hcard : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card ≤ ⌊2 * X⌋₊ / p ^ 2 :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hcast : ((⌊2 * X⌋₊ / p ^ 2 : ℕ) : ℝ) ≤ 2 * X / (p : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by exact_mod_cast hp0)]
              have h1 : ((⌊2 * X⌋₊ / p ^ 2 : ℕ) : ℝ) * ((p ^ 2 : ℕ) : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self ⌊2 * X⌋₊ (p ^ 2)
              have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
              push_cast at h1; linarith
            exact le_trans (by exact_mod_cast hcard) hcast
        _ = (8 / X) * ∑ p ∈ PjFin, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
            field_simp [hX0.ne', hp0]; ring
        _ ≤ (8 / X) * (2 / Pj j) := by gcongr; exact MRT1.sum_inv_sq_primes_ge (by linarith) (Qj j)
        _ = 16 / (X * Pj j) := by ring
    calc ∫ t in (-T)..T, ‖ESq t‖ ^ 2
        ≤ 16 * (T + 2 * X) * (16 / (X * Pj j)) := hmvt.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
      _ = 256 * (T / X + 2) * (1 / Pj j) := by field_simp; ring
      _ ≤ 256 * (2 * (T / (X / Q₁) + 1)) * (1 / Hj) := by
          have h1 : T / X + 2 ≤ 2 * (T / (X / Q₁) + 1) := by
            have h0 : 0 ≤ T / (X / Q₁) := div_nonneg hT0.le (div_pos hX0 hQ0).le
            linarith [hTX_le]
          gcongr
      _ ≤ 1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
          rw [hInvHj]; have : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by positivity
          linarith [show 256 * (2 * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) * (1 / (j : ℝ) ^ 2)) =
              512 * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) by ring]
  -- Step 4: Bound EBd
  have hEBd_bd : ∫ t in (-T)..T, ‖EBd t‖ ^ 2 ≤
      1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
    have he1H : Real.exp (1 / Hj) ≤ 3 := by
      have h1 : (1 : ℝ) / Hj ≤ 1 := div_le_one_of_le₀ (by linarith) hHj0.le
      linarith [MRT1.exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / Hj) h1]
    have hmvt := MRT1.mvt_l2 Bset X (6 * X) T hX0 (by linarith) hT0
      (fun m hm => by
        rw [hBset, Finset.mem_union] at hm
        rcases hm with h1 | h2
        · rw [Finset.mem_Icc] at h1; exact ⟨Nat.ceil_le.1 h1.1, le_trans ((Nat.le_floor_iff (by positivity)).1 h1.2) (by nlinarith)⟩
        · rw [Finset.mem_Icc] at h2; exact ⟨le_trans (by linarith) (Nat.ceil_le.1 h2.1), le_trans ((Nat.le_floor_iff (by positivity)).1 h2.2) (by nlinarith)⟩) eBd
    have heBd_norm : ∀ n, ‖eBd n‖ ≤ 1 := fun n => by
      by_cases hne : (PjFin.filter (fun p => p ∣ n)).Nonempty
      · have hom_pos : (0 : ℝ) < omj n := by exact_mod_cast Finset.card_pos.2 hne
        calc ‖eBd n‖
            ≤ ∑ p ∈ PjFin.filter (fun p => p ∣ n),
                ‖((if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then (1 : ℂ) else 0) -
                  (if X * Real.exp (-(⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) / Hj) ≤ ((n / p : ℕ) : ℝ) ∧
                      ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) / Hj)
                    then (1 : ℂ) else 0)) *
                  (f p * Snotj.indicator f (n / p) / ((omj (n / p) + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ PjFin.filter (fun p => p ∣ n), (1 / (omj n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
              have hdiff : ‖(if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then (1 : ℂ) else 0) -
                  (if X * Real.exp (-(⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) / Hj) ≤ ((n / p : ℕ) : ℝ) ∧
                      ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) / Hj)
                    then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
              have hnf1 : ‖f p‖ * ‖Snotj.indicator f (n / p)‖ ≤ 1 := by
                have ha : ‖Snotj.indicator f (n / p)‖ ≤ 1 := by
                    by_cases h : n / p ∈ Snotj
                    · rw [Set.indicator_of_mem h]; exact hfb _
                    · rw [Set.indicator_of_notMem h, norm_zero]; norm_num
                nlinarith [hfb p, norm_nonneg (f p), norm_nonneg (Snotj.indicator f (n / p))]
              have hpP : p ∈ PjFin := (Finset.mem_filter.1 hp).1
              have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
              have hom_le : omj n ≤ omj (n / p) + 1 := by
                by_cases hpdvd' : p ∣ n / p
                · have h1 : omj n = omj (n / p) := by
                    conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]
                    exact homj_dvd hpP hpdvd'
                  omega
                · have h1 : omj n = omj (n / p) + 1 := by
                    conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]
                    exact homj_mul hpP hpdvd'
                  omega
              have hle : (omj n : ℝ) ≤ ((omj (n / p) + 1 : ℕ) : ℝ) := by exact_mod_cast hom_le
              calc _ ≤ 1 * (1 / ((omj (n / p) + 1 : ℕ) : ℝ)) :=
                    mul_le_mul hdiff (div_le_div_of_nonneg_right hnf1 (Nat.cast_nonneg _))
                      (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
                _ ≤ 1 / (omj n : ℝ) := by rw [one_mul]; exact one_div_le_one_div_of_le hom_pos hle
          _ = (omj n : ℝ) * (1 / (omj n : ℝ)) := by simp [homjdef]
          _ = 1 := by field_simp
      · rw [heBd]; beta_reduce; rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; norm_num
    have hBcard : (Bset.card : ℝ) ≤ 8 * X / Hj := by
      have hsub_u : Bset.card ≤ (Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hj)⌋₊).card +
          (Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hj)⌋₊).card := Finset.card_union_le _ _
      have hc1 : ((Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hj)⌋₊).card : ℝ) ≤ 2 * X / Hj + 1 := by
        rw [Nat.card_Icc]
        by_cases hle : ⌈X⌉₊ ≤ ⌊X * Real.exp (1 / Hj)⌋₊ + 1
        · rw [Nat.cast_sub hle]; push_cast
          have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ X * Real.exp (1 / Hj))
          have h2 := Nat.le_ceil X
          have h3 := MRT1.exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / Hj) (div_le_one_of_le₀ (by linarith) hHj0.le)
          have h4 : X * (Real.exp (1 / Hj) - 1) ≤ 2 * X / Hj := by
            calc X * (Real.exp (1 / Hj) - 1) ≤ X * (2 * (1 / Hj)) := mul_le_mul_of_nonneg_left h3 hX0.le
              _ = 2 * X / Hj := by ring
          nlinarith
        · have : ⌊X * Real.exp (1 / Hj)⌋₊ + 1 - ⌈X⌉₊ = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [this]; push_cast; positivity
      have hc2 : ((Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hj)⌋₊).card : ℝ) ≤ 4 * X / Hj + 1 := by
        rw [Nat.card_Icc]
        by_cases hle : ⌈2 * X⌉₊ ≤ ⌊2 * X * Real.exp (1 / Hj)⌋₊ + 1
        · rw [Nat.cast_sub hle]; push_cast
          have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * X * Real.exp (1 / Hj))
          have h2 := Nat.le_ceil (2 * X)
          have h3 := MRT1.exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / Hj) (div_le_one_of_le₀ (by linarith) hHj0.le)
          have h4 : 2 * X * (Real.exp (1 / Hj) - 1) ≤ 4 * X / Hj := by
            calc 2 * X * (Real.exp (1 / Hj) - 1) ≤ 2 * X * (2 * (1 / Hj)) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 4 * X / Hj := by ring
          nlinarith
        · have : ⌊2 * X * Real.exp (1 / Hj)⌋₊ + 1 - ⌈2 * X⌉₊ = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [this]; push_cast; positivity
      have hXH : 1 ≤ X / Hj := by
        rw [one_le_div hHj0]
        have hPj_le_X : Pj j ≤ X := le_trans (hPj_le_Qj j (by omega)) (by linarith)
        have hHj_le_Pj : Hj ≤ Pj j := by
          have hlog : Real.log Hj ≤ Real.log (Pj j) := by
            rw [hPj_log j (by omega), if_neg hjne1, hHjdef]
            have h1 : Real.log ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) ≤ Real.log ((j : ℝ) ^ 2 * P₁) := by
              apply Real.log_le_log (by positivity)
              have hP1 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
                calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (by norm_num)
                  _ = P₁ := Real.rpow_one _
              have hQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
              calc _ ≤ (j : ℝ) ^ 2 * P₁ / 1 := div_le_div₀ (by positivity) (by gcongr) (by norm_num) hQ1
                _ = (j : ℝ) ^ 2 * P₁ := div_one _
            rw [Real.log_mul (by positivity) hP0.ne', Real.log_pow] at h1
            have hlj : Real.log (j : ℝ) ≤ (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
            have hj4 : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j)) (by omega)
            have hlQ1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
            push_cast at h1
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            have hjsq : 2 * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
            have hj4' : 2 * (j : ℝ) + 1 ≤ (j : ℝ) ^ 4 := by
              nlinarith [mul_le_mul hjsq hjsq (by positivity) (by positivity)]
            have hA : (j : ℝ) ^ 4 * Real.log P₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
              have hm : (j : ℝ) ^ 4 * 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
                mul_le_mul hj4 hlQ1 zero_le_one (by positivity)
              nlinarith [mul_le_mul_of_nonneg_right hm hlP0.le]
            nlinarith [mul_le_mul_of_nonneg_right hj4' hlP0.le,
              mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log P₁ by linarith) (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity)]
          rw [← Real.exp_log hHj0, ← Real.exp_log (hPj_pos j (by omega))]; exact Real.exp_le_exp.2 hlog
        linarith
      have hcast : (Bset.card : ℝ) ≤ ((Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hj)⌋₊).card : ℝ) +
          ((Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hj)⌋₊).card : ℝ) := by exact_mod_cast hsub_u
      have e2 : 2 * X / Hj = 2 * (X / Hj) := by ring
      have e4 : 4 * X / Hj = 4 * (X / Hj) := by ring
      have e8 : 8 * X / Hj = 8 * (X / Hj) := by ring
      linarith
    have hsum_bd : ∑ m ∈ Bset, ‖eBd m‖ ^ 2 / (m : ℝ) ^ 2 ≤ 8 / (X * Hj) := by
      calc ∑ m ∈ Bset, ‖eBd m‖ ^ 2 / (m : ℝ) ^ 2
          ≤ ∑ _m ∈ Bset, (1 / X ^ 2) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmX : X ≤ (m : ℝ) := by
              rw [hBset, Finset.mem_union] at hm
              rcases hm with h1 | h2
              · exact Nat.ceil_le.1 (Finset.mem_Icc.1 h1).1
              · linarith [Nat.ceil_le.1 (Finset.mem_Icc.1 h2).1]
            have hne2 : ‖eBd m‖ ^ 2 ≤ 1 := by nlinarith [heBd_norm m, norm_nonneg (eBd m)]
            calc _ ≤ 1 / (m : ℝ) ^ 2 := by gcongr
              _ ≤ 1 / X ^ 2 := by gcongr
        _ = (Bset.card : ℝ) * (1 / X ^ 2) := by simp
        _ ≤ (8 * X / Hj) * (1 / X ^ 2) := by gcongr
        _ = 8 / (X * Hj) := by field_simp
    calc ∫ t in (-T)..T, ‖EBd t‖ ^ 2
        ≤ 16 * (T + 6 * X) * (8 / (X * Hj)) := hmvt.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      _ = 128 * (T / X + 6) * (1 / Hj) := by field_simp; ring
      _ ≤ 128 * (6 * (T / (X / Q₁) + 1)) * (1 / Hj) := by
          have h1 : T / X + 6 ≤ 6 * (T / (X / Q₁) + 1) := by
            have h0 : 0 ≤ T / (X / Q₁) := div_nonneg hT0.le (div_pos hX0 hQ0).le
            linarith [hTX_le]
          gcongr
      _ ≤ 1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
          rw [hInvHj]; have : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by positivity
          linarith [show 128 * (6 * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) * (1 / (j : ℝ) ^ 2)) =
              768 * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) by ring]
  -- Step 5: Bound MainSum on TjSet using isSmall j t, ¬ isSmall (j-1) t, and mvt_prod_prime_pow
  have hMain_bd : ∫ t in TjSet, ‖MainSum t‖ ^ 2 ≤
      (10 : ℝ) ^ 23 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
    -- Pointwise bound on Qhalf v t for t ∈ TjSet
    have hQhalf_bd : ∀ t ∈ TjSet, ∀ v ∈ Ij, ‖Qhalf v t‖ ≤ 2 * Real.exp (-αj * (v : ℝ) / Hj) := by
      intro t ht v hv
      have hsm := ht.2.1 v hv
      set S_half := PjFin.filter (fun (p : ℕ) => ⌊Hj * Real.log (p : ℝ)⌋₊ = v)
      set S_poly := (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
          ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime
      have hsub : S_half ⊆ S_poly := by
        intro p hp; rw [Finset.mem_filter] at hp
        have hp_icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hp.1).1
        have hp_prime : p.Prime := (Finset.mem_filter.1 hp.1).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        have hp_lo : Real.exp ((v : ℝ) / Hj) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_pos]; apply Real.exp_le_exp.2; rw [div_le_iff₀ hHj0, ← hp.2, mul_comm]
          exact Nat.floor_le (mul_nonneg (Real.log_nonneg (x := (p : ℝ)) (by exact_mod_cast hp_prime.one_lt.le)) hHj0.le)
        have hp_hi : (p : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / Hj) := by
          rw [← Real.exp_log hp_pos]; apply Real.exp_le_exp.2; rw [le_div_iff₀ hHj0, ← hp.2, mul_comm]; push_cast
          exact (Nat.lt_floor_add_one _).le
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (max_le (Nat.ceil_le.1 hp_icc.1) hp_lo),
          (Nat.le_floor_iff (le_min (hQj_pos j (by omega)).le (Real.exp_pos _).le)).2
            (le_min ((Nat.le_floor_iff (hQj_pos j (by omega)).le).1 hp_icc.2) hp_hi)⟩, hp_prime⟩
      have hdiff_card : (S_poly \ S_half).card ≤ 1 := by
        refine Finset.card_le_one.2 fun p₁ hp₁ p₂ hp₂ => ?_
        have h_eq : ∀ p ∈ S_poly \ S_half, (p : ℝ) = Real.exp (((v + 1 : ℕ) : ℝ) / Hj) := by
          intro p hp; rw [Finset.mem_sdiff] at hp
          have hp_icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hp.1).1
          have hp_prime : p.Prime := (Finset.mem_filter.1 hp.1).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
          have hp_lo1 : Pj j ≤ (p : ℝ) := le_trans (le_max_left _ _) (Nat.ceil_le.1 hp_icc.1)
          have hp_lo2 : Real.exp ((v : ℝ) / Hj) ≤ (p : ℝ) := le_trans (le_max_right _ _) (Nat.ceil_le.1 hp_icc.1)
          have hp_hi1 : (p : ℝ) ≤ Qj j := le_trans ((Nat.le_floor_iff (le_min (hQj_pos j (by omega)).le (Real.exp_pos _).le)).1 hp_icc.2) (min_le_left _ _)
          have hp_hi2 : (p : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / Hj) := le_trans ((Nat.le_floor_iff (le_min (hQj_pos j (by omega)).le (Real.exp_pos _).le)).1 hp_icc.2) (min_le_right _ _)
          have hp_in : p ∈ PjFin := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hp_lo1, (Nat.le_floor_iff (hQj_pos j (by omega)).le).2 hp_hi1⟩, hp_prime⟩
          have hfl_ne : ⌊Hj * Real.log (p : ℝ)⌋₊ ≠ v := fun heq => hp.2 (Finset.mem_filter.2 ⟨hp_in, heq⟩)
          have hfl_ge : v ≤ ⌊Hj * Real.log (p : ℝ)⌋₊ := by
            apply Nat.le_floor
            have h1' : (v : ℝ) / Hj ≤ Real.log (p : ℝ) := by
              rw [← Real.log_exp ((v : ℝ) / Hj)]; exact Real.log_le_log (Real.exp_pos _) hp_lo2
            have h2' := (div_le_iff₀ hHj0).1 h1'
            linarith
          have hfl_ge1 : v + 1 ≤ ⌊Hj * Real.log (p : ℝ)⌋₊ := by omega
          have hlog_ge : ((v + 1 : ℕ) : ℝ) / Hj ≤ Real.log (p : ℝ) := by
            rw [div_le_iff₀ hHj0, mul_comm]
            have h1' : ((v + 1 : ℕ) : ℝ) ≤ (⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
            have h2' : (⌊Hj * Real.log (p : ℝ)⌋₊ : ℝ) ≤ Hj * Real.log (p : ℝ) :=
              Nat.floor_le (mul_nonneg hHj0.le (Real.log_nonneg (x := (p : ℝ)) (by exact_mod_cast hp_prime.one_lt.le)))
            linarith
          have hp_ge2 : Real.exp (((v + 1 : ℕ) : ℝ) / Hj) ≤ (p : ℝ) := by rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.2 hlog_ge
          linarith
        exact_mod_cast (h_eq p₁ hp₁).trans (h_eq p₂ hp₂).symm
      have hdiff_bd : ‖(∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) - Qhalf v t‖ ≤ Real.exp (-(v : ℝ) / Hj) := by
        have heq : (∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) - Qhalf v t =
            ∑ p ∈ S_poly \ S_half, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := by
          have : ∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) =
              (∑ p ∈ S_poly \ S_half, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) + Qhalf v t := by
            rw [hQhalf, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
          rw [this]; ring
        rw [heq]
        calc ‖∑ p ∈ S_poly \ S_half, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖
            ≤ ∑ p ∈ S_poly \ S_half, ‖f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ S_poly \ S_half, Real.exp (-(v : ℝ) / Hj) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_icc := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1
              have hp0 : 0 < p := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2.pos
              rw [MRT1.cpow_conv p hp0 t, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have hp_ge : Real.exp ((v : ℝ) / Hj) ≤ (p : ℝ) := le_trans (le_max_right _ _) (Nat.ceil_le.1 hp_icc.1)
              have hinv : (p : ℝ)⁻¹ ≤ Real.exp (-(v : ℝ) / Hj) := by rw [neg_div, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hp_ge
              calc ‖f p‖ * (p : ℝ)⁻¹ ≤ 1 * Real.exp (-(v : ℝ) / Hj) :=
                    mul_le_mul (hfb p) hinv (by positivity) (by norm_num)
                _ = Real.exp (-(v : ℝ) / Hj) := one_mul _
          _ = ((S_poly \ S_half).card : ℝ) * Real.exp (-(v : ℝ) / Hj) := by simp
          _ ≤ 1 * Real.exp (-(v : ℝ) / Hj) := by gcongr; exact_mod_cast hdiff_card
          _ = Real.exp (-(v : ℝ) / Hj) := one_mul _
      have hexp_le : Real.exp (-(v : ℝ) / Hj) ≤ Real.exp (-αj * (v : ℝ) / Hj) := by
        apply Real.exp_le_exp.2
        have hα1 : αj ≤ 1 := by
          simp only [hαjdef]
          have : (0 : ℝ) ≤ 1 / (2 * (j : ℝ)) := by positivity
          linarith
        have hv0 : 0 ≤ (v : ℝ) / Hj := by positivity
        nlinarith [show -(v : ℝ) / Hj = -(1 : ℝ) * ((v : ℝ) / Hj) by ring,
          show -αj * (v : ℝ) / Hj = -αj * ((v : ℝ) / Hj) by ring]
      have htri : ‖Qhalf v t‖ ≤ ‖∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ +
          ‖(∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) - Qhalf v t‖ := by
        have := norm_sub_le (∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t)))
          ((∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) - Qhalf v t)
        simpa using this
      have hsm' : ‖∑ p ∈ S_poly, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj) := hsm
      linarith
    -- For each v ∈ Ij, bound 4 * exp(-2*αj*v/Hj) * ∫_{TjSet} ‖Rpoly v t‖^2
    set Qjm1p : ℕ → ℝ → ℂ := fun w t =>
      ∑ p ∈ (Finset.Icc ⌈max (Pj (j - 1)) (Real.exp ((w : ℝ) / Hjm1))⌉₊
          ⌊min (Qj (j - 1)) (Real.exp (((w + 1 : ℕ) : ℝ) / Hjm1))⌋₊).filter Nat.Prime,
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))
    have hQjm1_cont : ∀ w, Continuous (Qjm1p w) := fun w => by
      apply continuous_finset_sum; intro p hp
      have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
      have : (fun t : ℝ => f p * (p : ℂ) ^ (-(1 + Complex.I * t))) =
          fun t => f p * ((p : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log p)) * I)) :=
        funext fun t => by rw [MRT1.cpow_conv p hp0 t]
      rw [this]; fun_prop
    have hv_bound : ∀ v ∈ Ij,
        4 * Real.exp (-2 * αj * ((v : ℝ) / Hj)) * ∫ t in TjSet, ‖Rpoly v t‖ ^ 2 ≤
          384 * (10 : ℝ) ^ 18 * (Ijm1.card : ℝ) *
            Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
      intro v hv
      set u_v := (v : ℝ) / Hj
      have huv_lo : (99 / 100 : ℝ) * ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ≤ u_v := by
        have h1 : (⌊Hj * Real.log (Pj j)⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).1
        have h2 : Hj * Real.log (Pj j) - 1 ≤ (v : ℝ) := by linarith [Nat.lt_floor_add_one (Hj * Real.log (Pj j))]
        have h3 : Real.log (Pj j) - 1 / Hj ≤ u_v := by
          have : (Hj * Real.log (Pj j) - 1) / Hj ≤ u_v := div_le_div_of_nonneg_right h2 hHj0.le
          have hrew : (Hj * Real.log (Pj j) - 1) / Hj = Real.log (Pj j) - 1 / Hj := by field_simp
          linarith
        rw [hPj_log j (by omega), if_neg hjne1] at h3
        have hbig : (100 : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
          have h1' : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
          have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
          have h12 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by nlinarith only [h1', h2']
          nlinarith only [h12, hlP]
        have hinv : 1 / Hj ≤ 1 := div_le_one_of_le₀ (by linarith) hHj0.le
        linarith
      have huv_hi : u_v ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
        have h1 : (v : ℝ) ≤ (⌊Hj * Real.log (Qj j)⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).2
        have h2 : (v : ℝ) ≤ Hj * Real.log (Qj j) :=
          le_trans h1 (Nat.floor_le (mul_nonneg hHj0.le (by rw [hQj_log j (by omega), if_neg hjne1]; positivity)))
        have h3 : u_v ≤ Real.log (Qj j) := (div_le_iff₀ hHj0).2 (by linarith)
        rw [hQj_log j (by omega), if_neg hjne1] at h3; exact h3
      -- Pointwise on TjSet, ∃ w ∈ Ijm1 with ‖Qjm1p w t‖ > exp(-αjm1 * w / Hjm1)
      have hpt_w : ∀ t ∈ TjSet,
          ‖Rpoly v t‖ ^ 2 ≤ ∑ w ∈ Ijm1,
            let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
            Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2 := by
        intro t ht
        have hnot := ht.2.2 (j - 1) hjm1_mem (by omega)
        simp only [isSmall, not_forall, not_le] at hnot
        obtain ⟨w, hw, hgt⟩ := hnot
        have hge1 : 1 ≤ Real.exp (2 * αjm1 * (⌈u_v / ((w : ℝ) / Hjm1)⌉₊ : ℝ) * ((w : ℝ) / Hjm1)) *
            ‖(Qjm1p w t) ^ ⌈u_v / ((w : ℝ) / Hjm1)⌉₊‖ ^ 2 := by
          set r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
          have hq : Real.exp (-αjm1 * (w : ℝ) / Hjm1) ≤ ‖Qjm1p w t‖ := hgt.le
          have hqr : Real.exp (-αjm1 * (w : ℝ) / Hjm1) ^ (2 * r) ≤ ‖Qjm1p w t‖ ^ (2 * r) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hq (2 * r)
          have hlhs : Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * Real.exp (-αjm1 * (w : ℝ) / Hjm1) ^ (2 * r) = 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast
            have : 2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1) + 2 * (r : ℝ) * (-αjm1 * (w : ℝ) / Hjm1) = 0 := by ring
            rw [this, Real.exp_zero]
          have hnorm_pow : ‖(Qjm1p w t) ^ r‖ ^ 2 = ‖Qjm1p w t‖ ^ (2 * r) := by
            rw [norm_pow, ← pow_mul, mul_comm]
          rw [hnorm_pow, ← hlhs]
          exact mul_le_mul_of_nonneg_left hqr (Real.exp_pos _).le
        have hsingle : ‖Rpoly v t‖ ^ 2 ≤
            Real.exp (2 * αjm1 * (⌈u_v / ((w : ℝ) / Hjm1)⌉₊ : ℝ) * ((w : ℝ) / Hjm1)) *
              ‖Rpoly v t * (Qjm1p w t) ^ ⌈u_v / ((w : ℝ) / Hjm1)⌉₊‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          calc ‖Rpoly v t‖ ^ 2 = ‖Rpoly v t‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖Rpoly v t‖ ^ 2 * (Real.exp (2 * αjm1 * (⌈u_v / ((w : ℝ) / Hjm1)⌉₊ : ℝ) * ((w : ℝ) / Hjm1)) *
                  ‖(Qjm1p w t) ^ ⌈u_v / ((w : ℝ) / Hjm1)⌉₊‖ ^ 2) := mul_le_mul_of_nonneg_left hge1 (sq_nonneg _)
            _ = _ := by ring
        have hw' : w ∈ Ijm1 := hw
        exact hsingle.trans (Finset.single_le_sum (f := fun (w : ℕ) =>
          let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
          Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2)
          (fun _ _ => by dsimp only; positivity) hw')
      have hint_R : IntegrableOn (fun t => ‖Rpoly v t‖ ^ 2) TjSet volume :=
        ((hRpoly_cont v).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hTj_sub
      have hint_w : ∀ w ∈ Ijm1, IntegrableOn (fun t =>
          let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
          Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2) (Set.Icc (-T) T) volume := by
        intro w _
        exact ((((hRpoly_cont v).mul ((hQjm1_cont w).pow _)).norm.pow 2).continuousOn.integrableOn_Icc).const_mul _
      have hint_sum : ∫ t in TjSet, ‖Rpoly v t‖ ^ 2 ≤
          ∑ w ∈ Ijm1, let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
            Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2 := by
        have h1 := MeasureTheory.setIntegral_mono_on hint_R
          (integrable_finset_sum Ijm1 fun w hw => (hint_w w hw).mono_set hTj_sub) hTj_meas hpt_w
        rw [MeasureTheory.integral_finset_sum Ijm1 fun w hw => (hint_w w hw).mono_set hTj_sub] at h1
        refine h1.trans (Finset.sum_le_sum fun w hw => ?_)
        dsimp only; rw [MeasureTheory.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set
          ((((hRpoly_cont v).mul ((hQjm1_cont w).pow _)).norm.pow 2).continuousOn.integrableOn_Icc)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hTj_sub)
      -- Bound each w term via mvt_prod_prime_pow + r_exp_bound!
      have hw_bd : ∀ w ∈ Ijm1,
          let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
          4 * Real.exp (-2 * αj * u_v) * (Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) *
              ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2) ≤
            384 * (10 : ℝ) ^ 18 * Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by
        intro w hw; dsimp only
        set u_w := (w : ℝ) / Hjm1
        set r := ⌈u_v / u_w⌉₊
        have huw_lo : (99 / 100 : ℝ) * (if j - 1 = 1 then Real.log P₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁) ≤ u_w := by
          have h1 : (⌊Hjm1 * Real.log (Pj (j - 1))⌋₊ : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).1
          have h2 : Hjm1 * Real.log (Pj (j - 1)) - 1 ≤ (w : ℝ) := by linarith [Nat.lt_floor_add_one (Hjm1 * Real.log (Pj (j - 1)))]
          have h3 : Real.log (Pj (j - 1)) - 1 / Hjm1 ≤ u_w := by
            have : (Hjm1 * Real.log (Pj (j - 1)) - 1) / Hjm1 ≤ u_w := div_le_div_of_nonneg_right h2 hHjm10.le
            have hrew : (Hjm1 * Real.log (Pj (j - 1)) - 1) / Hjm1 = Real.log (Pj (j - 1)) - 1 / Hjm1 := by field_simp
            linarith
          rw [hPj_log (j - 1) (by omega), show j - 1 - 1 = j - 2 by omega] at h3
          have hbig : (100 : ℝ) ≤ (if j - 1 = 1 then Real.log P₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁) := by
            split_ifs
            · linarith
            · have h1' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j - 1))
              have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 2) := one_le_pow₀ (by linarith)
              have h12 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) := by nlinarith only [h1', h2']
              nlinarith only [h12, hlP]
          have hinv : 1 / Hjm1 ≤ 1 := div_le_one_of_le₀ (by linarith) hHjm10.le
          linarith
        have huw_hi : u_w ≤ if j - 1 = 1 then Real.log Q₁ else ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * Real.log Q₁ ^ (j - 1) := by
          have h1 : (w : ℝ) ≤ (⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hw).2
          have h2 : (w : ℝ) ≤ Hjm1 * Real.log (Qj (j - 1)) :=
            le_trans h1 (Nat.floor_le (mul_nonneg hHjm10.le (by rw [hQj_log (j - 1) (by omega)]; split_ifs <;> positivity)))
          have h3 : u_w ≤ Real.log (Qj (j - 1)) := (div_le_iff₀ hHjm10).2 (by linarith)
          rw [hQj_log (j - 1) (by omega)] at h3; exact h3
        obtain ⟨hr1, hruw_ge, hexp_bd⟩ := r_exp_bound hP₀ hlogQ hPQ hj2 hPj_log huv_lo huv_hi huw_lo huw_hi
        set P_w := (Finset.Icc ⌈max (Pj (j - 1)) (Real.exp u_w)⌉₊
            ⌊min (Qj (j - 1)) (Real.exp (((w + 1 : ℕ) : ℝ) / Hjm1))⌋₊).filter Nat.Prime
        set p_lo := Real.exp u_w
        set p_hi := Real.exp (((w + 1 : ℕ) : ℝ) / Hjm1)
        have hp_hi_eq : p_hi = p_lo * Real.exp (1 / Hjm1) := by
          simp only [p_hi, p_lo, u_w, ← Real.exp_add]; congr 1; push_cast; ring
        have hp_le : p_lo ≤ p_hi := by rw [hp_hi_eq]; exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
        have hP_bnd : ∀ p ∈ P_w, p_lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ p_hi := fun p hp => by
          have hi := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
          exact ⟨le_trans (le_max_right _ _) (Nat.ceil_le.1 hi.1),
            le_trans ((Nat.le_floor_iff (le_min (hQj_pos (j - 1) (by omega)).le (Real.exp_pos _).le)).1 hi.2) (min_le_right _ _)⟩
        set M := X * Real.exp (-u_v)
        have hMp_ge_X : X ≤ M * p_lo ^ r := by
          have h1 : p_lo ^ r = Real.exp ((r : ℝ) * u_w) := (Real.exp_nat_mul u_w r).symm
          rw [h1]; simp only [M]
          have h2 : (1 : ℝ) ≤ Real.exp (-u_v) * Real.exp ((r : ℝ) * u_w) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          nlinarith
        have hXlo1 : 1 ≤ M * p_lo ^ r := le_trans (by linarith [Real.add_one_le_exp (Real.exp 1000)]) hMp_ge_X
        have hmvt := mvt_prod_prime_pow P_w (fun p hp => (Finset.mem_filter.1 hp).2) p_lo p_hi
          (Real.exp_pos _) hp_le hP_bnd r M T (by positivity) hT0 hXlo1
          (fun m => Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) f
          (fun m => by
            rw [norm_div, Complex.norm_natCast]
            have h1 : ‖Snotj.indicator f m‖ ≤ 1 := by
              by_cases h : m ∈ Snotj
              · rw [Set.indicator_of_mem h]; exact hfb m
              · rw [Set.indicator_of_notMem h, norm_zero]; norm_num
            have h2 : (1 : ℝ) ≤ ((omj m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            exact div_le_one_of_le₀ (le_trans h1 h2) (Nat.cast_nonneg _)) hfb
        have hsum_P : ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ) ≤ 3 :=
          sum_inv_prime_interval_le_three (Real.one_le_exp (by positivity)) (by linarith) hp_hi_eq.le P_w hP_bnd
        have hexp_12 : Real.exp (12 * ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ)) ≤ (10 : ℝ) ^ 18 :=
          (Real.exp_le_exp.2 (by linarith)).trans exp_36_le
        have hT_hi : T + 2 * M * p_hi ^ r ≤ 3 * (M * p_lo ^ r) * Real.exp ((r : ℝ) / Hjm1) := by
          have hpr : p_hi ^ r = p_lo ^ r * Real.exp ((r : ℝ) / Hjm1) := by
            rw [hp_hi_eq, mul_pow]; congr 1; rw [← Real.exp_nat_mul, mul_one_div]
          rw [hpr]
          have h1 : 1 ≤ Real.exp ((r : ℝ) / Hjm1) := Real.one_le_exp (by positivity)
          have h2 : T ≤ M * p_lo ^ r := by linarith
          nlinarith [mul_pos (by positivity : 0 < M) (pow_pos (Real.exp_pos u_w) r)]
        have hmvt2 : ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2 ≤
            96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1) := by
          have hReq : ∀ t, Rpoly v t = ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊,
              (Snotj.indicator f m / ((omj m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)) := fun t => by
            simp only [Rpoly, M, u_v, mul_assoc, neg_div]
          have hQeq : ∀ t, Qjm1p w t = ∑ p ∈ P_w, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := fun _ => rfl
          calc ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2
              ≤ 32 * (T + 2 * M * p_hi ^ r) * ((Nat.factorial r : ℝ) ^ 2 / (M * p_lo ^ r)) *
                  Real.exp (12 * ∑ p ∈ P_w, (1 : ℝ) / (p : ℝ)) := by
                simp_rw [hReq, hQeq]; exact hmvt
            _ ≤ 32 * (3 * (M * p_lo ^ r) * Real.exp ((r : ℝ) / Hjm1)) *
                  ((Nat.factorial r : ℝ) ^ 2 / (M * p_lo ^ r)) * (10 : ℝ) ^ 18 := by gcongr
            _ = 96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1) := by
                have hM0 : M ≠ 0 := by positivity
                have hplo0 : p_lo ≠ 0 := (Real.exp_pos _).ne'
                field_simp [hM0, hplo0]; ring
        calc 4 * Real.exp (-2 * αj * u_v) * (Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
                ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2)
            ≤ 4 * Real.exp (-2 * αj * u_v) * (Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
                (96 * (10 : ℝ) ^ 18 * ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1))) := by gcongr
          _ = 384 * (10 : ℝ) ^ 18 * (Real.exp (-2 * αj * u_v) * Real.exp (2 * αjm1 * (r : ℝ) * u_w) *
                ((Nat.factorial r : ℝ) ^ 2) * Real.exp ((r : ℝ) / Hjm1)) := by ring
          _ ≤ 384 * (10 : ℝ) ^ 18 * Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by gcongr
      calc 4 * Real.exp (-2 * αj * u_v) * ∫ t in TjSet, ‖Rpoly v t‖ ^ 2
          ≤ 4 * Real.exp (-2 * αj * u_v) *
              ∑ w ∈ Ijm1, let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
                Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) * ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hint_sum (by positivity)
        _ = ∑ w ∈ Ijm1, let r := ⌈u_v / ((w : ℝ) / Hjm1)⌉₊
              4 * Real.exp (-2 * αj * u_v) * (Real.exp (2 * αjm1 * (r : ℝ) * ((w : ℝ) / Hjm1)) *
                ∫ t in (-T)..T, ‖Rpoly v t * (Qjm1p w t) ^ r‖ ^ 2) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ Ijm1, (384 * (10 : ℝ) ^ 18 * Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum hw_bd
        _ = 384 * (10 : ℝ) ^ 18 * (Ijm1.card : ℝ) * Real.exp (-u_v / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) := by simp; ring
    -- Cauchy-Schwarz on MainSum t and sum over v ∈ Ij
    have hpt_cs : ∀ t ∈ TjSet, ‖MainSum t‖ ^ 2 ≤
        (Ij.card : ℝ) * ∑ v ∈ Ij, 4 * Real.exp (-2 * αj * ((v : ℝ) / Hj)) * ‖Rpoly v t‖ ^ 2 := by
      intro t ht
      have h1 : ‖MainSum t‖ ^ 2 ≤ (Ij.card : ℝ) * ∑ v ∈ Ij, ‖Qhalf v t * Rpoly v t‖ ^ 2 := by
        calc ‖MainSum t‖ ^ 2 ≤ (∑ v ∈ Ij, ‖Qhalf v t * Rpoly v t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (Ij.card : ℝ) * ∑ v ∈ Ij, ‖Qhalf v t * Rpoly v t‖ ^ 2 := by
              have hsq := sq_sum_le_card_mul_sum_sq (s := Ij) (f := fun v => ‖Qhalf v t * Rpoly v t‖)
              exact hsq
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _))
      rw [norm_mul, mul_pow]
      have hq := hQhalf_bd t ht v hv
      have hq2 : ‖Qhalf v t‖ ^ 2 ≤ 4 * Real.exp (-2 * αj * ((v : ℝ) / Hj)) := by
        have he2 : Real.exp (-αj * (v : ℝ) / Hj) ^ 2 = Real.exp (-2 * αj * ((v : ℝ) / Hj)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc ‖Qhalf v t‖ ^ 2 ≤ (2 * Real.exp (-αj * (v : ℝ) / Hj)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
          _ = 4 * Real.exp (-αj * (v : ℝ) / Hj) ^ 2 := by ring
          _ = 4 * Real.exp (-2 * αj * ((v : ℝ) / Hj)) := by rw [he2]
      gcongr
    have hint_cs : ∫ t in TjSet, ‖MainSum t‖ ^ 2 ≤
        (Ij.card : ℝ) * ∑ v ∈ Ij, 4 * Real.exp (-2 * αj * ((v : ℝ) / Hj)) * ∫ t in TjSet, ‖Rpoly v t‖ ^ 2 := by
      have hR_int : ∀ v ∈ Ij, IntegrableOn (fun t => ‖Rpoly v t‖ ^ 2) TjSet volume := fun v _ =>
        ((hRpoly_cont v).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hTj_sub
      have h1 := MeasureTheory.setIntegral_mono_on hMain_int
        ((integrable_finset_sum Ij fun v hv => (hR_int v hv).const_mul _).const_mul (Ij.card : ℝ)) hTj_meas hpt_cs
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum Ij fun v hv => (hR_int v hv).const_mul _] at h1
      refine h1.trans (le_of_eq (by congr 1; refine Finset.sum_congr rfl fun v _ => MeasureTheory.integral_const_mul _ _))
    -- Final elementary bound on Ij.card^2 * Ijm1.card * exp(-u_v / (30 * j * (j - 1)))
    have hIj_card : (Ij.card : ℝ) ≤ 2 * Hj * Real.log (Qj j) := by
      rw [hIjdef, Nat.card_Icc]
      have h1 : (⌊Hj * Real.log (Qj j)⌋₊ + 1 - ⌊Hj * Real.log (Pj j)⌋₊ : ℕ) ≤ ⌊Hj * Real.log (Qj j)⌋₊ + 1 := Nat.sub_le _ _
      have hlQj_ge : (1 : ℝ) ≤ Real.log (Qj j) := by
        rw [hQj_log j (by omega), if_neg hjne1]
        have h1' : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
        have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
        nlinarith
      have h2 : ((⌊Hj * Real.log (Qj j)⌋₊ + 1 : ℕ) : ℝ) ≤ Hj * Real.log (Qj j) + 1 := by
        push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ Hj * Real.log (Qj j))]
      have h1r : ((⌊Hj * Real.log (Qj j)⌋₊ + 1 - ⌊Hj * Real.log (Pj j)⌋₊ : ℕ) : ℝ) ≤ ((⌊Hj * Real.log (Qj j)⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      nlinarith
    have hIjm1_card : (Ijm1.card : ℝ) ≤ 2 * Hj * Real.log (Qj j) := by
      rw [hIjm1def, Nat.card_Icc]
      have h1 : (⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ + 1 - ⌊Hjm1 * Real.log (Pj (j - 1))⌋₊ : ℕ) ≤ ⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ + 1 := Nat.sub_le _ _
      have hH_le : Hjm1 ≤ Hj := by
        rw [hHjm1_eq, hHj_eq]; gcongr; exact_mod_cast Nat.sub_le j 1
      have hlQ_le : Real.log (Qj (j - 1)) ≤ Real.log (Qj j) :=
        Real.log_le_log (hQj_pos (j - 1) (by omega)) (le_trans (hPj_strict_mono (j - 1) j (by omega) (by omega)).le (hPj_le_Qj j (by omega)))
      have hlQj_ge : (1 : ℝ) ≤ Real.log (Qj j) := by
        rw [hQj_log j (by omega), if_neg hjne1]
        have h1' : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j))
        have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
        nlinarith
      have h2 : ((⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ + 1 : ℕ) : ℝ) ≤ Hjm1 * Real.log (Qj (j - 1)) + 1 := by
        have hnn : 0 ≤ Hjm1 * Real.log (Qj (j - 1)) :=
          mul_nonneg hHjm10.le (by rw [hQj_log (j - 1) (by omega)]; split_ifs <;> positivity)
        push_cast; linarith only [Nat.floor_le hnn]
      have h3 : Hjm1 * Real.log (Qj (j - 1)) ≤ Hj * Real.log (Qj j) :=
        mul_le_mul hH_le hlQ_le (by rw [hQj_log (j - 1) (by omega)]; split_ifs <;> positivity) hHj0.le
      have h1r : ((⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ + 1 - ⌊Hjm1 * Real.log (Pj (j - 1))⌋₊ : ℕ) : ℝ) ≤ ((⌊Hjm1 * Real.log (Qj (j - 1))⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      nlinarith only [h1r, h2, h3, hHj_ge, hlQj_ge]
    have hkill : ∀ v ∈ Ij,
        (2 * Hj * Real.log (Qj j)) ^ 3 * Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) ≤
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := fun v hv =>
      kill_bound P₁ Q₁ Hj j v Pj Qj hP₀ hPQ hj2 hHjdef (by linarith only [hHj_ge])
        (by rw [hPj_log j (by omega), if_neg hjne1])
        (by rw [hQj_log j (by omega), if_neg hjne1]) hv
    have hfac1 : (1 : ℝ) ≤ T / (X / Q₁) + 1 :=
      le_add_of_nonneg_left (div_nonneg hT0.le (div_pos hX0 hQ0).le)
    have h2HlQ_pos : 0 < 2 * Hj * Real.log (Qj j) := by
      have : 0 < Real.log (Qj j) := by rw [hQj_log j (by omega), if_neg hjne1]; positivity
      exact mul_pos (mul_pos two_pos hHj0) this
    calc ∫ t in TjSet, ‖MainSum t‖ ^ 2
        ≤ (Ij.card : ℝ) * ∑ v ∈ Ij,
            (384 * (10 : ℝ) ^ 18 * (Ijm1.card : ℝ) *
              Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) :=
          hint_cs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_bound) (Nat.cast_nonneg _))
      _ ≤ (2 * Hj * Real.log (Qj j)) * ∑ v ∈ Ij,
            (384 * (10 : ℝ) ^ 18 * (2 * Hj * Real.log (Qj j)) *
              Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) :=
          mul_le_mul hIj_card
            (Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIjm1_card (by norm_num)) (Real.exp_pos _).le)
            (Finset.sum_nonneg fun v _ =>
              mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
            h2HlQ_pos.le
      _ = 384 * (10 : ℝ) ^ 18 * ∑ v ∈ Ij,
            ((2 * Hj * Real.log (Qj j)) ^ 2 *
              Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ 384 * (10 : ℝ) ^ 18 * ∑ v ∈ Ij,
            ((2 * Hj * Real.log (Qj j)) ^ 3 *
              Real.exp (-((v : ℝ) / Hj) / (30 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)))) / (2 * Hj * Real.log (Qj j)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => le_of_eq ?_) (by norm_num)
          have hne : 2 * Hj * Real.log (Qj j) ≠ 0 := h2HlQ_pos.ne'
          field_simp [hne]
      _ ≤ 384 * (10 : ℝ) ^ 18 * ∑ _v ∈ Ij,
            ((Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) / (2 * Hj * Real.log (Qj j)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v hv => div_le_div_of_nonneg_right (hkill v hv) h2HlQ_pos.le)
            (by norm_num)
      _ = 384 * (10 : ℝ) ^ 18 * ((Ij.card : ℝ) / (2 * Hj * Real.log (Qj j))) *
            ((Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 384 * (10 : ℝ) ^ 18 * 1 * ((Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) := by
          have hdiv1 : (Ij.card : ℝ) / (2 * Hj * Real.log (Qj j)) ≤ 1 := (div_le_one h2HlQ_pos).2 hIj_card
          have hnn : 0 ≤ (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) hnn
      _ ≤ (10 : ℝ) ^ 23 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
          have hnn : 0 ≤ (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by positivity
          have h1 : (384 : ℝ) * (10 : ℝ) ^ 18 * 1 ≤ (10 : ℝ) ^ 23 * (T / (X / Q₁) + 1) := by nlinarith only [hfac1]
          calc 384 * (10 : ℝ) ^ 18 * 1 * ((Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2))
              ≤ (10 : ℝ) ^ 23 * (T / (X / Q₁) + 1) * ((Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = _ := by ring
  -- Combine all 3 bounds!
  have hpos_rhs : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by positivity
  linarith only [hsplit3, hESq_bd, hEBd_bd, hMain_bd, hpos_rhs]

end MRTj

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  MRTj.main_proof

