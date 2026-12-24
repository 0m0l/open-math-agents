import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open MeasureTheory Set Complex Finset
open scoped FourierTransform

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`
(Matomäki–Radziwiłł Proposition 1, Section 8.1: mean square over `𝒯_1`)

We prove the weighted `L²` Dirichlet polynomial mean value theorem via the Cauchy kernel,
apply Ramaré's identity on `[P₁, Q₁]` split into intervals `[exp(v / H₁), exp((v+1) / H₁)]`
with `H₁ = P₁^(1/12) / (log Q₁)^(1/3)`, bound the boundary (`O(1 / H₁)`) and square-factor
(`O(1 / P₁)`) error terms via weighted MVT, and bound the main sum on `𝒯_1` using
`‖Q_{v, H₁}(1 + it)‖ ≤ exp(-v / (8 H₁))` and MVT on each `R_{v, H₁}`.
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

/-! ## Part 2: Ramaré decomposition on `[P₁, Q₁]` and `𝒯_1` bound -/

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

noncomputable def Pj (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)

noncomputable def Qj (Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)

noncomputable def alphaJ (j : ℕ) : ℝ :=
  1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))

noncomputable def Hj (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)

noncomputable def Ij (P₁ Q₁ : ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Icc ⌊Hj P₁ Q₁ j * Real.log (Pj P₁ Q₁ j)⌋₊ ⌊Hj P₁ Q₁ j * Real.log (Qj Q₁ j)⌋₊

noncomputable def Qpoly (f : ℕ → ℂ) (P₁ Q₁ : ℝ) (j v : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ ((Finset.Icc ⌈max (Pj P₁ Q₁ j) (Real.exp ((v : ℝ) / Hj P₁ Q₁ j))⌉₊
      ⌊min (Qj Q₁ j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj P₁ Q₁ j))⌋₊).filter Nat.Prime),
    f p * (p : ℂ) ^ (-(1 + Complex.I * t))

/-- Prime interval `[P₁, Q₁]` as a `Finset ℕ`. -/
noncomputable def P1Fin (P₁ Q₁ : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter Nat.Prime

/-- Number of prime divisors of `n` in `[P₁, Q₁]`. -/
noncomputable def omega1 (P₁ Q₁ : ℝ) (n : ℕ) : ℕ :=
  ((P1Fin P₁ Q₁).filter (fun p => p ∣ n)).card

/-- Remaining factorizability condition for `j ≥ 2`. -/
def S1 (X P₁ Q₁ : ℝ) : Set ℕ :=
  {m | ∀ j : ℕ, 2 ≤ j → Qj Q₁ j ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ Pj P₁ Q₁ j ≤ (q : ℝ) ∧ (q : ℝ) ≤ Qj Q₁ j}

lemma Q1_lt_Pj_of_ge_two {P₁ Q₁ : ℝ} (hP3 : 3 ≤ P₁) (hPQ : P₁ ≤ Q₁) {j : ℕ} (hj : 2 ≤ j) :
    Q₁ < Pj P₁ Q₁ j := by
  have hjne : j ≠ 1 := by omega
  rw [Pj, if_neg hjne]
  have hQ0 : 0 < Q₁ := by linarith
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hlP : 1 ≤ Real.log P₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hP3)
  have hlQ : 1 ≤ Real.log Q₁ := le_trans hlP (Real.log_le_log (by linarith) hPQ)
  rw [← Real.exp_log hQ0]
  apply Real.exp_lt_exp.2
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hpow_j : (2 : ℝ) ^ (4 * j) ≤ (j : ℝ) ^ (4 * j) :=
    pow_le_pow_left₀ (by norm_num) hj2 _
  have h2_8 : (256 : ℝ) ≤ (2 : ℝ) ^ (4 * j) := by
    have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_Q : Real.log Q₁ ≤ Real.log Q₁ ^ (j - 1) := by
    calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
      _ ≤ Real.log Q₁ ^ (j - 1) := pow_le_pow_right₀ hlQ (by omega)
  have h1 : 256 * Real.log Q₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
    have h1a : 256 * Real.log Q₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by
      nlinarith
    nlinarith
  rw [Real.log_exp]
  linarith [hlQ, h1]

lemma omega1_mul_of_not_dvd {P₁ Q₁ : ℝ} {p m : ℕ} (hp : p ∈ P1Fin P₁ Q₁) (hndvd : ¬ p ∣ m) :
    omega1 P₁ Q₁ (p * m) = omega1 P₁ Q₁ m + 1 := by
  have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
  have hfilt : (P1Fin P₁ Q₁).filter (fun q => q ∣ p * m) =
      insert p ((P1Fin P₁ Q₁).filter (fun q => q ∣ m)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hdvd⟩
      have hq_prime : q.Prime := (Finset.mem_filter.1 hq).2
      rcases hq_prime.dvd_mul.1 hdvd with hqp | hqm
      · left; exact ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp)
      · right; exact ⟨hq, hqm⟩
    · rintro (rfl | ⟨hq, hqm⟩)
      · exact ⟨hp, dvd_mul_right _ m⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hqm p⟩
  have hnotmem : p ∉ (P1Fin P₁ Q₁).filter (fun q => q ∣ m) := by
    simp [hndvd]
  rw [omega1, hfilt, Finset.card_insert_of_notMem hnotmem, omega1]

lemma omega1_le_of_dvd {P₁ Q₁ : ℝ} {p m : ℕ} (hp : p ∈ P1Fin P₁ Q₁) (hdvd : p ∣ m) :
    omega1 P₁ Q₁ (p * m) = omega1 P₁ Q₁ m := by
  have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
  have hfilt : (P1Fin P₁ Q₁).filter (fun q => q ∣ p * m) =
      (P1Fin P₁ Q₁).filter (fun q => q ∣ m) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hqpm⟩
      have hq_prime : q.Prime := (Finset.mem_filter.1 hq).2
      rcases hq_prime.dvd_mul.1 hqpm with hqp | hqm
      · have hEq := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 hqp
        exact ⟨hq, hEq ▸ hdvd⟩
      · exact ⟨hq, hqm⟩
    · rintro ⟨hq, hqm⟩
      exact ⟨hq, dvd_mul_of_dvd_right hqm p⟩
  rw [omega1, hfilt, omega1]

lemma sum_inv_sq_primes_ge {P₁ : ℝ} (hP : 2 ≤ P₁) (Q₁ : ℝ) :
    ∑ p ∈ P1Fin P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P₁ := by
  have hP0 : 0 < P₁ := by linarith
  by_cases hne : (P1Fin P₁ Q₁).Nonempty
  · set M := (P1Fin P₁ Q₁).max' hne
    have hA2 : 2 ≤ ⌈P₁⌉₊ := by
      have : (2 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := le_trans hP (Nat.le_ceil P₁)
      exact_mod_cast this
    have hsub : P1Fin P₁ Q₁ ⊆ Finset.Icc ⌈P₁⌉₊ M := fun p hp =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1, Finset.le_max' _ _ hp⟩
    calc ∑ p ∈ P1Fin P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2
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
          have htel : ∀ m : ℕ, ⌈P₁⌉₊ ≤ m → ∑ n ∈ Finset.Icc ⌈P₁⌉₊ m, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
              1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIcc : Finset.Icc ⌈P₁⌉₊ (k + 1) = insert (k + 1) (Finset.Icc ⌈P₁⌉₊ k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
              ring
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

set_option maxHeartbeats 2400000 in
theorem main_proof : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨1000000, 1000, Real.exp 100, by norm_num,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTle => ?_⟩
  intro Pj' Qj' S f hf1 hfm hfb T₁ hT₁_meas hT₁_sub H1s I1' Tj1
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 100) hX
  have hlX100 : 100 ≤ Real.log X := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hX
  have hP3 : 3 ≤ P₁ := by linarith
  have hP0 : 0 < P₁ := by linarith
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hQ0 : 0 < Q₁ := by linarith
  have hT0 : 0 < T := by linarith
  have hlP1 : 1 ≤ Real.log P₁ := by
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hP3)
  have hlQ1 : 1 ≤ Real.log Q₁ := le_trans hlP1 (Real.log_le_log hP0 hPQ)
  set H : ℝ := Hj P₁ Q₁ 1 with hHdef
  have hHeq : H = P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by
    simp [hHdef, Hj]
  have hH_ge1 : 1 ≤ H := by
    rw [hHeq, one_le_div (by positivity)]
    have h1 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ Real.log Q₁ ^ (40 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlQ1 (by norm_num)
    have h2 : Real.log Q₁ ^ (40 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := by
      have hr : Real.log Q₁ ^ (40 : ℝ) = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hr]
      exact Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    exact le_trans h1 h2
  have hH0 : 0 < H := by linarith
  have hQ_le_X2 : Q₁ ≤ X / 4 := by
    have hsq : Real.sqrt (Real.log X) ≤ Real.log X / 10 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hle : Real.exp (Real.sqrt (Real.log X)) ≤ Real.exp (Real.log X - Real.log 4) := by
      apply Real.exp_le_exp.2
      have hl4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h4
      linarith
    rw [Real.exp_sub, Real.exp_log hX0, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hle
    exact le_trans hQX hle
  have hH_le_X : H ≤ X := by
    have h1 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
      calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = P₁ := Real.rpow_one _
    have h2 : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow hlQ1 (by norm_num)
    calc H = P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := hHeq
      _ ≤ P₁ / 1 := div_le_div₀ (by positivity) h1 (by norm_num) h2
      _ = P₁ := div_one _
      _ ≤ Q₁ := hPQ
      _ ≤ X := by linarith
  set I1 := Ij P₁ Q₁ 1 with hI1def
  set Q1h : ℕ → ℝ → ℂ := fun v t =>
    ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v),
      f p * (p : ℂ) ^ (-(1 + Complex.I * t)) with hQ1h
  set R1p : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
      ((S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) *
        (m : ℂ) ^ (-(1 + Complex.I * t)) with hR1p
  set MainSum : ℝ → ℂ := fun t => ∑ v ∈ I1, Q1h v t * R1p v t with hMainSum
  set Ffun : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hFfun
  -- Algebraic decomposition: Ffun t = MainSum t + E_sq t + E_bd t
  -- where E_sq is supported on [X, 2X] with p^2 ∣ n for some p ∈ P1Fin (coeff norm ≤ 2)
  -- and E_bd is supported on [X, X e^{1/H}] ∪ [2X, 2X e^{1/H}] (coeff norm ≤ 1).
  set eSq : ℕ → ℂ := fun n =>
    ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n),
      (S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ) -
        f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)) with heSq
  set Bset : Finset ℕ :=
    Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / H)⌋₊ ∪ Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / H)⌋₊ with hBset
  set eBd : ℕ → ℂ := fun n =>
    ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
      let m := n / p
      let v := ⌊H * Real.log (p : ℝ)⌋₊
      let inX := X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X
      let inM := X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)
      ((if inX then (1 : ℂ) else 0) - (if inM then (1 : ℂ) else 0)) *
        (f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) with heBd
  set ESq : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, eSq n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hESq
  set EBd : ℝ → ℂ := fun t => ∑ n ∈ Bset, eBd n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hEBd
  -- Step 1: Pointwise identity Ffun t = MainSum t + ESq t + EBd t
  have hdecomp : ∀ t : ℝ, Ffun t = MainSum t + ESq t + EBd t := by
    intro t
    set Nmax := ⌊2 * X * Real.exp (1 / H)⌋₊
    set Uset := Finset.Icc ⌈X⌉₊ Nmax
    -- Rewrite Ffun, MainSum, ESq, EBd all as sums over Uset!
    have hF_U : Ffun t = ∑ n ∈ Uset,
        (if (n : ℝ) ≤ 2 * X then S.indicator f n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [Ffun]
      calc ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
          = ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
              (if (n : ℝ) ≤ 2 * X then S.indicator f n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) :=
            Finset.sum_congr rfl fun n hn => by
              rw [if_pos ((Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2)]
        _ = ∑ n ∈ Uset,
              (if (n : ℝ) ≤ 2 * X then S.indicator f n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
            refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
            · rw [Finset.mem_Icc] at hn ⊢
              refine ⟨hn.1, le_trans hn.2 (Nat.floor_mono ?_)⟩
              have h1 : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
              nlinarith
            · rw [Finset.mem_Icc] at hn hn'
              have hgt : ¬ (n : ℝ) ≤ 2 * X := by
                intro hle
                exact hn' ⟨hn.1, (Nat.le_floor_iff (by linarith)).2 hle⟩
              simp [hgt]
    have hEsq_U : ESq t = ∑ n ∈ Uset,
        (if (n : ℝ) ≤ 2 * X then eSq n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [ESq]
      calc ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, eSq n * (n : ℂ) ^ (-(1 + Complex.I * t))
          = ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
              (if (n : ℝ) ≤ 2 * X then eSq n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) :=
            Finset.sum_congr rfl fun n hn => by
              rw [if_pos ((Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2)]
        _ = ∑ n ∈ Uset,
              (if (n : ℝ) ≤ 2 * X then eSq n else 0) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
            refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
            · rw [Finset.mem_Icc] at hn ⊢
              refine ⟨hn.1, le_trans hn.2 (Nat.floor_mono ?_)⟩
              have h1 : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
              nlinarith
            · rw [Finset.mem_Icc] at hn hn'
              have hgt : ¬ (n : ℝ) ≤ 2 * X := fun hle => hn' ⟨hn.1, (Nat.le_floor_iff (by linarith)).2 hle⟩
              simp [hgt]
    have hEbd_U : EBd t = ∑ n ∈ Uset, eBd n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
      · rw [hBset, Finset.mem_union] at hn
        rw [Finset.mem_Icc]
        rcases hn with h1 | h2
        · rw [Finset.mem_Icc] at h1
          exact ⟨h1.1, le_trans h1.2 (Nat.floor_mono (by nlinarith [Real.exp_pos (1 / H)]))⟩
        · rw [Finset.mem_Icc] at h2
          exact ⟨le_trans (Nat.ceil_mono (by linarith)) h2.1, h2.2⟩
      · suffices he0 : eBd n = 0 by simp [he0]
        rw [heBd]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpP : p ∈ P1Fin P₁ Q₁ := (Finset.mem_filter.1 hp).1
        have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hpP).2.pos
        have hn_lo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
        have hn_hi : (n : ℝ) ≤ 2 * X * Real.exp (1 / H) :=
          (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2
        have hpm : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hpdvd
        set v := ⌊H * Real.log (p : ℝ)⌋₊
        have hv_lo : (v : ℝ) / H ≤ Real.log (p : ℝ) := by
          rw [div_le_iff₀ hH0]
          have hlp0 : 0 ≤ H * Real.log (p : ℝ) := by
            have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hpP).2.one_lt.le
            exact mul_nonneg hH0.le (Real.log_nonneg hp1)
          linarith [Nat.floor_le hlp0]
        have hv_hi : Real.log (p : ℝ) < ((v : ℝ) + 1) / H := by
          rw [lt_div_iff₀ hH0]
          have := Nat.lt_floor_add_one (H * Real.log (p : ℝ))
          linarith
        have hp_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.2 hv_lo
        have hp_hi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) := by
          rw [← Real.exp_log hp_pos]; exact Real.exp_lt_exp.2 hv_hi
        have hnotB1 : ¬ (n : ℝ) ≤ X * Real.exp (1 / H) := by
          intro hle; apply hn'; rw [hBset, Finset.mem_union]; left
          exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by positivity)).2 hle⟩
        have hnotB2 : ¬ 2 * X ≤ (n : ℝ) := by
          intro hge; apply hn'; rw [hBset, Finset.mem_union]; right
          exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hge, (Finset.mem_Icc.1 hn).2⟩
        push_neg at hnotB1 hnotB2
        have hinX : X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := ⟨hn_lo, hnotB2.le⟩
        have hinM : X * Real.exp (-(v : ℝ) / H) ≤ ((n / p : ℕ) : ℝ) ∧
            ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) := by
          constructor
          · have h1 : X * Real.exp (-(v : ℝ) / H) * (p : ℝ) ≤ X * Real.exp (1 / H) := by
              have hpe : Real.exp (-(v : ℝ) / H) * (p : ℝ) ≤ Real.exp (1 / H) := by
                have heq : Real.exp (-(v : ℝ) / H) * Real.exp (((v : ℝ) + 1) / H) = Real.exp (1 / H) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc Real.exp (-(v : ℝ) / H) * (p : ℝ)
                    ≤ Real.exp (-(v : ℝ) / H) * Real.exp (((v : ℝ) + 1) / H) := by gcongr
                  _ = Real.exp (1 / H) := heq
              calc X * Real.exp (-(v : ℝ) / H) * (p : ℝ)
                  = X * (Real.exp (-(v : ℝ) / H) * (p : ℝ)) := by ring
                _ ≤ X * Real.exp (1 / H) := by gcongr
            nlinarith
          · have h2 : (n : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) * (p : ℝ) := by
              have hpe : (1 : ℝ) ≤ Real.exp (-(v : ℝ) / H) * (p : ℝ) := by
                have heq : Real.exp (-(v : ℝ) / H) * Real.exp ((v : ℝ) / H) = 1 := by
                  rw [← Real.exp_add]; simp [neg_div]
                calc (1 : ℝ) = Real.exp (-(v : ℝ) / H) * Real.exp ((v : ℝ) / H) := heq.symm
                  _ ≤ Real.exp (-(v : ℝ) / H) * (p : ℝ) := by gcongr
              nlinarith
            nlinarith
        simp [hinX, hinM]
    -- Rewrite MainSum as a sum over Uset as well!
    have hMain_U : MainSum t = ∑ n ∈ Uset,
        (∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
          let m := n / p
          let v := ⌊H * Real.log (p : ℝ)⌋₊
          (if X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)
           then f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ) else 0)) *
        (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      -- Expand MainSum over (p, m) and group by n = p * m ∈ Uset
      have hpart_p : ∀ p ∈ P1Fin P₁ Q₁, ⌊H * Real.log (p : ℝ)⌋₊ ∈ I1 := by
        intro p hp
        have hpm := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
        have hp1 : P₁ ≤ (p : ℝ) := Nat.ceil_le.1 hpm.1
        have hp2 : (p : ℝ) ≤ Q₁ := (Nat.le_floor_iff hQ0.le).1 hpm.2
        rw [hI1def, Ij, Finset.mem_Icc]
        simp only [Pj, Qj, ite_true]
        exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hp1) hH0.le),
          Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hp2) hH0.le)⟩
      -- Collapse ∑ v ∈ I1, Q1h v t * R1p v t into ∑ p ∈ P1Fin, ...
      have hM1 : MainSum t = ∑ p ∈ P1Fin P₁ Q₁,
          let v := ⌊H * Real.log (p : ℝ)⌋₊
          ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
            (f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) *
              ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        rw [hMainSum]
        have hstep : ∀ v ∈ I1, Q1h v t * R1p v t =
            ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v),
              ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
                (f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) *
                  ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
          intro v _
          rw [hQ1h, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hR1p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hp0 : 0 < p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.pos
          have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
          rw [cpow_mul_nat p m hp0 hm0 t]; ring
        dsimp only [MainSum]
        rw [Finset.sum_congr rfl hstep]
        rw [← Finset.sum_fiberwise_of_maps_to hpart_p]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
        have hv : ⌊H * Real.log (p : ℝ)⌋₊ = v := (Finset.mem_filter.1 hp).2
        simp only [hv]
      rw [hM1]
      -- Swap sums via n = p * m ∈ Uset
      have hswap : ∀ p ∈ P1Fin P₁ Q₁,
          let v := ⌊H * Real.log (p : ℝ)⌋₊
          (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
            (f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) *
              ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) =
          ∑ n ∈ Uset, if p ∣ n then
            let m := n / p
            (if X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)
             then f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ) else 0) *
              (n : ℂ) ^ (-(1 + Complex.I * t))
          else 0 := by
        intro p hp
        dsimp only
        set v := ⌊H * Real.log (p : ℝ)⌋₊
        have hp_pos : 0 < p := (Finset.mem_filter.1 hp).2.pos
        have hp_posR : (0 : ℝ) < p := by exact_mod_cast hp_pos
        have hp_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_le_exp.2
          rw [div_le_iff₀ hH0]
          have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
          have hfl := Nat.floor_le (mul_nonneg hH0.le (Real.log_nonneg hp1))
          linarith
        have hp_hi : (p : ℝ) < Real.exp (((v : ℝ) + 1) / H) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_lt_exp.2
          rw [lt_div_iff₀ hH0]
          have hlt := Nat.lt_floor_add_one (H * Real.log (p : ℝ))
          linarith
        set Mset := Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊
        have himg_sub : Mset.image (fun m => p * m) ⊆ Uset := by
          intro n hn
          rcases Finset.mem_image.1 hn with ⟨m, hm, rfl⟩
          rw [Finset.mem_Icc] at hm ⊢
          have hm1 : X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) := Nat.ceil_le.1 hm.1
          have hm2 : (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) := (Nat.le_floor_iff (by positivity)).1 hm.2
          constructor
          · apply Nat.ceil_le.2
            push_cast
            have h1 : (1 : ℝ) ≤ (p : ℝ) * Real.exp (-(v : ℝ) / H) := by
              have heq : Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H) = 1 := by
                rw [← Real.exp_add]; simp [neg_div]
              calc (1 : ℝ) = Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H) := heq.symm
                _ ≤ (p : ℝ) * Real.exp (-(v : ℝ) / H) := by gcongr
            nlinarith
          · apply (Nat.le_floor_iff (by positivity)).2
            push_cast
            have h2 : (p : ℝ) * Real.exp (-(v : ℝ) / H) ≤ Real.exp (1 / H) := by
              have heq : Real.exp (((v : ℝ) + 1) / H) * Real.exp (-(v : ℝ) / H) = Real.exp (1 / H) := by
                rw [← Real.exp_add]; congr 1; ring
              calc (p : ℝ) * Real.exp (-(v : ℝ) / H)
                  ≤ Real.exp (((v : ℝ) + 1) / H) * Real.exp (-(v : ℝ) / H) := by gcongr
                _ = Real.exp (1 / H) := heq
            nlinarith
        symm
        rw [← Finset.sum_subset himg_sub]
        · rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp_pos.ne' hab)]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have hm1 : X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) := Nat.ceil_le.1 hm.1
          have hm2 : (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) := (Nat.le_floor_iff (by positivity)).1 hm.2
          simp [dvd_mul_right, Nat.mul_div_cancel_left m hp_pos, hm1, hm2]
        · intro n _ hn'
          by_cases hpdvd : p ∣ n
          · rw [if_pos hpdvd]
            have hnotm : ¬ (X * Real.exp (-(v : ℝ) / H) ≤ ((n / p : ℕ) : ℝ) ∧
                ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)) := by
              rintro ⟨h1, h2⟩
              apply hn'
              exact Finset.mem_image.2 ⟨n / p, Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Nat.le_floor_iff (by positivity)).2 h2⟩,
                Nat.mul_div_cancel' hpdvd⟩
            simp [hnotm]
          · simp [hpdvd]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [hF_U, hMain_U, hEsq_U, hEbd_U, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    -- Pointwise coefficient identity at each n ∈ Uset!
    have hn_lo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
    by_cases hn_hi : (n : ℝ) ≤ 2 * X
    · rw [if_pos hn_hi, if_pos hn_hi]
      -- Simplify Main + eBd = ∑_{p ∈ P1Fin, p ∣ n} f p * S1.indicator f (n/p) / (ω1 (n/p) + 1)
      have hMB :
          (∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
            let m := n / p
            let v := ⌊H * Real.log (p : ℝ)⌋₊
            if X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)
            then f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ) else 0) + eBd n =
          ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
            f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ) := by
        rw [heBd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hinX : X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := ⟨hn_lo, hn_hi⟩
        dsimp only
        rw [if_pos hinX]
        split_ifs <;> ring
      have hcomb :
          (∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
            let m := n / p
            let v := ⌊H * Real.log (p : ℝ)⌋₊
            if X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H)
            then f p * (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ) else 0) +
          eSq n + eBd n =
          (∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
            f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)) + eSq n := by
        linear_combination hMB
      rw [hcomb]
      -- Now split p ∈ P1Fin with p ∣ n into p^2 ∣ n and ¬ p^2 ∣ n
      have hsub_sq : (P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n) ⊆ (P1Fin P₁ Q₁).filter (fun p => p ∣ n) := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, dvd_trans (dvd_pow_self p (by norm_num)) hp.2⟩
      have heSq_eq : eSq n = ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
          if p ^ 2 ∣ n then
            S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ) -
              f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)
          else 0 := by
        rw [heSq, ← Finset.sum_subset hsub_sq]
        · refine Finset.sum_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.1 hp).2]
        · intro p hp hp'
          have hnot : ¬ p ^ 2 ∣ n := fun h => hp' (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, h⟩)
          rw [if_neg hnot]
      rw [heSq_eq, ← Finset.sum_add_distrib]
      -- For ¬ p^2 ∣ n, p ∤ (n/p), so f p * S1.indicator f (n/p) / (ω1(n/p) + 1) = S.indicator f n / ω1 n!
      have hterm_eq : ∀ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
          f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ) +
            (if p ^ 2 ∣ n then
              S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ) -
                f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)
            else 0) = S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ) := by
        intro p hp
        by_cases hsq : p ^ 2 ∣ n
        · rw [if_pos hsq]; ring
        · rw [if_neg hsq, add_zero]
          have hpP : p ∈ P1Fin P₁ Q₁ := (Finset.mem_filter.1 hp).1
          have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
          have hp_prime : p.Prime := (Finset.mem_filter.1 hpP).2
          have hndvd : ¬ p ∣ n / p := by
            intro h
            apply hsq
            rcases h with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have h1 := Nat.mul_div_cancel' hpdvd
            rw [hk] at h1; linarith
          have hom : omega1 P₁ Q₁ n = omega1 P₁ Q₁ (n / p) + 1 := by
            conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]
            exact omega1_mul_of_not_dvd hpP hndvd
          rw [hom]
          congr 1
          have hnS_iff : n ∈ S ↔ n / p ∈ S1 X P₁ Q₁ := by
            simp only [S, S1, Set.mem_setOf_eq]
            constructor
            · intro h j hj2 hQ
              obtain ⟨q, hq, hqn, hq1, hq2⟩ := h.2.2 j (by omega) hQ
              have hqne : q ≠ p := by
                intro heq; subst heq
                have hpQ : (q : ℝ) ≤ Q₁ := (Nat.le_floor_iff hQ0.le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1).2
                have hlt := Q1_lt_Pj_of_ge_two hP3 hPQ hj2
                have hpeq : Pj' j = Pj P₁ Q₁ j := rfl
                linarith
              have hqdvd : q ∣ n / p := by
                rw [← Nat.mul_div_cancel' hpdvd] at hqn
                rcases hq.dvd_mul.1 hqn with hqp | hqm
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp_prime).1 hqp) hqne
                · exact hqm
              exact ⟨q, hq, hqdvd, hq1, hq2⟩
            · intro h
              refine ⟨hn_lo, hn_hi, fun j hj1 hQ => ?_⟩
              by_cases hj : j = 1
              · subst hj
                have hpm := Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1
                exact ⟨p, hp_prime, hpdvd, by simpa [Pj'] using Nat.ceil_le.1 hpm.1,
                  by simpa [Qj'] using (Nat.le_floor_iff hQ0.le).1 hpm.2⟩
              · obtain ⟨q, hq, hqm, hq1, hq2⟩ := h j (by omega) hQ
                exact ⟨q, hq, dvd_trans hqm (Nat.div_dvd_of_dvd hpdvd), hq1, hq2⟩
          by_cases hmS1 : n / p ∈ S1 X P₁ Q₁
          · rw [Set.indicator_of_mem hmS1, Set.indicator_of_mem (hnS_iff.2 hmS1), ← hfm p (n / p),
              Nat.mul_div_cancel' hpdvd]
          · rw [Set.indicator_of_notMem hmS1, Set.indicator_of_notMem (fun h => hmS1 (hnS_iff.1 h)), mul_zero]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      change S.indicator f n = ((omega1 P₁ Q₁ n : ℕ) : ℂ) * (S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ))
      by_cases hnS : n ∈ S
      · have hom_pos : 0 < omega1 P₁ Q₁ n := by
          obtain ⟨p, hp, hpdvd, hp1, hp2⟩ := hnS.2.2 1 le_rfl (by simpa [Qj'] using hQX)
          simp only [Pj', Qj', ite_true] at hp1 hp2
          refine Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hp1, (Nat.le_floor_iff hQ0.le).2 hp2⟩, hp⟩, hpdvd⟩⟩
        have homC : ((omega1 P₁ Q₁ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hom_pos.ne'
        rw [mul_div_cancel₀ _ homC]
      · simp [Set.indicator_of_notMem hnS]
    · rw [if_neg hn_hi, if_neg hn_hi, add_zero, heBd, ← Finset.sum_add_distrib]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnotX : ¬ (X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X) := fun h => hn_hi h.2
      dsimp only; rw [if_neg hnotX]; split_ifs <;> ring
  -- Step 2: Integrate |Ffun|^2 ≤ 3 |MainSum|^2 + 3 |ESq|^2 + 3 |EBd|^2 over Tj1
  have hTj1_meas : MeasurableSet Tj1 := by
    have heq : Tj1 = T₁ ∩ ⋂ v ∈ I1',
        {t : ℝ | ‖∑ p ∈ ((Finset.Icc ⌈max P₁ (Real.exp ((v : ℝ) / H1s))⌉₊
          ⌊min Q₁ (Real.exp (((v + 1 : ℕ) : ℝ) / H1s))⌋₊).filter Nat.Prime),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H1s)} := by
      ext t; simp [Tj1]
    rw [heq]
    exact hT₁_meas.inter (Finset.measurableSet_biInter _ fun v _ =>
      measurableSet_le (prime_dirpoly_cont f _ _).measurable measurable_const)
  have hTj1_sub : Tj1 ⊆ Set.Icc (-T) T := fun t ht => hT₁_sub ht.1
  have hdir_cont : ∀ (I : Finset ℕ) (c : ℕ → ℂ), (∀ m ∈ I, 0 < m) →
      Continuous (fun t : ℝ => ‖∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) :=
    fun I c hI => dirpoly_sq_cont I c hI
  have hF_int : IntegrableOn (fun t => ‖Ffun t‖ ^ 2) Tj1 volume :=
    (hdir_cont _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).continuousOn.integrableOn_Icc.mono_set hTj1_sub
  have hESq_int : IntegrableOn (fun t => ‖ESq t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hdir_cont _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).continuousOn.integrableOn_Icc
  have hEBd_int : IntegrableOn (fun t => ‖EBd t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hdir_cont _ _ fun m hm => by
      rw [hBset, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 h1).1
      · exact lt_of_lt_of_le (Nat.ceil_pos.2 (by linarith)) (Finset.mem_Icc.1 h2).1).continuousOn.integrableOn_Icc
  have hMain_cont : Continuous (fun t => ‖MainSum t‖ ^ 2) := by
    apply Continuous.pow _ 2; apply Continuous.norm; apply continuous_finset_sum; intro v _
    apply Continuous.mul
    · apply continuous_finset_sum; intro p hp
      have hp0 : 0 < p := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.pos
      have : (fun t : ℝ => f p * (p : ℂ) ^ (-(1 + Complex.I * t))) =
          fun t => f p * ((p : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log p)) * I)) := funext fun t => by rw [cpow_conv p hp0 t]
      rw [this]; fun_prop
    · apply continuous_finset_sum; intro m hm
      have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
      have : (fun t : ℝ => ((S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))) =
          fun t => ((S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)) * ((m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * I)) :=
        funext fun t => by rw [cpow_conv m hm0 t]
      rw [this]; fun_prop
  have hMain_int : IntegrableOn (fun t => ‖MainSum t‖ ^ 2) Tj1 volume :=
    hMain_cont.continuousOn.integrableOn_Icc.mono_set hTj1_sub
  have hsplit3 : ∫ t in Tj1, ‖Ffun t‖ ^ 2 ≤
      3 * (∫ t in Tj1, ‖MainSum t‖ ^ 2) + 3 * (∫ t in (-T)..T, ‖ESq t‖ ^ 2) +
        3 * (∫ t in (-T)..T, ‖EBd t‖ ^ 2) := by
    have hpt : ∀ t ∈ Tj1, ‖Ffun t‖ ^ 2 ≤ 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2 + 3 * ‖EBd t‖ ^ 2 := by
      intro t _; rw [hdecomp t]; exact sq_add_three_le _ _ _
    have hi1 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2) Tj1 volume := hMain_int.const_mul 3
    have hi2 : IntegrableOn (fun t => 3 * ‖ESq t‖ ^ 2) Tj1 volume := (hESq_int.mono_set hTj1_sub).const_mul 3
    have hi3 : IntegrableOn (fun t => 3 * ‖EBd t‖ ^ 2) Tj1 volume := (hEBd_int.mono_set hTj1_sub).const_mul 3
    have hi12 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2) Tj1 volume := hi1.add hi2
    have hi123 : IntegrableOn (fun t => 3 * ‖MainSum t‖ ^ 2 + 3 * ‖ESq t‖ ^ 2 + 3 * ‖EBd t‖ ^ 2) Tj1 volume := hi12.add hi3
    have h1 := MeasureTheory.setIntegral_mono_on hF_int hi123 hTj1_meas hpt
    rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
    have hE1 : ∫ t in Tj1, ‖ESq t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖ESq t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set hESq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hTj1_sub)
    have hE2 : ∫ t in Tj1, ‖EBd t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖EBd t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set hEBd_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hTj1_sub)
    linarith
  -- Step 3: Bound ∫ |ESq|^2 ≤ 1024 * (T / X + 1) / P₁
  have hESq_bd : ∫ t in (-T)..T, ‖ESq t‖ ^ 2 ≤ 1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hmvt := mvt_l2 (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) X (2 * X) T hX0 (by linarith) hT0
      (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2⟩) eSq
    have heSq_norm : ∀ n, ‖eSq n‖ ≤ 2 := fun n => by
      by_cases hne : ((P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n)).Nonempty
      · have hsub : (P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n) ⊆ (P1Fin P₁ Q₁).filter (fun p => p ∣ n) := by
          intro p hp; rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, dvd_trans (dvd_pow_self p (by norm_num)) hp.2⟩
        have hcard_le : ((P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n)).card ≤ omega1 P₁ Q₁ n :=
          Finset.card_le_card hsub
        have hom_pos : (0 : ℝ) < omega1 P₁ Q₁ n := by
          have : 0 < ((P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n)).card := Finset.card_pos.2 hne
          exact_mod_cast (lt_of_lt_of_le this hcard_le)
        calc ‖eSq n‖
            ≤ ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n),
                ‖S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ) -
                  f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ (P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n), (2 / (omega1 P₁ Q₁ n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP : p ∈ P1Fin P₁ Q₁ := (Finset.mem_filter.1 hp).1
              have hsq : p ^ 2 ∣ n := (Finset.mem_filter.1 hp).2
              have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hsq
              have hpdvd' : p ∣ n / p := by
                rcases hsq with ⟨k, hk⟩
                refine ⟨k, ?_⟩
                have hp0 : 0 < p := (Finset.mem_filter.1 hpP).2.pos
                have h1 : p * (n / p) = p * (p * k) := by rw [Nat.mul_div_cancel' hpdvd, hk]; ring
                exact mul_left_cancel₀ hp0.ne' h1
              have hom_eq : omega1 P₁ Q₁ n = omega1 P₁ Q₁ (n / p) := by
                conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]
                exact omega1_le_of_dvd hpP hpdvd'
              have h1 : ‖S.indicator f n / ((omega1 P₁ Q₁ n : ℕ) : ℂ)‖ ≤ 1 / (omega1 P₁ Q₁ n : ℝ) := by
                rw [norm_div, Complex.norm_natCast]
                have hnf : ‖S.indicator f n‖ ≤ 1 := by by_cases h : n ∈ S <;> simp [Set.indicator, h, hfb n]
                gcongr
              have h2 : ‖f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ)‖ ≤
                  1 / (omega1 P₁ Q₁ n : ℝ) := by
                rw [norm_div, norm_mul, Complex.norm_natCast]
                have hnf1 : ‖f p‖ * ‖(S1 X P₁ Q₁).indicator f (n / p)‖ ≤ 1 := by
                  have ha : ‖(S1 X P₁ Q₁).indicator f (n / p)‖ ≤ 1 := by
                    by_cases h : n / p ∈ S1 X P₁ Q₁ <;> simp [Set.indicator, h, hfb _]
                  nlinarith [hfb p, norm_nonneg (f p), norm_nonneg ((S1 X P₁ Q₁).indicator f (n / p))]
                have hle : (omega1 P₁ Q₁ n : ℝ) ≤ ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ) := by
                  rw [hom_eq]; push_cast; linarith
                calc ‖f p‖ * ‖(S1 X P₁ Q₁).indicator f (n / p)‖ / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ)
                    ≤ 1 / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ) := by gcongr
                  _ ≤ 1 / (omega1 P₁ Q₁ n : ℝ) := one_div_le_one_div_of_le hom_pos hle
              have h12 : 1 / (omega1 P₁ Q₁ n : ℝ) + 1 / (omega1 P₁ Q₁ n : ℝ) = 2 / (omega1 P₁ Q₁ n : ℝ) := by ring
              exact (norm_sub_le _ _).trans (by linarith)
          _ = (((P1Fin P₁ Q₁).filter (fun p => p ^ 2 ∣ n)).card : ℝ) * (2 / (omega1 P₁ Q₁ n : ℝ)) := by simp
          _ ≤ (omega1 P₁ Q₁ n : ℝ) * (2 / (omega1 P₁ Q₁ n : ℝ)) := by gcongr
          _ = 2 := by field_simp
      · simp only [heSq, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; norm_num
    have hsum_sq : ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 16 / (X * P₁) := by
      have hterm : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤
            ∑ p ∈ P1Fin P₁ Q₁, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := by
        intro n hn
        by_cases hex : ∃ p ∈ P1Fin P₁ Q₁, p ^ 2 ∣ n
        · rcases hex with ⟨p₀, hp₀, hsq₀⟩
          have h1 : (4 : ℝ) / X ^ 2 ≤ ∑ p ∈ P1Fin P₁ Q₁, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 := by
            have := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0)
              (fun p _ => by split_ifs <;> positivity) hp₀
            simpa [hsq₀] using this
          refine le_trans ?_ h1
          have hnX : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
          have h2 : ‖eSq n‖ ^ 2 ≤ 4 := by nlinarith [heSq_norm n, norm_nonneg (eSq n)]
          calc ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by gcongr
            _ ≤ 4 / X ^ 2 := by gcongr
        · push_neg at hex
          have h0 : eSq n = 0 := by
            rw [heSq]; refine Finset.sum_eq_zero fun p hp => ?_
            exact absurd (Finset.mem_filter.1 hp).2 (hex p (Finset.mem_filter.1 hp).1)
          rw [h0, norm_zero, zero_pow (by norm_num), zero_div]
          exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
      calc ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖eSq n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∑ p ∈ P1Fin P₁ Q₁, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 :=
            Finset.sum_le_sum hterm
        _ = ∑ p ∈ P1Fin P₁ Q₁, ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, if p ^ 2 ∣ n then (4 : ℝ) / X ^ 2 else 0 :=
            Finset.sum_comm
        _ ≤ ∑ p ∈ P1Fin P₁ Q₁, (2 * X / (p : ℝ) ^ 2) * (4 / X ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hp0 : 0 < p ^ 2 := pow_pos (Finset.mem_filter.1 hp).2.pos 2
            have hcard : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n)).card ≤ ⌊2 * X⌋₊ / p ^ 2 := by
              have hsub : (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => p ^ 2 ∣ n) ⊆
                  (Finset.Icc 1 (⌊2 * X⌋₊ / p ^ 2)).image (fun k => p ^ 2 * k) := by
                intro n hn
                rw [Finset.mem_filter, Finset.mem_Icc] at hn
                rcases hn.2 with ⟨k, rfl⟩
                refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
                · have hnpos : 0 < p ^ 2 * k := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) hn.1.1
                  exact Nat.pos_of_mul_pos_left hnpos
                · exact (Nat.le_div_iff_mul_le hp0).2 (by linarith [hn.1.2])
              exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hcast : ((⌊2 * X⌋₊ / p ^ 2 : ℕ) : ℝ) ≤ 2 * X / (p : ℝ) ^ 2 := by
              have hp0R : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp0
              rw [le_div_iff₀ hp0R]
              have h1 : ((⌊2 * X⌋₊ / p ^ 2 : ℕ) : ℝ) * ((p ^ 2 : ℕ) : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self ⌊2 * X⌋₊ (p ^ 2)
              have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
              push_cast at h1; linarith
            exact le_trans (by exact_mod_cast hcard) hcast
        _ = (8 / X) * ∑ p ∈ P1Fin P₁ Q₁, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by field_simp; ring
        _ ≤ (8 / X) * (2 / P₁) := by gcongr; exact sum_inv_sq_primes_ge (by linarith) Q₁
        _ = 16 / (X * P₁) := by ring
    have hP1_le : 1 / P₁ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      have h1 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
        calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = P₁ := Real.rpow_one _
      have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow hlQ1 (by norm_num)
      calc 1 / P₁ ≤ 1 / P₁ ^ (1 / 12 : ℝ) := one_div_le_one_div_of_le (by positivity) h1
        _ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by gcongr
    have hTX_le : T / X + 2 ≤ 2 * (T / (X / Q₁) + 1) := by
      have h1 : T / X ≤ T / (X / Q₁) := by
        rw [div_le_div_iff₀ hX0 (by positivity)]
        have : X / Q₁ ≤ X := div_le_self hX0.le (by linarith)
        nlinarith
      have h2 : 0 ≤ T / (X / Q₁) := by positivity
      linarith
    calc ∫ t in (-T)..T, ‖ESq t‖ ^ 2
        ≤ 16 * (T + 2 * X) * (16 / (X * P₁)) := hmvt.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
      _ = 256 * (T / X + 2) * (1 / P₁) := by field_simp; ring
      _ ≤ 256 * (2 * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by gcongr
      _ ≤ 1024 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          have : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by positivity
          linarith
  -- Step 4: Bound ∫ |EBd|^2 ≤ 10000 * (T / (X / Q₁) + 1) / H
  have hEBd_bd : ∫ t in (-T)..T, ‖EBd t‖ ^ 2 ≤ 10000 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have he1H : Real.exp (1 / H) ≤ 3 := by
      have := exp_sub_one_le_two_mul (u := 1 / H) (by positivity) (div_le_one_of_le₀ hH_ge1 hH0.le)
      have h1 : 1 / H ≤ 1 := div_le_one_of_le₀ hH_ge1 hH0.le
      linarith
    have hmvt := mvt_l2 Bset X (6 * X) T hX0 (by linarith) hT0 (fun m hm => by
      rw [hBset, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · rw [Finset.mem_Icc] at h1
        exact ⟨Nat.ceil_le.1 h1.1, le_trans ((Nat.le_floor_iff (by positivity)).1 h1.2) (by nlinarith)⟩
      · rw [Finset.mem_Icc] at h2
        exact ⟨le_trans (by linarith) (Nat.ceil_le.1 h2.1),
          le_trans ((Nat.le_floor_iff (by positivity)).1 h2.2) (by nlinarith)⟩) eBd
    have heBd_norm : ∀ n, ‖eBd n‖ ≤ 1 := fun n => by
      by_cases hne : ((P1Fin P₁ Q₁).filter (fun p => p ∣ n)).Nonempty
      · have hom_pos : (0 : ℝ) < omega1 P₁ Q₁ n := by exact_mod_cast Finset.card_pos.2 hne
        calc ‖eBd n‖
            ≤ ∑ p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n),
                ‖((if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then (1 : ℂ) else 0) -
                  (if X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) ≤ ((n / p : ℕ) : ℝ) ∧
                    ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) then (1 : ℂ) else 0)) *
                  (f p * (S1 X P₁ Q₁).indicator f (n / p) / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ (P1Fin P₁ Q₁).filter (fun p => p ∣ n), (1 / (omega1 P₁ Q₁ n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
              have hdiff1 : ‖(if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then (1 : ℂ) else 0) -
                  (if X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) ≤ ((n / p : ℕ) : ℝ) ∧
                    ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) then (1 : ℂ) else 0)‖ ≤ 1 := by
                split_ifs <;> simp
              have hnf1 : ‖f p‖ * ‖(S1 X P₁ Q₁).indicator f (n / p)‖ ≤ 1 := by
                have ha : ‖(S1 X P₁ Q₁).indicator f (n / p)‖ ≤ 1 := by
                  by_cases h : n / p ∈ S1 X P₁ Q₁ <;> simp [Set.indicator, h, hfb _]
                nlinarith [hfb p, norm_nonneg (f p), norm_nonneg ((S1 X P₁ Q₁).indicator f (n / p))]
              have hom_le : omega1 P₁ Q₁ n ≤ omega1 P₁ Q₁ (n / p) + 1 := by
                have hpP : p ∈ P1Fin P₁ Q₁ := (Finset.mem_filter.1 hp).1
                have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
                conv_lhs => rw [← Nat.mul_div_cancel' hpdvd]
                by_cases h : p ∣ n / p
                · rw [omega1_le_of_dvd hpP h]; omega
                · rw [omega1_mul_of_not_dvd hpP h]
              have hom_leR : (omega1 P₁ Q₁ n : ℝ) ≤ ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ) := by exact_mod_cast hom_le
              calc ‖(if X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X then (1 : ℂ) else 0) -
                      (if X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) ≤ ((n / p : ℕ) : ℝ) ∧
                        ((n / p : ℕ) : ℝ) ≤ 2 * X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H) then (1 : ℂ) else 0)‖ *
                    (‖f p‖ * ‖(S1 X P₁ Q₁).indicator f (n / p)‖ / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ))
                  ≤ 1 * (1 / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ)) := by gcongr
                _ = 1 / ((omega1 P₁ Q₁ (n / p) + 1 : ℕ) : ℝ) := one_mul _
                _ ≤ 1 / (omega1 P₁ Q₁ n : ℝ) := one_div_le_one_div_of_le hom_pos hom_leR
          _ = (omega1 P₁ Q₁ n : ℝ) * (1 / (omega1 P₁ Q₁ n : ℝ)) := by simp [omega1]
          _ = 1 := by field_simp
      · simp only [heBd, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; norm_num
    have hBcard : (Bset.card : ℝ) ≤ 8 * X / H := by
      have hcard_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
        intro a b ha hab
        rw [Nat.card_Icc]
        by_cases hle : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1
        · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
          linarith [Nat.le_ceil a, Nat.floor_le (le_trans ha hab)]
        · have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [this, Nat.cast_zero]; linarith
      have h1 : ((Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / H)⌋₊).card : ℝ) ≤ X * (Real.exp (1 / H) - 1) + 1 := by
        have := hcard_Icc X (X * Real.exp (1 / H)) hX0.le (by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 / H by positivity)])
        linarith
      have h2 : ((Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / H)⌋₊).card : ℝ) ≤ 2 * X * (Real.exp (1 / H) - 1) + 1 := by
        have := hcard_Icc (2 * X) (2 * X * Real.exp (1 / H)) (by linarith)
          (by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 / H by positivity)])
        linarith
      have hesub : Real.exp (1 / H) - 1 ≤ 2 / H := by
        have h := exp_sub_one_le_two_mul (u := 1 / H) (by positivity) (div_le_one_of_le₀ hH_ge1 hH0.le)
        linarith [show 2 * (1 / H) = 2 / H by ring]
      have h1XH : (1 : ℝ) ≤ X / H := (one_le_div hH0).2 hH_le_X
      have hun : (Bset.card : ℝ) ≤ ((Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / H)⌋₊).card : ℝ) +
          ((Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / H)⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hmul : 3 * X * (Real.exp (1 / H) - 1) ≤ 6 * X / H := by
        calc 3 * X * (Real.exp (1 / H) - 1) ≤ 3 * X * (2 / H) := by gcongr
          _ = 6 * X / H := by ring
      have h3x : X * (Real.exp (1 / H) - 1) + 2 * X * (Real.exp (1 / H) - 1) =
          3 * X * (Real.exp (1 / H) - 1) := by ring
      have h68 : 6 * X / H + 2 * (X / H) = 8 * X / H := by ring
      linarith
    have hsum_bd : ∑ n ∈ Bset, ‖eBd n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 8 / (X * H) := by
      calc ∑ n ∈ Bset, ‖eBd n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ Bset, (1 / X ^ 2) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnX : X ≤ (n : ℝ) := by
              rw [hBset, Finset.mem_union] at hn
              rcases hn with h1 | h2
              · exact Nat.ceil_le.1 (Finset.mem_Icc.1 h1).1
              · linarith [Nat.ceil_le.1 (Finset.mem_Icc.1 h2).1]
            have h1 : ‖eBd n‖ ^ 2 ≤ 1 := by nlinarith [heBd_norm n, norm_nonneg (eBd n)]
            calc ‖eBd n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by gcongr
              _ ≤ 1 / X ^ 2 := by gcongr
        _ = (Bset.card : ℝ) * (1 / X ^ 2) := by simp
        _ ≤ (8 * X / H) * (1 / X ^ 2) := by gcongr
        _ = 8 / (X * H) := by field_simp
    have h1H : 1 / H = Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      rw [hHeq]; field_simp
    have hTX_le : T / X + 6 ≤ 6 * (T / (X / Q₁) + 1) := by
      have h1 : T / X ≤ T / (X / Q₁) := by
        rw [div_le_div_iff₀ hX0 (by positivity)]
        have : X / Q₁ ≤ X := div_le_self hX0.le (by linarith)
        nlinarith
      have h2 : 0 ≤ T / (X / Q₁) := by positivity
      linarith
    calc ∫ t in (-T)..T, ‖EBd t‖ ^ 2
        ≤ 16 * (T + 6 * X) * (8 / (X * H)) := hmvt.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      _ = 128 * (T / X + 6) * (1 / H) := by field_simp; ring
      _ ≤ 128 * (6 * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          rw [h1H]; gcongr
      _ ≤ 10000 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          have : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by positivity
          linarith
  -- Step 5: Bound ∫_{Tj1} |MainSum|^2 via Cauchy-Schwarz + small Q1h + MVT on R1p
  have hMain_bd : ∫ t in Tj1, ‖MainSum t‖ ^ 2 ≤
      100000 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hQ1h_bd : ∀ t ∈ Tj1, ∀ v ∈ I1, ‖Q1h v t‖ ≤ 2 * Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H) := by
      intro t ht v hv
      have hsmall : ‖Qpoly f P₁ Q₁ 1 v t‖ ≤ Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H) := by
        have hv' : v ∈ I1' := by simpa [hI1def, Ij, Pj, Qj, hHdef, Hj, H1s, I1'] using hv
        have := ht.2 v hv'
        simpa [Qpoly, Pj, Qj, hHdef, Hj, H1s] using this
      -- Show Q1h v t and Qpoly f P₁ Q₁ 1 v t differ by at most 1 prime p = exp((v+1)/H)
      set S_half := (P1Fin P₁ Q₁).filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v)
      set S_poly := (Finset.Icc ⌈max (Pj P₁ Q₁ 1) (Real.exp ((v : ℝ) / H))⌉₊
        ⌊min (Qj Q₁ 1) (Real.exp (((v + 1 : ℕ) : ℝ) / H))⌋₊).filter Nat.Prime
      have hsub_sp : S_half ⊆ S_poly := by
        intro p hp
        have hpP := (Finset.mem_filter.1 hp).1
        have hv_eq := (Finset.mem_filter.1 hp).2
        have hp_prime := (Finset.mem_filter.1 hpP).2
        have hpm := Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1
        have hp1 : P₁ ≤ (p : ℝ) := Nat.ceil_le.1 hpm.1
        have hp2 : (p : ℝ) ≤ Q₁ := (Nat.le_floor_iff hQ0.le).1 hpm.2
        have hp_posR : (0 : ℝ) < p := by linarith
        have hv_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_le_exp.2
          rw [div_le_iff₀ hH0, ← hv_eq]
          have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
          linarith [Nat.floor_le (mul_nonneg hH0.le (Real.log_nonneg hp1R))]
        have hv_hi : (p : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / H) := by
          rw [← Real.exp_log hp_posR]; apply Real.exp_le_exp.2
          rw [le_div_iff₀ hH0, Nat.cast_add, Nat.cast_one, ← hv_eq, mul_comm]
          exact (Nat.lt_floor_add_one _).le
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (max_le (by simpa [Pj] using hp1) hv_lo),
          (Nat.le_floor_iff (le_min (by simpa [Qj] using hQ0.le) (Real.exp_pos _).le)).2
            (le_min (by simpa [Qj] using hp2) hv_hi)⟩, hp_prime⟩
      have hdiff_card : (S_poly \ S_half).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        have hpeq : ∀ r ∈ S_poly \ S_half, (r : ℝ) = Real.exp (((v + 1 : ℕ) : ℝ) / H) := by
          intro r hr
          have hrP := (Finset.mem_sdiff.1 hr).1
          have hrN := (Finset.mem_sdiff.1 hr).2
          have hr_prime := (Finset.mem_filter.1 hrP).2
          have hrm := Finset.mem_Icc.1 (Finset.mem_filter.1 hrP).1
          have hr1 : max P₁ (Real.exp ((v : ℝ) / H)) ≤ (r : ℝ) := by
            simpa [Pj] using Nat.ceil_le.1 hrm.1
          have hr2 : (r : ℝ) ≤ min Q₁ (Real.exp (((v + 1 : ℕ) : ℝ) / H)) := by
            simpa [Qj] using (Nat.le_floor_iff (le_min (by simpa [Qj] using hQ0.le) (Real.exp_pos _).le)).1 hrm.2
          have hr_pos : (0 : ℝ) < r := by linarith [le_trans (le_max_left _ _) hr1]
          have hlog_lo : (v : ℝ) ≤ H * Real.log (r : ℝ) := by
            have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hr1)
            rw [Real.log_exp, div_le_iff₀ hH0] at this; linarith
          have hlog_hi : H * Real.log (r : ℝ) ≤ (v : ℝ) + 1 := by
            have := Real.log_le_log hr_pos (le_trans hr2 (min_le_right _ _))
            rw [Real.log_exp, le_div_iff₀ hH0] at this; push_cast at this; linarith
          have hne_v : ⌊H * Real.log (r : ℝ)⌋₊ ≠ v := by
            intro heq; apply hrN
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2
              ⟨Nat.ceil_le.2 (le_trans (le_max_left _ _) hr1),
               (Nat.le_floor_iff hQ0.le).2 (le_trans hr2 (min_le_left _ _))⟩, hr_prime⟩, heq⟩
          have hge_v1 : (v : ℝ) + 1 ≤ H * Real.log (r : ℝ) := by
            by_contra hlt; push_neg at hlt
            apply hne_v
            exact le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).2 (by push_cast; linarith)))
              (Nat.le_floor hlog_lo)
          have heq_log : Real.log (r : ℝ) = ((v + 1 : ℕ) : ℝ) / H := by
            rw [eq_div_iff hH0.ne']; push_cast; linarith
          rw [← Real.exp_log hr_pos, heq_log]
        have hEqR : (p : ℝ) = (q : ℝ) := (hpeq p hp).trans (hpeq q hq).symm
        exact_mod_cast hEqR
      have hdiff_norm : ‖Qpoly f P₁ Q₁ 1 v t - Q1h v t‖ ≤ Real.exp (-(v : ℝ) / H) := by
        have hsub_eq : Qpoly f P₁ Q₁ 1 v t - Q1h v t =
            ∑ p ∈ S_poly \ S_half, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := by
          rw [Qpoly, hQ1h, ← Finset.sum_sdiff hsub_sp]; ring
        rw [hsub_eq]
        calc ‖∑ p ∈ S_poly \ S_half, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖
            ≤ ∑ p ∈ S_poly \ S_half, ‖f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ S_poly \ S_half, Real.exp (-(v : ℝ) / H) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP := (Finset.mem_sdiff.1 hp).1
              have hp_prime := (Finset.mem_filter.1 hpP).2
              have hpm := Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1
              have hp_ge : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) :=
                le_trans (le_max_right _ _) (Nat.ceil_le.1 hpm.1)
              rw [cpow_conv p hp_prime.pos t, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
                mul_one, norm_inv, Complex.norm_natCast]
              have hinv : (p : ℝ)⁻¹ ≤ Real.exp (-(v : ℝ) / H) := by
                rw [neg_div, Real.exp_neg]
                exact inv_anti₀ (Real.exp_pos _) hp_ge
              have hp_inv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
              nlinarith [hfb p, norm_nonneg (f p)]
          _ = ((S_poly \ S_half).card : ℝ) * Real.exp (-(v : ℝ) / H) := by simp
          _ ≤ 1 * Real.exp (-(v : ℝ) / H) := by gcongr; exact_mod_cast hdiff_card
          _ = Real.exp (-(v : ℝ) / H) := one_mul _
      have hexp_le : Real.exp (-(v : ℝ) / H) ≤ Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (v : ℝ) / H := by positivity
        linarith [show -(v : ℝ) / H = -((v : ℝ) / H) by ring,
          show -(1 / 8 : ℝ) * (v : ℝ) / H = -(1 / 8 : ℝ) * ((v : ℝ) / H) by ring]
      have htri : ‖Q1h v t‖ ≤ ‖Qpoly f P₁ Q₁ 1 v t‖ + ‖Qpoly f P₁ Q₁ 1 v t - Q1h v t‖ := by
        have := norm_sub_le (Qpoly f P₁ Q₁ 1 v t) (Qpoly f P₁ Q₁ 1 v t - Q1h v t)
        simpa using this
      linarith
    -- Pointwise Cauchy-Schwarz on MainSum t
    have hpt_cs : ∀ t ∈ Tj1, ‖MainSum t‖ ^ 2 ≤
        (I1.card : ℝ) * ∑ v ∈ I1, 4 * Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) * ‖R1p v t‖ ^ 2 := by
      intro t ht
      have h1 : ‖MainSum t‖ ^ 2 ≤ (I1.card : ℝ) * ∑ v ∈ I1, ‖Q1h v t * R1p v t‖ ^ 2 := by
        calc ‖MainSum t‖ ^ 2
            ≤ (∑ v ∈ I1, ‖Q1h v t * R1p v t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (I1.card : ℝ) * ∑ v ∈ I1, ‖Q1h v t * R1p v t‖ ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := I1) (f := fun v => ‖Q1h v t * R1p v t‖)
              simpa [nsmul_eq_mul] using this
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity))
      rw [norm_mul, mul_pow]
      have hq := hQ1h_bd t ht v hv
      have hq2 : ‖Q1h v t‖ ^ 2 ≤ 4 * Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) := by
        have he2 : Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H) ^ 2 = Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc ‖Q1h v t‖ ^ 2 ≤ (2 * Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hq 2
          _ = 4 * Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H) ^ 2 := by ring
          _ = 4 * Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) := by rw [he2]
      gcongr
    have hR1_int : ∀ v ∈ I1, IntegrableOn (fun t => ‖R1p v t‖ ^ 2) (Set.Icc (-T) T) volume := fun v _ =>
      (hdir_cont _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1).continuousOn.integrableOn_Icc
    -- Integrate hpt_cs over Tj1
    have hint_cs : ∫ t in Tj1, ‖MainSum t‖ ^ 2 ≤
        (I1.card : ℝ) * ∑ v ∈ I1, 4 * Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) *
          ∫ t in (-T)..T, ‖R1p v t‖ ^ 2 := by
      have hmono := MeasureTheory.setIntegral_mono_on hMain_int
        ((integrable_finset_sum I1 fun v hv =>
          ((hR1_int v hv).mono_set hTj1_sub).const_mul _).const_mul (I1.card : ℝ)) hTj1_meas hpt_cs
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum I1
        fun v hv => ((hR1_int v hv).mono_set hTj1_sub).const_mul _] at hmono
      refine hmono.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity))
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set (hR1_int v hv) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hTj1_sub)
    -- Bound each ∫_{-T}^T |R1p v t|^2 dt ≤ 64 * (T / (X / Q₁) + 1) via mvt_l2
    have hR_mvt : ∀ v ∈ I1, ∫ t in (-T)..T, ‖R1p v t‖ ^ 2 ≤ 64 * (T / (X / Q₁) + 1) := by
      intro v hv
      set A := X * Real.exp (-(v : ℝ) / H) with hAdef
      have hA0 : 0 < A := by positivity
      have hv_hi : (v : ℝ) / H ≤ Real.log Q₁ := by
        rw [div_le_iff₀ hH0]
        have h1 : (v : ℝ) ≤ (⌊H * Real.log Q₁⌋₊ : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.1 (by simpa [hI1def, Ij, Qj] using hv)).2
        linarith [Nat.floor_le (mul_nonneg hH0.le (le_trans zero_le_one hlQ1))]
      have hA_ge : X / Q₁ ≤ A := by
        rw [hAdef, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hX0.le
        rw [neg_div, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (by rw [← Real.exp_log hQ0]; exact Real.exp_le_exp.2 hv_hi)
      have hA_ge4 : 4 ≤ A := by
        have : 4 ≤ X / Q₁ := by rw [le_div_iff₀ hQ0]; linarith
        linarith
      have hmvt := mvt_l2 (Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊) A (2 * A) T hA0 (by linarith) hT0
        (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hm).2⟩)
        (fun m => (S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ))
      have hsum_R : ∑ m ∈ Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊,
          ‖(S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)‖ ^ 2 / (m : ℝ) ^ 2 ≤ 2 / A := by
        calc ∑ m ∈ Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊,
              ‖(S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)‖ ^ 2 / (m : ℝ) ^ 2
            ≤ ∑ _m ∈ Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊, (1 / A ^ 2) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmA : A ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
              have hnc : ‖(S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)‖ ≤ 1 := by
                rw [norm_div, Complex.norm_natCast]
                have h1 : ‖(S1 X P₁ Q₁).indicator f m‖ ≤ 1 := by
                  by_cases h : m ∈ S1 X P₁ Q₁ <;> simp [Set.indicator, h, hfb m]
                have h2 : (1 : ℝ) ≤ ((omega1 P₁ Q₁ m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
                exact div_le_one_of_le₀ (le_trans h1 h2) (by positivity)
              have hnc2 : ‖(S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)‖ ^ 2 ≤ 1 := by
                nlinarith [norm_nonneg ((S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ))]
              calc ‖(S1 X P₁ Q₁).indicator f m / ((omega1 P₁ Q₁ m + 1 : ℕ) : ℂ)‖ ^ 2 / (m : ℝ) ^ 2
                  ≤ 1 / (m : ℝ) ^ 2 := by gcongr
                _ ≤ 1 / A ^ 2 := by gcongr
          _ = ((Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊).card : ℝ) * (1 / A ^ 2) := by simp
          _ ≤ (2 * A) * (1 / A ^ 2) := by
              have hcard : ((Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊).card : ℝ) ≤ 2 * A := by
                have hsub : Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊ ⊆ Finset.Icc 1 ⌊2 * A⌋₊ := fun m hm =>
                  Finset.mem_Icc.2 ⟨le_trans (Nat.ceil_pos.2 hA0) (Finset.mem_Icc.1 hm).1, (Finset.mem_Icc.1 hm).2⟩
                exact le_trans (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)) (Nat.floor_le (by linarith))
              gcongr
          _ = 2 / A := by field_simp
      have hR1p_eq : ∀ t : ℝ, R1p v t = ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊,
          (S1 X P₁ Q₁).indicator f n / ((omega1 P₁ Q₁ n + 1 : ℕ) : ℂ) * (n : ℂ) ^ (-(1 + I * t)) := by
        intro t; simp only [hR1p, A]
        have h2A : 2 * (X * Real.exp (-(v : ℝ) / H)) = 2 * X * Real.exp (-(v : ℝ) / H) := by ring
        rw [h2A]
      have hTA : T / A ≤ T / (X / Q₁) := div_le_div_of_nonneg_left hT0.le (by positivity) hA_ge
      calc ∫ t in (-T)..T, ‖R1p v t‖ ^ 2
          = ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊,
              (S1 X P₁ Q₁).indicator f n / ((omega1 P₁ Q₁ n + 1 : ℕ) : ℂ) * (n : ℂ) ^ (-(1 + I * t))‖ ^ 2 :=
            intervalIntegral.integral_congr fun t _ => by rw [hR1p_eq t]
        _ ≤ 16 * (T + 2 * A) * (2 / A) := hmvt.trans (mul_le_mul_of_nonneg_left hsum_R (by positivity))
        _ = 32 * (T / A + 2) := by field_simp; ring
        _ ≤ 64 * (T / (X / Q₁) + 1) := by
            have hnn : 0 ≤ T / (X / Q₁) := by positivity
            linarith
    -- Geometric sum over v ∈ I1
    set v0 := ⌊H * Real.log P₁⌋₊ with hv0def
    have hgeom : ∑ v ∈ I1, Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) ≤ 10 * H * P₁ ^ (-(1 / 4 : ℝ)) := by
      have hv0_ge : H * Real.log P₁ - 1 ≤ (v0 : ℝ) := by linarith [Nat.lt_floor_add_one (H * Real.log P₁)]
      have hshift : ∑ v ∈ I1, Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) ≤
          Real.exp (-(1 / 4 : ℝ) * (v0 : ℝ) / H) *
            ∑ k ∈ Finset.range (I1.card), Real.exp (-(1 / (4 * H) * (k : ℝ))) := by
        have hI1_eq : I1 = (Finset.range I1.card).image (fun k => v0 + k) := by
          ext v
          simp only [hI1def, Ij, Pj, Qj, ite_true, ← hHdef, Finset.mem_Icc, Finset.mem_image, Finset.mem_range,
            Nat.card_Icc, hv0def]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨v - v0, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        conv_lhs => rw [hI1_eq]
        rw [Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hgs := geom_exp_sum (1 / (4 * H)) (by positivity) I1.card
      have h14H : 1 + 1 / (1 / (4 * H)) ≤ 5 * H := by
        have : 1 / (1 / (4 * H)) = 4 * H := by field_simp
        linarith
      have hv0_exp : Real.exp (-(1 / 4 : ℝ) * (v0 : ℝ) / H) ≤ 2 * P₁ ^ (-(1 / 4 : ℝ)) := by
        have hP_pow : P₁ ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.log P₁) := by
          rw [Real.rpow_def_of_pos hP0]; congr 1; ring
        rw [hP_pow]
        have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have := exp_sub_one_le_two_mul (u := 1 / 4) (by norm_num) (by norm_num)
          linarith
        have hdiff : -(1 / 4 : ℝ) * (v0 : ℝ) / H ≤ -(1 / 4 : ℝ) * Real.log P₁ + 1 / 4 := by
          have h1 : -(1 / 4 : ℝ) * (v0 : ℝ) / H ≤ -(1 / 4 : ℝ) * (H * Real.log P₁ - 1) / H :=
            div_le_div_of_nonneg_right (by linarith) hH0.le
          have h2 : -(1 / 4 : ℝ) * (H * Real.log P₁ - 1) / H = -(1 / 4 : ℝ) * Real.log P₁ + (1 / 4) / H := by
            field_simp; ring
          have h3 : (1 / 4 : ℝ) / H ≤ 1 / 4 := div_le_self (by norm_num) hH_ge1
          linarith
        calc Real.exp (-(1 / 4 : ℝ) * (v0 : ℝ) / H)
            ≤ Real.exp (-(1 / 4 : ℝ) * Real.log P₁ + 1 / 4) := Real.exp_le_exp.2 hdiff
          _ = Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ) * Real.log P₁) := by rw [Real.exp_add]; ring
          _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * Real.log P₁) := by gcongr
      calc ∑ v ∈ I1, Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H)
          ≤ Real.exp (-(1 / 4 : ℝ) * (v0 : ℝ) / H) * (5 * H) :=
            hshift.trans (mul_le_mul_of_nonneg_left (hgs.trans h14H) (Real.exp_pos _).le)
        _ ≤ (2 * P₁ ^ (-(1 / 4 : ℝ))) * (5 * H) := by gcongr
        _ = 10 * H * P₁ ^ (-(1 / 4 : ℝ)) := by ring
    have hI1_card : (I1.card : ℝ) ≤ 2 * H * Real.log Q₁ := by
      rw [hI1def, Ij, Pj, Qj]; simp only [ite_true, ← hHdef, Nat.card_Icc]
      have h1 : (⌊H * Real.log Q₁⌋₊ + 1 - ⌊H * Real.log P₁⌋₊ : ℕ) ≤ ⌊H * Real.log Q₁⌋₊ + 1 := Nat.sub_le _ _
      have h2 : ((⌊H * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) ≤ H * Real.log Q₁ + 1 := by
        push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ H * Real.log Q₁)]
      have h3 : (1 : ℝ) ≤ H * Real.log Q₁ := by nlinarith
      calc ((⌊H * Real.log Q₁⌋₊ + 1 - ⌊H * Real.log P₁⌋₊ : ℕ) : ℝ)
          ≤ ((⌊H * Real.log Q₁⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ H * Real.log Q₁ + 1 := h2
        _ ≤ 2 * H * Real.log Q₁ := by linarith
    have hpow_alg : H ^ 2 * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ)) =
        Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      rw [hHeq, div_pow]
      have hP1 : (P₁ ^ (1 / 12 : ℝ)) ^ 2 = P₁ ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
      have hP2 : P₁ ^ (1 / 6 : ℝ) * P₁ ^ (-(1 / 4 : ℝ)) = 1 / P₁ ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_add hP0, show (1 / 6 : ℝ) + -(1 / 4 : ℝ) = -(1 / 12 : ℝ) by norm_num,
          Real.rpow_neg hP0.le, ← one_div]
      have hQ1 : (Real.log Q₁ ^ (1 / 3 : ℝ)) ^ 2 = Real.log Q₁ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hQ2 : Real.log Q₁ / Real.log Q₁ ^ (2 / 3 : ℝ) = Real.log Q₁ ^ (1 / 3 : ℝ) := by
        rw [div_eq_iff (by positivity), ← Real.rpow_add (by linarith),
          show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
      rw [hP1, hQ1]
      calc P₁ ^ (1 / 6 : ℝ) / Real.log Q₁ ^ (2 / 3 : ℝ) * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ))
          = (Real.log Q₁ / Real.log Q₁ ^ (2 / 3 : ℝ)) * (P₁ ^ (1 / 6 : ℝ) * P₁ ^ (-(1 / 4 : ℝ))) := by ring
        _ = Real.log Q₁ ^ (1 / 3 : ℝ) * (1 / P₁ ^ (1 / 12 : ℝ)) := by rw [hQ2, hP2]
        _ = Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by ring
    calc ∫ t in Tj1, ‖MainSum t‖ ^ 2
        ≤ (I1.card : ℝ) * ∑ v ∈ I1, 4 * Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) * (64 * (T / (X / Q₁) + 1)) :=
          hint_cs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hR_mvt v hv) (by positivity)) (by positivity))
      _ = (I1.card : ℝ) * (256 * (T / (X / Q₁) + 1)) * ∑ v ∈ I1, Real.exp (-(1 / 4 : ℝ) * (v : ℝ) / H) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ (2 * H * Real.log Q₁) * (256 * (T / (X / Q₁) + 1)) * (10 * H * P₁ ^ (-(1 / 4 : ℝ))) := by
          gcongr
      _ = 5120 * (T / (X / Q₁) + 1) * (H ^ 2 * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ))) := by ring
      _ = 5120 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by rw [hpow_alg]
      _ ≤ 100000 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          have : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by positivity
          linarith
  have hpos_rhs : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by positivity
  linarith

end MRT1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  MRT1.main_proof
