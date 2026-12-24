import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos67.erdos_67.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (LTS 30ca542). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30ca54252632ef37addac7e225e202976504402f/proofs/Erdos67.erdos_67.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

open MeasureTheory Set Complex Finset
open scoped FourierTransform

/-!
# Proof of `Erdos67.erdos_67.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`
(Mean Value Theorem for Dirichlet polynomials on `[X, 2X]`)

Using the Cauchy kernel `1 / (1 + (t / T)^2)` (which is `≥ 1/2` on `[-T, T]` and has Fourier
transform `π T exp(-T |x|)`), we bound `∫_{-T}^T |∑_{n ∈ [X, 2X]} a n * n^{-(1+it)}|^2 dt`
by `2 π T ∑_{m, n ∈ [X, 2X]} (m n)^{-1} exp(-T |log(n/m)|) ≤ 120 (T / X + 1)`.
-/

namespace MVTDirPoly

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
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by
    intro h; apply h1; linear_combination -h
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

lemma log_dist_ge {X : ℝ} (hX : 0 < X) {m n : ℕ}
    (hm1 : X ≤ m) (hm2 : (m : ℝ) ≤ 2 * X) (hn1 : X ≤ n) (hn2 : (n : ℝ) ≤ 2 * X) :
    |(n : ℝ) - m| / (2 * X) ≤ |Real.log n - Real.log m| := by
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
  calc ((n : ℝ) - m) / (2 * X)
      ≤ ((n : ℝ) - m) / (n : ℝ) := by gcongr
    _ ≤ Real.log n - Real.log m := h1

lemma geom_exp_sum (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(α * k)) ≤ 1 + 1 / α := by
  have hr_nn : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hterm : ∀ k ∈ Finset.range N, Real.exp (-(α * k)) = (Real.exp (-α)) ^ k := by
    intro k _
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hr_lt.ne]
  have hnum : (Real.exp (-α)) ^ N - 1 ≥ -1 := by
    have : 0 ≤ (Real.exp (-α)) ^ N := pow_nonneg hr_nn N
    linarith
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
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hexp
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
      have hnI : n ∈ I := (Finset.mem_filter.1 hn).1
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) hnI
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
      rw [Finset.mem_range]
      omega
  linarith [geom_exp_sum α hα N]

theorem main_proof : OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨120, by norm_num, fun X T hX hT a ha => ?_⟩
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  set J := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ with hJdef
  have hIpos : ∀ m ∈ J, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  have hIbounds : ∀ m ∈ J, X ≤ m ∧ (m : ℝ) ≤ 2 * X := fun m hm => by
    rw [hJdef, Finset.mem_Icc] at hm
    exact ⟨Nat.ceil_le.1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
  set D : ℝ → ℂ := fun t => ∑ n ∈ J, a n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hDdef
  set w : ℝ → ℝ := fun t => (1 + (t / T) ^ 2)⁻¹ with hwdef
  have hw_nn : ∀ t, 0 ≤ w t := fun t => by positivity
  have hw_ge : ∀ t ∈ Set.Ioc (-T) T, (1 : ℝ) / 2 ≤ w t := by
    intro t ht
    have ht2 : (t / T) ^ 2 ≤ 1 := by
      have : |t / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT0, div_le_one hT0, abs_le]
        exact ⟨ht.1.le, ht.2⟩
      nlinarith [sq_abs (t / T), abs_nonneg (t / T)]
    rw [hwdef, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hD_cont : Continuous D := by
    apply continuous_finset_sum
    intro m hm
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := funext (cpow_conv m (hIpos m hm))
    rw [this]; fun_prop
  have hD_bd : ∀ t : ℝ, ‖D t‖ ≤ (J.card : ℝ) := fun t => by
    calc ‖D t‖ ≤ ∑ n ∈ J, ‖a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ J, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [cpow_conv n (hIpos n hn), norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            norm_inv, Complex.norm_natCast]
          have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hIpos n hn
          have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
          nlinarith [ha n, norm_nonneg (a n)]
      _ = J.card := by simp
  have hw_cont : Continuous w :=
    Continuous.inv₀ (continuous_const.add ((continuous_id.div_const T).pow 2)) (fun t => by positivity)
  have hw_int : Integrable w := by
    simpa [hwdef, div_eq_inv_mul] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT0.ne')
  have hwD_int : Integrable (fun t => w t * ‖D t‖ ^ 2) := by
    refine (hw_int.const_mul ((J.card : ℝ) ^ 2)).mono'
      ((hw_cont.mul (hD_cont.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (sq_nonneg _)), mul_comm (w t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD_bd t) 2) (hw_nn t)
  have hstep1 : ∫ t in (-T)..T, ‖D t‖ ^ 2 ≤ 2 * ∫ t : ℝ, w t * ‖D t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h1 : ∫ t in Set.Ioc (-T) T, ‖D t‖ ^ 2 ≤ ∫ t in Set.Ioc (-T) T, 2 * (w t * ‖D t‖ ^ 2) := by
      refine setIntegral_mono_on ((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hwD_int.const_mul 2).integrableOn) measurableSet_Ioc fun t ht => ?_
      have := hw_ge t ht
      nlinarith [sq_nonneg ‖D t‖]
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact setIntegral_le_integral hwD_int (Filter.Eventually.of_forall fun t =>
      mul_nonneg (hw_nn t) (sq_nonneg _))
  -- Expand ∫ w(t) |D(t)|^2 dt as a double sum
  have hexpand : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ J, ∑ n ∈ J, (a m * (m : ℂ)⁻¹ * (starRingEnd ℂ (a n) * (n : ℂ)⁻¹)) *
        ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|))) := by
    have hofR : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) = ∫ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun t => w t * ‖D t‖ ^ 2)).symm
    rw [hofR]
    have hpt : ∀ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ J, ∑ n ∈ J, (a m * (m : ℂ)⁻¹ * (starRingEnd ℂ (a n) * (n : ℂ)⁻¹)) *
          (Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by
      intro t
      have hD_eq : D t = ∑ m ∈ J, (a m * (m : ℂ)⁻¹) * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [cpow_conv m (hIpos m hm)]; ring
      have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = D t * starRingEnd ℂ (D t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm, hD_eq, map_sum, Finset.sum_mul]
      rw [Finset.mul_sum]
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
            (a m * (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) *
              (starRingEnd ℂ (a n) * (n : ℂ)⁻¹ * Complex.exp (↑(t * Real.log n) * Complex.I)))
          = (a m * (m : ℂ)⁻¹ * (starRingEnd ℂ (a n) * (n : ℂ)⁻¹)) *
              ((Complex.exp (↑(-(t * Real.log m)) * Complex.I) * Complex.exp (↑(t * Real.log n) * Complex.I)) *
                ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = _ := by rw [hexp_mul]
    simp_rw [hpt]
    have hterm_int : ∀ m ∈ J, ∀ n ∈ J,
        Integrable (fun t : ℝ => (a m * (m : ℂ)⁻¹ * (starRingEnd ℂ (a n) * (n : ℂ)⁻¹)) *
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
    rw [integral_const_mul, cauchy_integral_scaled T (Real.log n - Real.log m) hT0]
  -- Take norms to bound ∫ w(t) |D(t)|^2 dt
  have hstep2 : ∫ t : ℝ, w t * ‖D t‖ ^ 2 ≤
      Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
        (1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|)) := by
    have hnn : 0 ≤ ∫ t : ℝ, w t * ‖D t‖ ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hw_nn t) (sq_nonneg _)
    calc ∫ t : ℝ, w t * ‖D t‖ ^ 2
        = ‖((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ∑ m ∈ J, ∑ n ∈ J,
            ‖(a m * (m : ℂ)⁻¹ * (starRingEnd ℂ (a n) * (n : ℂ)⁻¹)) *
              ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))‖ := by
          rw [hexpand]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
      _ ≤ ∑ m ∈ J, ∑ n ∈ J,
            Real.pi * T * ((1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|))) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hm1, hm2⟩ := hIbounds m hm
          obtain ⟨hn1, hn2⟩ := hIbounds n hn
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_conj, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hT0.le, Real.norm_of_nonneg Real.pi_pos.le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have hmn_inv : (m : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ 1 / X ^ 2 := by
            rw [one_div, sq, mul_inv]
            exact mul_le_mul (inv_anti₀ hX0 hm1) (inv_anti₀ hX0 hn1) (by positivity) (by positivity)
          have hcoef : ‖a m‖ * (m : ℝ)⁻¹ * (‖a n‖ * (n : ℝ)⁻¹) ≤ 1 / X ^ 2 := by
            calc ‖a m‖ * (m : ℝ)⁻¹ * (‖a n‖ * (n : ℝ)⁻¹)
                ≤ 1 * (m : ℝ)⁻¹ * (1 * (n : ℝ)⁻¹) := by gcongr; exact ha m; exact ha n
              _ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹ := by ring
              _ ≤ 1 / X ^ 2 := hmn_inv
          have hexp_le : Real.exp (-(T * |Real.log n - Real.log m|)) ≤
              Real.exp (-(T / (2 * X) * |(n : ℝ) - m|)) := by
            apply Real.exp_le_exp.2
            have hld := log_dist_ge hX0 hm1 hm2 hn1 hn2
            have : T / (2 * X) * |(n : ℝ) - m| = T * (|(n : ℝ) - m| / (2 * X)) := by ring
            rw [this]
            nlinarith
          calc ‖a m‖ * (m : ℝ)⁻¹ * (‖a n‖ * (n : ℝ)⁻¹) *
                (T * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))
              ≤ (1 / X ^ 2) * (T * Real.pi * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|))) := by
                gcongr
            _ = Real.pi * T * ((1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|))) := by ring
      _ = Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
            (1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|)) := by
          simp_rw [← Finset.mul_sum]
  -- Evaluate the geometric double sum
  have hIcard : (J.card : ℝ) ≤ 2 * X := by
    have h1 : J.card ≤ ⌊2 * X⌋₊ := by
      have : J ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
        intro m hm
        have hm' := Finset.mem_Icc.1 hm
        exact Finset.mem_Icc.2 ⟨hIpos m hm, hm'.2⟩
      exact (Finset.card_le_card this).trans (by simp)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  have hsum : ∑ m ∈ J, ∑ n ∈ J, (1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|)) ≤
      (2 * X) * ((1 / X ^ 2) * (2 * (1 + 2 * X / T))) := by
    have hinner : ∀ m ∈ J, ∑ n ∈ J, (1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|)) ≤
        (1 / X ^ 2) * (2 * (1 + 2 * X / T)) := by
      intro m _
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hα : 0 < T / (2 * X) := by positivity
      have h1 := exp_abs_sub_sum J m (T / (2 * X)) hα
      have h2 : 1 / (T / (2 * X)) = 2 * X / T := by field_simp
      rwa [h2] at h1
    calc ∑ m ∈ J, ∑ n ∈ J, (1 / X ^ 2) * Real.exp (-(T / (2 * X) * |(n : ℝ) - m|))
        ≤ ∑ _m ∈ J, ((1 / X ^ 2) * (2 * (1 + 2 * X / T))) := Finset.sum_le_sum hinner
      _ = (J.card : ℝ) * ((1 / X ^ 2) * (2 * (1 + 2 * X / T))) := by simp
      _ ≤ (2 * X) * ((1 / X ^ 2) * (2 * (1 + 2 * X / T))) := by gcongr
  have hpi4 : Real.pi ≤ 4 := by have := Real.pi_lt_four; linarith
  have halg : 2 * (Real.pi * T * ((2 * X) * ((1 / X ^ 2) * (2 * (1 + 2 * X / T))))) =
      8 * Real.pi * (T / X + 2) := by field_simp; ring
  calc ∫ t in (-T)..T, ‖D t‖ ^ 2
      ≤ 2 * ∫ t : ℝ, w t * ‖D t‖ ^ 2 := hstep1
    _ ≤ 2 * (Real.pi * T * ((2 * X) * ((1 / X ^ 2) * (2 * (1 + 2 * X / T))))) := by
        gcongr; exact hstep2.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 8 * Real.pi * (T / X + 2) := halg
    _ ≤ 8 * 4 * (2 * (T / X + 1)) := by
        have : 0 ≤ T / X := by positivity
        nlinarith [Real.pi_pos]
    _ ≤ 120 * (T / X + 1) := by
        have : 0 ≤ T / X := by positivity
        linarith

end MVTDirPoly

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  MVTDirPoly.main_proof
