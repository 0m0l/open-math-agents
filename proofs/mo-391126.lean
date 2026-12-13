import OMAStatements.S_mo_391126
import Mathlib


namespace OMA.S_mo_391126

open Filter Topology

lemma quad0 (φ : ℝ → ℝ) (hφ : ∀ x, |φ x| ≤ x ^ 2) : HasDerivAt φ 0 0 := by
  have h0 : φ 0 = 0 := by simpa using hφ 0
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, sub_zero, smul_zero]
  have hb : φ =O[𝓝 0] fun x : ℝ => x ^ 2 :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_pow] using hφ x)
  exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

lemma sq_sin_bound (k x : ℝ) : |x ^ 2 * Real.sin (k * x⁻¹)| ≤ x ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

lemma hasDeriv_sq_sin (k x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x => x ^ 2 * Real.sin (k * x⁻¹))
      (2 * x * Real.sin (k * x⁻¹) - k * Real.cos (k * x⁻¹)) x := by
  have h1 := hasDerivAt_pow 2 x
  have h2 := (((hasDerivAt_inv hx).const_mul k).sin)
  refine (h1.mul h2).congr_deriv ?_
  field_simp
  ring

noncomputable def Fq (x : ℝ) : ℝ := x ^ 2 * Real.sin (1 * x⁻¹)
noncomputable def fq (x : ℝ) : ℝ := if x = 0 then 0 else 2 * x * Real.sin (1 * x⁻¹) - 1 * Real.cos (1 * x⁻¹)
noncomputable def Pq (x : ℝ) : ℝ := x ^ 2 * Real.sin (2 * x⁻¹)
noncomputable def pq (x : ℝ) : ℝ := if x = 0 then 0 else 2 * x * Real.sin (2 * x⁻¹) - 2 * Real.cos (2 * x⁻¹)

lemma hasDeriv_Fq (x : ℝ) : HasDerivAt Fq (fq x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [show fq 0 = 0 by simp [fq]]
    exact quad0 Fq fun x => sq_sin_bound 1 x
  · have e : fq x = 2 * x * Real.sin (1 * x⁻¹) - 1 * Real.cos (1 * x⁻¹) := if_neg hx
    rw [e]
    exact hasDeriv_sq_sin 1 x hx

lemma hasDeriv_Pq (x : ℝ) : HasDerivAt Pq (pq x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [show pq 0 = 0 by simp [pq]]
    exact quad0 Pq fun x => sq_sin_bound 2 x
  · have e : pq x = 2 * x * Real.sin (2 * x⁻¹) - 2 * Real.cos (2 * x⁻¹) := if_neg hx
    rw [e]
    exact hasDeriv_sq_sin 2 x hx

lemma two_x_sin (x : ℝ) : |2 * x * Real.sin (1 * x⁻¹)| ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_mul, abs_mul, one_mul]
  have h1 := Real.abs_sin_le_abs (x := x⁻¹)
  have h2 : |x| * |x⁻¹| = 1 := by rw [← abs_mul, mul_inv_cancel₀ hx, abs_one]
  have h3 : 0 ≤ |x| := abs_nonneg x
  calc |(2:ℝ)| * |x| * |Real.sin x⁻¹| ≤ |(2:ℝ)| * |x| * |x⁻¹| := by gcongr
    _ = 2 := by rw [mul_assoc, h2]; norm_num

lemma fq_bound (x : ℝ) : |fq x| ≤ 3 := by
  unfold fq
  split_ifs
  · norm_num
  · have h1 := two_x_sin x
    have h2 := Real.abs_cos_le_one (1 * x⁻¹)
    calc |2 * x * Real.sin (1 * x⁻¹) - 1 * Real.cos (1 * x⁻¹)|
        ≤ |2 * x * Real.sin (1 * x⁻¹)| + |1 * Real.cos (1 * x⁻¹)| := abs_sub _ _
      _ ≤ 2 + 1 := add_le_add h1 (by rw [one_mul]; exact h2)
      _ = 3 := by norm_num

noncomputable def HH (x : ℝ) : ℝ := x + (1 / 4) * Fq x

lemma hasDeriv_HH (x : ℝ) : HasDerivAt HH (1 + (1 / 4) * fq x) x :=
  (hasDerivAt_id x).add ((hasDeriv_Fq x).const_mul (1 / 4))

lemma HH_pos (x : ℝ) : 0 < 1 + (1 / 4) * fq x := by
  have := fq_bound x
  have := neg_abs_le (fq x)
  linarith

lemma Fq_lin (x : ℝ) : |Fq x| ≤ |x| := by
  by_cases hx : x = 0
  · simp [Fq, hx]
  unfold Fq
  rw [one_mul, abs_mul, abs_pow, sq_abs]
  have h1 := Real.abs_sin_le_abs (x := x⁻¹)
  calc x ^ 2 * |Real.sin x⁻¹| ≤ x ^ 2 * |x⁻¹| := by gcongr
    _ = |x| := by rw [abs_inv, ← sq_abs]; field_simp

lemma HH_strictMono : StrictMono HH :=
  strictMono_of_deriv_pos fun x => by rw [(hasDeriv_HH x).deriv]; exact HH_pos x

lemma HH_cont : Continuous HH :=
  continuous_iff_continuousAt.2 fun x => (hasDeriv_HH x).continuousAt

lemma HH_surj : Function.Surjective HH := by
  refine HH_cont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun x hx => ?_)
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3 / 4))
    have := Fq_lin x
    rw [abs_of_nonneg hx] at this
    have := neg_abs_le (Fq x)
    simp only [HH, id]
    linarith
  · refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun x hx => ?_)
      (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ) < 3 / 4))
    have := Fq_lin x
    rw [abs_of_nonpos hx] at this
    have := le_abs_self (Fq x)
    simp only [HH, id]
    linarith

noncomputable def hh : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective HH HH_strictMono HH_surj).toHomeomorph

lemma hh_symm (x : ℝ) : hh.symm (HH x) = x :=
  hh.symm_apply_eq.mpr rfl

lemma e_bound (y : ℝ) (hy : y ≠ 0) : |fq y ^ 2 + pq y / 4 - 1 / 2| ≤ 4 * y ^ 2 + 5 * |y| := by
  simp only [fq, pq, if_neg hy, one_mul]
  have hc : Real.cos (2 * y⁻¹) = 2 * Real.cos y⁻¹ ^ 2 - 1 := Real.cos_two_mul _
  rw [hc]
  have key : (2 * y * Real.sin y⁻¹ - Real.cos y⁻¹) ^ 2 +
      (2 * y * Real.sin (2 * y⁻¹) - 2 * (2 * Real.cos y⁻¹ ^ 2 - 1)) / 4 - 1 / 2 =
      4 * y ^ 2 * Real.sin y⁻¹ ^ 2 + (-(4 * y * (Real.sin y⁻¹ * Real.cos y⁻¹))) +
        y / 2 * Real.sin (2 * y⁻¹) := by ring
  rw [key]
  have hs := Real.abs_sin_le_one y⁻¹
  have hco := Real.abs_cos_le_one y⁻¹
  have hs2 := Real.abs_sin_le_one (2 * y⁻¹)
  have hsc : |Real.sin y⁻¹ * Real.cos y⁻¹| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) hco
  have hss : Real.sin y⁻¹ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
  have hy0 := abs_nonneg y
  refine (abs_add_three _ _ _).trans ?_
  have t1 : |4 * y ^ 2 * Real.sin y⁻¹ ^ 2| ≤ 4 * y ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg y]
  have t2 : |-(4 * y * (Real.sin y⁻¹ * Real.cos y⁻¹))| ≤ 4 * |y| := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith
  have t3 : |y / 2 * Real.sin (2 * y⁻¹)| ≤ |y| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith
  linarith


end OMA.S_mo_391126

open OMA.S_mo_391126

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := by
  refine ⟨fq, Fq, hh.symm, hasDeriv_Fq, ?_⟩
  rintro ⟨G, hG⟩
  have hK : ∀ x, HasDerivAt (fun y => G (HH y)) (fq x * (1 + (1 / 4) * fq x)) x := by
    intro x
    have := (hG (HH x)).comp x (hasDeriv_HH x)
    rwa [hh_symm] at this
  have hE : ∀ y, HasDerivAt (fun y => 4 * (G (HH y) - Fq y) + (1 / 4) * Pq y)
      (4 * (fq y * (1 + (1 / 4) * fq y) - fq y) + (1 / 4) * pq y) y := fun y =>
    (((hK y).sub (hasDeriv_Fq y)).const_mul 4).add ((hasDeriv_Pq y).const_mul (1 / 4))
  have hE0 : HasDerivAt (fun y => 4 * (G (HH y) - Fq y) + (1 / 4) * Pq y) 0 0 := by
    have := hE 0
    simpa [fq, pq] using this
  let e : ℝ → ℝ := fun y => if y = 0 then 1 / 2 else fq y ^ 2 + pq y / 4
  have hEne : ∀ y ≠ 0, HasDerivAt (fun y => 4 * (G (HH y) - Fq y) + (1 / 4) * Pq y) (e y) y := by
    intro y hy
    refine (hE y).congr_deriv ?_
    simp only [e, if_neg hy]
    ring
  have he : ContinuousAt e 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 10), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x| < ε / 10 := lt_of_lt_of_le hx (min_le_right _ _)
    rw [Real.dist_eq]
    by_cases hx0 : x = 0
    · simp [e, hx0, hε]
    · simp only [e, if_neg hx0, if_pos rfl]
      have := e_bound x hx0
      have hsq : x ^ 2 ≤ |x| := by
        rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
  have h1 := hasDerivAt_of_hasDerivAt_of_ne hEne hE0.continuousAt he
  have h2 := h1.unique hE0
  simp [e] at h2
