import OMAStatements.S_mo_320359
import Mathlib

namespace OMA_Helpers

noncomputable def rho (z : ℝ) : ℝ := Real.sqrt (1 + 3 * z ^ 4)

noncomputable def G (z : ℝ) : ℝ :=
  (rho z)⁻¹ * ((1 + 3 * |z|) / (1 + |z|) - 3 * |z| * (1 + z ^ 2) / (rho z + 2))

lemma rho_pos (z : ℝ) : 0 < rho z := Real.sqrt_pos.mpr (by positivity)

lemma rho_sq (z : ℝ) : rho z ^ 2 = 1 + 3 * z ^ 4 := Real.sq_sqrt (by positivity)

lemma G_eq (z : ℝ) : G z * (1 - z ^ 2) = |z| + (rho z)⁻¹ * (1 - 3 * z ^ 2) := by
  have h1 := rho_pos z
  have h2 := rho_sq z
  have h3 := abs_nonneg z
  have h4 := sq_abs z
  have h5 : z ^ 4 = |z| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  unfold G
  rw [h5] at h2
  rw [← h4]
  generalize |z| = w at *
  generalize rho z = p at *
  have : p + 2 ≠ 0 := by positivity
  have : 1 + w ≠ 0 := by positivity
  field_simp
  linear_combination (-w * (1 + w)) * h2

lemma G_A (z : ℝ) : 6 * z ^ 2 * (rho z)⁻¹ ^ 2 - 2 * |z| * G z + G z ^ 2 * (1 - z ^ 2) = 1 := by
  have hg := G_eq z
  have h1 := rho_pos z
  have h2 := rho_sq z
  have h4 := sq_abs z
  have hr : (rho z)⁻¹ ^ 2 * (1 + 3 * z ^ 4) = 1 := by
    rw [← h2]; field_simp
  by_cases hz : 1 - z ^ 2 = 0
  · have hz2 : z ^ 2 = 1 := by linarith
    have hw : |z| = 1 := by
      have := abs_nonneg z
      nlinarith
    have hp : rho z = 2 := by
      have : z ^ 4 = 1 := by nlinarith
      rw [this] at h2
      nlinarith
    unfold G
    rw [hw, hp, hz2]
    norm_num
  · apply mul_right_cancel₀ hz
    linear_combination (G z * (1 - z ^ 2) + (rho z)⁻¹ * (1 - 3 * z ^ 2) - |z|) * hg - h4 + hr

lemma frame (x y z r s g : ℝ) (hs : s ^ 2 = 6) (hs0 : 0 < s) (hr0 : 0 < r)
    (hS : x * x + y * y + z * z = 1) (hg : g * (1 - z ^ 2) = z + r * (1 - 3 * z ^ 2))
    (hA : 6 * z ^ 2 * r ^ 2 - 2 * z * g + g ^ 2 * (1 - z ^ 2) = 1) :
    (1 - 3 * z ^ 2) * (-s * z * y * r) + s * z * (x * (g * x * y) - y * (z - g * y ^ 2)) = 0 ∧
    (1 - 3 * z ^ 2) * (-s * z * x * r) + s * z * (x * (-z + g * x ^ 2) - y * (-g * x * y)) = 0 ∧
    (-s * z * y * r) ^ 2 + ((z - g * y ^ 2) * (z - g * y ^ 2) + g * x * y * (g * x * y) + -x * -x) = 1 ∧
    (-s * z * x * r) ^ 2 + (-g * x * y * (-g * x * y) + (-z + g * x ^ 2) * (-z + g * x ^ 2) + y * y) = 1 ∧
    (-s * z * y * r) * (-s * z * x * r) +
      ((z - g * y ^ 2) * (-g * x * y) + g * x * y * (-z + g * x ^ 2) + -x * y) = 0 ∧
    -6 * z * (-x * (-s * z * x * r) - y * (-s * z * y * r)) +
      s * (-x * (x * (-z + g * x ^ 2) - y * (-g * x * y)) - y * (x * (g * x * y) - y * (z - g * y ^ 2))) +
      2 * s * z * ((z - g * y ^ 2) * (-z + g * x ^ 2) - -g * x * y * (g * x * y)) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination s * z * y * hg + s * z * y * g * hS
  · linear_combination s * z * x * hg + s * z * x * g * hS
  · linear_combination y ^ 2 * hA + (1 + g ^ 2 * y ^ 2) * hS + z ^ 2 * y ^ 2 * r ^ 2 * hs
  · linear_combination x ^ 2 * hA + (1 + g ^ 2 * x ^ 2) * hS + z ^ 2 * x ^ 2 * r ^ 2 * hs
  · linear_combination x * y * hA + g ^ 2 * x * y * hS + z ^ 2 * x * y * r ^ 2 * hs
  · have key : -6 * z * (-x * (-s * z * x * r) - y * (-s * z * y * r)) +
      s * (-x * (x * (-z + g * x ^ 2) - y * (-g * x * y)) - y * (x * (g * x * y) - y * (z - g * y ^ 2))) +
      2 * s * z * ((z - g * y ^ 2) * (-z + g * x ^ 2) - -g * x * y * (g * x * y))
        = -(s * r * (1 + 3 * z ^ 4)) := by
      have hT : x ^ 2 + y ^ 2 = 1 - z ^ 2 := by linarith
      have e : g * (x ^ 2 + y ^ 2) = z + r * (1 - 3 * z ^ 2) := by rw [hT]; exact hg
      linear_combination (-6 * s * z ^ 2 * r - s * r * (1 - 3 * z ^ 2)) * hT
        + (-s * (x ^ 2 + y ^ 2) + 2 * s * z ^ 2) * e
    rw [key]
    have : 0 < s * r * (1 + 3 * z ^ 4) := by positivity
    linarith

noncomputable def f1p (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-Real.sqrt 6 * q 3 * q 2 * (rho (q 3))⁻¹, q 3 - G (q 3) * q 2 ^ 2, G (q 3) * q 1 * q 2, -q 1]
noncomputable def f2p (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-Real.sqrt 6 * q 3 * q 1 * (rho (q 3))⁻¹, -G (q 3) * q 1 * q 2, -q 3 + G (q 3) * q 1 ^ 2, q 2]
noncomputable def f1m (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt 6 * q 3 * q 2 * (rho (q 3))⁻¹, q 3 + G (q 3) * q 2 ^ 2, -G (q 3) * q 1 * q 2, -q 1]
noncomputable def f2m (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-Real.sqrt 6 * q 3 * q 1 * (rho (q 3))⁻¹, -G (q 3) * q 1 * q 2, q 3 + G (q 3) * q 1 ^ 2, -q 2]

lemma cr : Continuous fun q : Fin 4 → ℝ => (rho (q 3))⁻¹ := by
  refine Continuous.inv₀ ?_ (fun q => (rho_pos _).ne')
  unfold rho
  fun_prop

lemma cG : Continuous fun q : Fin 4 → ℝ => G (q 3) := by
  unfold G
  refine cr.mul (Continuous.sub ?_ ?_)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun q => by positivity)
  · refine Continuous.div (by fun_prop) ?_ (fun q => by have := rho_pos (q 3); positivity)
    unfold rho
    fun_prop

lemma cont : Continuous f1p ∧ Continuous f2p ∧ Continuous f1m ∧ Continuous f2m := by
  have := cr
  have := cG
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine continuous_pi fun i => ?_ <;> fin_cases i <;>
    simp [f1p, f2p, f1m, f2m] <;> fun_prop

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_320359.main := by
  intro α dα wedge dot3 det3 S2 e0
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hw : ∀ q ∈ S2, ∀ v₁ v₂ : Fin 4 → ℝ, dot3 q v₁ = 0 → dot3 q v₂ = 0 →
        wedge q e0 v₁ v₂ = -Real.sqrt 6 * (1 + 3 * q 3 ^ 4) * det3 q v₁ v₂ := by
    intro q hq u v hu hv
    simp only [S2, dot3, Set.mem_setOf_eq] at hq hu hv
    simp only [wedge, α, dα, det3, e0, Matrix.cons_val]
    generalize q 1 = x at *
    generalize q 2 = y at *
    generalize q 3 = z at *
    generalize Real.sqrt 6 = s at *
    have h1 : u 3 * (x * v 2 - y * v 1) - v 3 * (x * u 2 - y * u 1) =
        -(1 - z ^ 2) * (x * (u 2 * v 3 - u 3 * v 2) + y * (u 3 * v 1 - u 1 * v 3) + z * (u 1 * v 2 - u 2 * v 1)) := by
      grind
    have h2 : u 1 * v 2 - v 1 * u 2 =
        z * (x * (u 2 * v 3 - u 3 * v 2) + y * (u 3 * v 1 - u 1 * v 3) + z * (u 1 * v 2 - u 2 * v 1)) := by
      grind
    linear_combination (s * (1 - 3 * z ^ 2) + 6 * s * z ^ 2) * h1 + 2 * s * z * (1 - 3 * z ^ 2) * h2
  refine ⟨?_, ⟨?_, ?_, ?_, hw, ?_, ?_⟩, ⟨?_, ?_⟩, f1p, f2p, f1m, f2m,
    cont.1.continuousOn, cont.2.1.continuousOn, cont.2.2.1.continuousOn, cont.2.2.2.continuousOn,
    ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro t θ φ q
    simp only [q, α, Matrix.cons_val]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination Real.sqrt 6 * Real.cos θ * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ
  · simp only [α]
    fun_prop
  · intro q v
    have h : ∀ i : Fin 4, i ≠ 0 → (q + (2 * Real.pi) • e0) i = q i := by
      intro i hi
      have : e0 i = 0 := by fin_cases i <;> first | exact absurd rfl hi | rfl
      rw [Pi.add_apply, Pi.smul_apply, this, smul_zero, add_zero]
    simp only [α]
    rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · intro q u v
    have key : ∀ w a : Fin 4 → ℝ, fderiv ℝ (fun r => α r w) q a =
        -6 * q 3 * a 3 * w 0 + Real.sqrt 6 * a 3 * (q 1 * w 2 - q 2 * w 1)
          + Real.sqrt 6 * q 3 * (a 1 * w 2 - a 2 * w 1) := by
      intro w a
      have p : ∀ i : Fin 4, HasFDerivAt (fun r : Fin 4 → ℝ => r i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) q :=
        fun i => hasFDerivAt_apply i q
      have h := ((((p 3).pow 2).const_mul 3).const_sub 1 |>.mul_const (w 0)).add
        (((p 3).const_mul (Real.sqrt 6)).mul (((p 1).mul_const (w 2)).sub ((p 2).mul_const (w 1))))
      have h' : HasFDerivAt (fun r => α r w) _ q := h
      rw [h'.fderiv]
      simp
      ring
    rw [key, key]
    simp only [dα]
    ring
  · intro q hq u v hu hv hd
    rw [hw q hq u v hu hv]
    have : 0 < 1 + 3 * q 3 ^ 4 := by positivity
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs0.ne') this.ne') hd
  · intro q _
    have : 0 ≤ q 3 ^ 4 := by positivity
    linarith
  · intro q _ hz
    refine ⟨fun v hv _ => ?_, ?_⟩ <;> simp [α, hz, *]
  · intro q _ hz _ v hv _
    simp only [α, hv, mul_zero, zero_add]
    rw [mul_eq_zero, or_iff_right (mul_pos hs0 hz).ne']
    constructor <;> intro h <;> linarith
  · intro q hq hz
    have hG := G_eq (q 3)
    have hA := G_A (q 3)
    rw [abs_of_nonneg hz] at hG hA
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := frame (q 1) (q 2) (q 3) _ _ _ hs hs0
      (inv_pos.mpr (rho_pos (q 3))) hq hG hA
    simp only [dot3, α, dα, f1p, f2p, Matrix.cons_val]
    exact ⟨by ring, by ring, h1, h2, h3, h4, h5, h6⟩
  · intro q hq hz
    have hG := G_eq (q 3)
    have hA := G_A (q 3)
    rw [abs_of_nonpos hz] at hG hA
    have hq' : q 1 * q 1 + q 2 * q 2 + q 3 * q 3 = 1 := hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := frame (q 1) (q 2) (-q 3) _ _ (G (q 3)) hs hs0
      (inv_pos.mpr (rho_pos (q 3))) (by linarith) (by rw [neg_sq]; exact hG) (by rw [neg_sq]; exact hA)
    simp only [dot3, α, dα, f1m, f2m, Matrix.cons_val]
    refine ⟨by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination -h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination -h5
    · refine lt_of_eq_of_lt ?_ h6
      ring
  · intro φ q
    have hr : rho 0 = 1 := by simp [rho]
    have hG : G 0 = 1 := by simp [G, hr]
    have hc := Real.sin_sq_add_cos_sq φ
    constructor <;> ext i <;> fin_cases i <;>
      simp [q, f1p, f2p, f1m, f2m, hG, Real.cos_two_mul, Real.sin_two_mul] <;> grind
  · simp only
    have : ((2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (2 : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    simp
  · have hd : ∀ φ : ℝ, deriv (fun φ : ℝ => Complex.exp ((2 * φ : ℝ) * Complex.I)) φ =
        Complex.exp ((2 * φ : ℝ) * Complex.I) * (2 * Complex.I) := by
      intro φ
      have h1 : HasDerivAt (fun φ : ℝ => (2 * φ : ℝ)) 2 φ := by
        simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
      have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
      simpa using h2.deriv
    have : ∀ φ : ℝ, deriv (fun φ : ℝ => Complex.exp ((2 * φ : ℝ) * Complex.I)) φ /
        (Complex.I * Complex.exp ((2 * φ : ℝ) * Complex.I)) = 2 := by
      intro φ
      rw [hd]
      have := Complex.exp_ne_zero ((2 * φ : ℝ) * Complex.I)
      have := Complex.I_ne_zero
      field_simp
    simp only [this]
    simp
    ring
  · intro n hn
    simpa using hn
