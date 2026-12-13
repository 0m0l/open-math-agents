import OMAStatements.S_mo_468110

/-!
Proof of OMA.S_mo_468110.main (variation of parameters).

Write `c_m = i α^m k`, `g = u ψ`, `T_c(y) = e^{c y} ∫_0^y e^{-c ξ} g(ξ) dξ` (so `T_c' = c T_c + g`), and
`G_n = c_j^n e^{c_j y} + (1/(3k²)) ∑_m α^m c_m^n T_{c_m}`. On `x ≥ 0` the integral equation says
`ψ = G_0`, and `G_n' = G_{n+1} + (1/(3k²)) S_n g` with `S_n = ∑_m α^m c_m^n`. Since
`1 + α + α² = 0` and `α³ = 1`: `S_0 = S_1 = 0`, `S_2 = -3k²`, and `G_3 = (ik)³ G_0`. Hence on
`x > 0`: `ψ' = G_1`, `ψ'' = G_2`, `ψ''' = (ik)³ ψ - u ψ`.
-/

namespace OMA.P_mo_468110

open OMA.S_mo_468110 Complex

lemma alpha_cube : alpha ^ 3 = 1 := by
  unfold alpha
  rw [← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma alpha_ne_one : alpha ≠ 1 := by
  unfold alpha
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h2 : ((1 : ℂ) - 3 * n) * (2 * Real.pi * I) = 0 := by linear_combination 3 * hn
  rcases mul_eq_zero.1 h2 with h | h
  · have h3 : ((1 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by push_cast; linear_combination h
    have h3' : (1 : ℤ) = 3 * n := Int.cast_injective h3
    omega
  · exact hpi h

lemma alpha_sum : 1 + alpha + alpha ^ 2 = 0 := by
  have h : (alpha - 1) * (1 + alpha + alpha ^ 2) = 0 := by
    linear_combination alpha_cube
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) alpha_ne_one
  · exact h

lemma hasDerivAt_cexp_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (c * y)) (c * cexp (c * y)) y := by
  have := (((hasDerivAt_id y).ofReal_comp).const_mul c).cexp
  simpa [mul_comm] using this

/-- `T_c(y) = e^{c y} ∫_0^y e^{-c ξ} g(ξ) dξ`. -/
noncomputable def T (g : ℝ → ℂ) (c : ℂ) (y : ℝ) : ℂ :=
  cexp (c * y) * ∫ ξ in (0 : ℝ)..y, cexp (-(c * ξ)) * g ξ

lemma T_deriv (g : ℝ → ℂ) (hg : Continuous g) (c : ℂ) (y : ℝ) :
    HasDerivAt (T g c) (c * T g c y + g y) y := by
  have hJ := (Continuous.integral_hasStrictDerivAt
    (by fun_prop : Continuous fun ξ : ℝ => cexp (-(c * ξ)) * g ξ) 0 y).hasDerivAt
  have := (hasDerivAt_cexp_mul c y).mul hJ
  refine this.congr_deriv ?_
  unfold T
  have e : cexp (c * y) * cexp (-(c * y)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination g y * e

/-- `G_n`. -/
noncomputable def G (g : ℝ → ℂ) (k : ℂ) (j : ℕ) (n : ℕ) (y : ℝ) : ℂ :=
  (I * alpha ^ j * k) ^ n * cexp (I * alpha ^ j * k * y) +
    1 / (3 * k ^ 2) * ((I * k) ^ n * T g (I * k) y + alpha * (I * alpha * k) ^ n *
      T g (I * alpha * k) y + alpha ^ 2 * (I * alpha ^ 2 * k) ^ n * T g (I * alpha ^ 2 * k) y)

/-- `S_n`. -/
noncomputable def S (k : ℂ) (n : ℕ) : ℂ :=
  (I * k) ^ n + alpha * (I * alpha * k) ^ n + alpha ^ 2 * (I * alpha ^ 2 * k) ^ n

lemma G_deriv (g : ℝ → ℂ) (hg : Continuous g) (k : ℂ) (j n : ℕ) (y : ℝ) :
    HasDerivAt (G g k j n) (G g k j (n + 1) y + 1 / (3 * k ^ 2) * S k n * g y) y := by
  have h := ((hasDerivAt_cexp_mul (I * alpha ^ j * k) y).const_mul ((I * alpha ^ j * k) ^ n)).add
    (((((T_deriv g hg (I * k) y).const_mul ((I * k) ^ n)).add
      ((T_deriv g hg (I * alpha * k) y).const_mul (alpha * (I * alpha * k) ^ n))).add
      ((T_deriv g hg (I * alpha ^ 2 * k) y).const_mul (alpha ^ 2 * (I * alpha ^ 2 * k) ^ n))).const_mul
      (1 / (3 * k ^ 2)))
  refine h.congr_deriv ?_
  unfold G S
  ring

lemma S0 (k : ℂ) : S k 0 = 0 := by
  unfold S; simp only [pow_zero, mul_one]; exact alpha_sum

lemma S1 (k : ℂ) : S k 1 = 0 := by
  unfold S
  have h4 : alpha ^ 4 = alpha := by
    rw [show alpha ^ 4 = alpha ^ 3 * alpha by ring, alpha_cube, one_mul]
  linear_combination (I * k) * alpha_sum + I * k * h4

lemma S2 (k : ℂ) : S k 2 = -3 * k ^ 2 := by
  unfold S
  have h6 : alpha ^ 6 = 1 := by
    rw [show alpha ^ 6 = (alpha ^ 3) ^ 2 by ring, alpha_cube, one_pow]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination (-(k ^ 2)) * alpha_cube + (-(k ^ 2)) * h6 +
    (k ^ 2 * (1 + alpha ^ 3 + alpha ^ 6)) * hI

lemma G3 (g : ℝ → ℂ) (k : ℂ) (j : ℕ) (y : ℝ) : G g k j 3 y = (I * k) ^ 3 * G g k j 0 y := by
  unfold G
  have h3 : alpha ^ 3 = 1 := alpha_cube
  have hj : (alpha ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  have h6 : (alpha ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  rw [show (I * alpha ^ j * k) ^ 3 = (I * k) ^ 3 * (alpha ^ j) ^ 3 by ring, hj,
    show (I * alpha * k) ^ 3 = (I * k) ^ 3 * alpha ^ 3 by ring, h3,
    show (I * alpha ^ 2 * k) ^ 3 = (I * k) ^ 3 * (alpha ^ 2) ^ 3 by ring, h6]
  ring

end OMA.P_mo_468110

open OMA.P_mo_468110 OMA.S_mo_468110 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_468110.main := by
  intro u k j ψ hu hk hψc hint x hx
  set g : ℝ → ℂ := fun ξ => (u ξ : ℂ) * ψ ξ with hgdef
  have hg : Continuous g := by
    have : Continuous fun ξ => ((u ξ : ℝ) : ℂ) := continuous_ofReal.comp hu
    exact this.mul hψc
  have hexp : ∀ (c : ℂ) (y ξ : ℝ), cexp (c * (y - ξ)) = cexp (c * y) * cexp (-(c * ξ)) := by
    intro c y ξ; rw [← Complex.exp_add]; ring_nf
  have hψ : ∀ y : ℝ, 0 ≤ y → ψ y = G g k j 0 y := by
    intro y hy
    rw [hint y hy]
    unfold G T
    simp only [pow_zero, one_mul, mul_one]
    congr 2
    have hc : ∀ c : ℂ, Continuous fun ξ : ℝ => cexp (-(c * ξ)) * g ξ := fun c => by fun_prop
    have hA : Continuous fun ξ : ℝ => cexp (I * k * y) * (cexp (-(I * k * ξ)) * g ξ) := by
      fun_prop
    have hB : Continuous fun ξ : ℝ =>
        alpha * cexp (I * alpha * k * y) * (cexp (-(I * alpha * k * ξ)) * g ξ) := by fun_prop
    have hC : Continuous fun ξ : ℝ =>
        alpha ^ 2 * cexp (I * alpha ^ 2 * k * y) * (cexp (-(I * alpha ^ 2 * k * ξ)) * g ξ) := by
      fun_prop
    rw [intervalIntegral.integral_congr (g := fun ξ : ℝ =>
        cexp (I * k * y) * (cexp (-(I * k * ξ)) * g ξ) +
        alpha * cexp (I * alpha * k * y) * (cexp (-(I * alpha * k * ξ)) * g ξ) +
        alpha ^ 2 * cexp (I * alpha ^ 2 * k * y) * (cexp (-(I * alpha ^ 2 * k * ξ)) * g ξ))
      (fun ξ _ => by
        simp only [hgdef]
        rw [hexp (I * k), hexp (I * alpha * k), hexp (I * alpha ^ 2 * k)]
        ring)]
    rw [intervalIntegral.integral_add (f := fun ξ : ℝ =>
          cexp (I * k * y) * (cexp (-(I * k * ξ)) * g ξ) +
          alpha * cexp (I * alpha * k * y) * (cexp (-(I * alpha * k * ξ)) * g ξ))
        ((hA.add hB).intervalIntegrable _ _) (hC.intervalIntegrable _ _),
      intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hK : 1 / (3 * k ^ 2) * (-3 * k ^ 2) = -1 := by field_simp
  -- first derivative
  have D1 : ∀ y : ℝ, 0 < y → deriv ψ y = G g k j 1 y := by
    intro y hy
    have hev : ψ =ᶠ[nhds y] G g k j 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => hψ z (le_of_lt hz)
    rw [hev.deriv_eq, (G_deriv g hg k j 0 y).deriv, S0]
    ring
  have D2 : ∀ y : ℝ, 0 < y → deriv (deriv ψ) y = G g k j 2 y := by
    intro y hy
    have hev : deriv ψ =ᶠ[nhds y] G g k j 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => D1 z hz
    rw [hev.deriv_eq, (G_deriv g hg k j 1 y).deriv, S1]
    ring
  have hev : deriv (deriv ψ) =ᶠ[nhds x] G g k j 2 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => D2 z hz
  rw [hev.deriv_eq, (G_deriv g hg k j 2 x).deriv, S2, G3, ← hψ x hx.le]
  simp only [hgdef]
  field_simp
  ring
