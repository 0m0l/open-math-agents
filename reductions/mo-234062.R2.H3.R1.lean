import OMAReductions.R_mo_234062_R2

/-!
# mo-234062.R2.H3 (outer single pairs) ⇐ Lemma C, Huber, profile 0.08 + ν′ bound, path cells

Poisson summation (Mathlib) turns the continuum lemmas into positivity of the sampled profiles; path averaging (variance and
Jensen gap) and the profile bounds give `E₁ ≥ 0` and `D_N + Q_τ > 0`, or diagonal dominance. No definitions besides H1–H4:
auxiliary objects are `let`s in the statements of the lemmas that use them. wDB, 8 Dec 2026 (draft).
-/

namespace OMA.R_mo_234062_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ,
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
    let E : ℝ → ℝ := fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
      (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q))
    ∀ u : ℝ, 0 < u →
      let a := 1 / Real.sinh (u / 2)
      let R := Real.sqrt (a ^ 2 + ((k : ℝ) / m) ^ 2)
      |deriv E u - (m : ℝ) / 2 * ((Real.sqrt (1 + a ^ 2) - R) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + ((k : ℝ) / m) ^ 2))))| ≤
          2 / 25 / ((m : ℝ) * R) ∧
        0 ≤ deriv (deriv E) u ∧ deriv (deriv E) u ≤ (m : ℝ) * a ^ 2 * (Real.sqrt (1 + a ^ 2) - R) / (4 * R) + 2 / 25

def H4 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
    (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) →
    let A : ℝ → ℝ := fun u => 1 / Real.sinh (u / 2)
    let R : ℕ → ℝ → ℝ := fun k u => Real.sqrt (A u ^ 2 + ((k : ℝ) / m) ^ 2)
    let Y : ℕ → ℝ → ℝ := fun k u => (m : ℝ) / 2 *
      ((Real.sqrt (1 + A u ^ 2) - R k u) * (1 + A u ^ 2 / (2 * (m : ℝ) * (A u ^ 2 + ((k : ℝ) / m) ^ 2))))
    let e : ℕ → ℝ → ℝ := fun k u => 2 / 25 / ((m : ℝ) * R k u)
    let V : ℕ → ℝ → ℝ := fun k u => (m : ℝ) * A u ^ 2 * (Real.sqrt (1 + A u ^ 2) - R k u) / (4 * R k u) + 2 / 25
    let c : ℝ → ℝ := fun y => ((b - a) * y - 1 + Real.exp (-((b - a) * y))) / 2
    let J : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Y 0 u ^ 2) -
      2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Y k u * e k u + e k u ^ 2)
    let K : ℝ → ℝ := fun u => ((m : ℝ) + 1) * (c ((m : ℝ) / 2) - c (Y 0 u)) - 2 * ∑ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * (((b - a) - (b - a) * Real.exp (-((b - a) * (Y 0 u + e k u)))) / 2 * e k u)
    (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Y k b + e k b)) + 2 <
        ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
    ∃ Vm lo : ℕ → ℝ, (∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → V k u ≤ Vm k ∧ lo k ≤ max 0 (Y k u - e k u)) ∧
      IntervalIntegrable J MeasureTheory.volume a b ∧
      (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J u) / (b - a) ∧
      ∀ u, a < u → u ≤ b →
        (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 < K u

open Real MeasureTheory Filter Asymptotics
open scoped FourierTransform

-- (skipped chunk) 

/-
# POISSON–PD LEMMA (wDB run 12, mo-234062 outer side, wDH9.6 P3/P4)

If `F : ℝ → ℝ` is `C²`, `F 1 = 0`, and `∫₀¹ F(t) cos(ξ t) dt ≥ 0` for every real `ξ` (Lemma C / Huber form), then for every
`m ≥ 1` and every `θ`:  `F 0 + 2 ∑_{k=1}^{m-1} F(k/m) cos(k θ) ≥ 0`.

Proof: Mathlib's Poisson summation `Real.tsum_eq_tsum_fourier_of_rpow_decay` for `f v = G(v) e^{-iθv}`,
`G v = F(min(|v|/m, 1))` (even, continuous, supported in `[-m, m]`): `𝓕 f w = 2m ∫₀¹ F(t) cos(m(2πw+θ)t) dt ≥ 0`, and
`|𝓕 f w| = O(w⁻²)` by two integrations by parts (`F 1 = 0`).
-/

/- ## 1. Two integrations by parts: `|∫₀¹ F cos(ηt)| ≤ K/η²` -/

/- the IBP constant -/

set_option maxHeartbeats 4000000 in
theorem Kc_nonneg :
    let Kc : (ℝ → ℝ) → ℝ := (fun (F : ℝ → ℝ) => |deriv F 0| + |deriv F 1| + ∫ t in (0:ℝ)..1, |deriv (deriv F) t|);
    ∀ (F : ℝ → ℝ), 0 ≤ Kc F := by
  intro Kc
  have h_Kc : Kc = fun (F : ℝ → ℝ) => |deriv F 0| + |deriv F 1| + ∫ t in (0:ℝ)..1, |deriv (deriv F) t| := rfl
  intro F
  simp only [h_Kc]
  have : 0 ≤ ∫ t in (0:ℝ)..1, |deriv (deriv F) t| :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => abs_nonneg _)
  have := abs_nonneg (deriv F 0); have := abs_nonneg (deriv F 1)
  linarith

lemma hasDerivAt_sin_mul (η x : ℝ) : HasDerivAt (fun t => Real.sin (η * t)) (Real.cos (η * x) * η) x := by
  have h := ((hasDerivAt_id x).const_mul η).sin
  simpa using h

lemma hasDerivAt_cos_mul (η x : ℝ) : HasDerivAt (fun t => Real.cos (η * t)) (-Real.sin (η * x) * η) x := by
  have h := ((hasDerivAt_id x).const_mul η).cos
  simpa using h

set_option maxHeartbeats 4000000 in
theorem ibp_cos_bound :
    let Kc : (ℝ → ℝ) → ℝ := (fun (F : ℝ → ℝ) => |deriv F 0| + |deriv F 1| + ∫ t in (0:ℝ)..1, |deriv (deriv F) t|);
    ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0) (η : ℝ) (hη : η ≠ 0), |∫ t in (0:ℝ)..1, F t * Real.cos (η * t)| ≤ Kc F / η ^ 2 := by
  intro Kc
  have h_Kc : Kc = fun (F : ℝ → ℝ) => |deriv F 0| + |deriv F 1| + ∫ t in (0:ℝ)..1, |deriv (deriv F) t| := rfl
  intro F hF hF1 η hη
  have hd1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (deriv F) := ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hF)).2.2
  have hd2 : Differentiable ℝ (deriv F) := h1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv F)) := h1.continuous_deriv (by norm_num)
  have hc1 : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hη2 : 0 < η ^ 2 := by positivity
  -- first IBP: u = F, v = sin(η t)/η
  have hv1 : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => Real.sin (η * t) / η) (Real.cos (η * x)) x := by
    intro x _
    exact ((hasDerivAt_sin_mul η x).div_const η).congr_deriv (by first | (field_simp; done) | (field_simp; ring))
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := F) (u' := deriv F)
    (v := fun t => Real.sin (η * t) / η) (v' := fun t => Real.cos (η * t))
    (fun x _ => (hd1 x).hasDerivAt) hv1 (hc1.intervalIntegrable _ _)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  -- second IBP: u = F', v = -cos(η t)/η²
  have hv2 : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => -Real.cos (η * t) / η ^ 2) (Real.sin (η * x) / η) x := by
    intro x _
    exact (((hasDerivAt_cos_mul η x).neg).div_const (η ^ 2)).congr_deriv
      (by first | (field_simp; done) | (field_simp; ring))
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := deriv F)
    (u' := deriv (deriv F)) (v := fun t => -Real.cos (η * t) / η ^ 2) (v' := fun t => Real.sin (η * t) / η)
    (fun x _ => (hd2 x).hasDerivAt) hv2 (hc2.intervalIntegrable _ _)
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const η).intervalIntegrable _ _)
  beta_reduce at e1 e2
  have hB : |∫ t in (0:ℝ)..1, deriv (deriv F) t * (-Real.cos (η * t) / η ^ 2)| ≤
      (∫ t in (0:ℝ)..1, |deriv (deriv F) t|) / η ^ 2 := by
    calc |∫ t in (0:ℝ)..1, deriv (deriv F) t * (-Real.cos (η * t) / η ^ 2)|
        ≤ ∫ t in (0:ℝ)..1, |deriv (deriv F) t * (-Real.cos (η * t) / η ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (0:ℝ)..1, |deriv (deriv F) t| / η ^ 2 := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (continuous_abs.comp (hc2.mul ((Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).neg.div_const _))).intervalIntegrable _ _
          · exact (continuous_abs.comp hc2).div_const _ |>.intervalIntegrable _ _
          · intro t _
            rw [abs_mul, abs_div, abs_neg, abs_of_pos hη2]
            have hc : |Real.cos (η * t)| ≤ 1 := Real.abs_cos_le_one _
            have h0 : 0 ≤ |deriv (deriv F) t| := abs_nonneg _
            calc |deriv (deriv F) t| * (|Real.cos (η * t)| / η ^ 2)
                ≤ |deriv (deriv F) t| * (1 / η ^ 2) := by
                  apply mul_le_mul_of_nonneg_left _ h0
                  exact div_le_div_of_nonneg_right hc hη2.le
              _ = |deriv (deriv F) t| / η ^ 2 := by ring
      _ = (∫ t in (0:ℝ)..1, |deriv (deriv F) t|) / η ^ 2 := intervalIntegral.integral_div _ _
  set B := ∫ t in (0:ℝ)..1, deriv (deriv F) t * (-Real.cos (η * t) / η ^ 2) with hBdef
  set X := deriv F 1 * (-Real.cos (η * 1) / η ^ 2) with hX
  set Y := deriv F 0 * (-Real.cos (η * 0) / η ^ 2) with hY
  have hI : ∫ t in (0:ℝ)..1, F t * Real.cos (η * t) = -(X - Y - B) := by
    rw [e1, e2, hF1]
    simp only [zero_mul, mul_zero, Real.sin_zero, zero_div, sub_zero, zero_sub]
  have tX : |X| ≤ |deriv F 1| / η ^ 2 := by
    rw [hX, abs_mul, abs_div, abs_neg, abs_of_pos hη2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hη2.le
  have tY : |Y| ≤ |deriv F 0| / η ^ 2 := by
    rw [hY, abs_mul, abs_div, abs_neg, abs_of_pos hη2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hη2.le
  rw [hI, abs_neg]
  have aX := abs_le.mp tX
  have aY := abs_le.mp tY
  have aB := abs_le.mp hB
  simp only [h_Kc]
  rw [add_div, add_div]
  exact abs_le.mpr ⟨by linarith [aX.1, aY.2, aB.2], by linarith [aX.2, aY.1, aB.1]⟩

/- ## 2. Even sums over `ℤ` -/

theorem sum_Ioo_even (φ : ℤ → ℝ) (hφ : ∀ n, φ (-n) = φ n) :
    ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Ioo (-(M:ℤ)) M, φ n = φ 0 + 2 * ∑ k ∈ Finset.Ico 1 M, φ k := by
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      have : Finset.Ioo (-((0 + 1 : ℕ) : ℤ)) ((0 + 1 : ℕ) : ℤ) = {0} := by
        ext n; simp only [Finset.mem_Ioo, Finset.mem_singleton]; push_cast; omega
      rw [this]; simp
    · have hset : Finset.Ioo (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (M : ℤ) (insert (-(M : ℤ)) (Finset.Ioo (-(M:ℤ)) M)) := by
        ext n; simp only [Finset.mem_Ioo, Finset.mem_insert]; push_cast; omega
      have hnot1 : (M : ℤ) ∉ insert (-(M : ℤ)) (Finset.Ioo (-(M:ℤ)) M) := by
        simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
      have hnot2 : -(M : ℤ) ∉ Finset.Ioo (-(M:ℤ)) M := by
        simp only [Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih hpos, hφ,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ M)]
      push_cast; ring

/- ## 3. The even compactly supported extension and its Fourier transform -/

/- `G m F v = F(min(|v|/m, 1))` -/

set_option maxHeartbeats 4000000 in
theorem Gx_cont :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    ∀ {m : ℝ} {F : ℝ → ℝ} (hF : Continuous F), Continuous (Gx m F) := by
  intro Gx
  intro m F hF
  exact (hF.comp ((continuous_abs.div_const m).min continuous_const))

set_option maxHeartbeats 4000000 in
theorem Gx_zero :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) {v : ℝ} (hv : m ≤ |v|), Gx m F v = 0 := by
  intro Gx
  have h_Gx : Gx = fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1) := rfl
  intro m hm F hF1 v hv
  simp only [h_Gx]
  have : 1 ≤ |v| / m := by rw [le_div_iff₀ hm]; linarith
  rw [min_eq_right this, hF1]

set_option maxHeartbeats 4000000 in
theorem Gx_neg :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    ∀ (m : ℝ) (F : ℝ → ℝ) (v : ℝ), Gx m F (-v) = Gx m F v := by
  intro Gx
  have h_Gx : Gx = fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1) := rfl
  intro m F v
  simp only [h_Gx]; rw [abs_neg]

set_option maxHeartbeats 4000000 in
theorem Gx_on :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    ∀ {m : ℝ} (hm : 0 < m) (F : ℝ → ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ m), Gx m F v = F (v / m) := by
  intro Gx
  have h_Gx : Gx = fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1) := rfl
  intro m hm F v h0 h1
  simp only [h_Gx]
  have : v / m ≤ 1 := by rw [div_le_one hm]; exact h1
  rw [abs_of_nonneg h0, min_eq_left this]

/- Fourier integral of an even, continuous, compactly supported real function. -/

theorem four_even (h : ℝ → ℝ) (M : ℝ) (hM : 0 < M) (hc : Continuous h) (hsupp : ∀ v, M ≤ |v| → h v = 0)
    (heven : ∀ v, h (-v) = h v) (α : ℝ) :
    ∫ v, (h v : ℂ) * Complex.exp (((-(α * v) : ℝ) : ℂ) * Complex.I) =
      ((2 * ∫ v in (0:ℝ)..M, h v * Real.cos (α * v) : ℝ) : ℂ) := by
  set k : ℝ → ℂ := fun v => (h v : ℂ) * Complex.exp (((-(α * v) : ℝ) : ℂ) * Complex.I) with hk
  have hkc : Continuous k := by
    rw [hk]
    exact (Complex.continuous_ofReal.comp hc).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).neg).mul continuous_const))
  -- reduce to the interval [-M, M]
  have hfull : ∫ v, k v = ∫ v in (-M)..M, k v := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro v hv
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    have : M ≤ |v| := by
      rcases hv with hv | hv
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hk, hsupp v this]
  -- expand the exponential
  have hexp : ∀ v, k v = ((h v * Real.cos (α * v) : ℝ) : ℂ) - ((h v * Real.sin (α * v) : ℝ) : ℂ) * Complex.I := by
    intro v
    simp only [hk]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos_c : Continuous (fun v => h v * Real.cos (α * v)) :=
    hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsin_c : Continuous (fun v => h v * Real.sin (α * v)) :=
    hc.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ v in (-M)..M, k v =
      ((∫ v in (-M)..M, h v * Real.cos (α * v) : ℝ) : ℂ) - ((∫ v in (-M)..M, h v * Real.sin (α * v) : ℝ) : ℂ) * Complex.I := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    · exact (Complex.continuous_ofReal.comp hcos_c).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp hsin_c).mul continuous_const).intervalIntegrable _ _
  -- odd part vanishes
  have hodd : ∫ v in (-M)..M, h v * Real.sin (α * v) = 0 := by
    have hr := intervalIntegral.integral_comp_neg (a := -M) (b := M) (fun v => h v * Real.sin (α * v))
    simp only [neg_neg] at hr
    have hneg : (fun v => h (-v) * Real.sin (α * -v)) = fun v => -(h v * Real.sin (α * v)) := by
      funext v; rw [heven, mul_neg, Real.sin_neg]; ring
    rw [hneg, intervalIntegral.integral_neg] at hr
    linarith
  -- even part doubles
  have heven_int : ∫ v in (-M)..M, h v * Real.cos (α * v) = 2 * ∫ v in (0:ℝ)..M, h v * Real.cos (α * v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := -M) (b := 0) (c := M)
      (hcos_c.intervalIntegrable _ _) (hcos_c.intervalIntegrable _ _)]
    have hr := intervalIntegral.integral_comp_neg (a := 0) (b := M) (fun v => h v * Real.cos (α * v))
    simp only [neg_zero] at hr
    have hneg : (fun v => h (-v) * Real.cos (α * -v)) = fun v => h v * Real.cos (α * v) := by
      funext v; rw [heven, mul_neg, Real.cos_neg]
    rw [hneg] at hr
    rw [← hr]; ring
  rw [hfull, hsplit, hodd, heven_int]; simp

/- the Fourier transform at `w` of `f v = G(v) e^{-iθv}` -/

set_option maxHeartbeats 4000000 in
theorem four_Gx :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    ∀ (F : ℝ → ℝ) (hFc : Continuous F) (hF1 : F 1 = 0) (m : ℝ) (hm : 0 < m) (θ w : ℝ), 𝓕 (fun v : ℝ => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I)) w =
          ((2 * m * ∫ t in (0:ℝ)..1, F t * Real.cos (((2 * π * w + θ) * m) * t) : ℝ) : ℂ) := by
  intro Gx
  have Gx_cont : ∀ {m : ℝ} {F : ℝ → ℝ} (hF : Continuous F), Continuous (Gx m F) := @Gx_cont
  have Gx_zero : ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) {v : ℝ} (hv : m ≤ |v|), Gx m F v = 0 := @Gx_zero
  have Gx_neg : ∀ (m : ℝ) (F : ℝ → ℝ) (v : ℝ), Gx m F (-v) = Gx m F v := @Gx_neg
  have Gx_on : ∀ {m : ℝ} (hm : 0 < m) (F : ℝ → ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ m), Gx m F v = F (v / m) := @Gx_on
  intro F hFc hF1 m hm θ w
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) •
      ((Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I)) =
      (Gx m F v : ℂ) * Complex.exp (((-((2 * π * w + θ) * v) : ℝ) : ℂ) * Complex.I) := by
    intro v
    rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hpt]
  rw [four_even (Gx m F) m hm (Gx_cont hFc) (fun v hv => Gx_zero hm hF1 hv) (Gx_neg m F)]
  congr 1
  -- ∫₀^m G(v) cos(αv) = m ∫₀¹ F(t) cos(αm t)
  have hon : ∫ v in (0:ℝ)..m, Gx m F v * Real.cos ((2 * π * w + θ) * v) =
      ∫ v in (0:ℝ)..m, F (v / m) * Real.cos ((2 * π * w + θ) * v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hm.le] at hv
    simp only [Gx_on hm F hv.1 hv.2]
  have hcv := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun v => F (v / m) * Real.cos ((2 * π * w + θ) * v)) (ne_of_gt hm)
  simp only [mul_zero, mul_one] at hcv
  have hsimp : (fun x => F (m * x / m) * Real.cos ((2 * π * w + θ) * (m * x))) =
      fun t => F t * Real.cos (((2 * π * w + θ) * m) * t) := by
    funext x; rw [mul_div_cancel_left₀ x (ne_of_gt hm)]; ring_nf
  rw [hsimp] at hcv
  have hm0 : m ≠ 0 := ne_of_gt hm
  rw [hon, hcv, smul_eq_mul, ← mul_assoc, mul_assoc 2 m, mul_inv_cancel₀ hm0, mul_one]

/- ## 4. Decay and Poisson summation -/

/- the Poisson input function `f v = G(v) e^{-iθv}` -/

set_option maxHeartbeats 4000000 in
theorem fP_cont :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    let fP : (ℝ) → (ℝ → ℝ) → (ℝ) → (ℝ) → ℂ := (fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I));
    ∀ {m : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (θ : ℝ), Continuous (fP m F θ) := by
  intro Gx fP
  have h_fP : fP = fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I) := rfl
  have Gx_cont : ∀ {m : ℝ} {F : ℝ → ℝ} (hF : Continuous F), Continuous (Gx m F) := @Gx_cont
  intro m F hF θ
  simp only [h_fP]
  exact (Complex.continuous_ofReal.comp (Gx_cont hF)).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).neg).mul continuous_const))

set_option maxHeartbeats 4000000 in
theorem fP_zero :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    let fP : (ℝ) → (ℝ → ℝ) → (ℝ) → (ℝ) → ℂ := (fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I));
    ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) (θ : ℝ) {v : ℝ} (hv : m ≤ |v|), fP m F θ v = 0 := by
  intro Gx fP
  have h_fP : fP = fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I) := rfl
  have Gx_zero : ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) {v : ℝ} (hv : m ≤ |v|), Gx m F v = 0 := @Gx_zero
  intro m hm F hF1 θ v hv
  simp only [h_fP]; rw [Gx_zero hm hF1 hv]; simp

lemma cocompact_abs_ge (R : ℝ) : ∀ᶠ x in cocompact ℝ, R ≤ |x| := by
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Set.Icc (-R) R, isCompact_Icc, fun x hx => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [Set.mem_setOf_eq]
  rcases hx with hx | hx
  · have := neg_le_abs x; linarith
  · have := le_abs_self x; linarith

set_option maxHeartbeats 4000000 in
theorem fP_decay :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    let fP : (ℝ) → (ℝ → ℝ) → (ℝ) → (ℝ) → ℂ := (fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I));
    ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) (θ : ℝ), fP m F θ =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  intro Gx fP
  have fP_zero : ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) (θ : ℝ) {v : ℝ} (hv : m ≤ |v|), fP m F θ v = 0 := @fP_zero
  intro m hm F hF1 θ
  apply IsBigO.of_bound 0
  filter_upwards [cocompact_abs_ge m] with x hx
  rw [fP_zero hm hF1 θ hx]; simp

lemma rpow_neg_two_abs {w : ℝ} (hw : w ≠ 0) : |w| ^ (-(2:ℝ)) = 1 / w ^ 2 := by
  rw [Real.rpow_neg (abs_nonneg w), Real.rpow_two, sq_abs, one_div]

set_option maxHeartbeats 4000000 in
theorem fourier_decay :
    let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1));
    let fP : (ℝ) → (ℝ → ℝ) → (ℝ) → (ℝ) → ℂ := (fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I));
    ∀ {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0) {m : ℝ} (hm : 0 < m) (θ : ℝ), 𝓕 (fP m F θ) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  intro Gx fP
  let Kc : (ℝ → ℝ) → ℝ := (fun (F : ℝ → ℝ) => |deriv F 0| + |deriv F 1| + ∫ t in (0:ℝ)..1, |deriv (deriv F) t|)
  have Kc_nonneg : ∀ (F : ℝ → ℝ), 0 ≤ Kc F := @Kc_nonneg
  have ibp_cos_bound : ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0) (η : ℝ) (hη : η ≠ 0), |∫ t in (0:ℝ)..1, F t * Real.cos (η * t)| ≤ Kc F / η ^ 2 := @ibp_cos_bound
  have four_Gx : ∀ (F : ℝ → ℝ) (hFc : Continuous F) (hF1 : F 1 = 0) (m : ℝ) (hm : 0 < m) (θ w : ℝ), 𝓕 (fun v : ℝ => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I)) w =
          ((2 * m * ∫ t in (0:ℝ)..1, F t * Real.cos (((2 * π * w + θ) * m) * t) : ℝ) : ℂ) := @four_Gx
  intro F hF hF1 m hm θ
  have hFc : Continuous F := hF.continuous
  apply IsBigO.of_bound (2 * Kc F / (m * π ^ 2))
  filter_upwards [cocompact_abs_ge (max 1 (|θ| / π))] with w hw
  have hw1 : 1 ≤ |w| := le_trans (le_max_left _ _) hw
  have hw0 : w ≠ 0 := by intro h; rw [h, abs_zero] at hw1; linarith
  have hwθ : |θ| ≤ π * |w| := by
    have := le_trans (le_max_right _ _) hw
    rw [div_le_iff₀ pi_pos] at this; linarith
  have hlow : π * |w| ≤ |2 * π * w + θ| := by
    have h1 : |2 * π * w| = 2 * π * |w| := by rw [abs_mul, abs_of_pos (by positivity)]
    have h2 := abs_sub_abs_le_abs_sub (2 * π * w) (-θ)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith
  have hpw : 0 < π * |w| := mul_pos pi_pos (by linarith)
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hα : 2 * π * w + θ ≠ 0 := by
    intro h; rw [h, abs_zero] at hlow; linarith
  have hη : (2 * π * w + θ) * m ≠ 0 := mul_ne_zero hα (ne_of_gt hm)
  have unfoldF : (𝓕 (fP m F θ)) w = 𝓕 (fun v : ℝ => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I)) w := rfl
  rw [unfoldF, four_Gx F hFc hF1 m hm θ w, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) _), rpow_neg_two_abs hw0]
  have hb := ibp_cos_bound F hF hF1 _ hη
  have hK := Kc_nonneg F
  rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * m)]
  have hsq : (π * |w|) ^ 2 ≤ (2 * π * w + θ) ^ 2 := by
    rw [← sq_abs (2 * π * w + θ)]; exact pow_le_pow_left₀ hpw.le hlow 2
  have hη2 : ((2 * π * w + θ) * m) ^ 2 = (2 * π * w + θ) ^ 2 * m ^ 2 := by ring
  have hden : 0 < (π * |w|) ^ 2 * m ^ 2 := mul_pos (pow_pos hpw 2) (pow_pos hm 2)
  calc 2 * m * |∫ t in (0:ℝ)..1, F t * Real.cos ((2 * π * w + θ) * m * t)|
      ≤ 2 * m * (Kc F / ((2 * π * w + θ) * m) ^ 2) := mul_le_mul_of_nonneg_left hb (by linarith)
    _ ≤ 2 * m * (Kc F / ((π * |w|) ^ 2 * m ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [hη2]
        apply div_le_div_of_nonneg_left hK hden
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 2 * Kc F / (m * π ^ 2) * (1 / w ^ 2) := by
        rw [mul_pow, sq_abs]; first | (field_simp; done) | (field_simp; ring)

/- ## 5. THE POISSON–PD LEMMA -/

set_option maxHeartbeats 4000000 in
theorem poisson_pd :
    ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0)
        (hpos : ∀ ξ : ℝ, 0 ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t)) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ), 0 ≤ F 0 + 2 * ∑ k ∈ Finset.Ico 1 m, F (k / m) * Real.cos (k * θ) := by
  let Gx : (ℝ) → (ℝ → ℝ) → (ℝ) → ℝ := (fun (m : ℝ) (F : ℝ → ℝ) (v : ℝ) => F (min (|v| / m) 1))
  let fP : (ℝ) → (ℝ → ℝ) → (ℝ) → (ℝ) → ℂ := (fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I))
  have h_fP : fP = fun (m : ℝ) (F : ℝ → ℝ) (θ : ℝ) (v : ℝ) => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I) := rfl
  have Gx_neg : ∀ (m : ℝ) (F : ℝ → ℝ) (v : ℝ), Gx m F (-v) = Gx m F v := @Gx_neg
  have Gx_on : ∀ {m : ℝ} (hm : 0 < m) (F : ℝ → ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ m), Gx m F v = F (v / m) := @Gx_on
  have four_Gx : ∀ (F : ℝ → ℝ) (hFc : Continuous F) (hF1 : F 1 = 0) (m : ℝ) (hm : 0 < m) (θ w : ℝ), 𝓕 (fun v : ℝ => (Gx m F v : ℂ) * Complex.exp (((-(θ * v) : ℝ) : ℂ) * Complex.I)) w =
          ((2 * m * ∫ t in (0:ℝ)..1, F t * Real.cos (((2 * π * w + θ) * m) * t) : ℝ) : ℂ) := @four_Gx
  have fP_cont : ∀ {m : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (θ : ℝ), Continuous (fP m F θ) := @fP_cont
  have fP_zero : ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) (θ : ℝ) {v : ℝ} (hv : m ≤ |v|), fP m F θ v = 0 := @fP_zero
  have fP_decay : ∀ {m : ℝ} (hm : 0 < m) {F : ℝ → ℝ} (hF1 : F 1 = 0) (θ : ℝ), fP m F θ =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := @fP_decay
  have fourier_decay : ∀ {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0) {m : ℝ} (hm : 0 < m) (θ : ℝ), 𝓕 (fP m F θ) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := @fourier_decay
  intro F hF hF1 hpos m hm θ
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hFc : Continuous F := hF.continuous
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (fP_cont (m := (m:ℝ)) hFc θ) (b := 2) (by norm_num)
    (fP_decay hmR hF1 θ) (fourier_decay hF hF1 hmR θ) 0
  simp only [zero_add] at hP
  have h1 : ∀ n : ℤ, fourier n (((0:ℝ)) : UnitAddCircle) = 1 := by
    intro n; rw [fourier_coe_apply]; simp
  simp only [h1, mul_one] at hP
  -- right side: a sum of nonnegative reals
  set r : ℤ → ℝ := fun n => 2 * m * ∫ t in (0:ℝ)..1, F t * Real.cos (((2 * π * n + θ) * m) * t) with hr
  have hR : ∀ n : ℤ, 𝓕 (fP m F θ) n = ((r n : ℝ) : ℂ) := fun n => four_Gx F hFc hF1 m hmR θ n
  have hRs : (∑' n : ℤ, 𝓕 (fP m F θ) n) = ((∑' n : ℤ, r n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr hR
  have hnn : 0 ≤ ∑' n : ℤ, r n := tsum_nonneg (fun n => mul_nonneg (by positivity) (hpos _))
  -- left side: a finite sum
  have hL : ∑' n : ℤ, fP m F θ n = ∑ n ∈ Finset.Ioo (-(m:ℤ)) m, fP m F θ n := by
    apply tsum_eq_sum
    intro n hn
    apply fP_zero hmR hF1
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hn
    have hz : (m:ℤ) ≤ |n| := by
      rcases hn with hn | hn
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hn)
    have : ((m:ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := Int.cast_le.mpr hz
    simpa [Int.cast_abs] using this
  rw [hL, hRs] at hP
  have hre := congrArg Complex.re hP
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  have hterm : ∀ n : ℤ, (fP m F θ n).re = Gx m F n * Real.cos (θ * n) := by
    intro n
    simp only [h_fP]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp only [hterm] at hre
  -- even sum
  have hev := sum_Ioo_even (fun n : ℤ => Gx m F n * Real.cos (θ * n))
    (fun n => by simp only [Int.cast_neg, Gx_neg, mul_neg, Real.cos_neg]) m hm
  beta_reduce at hev
  rw [hev] at hre
  have hG0 : Gx m F 0 = F 0 := by
    rw [Gx_on hmR F le_rfl hmR.le, zero_div]
  have hGk : ∀ k ∈ Finset.Ico 1 m, Gx m F ((k:ℤ):ℝ) * Real.cos (θ * ((k:ℤ):ℝ)) = F (k / m) * Real.cos (k * θ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Int.cast_natCast, Gx_on hmR F (Nat.cast_nonneg k) (by exact_mod_cast hk.2.le), mul_comm θ]
  rw [Finset.sum_congr rfl hGk] at hre
  simp only [Int.cast_zero, mul_zero, Real.cos_zero, mul_one, hG0] at hre
  linarith

/- ## 6. P3 instance: Lemma C ⇒ the continuum part of `E₁` is nonnegative
Read-only verbatim copy of wDG's definitions (`.oma/scratch/wDG/r8/lean/LemmaC_stmt.lean`, namespace `WDG234LC`). -/

/- actual outer profile `g(t) = (√(1+a²) − √(a²+t²)) (1 + a²/(2 m (a²+t²)))` -/

/- `F(t) = (1 − (m/(m+1)) t) g(t)²` -/

/- cosine form of Lemma C at one `(m, a, ξ)` -/

/- LEMMA C (τ → 0), outer regime `a·m ≥ L0(m)`, every real `ξ` -/

set_option maxHeartbeats 4000000 in
theorem gprof_contDiff :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => gprof m a t) := by
  intro gprof
  have h_gprof : gprof = fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) := rfl
  intro m hm a ha
  have hq : ContDiff ℝ 2 (fun t : ℝ => a ^ 2 + t ^ 2) := by fun_prop
  have hpos : ∀ t : ℝ, a ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
  have hs : ContDiff ℝ 2 (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) := hq.sqrt hpos
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ContDiff ℝ 2 (fun t : ℝ => a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + t ^ 2))) :=
    contDiff_const.div (contDiff_const.mul hq) (fun t => mul_ne_zero (mul_ne_zero two_ne_zero hmR) (hpos t))
  simp only [h_gprof]
  exact (contDiff_const.sub hs).mul (contDiff_const.add hd)

set_option maxHeartbeats 4000000 in
theorem Fprof_contDiff :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => Fprof m a t) := by
  intro gprof Fprof
  have h_Fprof : Fprof = fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2 := rfl
  have gprof_contDiff : ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => gprof m a t) := @gprof_contDiff
  intro m hm a ha
  simp only [h_Fprof]
  exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul ((gprof_contDiff m hm a ha).pow 2)

set_option maxHeartbeats 4000000 in
theorem gprof_one :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := by
  intro gprof
  have h_gprof : gprof = fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) := rfl
  intro m a
  simp only [h_gprof]; rw [one_pow, add_comm (a ^ 2) 1, sub_self, zero_mul]

set_option maxHeartbeats 4000000 in
theorem Fprof_one :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    ∀ (m : ℕ) (a : ℝ), Fprof m a 1 = 0 := by
  intro gprof Fprof
  have h_Fprof : Fprof = fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2 := rfl
  have gprof_one : ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := @gprof_one
  intro m a
  simp only [h_Fprof]; rw [gprof_one]; ring

/- **P3 (cosine form)**: Lemma C ⇒ `F(0) + 2 Σ_{k<m} F(k/m) cos kθ ≥ 0` for the actual outer profile. -/

set_option maxHeartbeats 4000000 in
theorem E1cont_pos :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    ∀ (hC : LemmaC) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), 0 ≤ Fprof m a 0 + 2 * ∑ k ∈ Finset.Ico 1 m, Fprof m a (k / m) * Real.cos (k * θ) := by
  intro gprof Fprof LemmaCcos LemmaC
  have poisson_pd : ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0)
        (hpos : ∀ ξ : ℝ, 0 ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t)) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ), 0 ≤ F 0 + 2 * ∑ k ∈ Finset.Ico 1 m, F (k / m) * Real.cos (k * θ) := @poisson_pd
  have Fprof_contDiff : ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => Fprof m a t) := @Fprof_contDiff
  have Fprof_one : ∀ (m : ℕ) (a : ℝ), Fprof m a 1 = 0 := @Fprof_one
  intro hC m hm a ha hL θ
  exact (poisson_pd (fun t => Fprof m a t) (Fprof_contDiff m (by omega) a ha) (Fprof_one m a)
    (fun ξ => hC m hm a ha hL ξ) m (by omega) θ)

/- **P3 (E₁ form)**, `N = m + 1`, `Ỹ_k = (m/2) g(k/m)`:
`N Ỹ_0² + 2 Σ_{k=1}^{m} (N − k) Ỹ_k² cos kθ ≥ 0`. -/

set_option maxHeartbeats 4000000 in
theorem E1cont_form :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    ∀ (hC : LemmaC) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * (((m : ℝ) / 2) * gprof m a 0) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * ((((m : ℝ) / 2) * gprof m a (k / m)) ^ 2 * Real.cos (k * θ)) := by
  intro gprof Fprof LemmaCcos LemmaC
  have h_Fprof : Fprof = fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2 := rfl
  have gprof_one : ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := @gprof_one
  have E1cont_pos : ∀ (hC : LemmaC) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), 0 ≤ Fprof m a 0 + 2 * ∑ k ∈ Finset.Ico 1 m, Fprof m a (k / m) * Real.cos (k * θ) := @E1cont_pos
  intro hC m hm a ha hL θ
  have h := E1cont_pos hC m hm a ha hL θ
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm0 : (m:ℝ) ≠ 0 := ne_of_gt hmR
  have hc : 0 ≤ ((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 := by positivity
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
  have hlast : ((m : ℝ) + 1 - (m : ℕ)) * ((((m : ℝ) / 2) * gprof m a ((m : ℕ) / m)) ^ 2 * Real.cos ((m : ℕ) * θ)) = 0 := by
    rw [div_self hm0, gprof_one]; ring
  rw [hlast, add_zero]
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((((m : ℝ) / 2) * gprof m a (k / m)) ^ 2 * Real.cos (k * θ)) =
        ((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 * (Fprof m a (k / m) * Real.cos (k * θ)) := by
    intro k _
    simp only [h_Fprof]
    have hm1 : (m:ℝ) + 1 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h0 : ((m : ℝ) + 1) * (((m : ℝ) / 2) * gprof m a 0) ^ 2 = ((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 * Fprof m a 0 := by
    simp only [h_Fprof]; ring
  rw [h0]
  have := mul_nonneg hc h
  have e : ((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 * (Fprof m a 0 + 2 * ∑ k ∈ Finset.Ico 1 m, Fprof m a (k / m) * Real.cos (k * θ)) =
      ((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 * Fprof m a 0 +
        2 * (((m:ℝ) + 1) * ((m:ℝ) / 2) ^ 2 * ∑ k ∈ Finset.Ico 1 m, Fprof m a (k / m) * Real.cos (k * θ)) := by ring
  linarith

/- ## 7. P4: layer cake + Huber ⇒ the continuum part of `Q_τ` is nonnegative
Read-only verbatim copy of wDH's definitions (`.oma/scratch/wDH/lean/Huber_stmt.lean`, namespace `WDH234H`). -/

/- actual outer profile (identical to `gprof`) -/

/- Huber function `h_z(y)` -/

/- Huber profile `F_z(t) = (1 − (m/(m+1)) t) h_z(g(t))` -/

/- cosine form at one `(m, a, z, ξ)` -/

/- HUBER LEMMA, outer regime, every level `z ∈ (0, g(0)]`, every real `ξ` -/

set_option maxHeartbeats 4000000 in
theorem gprof_HG :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    gprofH = gprof := by
  intro gprof gprofH
  exact (rfl)

/- (copied from wDG's `gprof_anti`, LemmaC_stmt.lean) -/

set_option maxHeartbeats 4000000 in
theorem gprof_anti :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    ∀ {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1), 0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := by
  intro gprof
  have h_gprof : gprof = fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) := rfl
  intro m hm a ha s u hs hsu hu
  simp only [h_gprof]
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : s ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hU1 : Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (a ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hU2 : Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hUu : 0 ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) := by linarith
  have hUle : Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2) := by
    linarith
  have hs0 : 0 < a ^ 2 + s ^ 2 := by positivity
  have hVle : a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) ≤ a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + s ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hVu : 0 ≤ 1 + a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) := by positivity
  refine ⟨mul_nonneg hUu hVu, ?_⟩
  apply mul_le_mul hUle (by linarith) hVu (by linarith)

set_option maxHeartbeats 4000000 in
theorem hub_eq :
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    ∀ (z y : ℝ), hub z y = min y z * y - (min y z) ^ 2 / 2 := by
  intro hub
  have h_hub : hub = fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2 := rfl
  intro z y
  simp only [h_hub]
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (le_of_lt (not_le.mp h))]

set_option maxHeartbeats 4000000 in
theorem hub_cont2 :
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    Continuous (fun p : ℝ × ℝ => hub p.1 p.2) := by
  intro hub
  have hub_eq : ∀ (z y : ℝ), hub z y = min y z * y - (min y z) ^ 2 / 2 := @hub_eq
  simp_rw [hub_eq]
  fun_prop

set_option maxHeartbeats 4000000 in
theorem hub_low :
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    ∀ {z y : ℝ} (h : z ≤ y), hub z y = z * y - z ^ 2 / 2 := by
  intro hub
  have hub_eq : ∀ (z y : ℝ), hub z y = min y z * y - (min y z) ^ 2 / 2 := @hub_eq
  intro z y h
  rw [hub_eq, min_eq_right h]

set_option maxHeartbeats 4000000 in
theorem hub_high :
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    ∀ {z y : ℝ} (h : y ≤ z), hub z y = y ^ 2 / 2 := by
  intro hub
  have hub_eq : ∀ (z y : ℝ), hub z y = min y z * y - (min y z) ^ 2 / 2 := @hub_eq
  intro z y h
  rw [hub_eq, min_eq_left h]; ring

/- `ψ_s(y) = (s y − 1 + e^{−s y}) / s²` -/

lemma hasDerivAt_expneg (s z : ℝ) : HasDerivAt (fun x => Real.exp (-(s * x))) (-s * Real.exp (-(s * z))) z := by
  exact (((hasDerivAt_id' z).const_mul s).neg.exp).congr_deriv
    (by first | (simp only [Pi.neg_apply]; ring) | (simp; done) | (simp; ring))

/- LAYER CAKE: `ψ_s(y) = e^{−s g0} h_{g0}(y) + ∫₀^{g0} s e^{−s z} h_z(y) dz` for `0 ≤ y ≤ g0`. -/

set_option maxHeartbeats 4000000 in
theorem layer_cake :
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let psi : (ℝ) → (ℝ) → ℝ := (fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2);
    ∀ (s : ℝ) (hs : 0 < s) (g0 y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ g0), psi s y = Real.exp (-(s * g0)) * hub g0 y +
          ∫ z in (0:ℝ)..g0, s * Real.exp (-(s * z)) * hub z y := by
  intro hub psi
  have h_psi : psi = fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2 := rfl
  have hub_cont2 : Continuous (fun p : ℝ × ℝ => hub p.1 p.2) := @hub_cont2
  have hub_low : ∀ {z y : ℝ} (h : z ≤ y), hub z y = z * y - z ^ 2 / 2 := @hub_low
  have hub_high : ∀ {z y : ℝ} (h : y ≤ z), hub z y = y ^ 2 / 2 := @hub_high
  intro s hs g0 y hy0 hy
  have hc : Continuous (fun z => s * Real.exp (-(s * z)) * hub z y) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
      (hub_cont2.comp (continuous_id.prodMk continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := y) (c := g0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ z in (0:ℝ)..y, s * Real.exp (-(s * z)) * hub z y =
      ∫ z in (0:ℝ)..y, s * Real.exp (-(s * z)) * (z * y - z ^ 2 / 2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hy0] at hz
    simp only [hub_low hz.2]
  have h2 : ∫ z in y..g0, s * Real.exp (-(s * z)) * hub z y =
      ∫ z in y..g0, s * Real.exp (-(s * z)) * (y ^ 2 / 2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hy] at hz
    simp only [hub_high hz.1]
  -- antiderivatives
  set E : ℝ → ℝ := fun z => Real.exp (-(s * z)) with hE
  have hEd : ∀ z, HasDerivAt E (-s * E z) z := fun z => hasDerivAt_expneg s z
  have hΦ1 : ∀ z ∈ Set.uIcc (0:ℝ) y, HasDerivAt
      (fun z => -E z * (z * y - z ^ 2 / 2) - E z * (y - z) / s + E z / s ^ 2)
      (s * Real.exp (-(s * z)) * (z * y - z ^ 2 / 2)) z := by
    intro z _
    have hp : HasDerivAt (fun z : ℝ => z * y - z ^ 2 / 2) (y - z) z :=
      (((hasDerivAt_id' z).mul_const y).sub ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv
        (by first | (norm_num; done) | (norm_num; ring))
    have hq : HasDerivAt (fun z : ℝ => y - z) (-1) z :=
      ((hasDerivAt_const z y).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hs0 : s ≠ 0 := ne_of_gt hs
    exact ((((hEd z).neg).mul hp).sub (((hEd z).mul hq).div_const s)).add ((hEd z).div_const (s ^ 2)) |>.congr_deriv
      (by simp only [hE, Pi.neg_apply]; first | (field_simp; done) | (field_simp; ring))
  have hΦ2 : ∀ z ∈ Set.uIcc y g0, HasDerivAt (fun z => -E z * (y ^ 2 / 2))
      (s * Real.exp (-(s * z)) * (y ^ 2 / 2)) z := by
    intro z _
    exact (((hEd z).neg).mul_const (y ^ 2 / 2)).congr_deriv (by simp only [hE, Pi.neg_apply]; ring)
  have hi1 : IntervalIntegrable (fun z => s * Real.exp (-(s * z)) * (z * y - z ^ 2 / 2)) MeasureTheory.volume 0 y := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun z => s * Real.exp (-(s * z)) * (y ^ 2 / 2)) MeasureTheory.volume y g0 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ1 hi1, intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ2 hi2, hub_high hy]
  simp only [hE, h_psi, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

/- the `Q_τ` profile `F_ψ(t) = (1 − β t) ψ_s(g(t))` -/

set_option maxHeartbeats 4000000 in
theorem Fpsi_contDiff :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let psi : (ℝ) → (ℝ) → ℝ := (fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2);
    let Fpsi : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t));
    ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (s : ℝ), ContDiff ℝ 2 (fun t => Fpsi m a s t) := by
  intro gprof psi Fpsi
  have h_psi : psi = fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2 := rfl
  have h_Fpsi : Fpsi = fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t) := rfl
  have gprof_contDiff : ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => gprof m a t) := @gprof_contDiff
  intro m hm a ha s
  have hg := gprof_contDiff m hm a ha
  simp only [h_Fpsi, h_psi]
  apply (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
  apply ContDiff.div_const
  exact ((contDiff_const.mul hg).sub contDiff_const).add ((contDiff_const.mul hg).neg.exp)

set_option maxHeartbeats 4000000 in
theorem Fpsi_one :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let psi : (ℝ) → (ℝ) → ℝ := (fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2);
    let Fpsi : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t));
    ∀ (m : ℕ) (a s : ℝ), Fpsi m a s 1 = 0 := by
  intro gprof psi Fpsi
  have h_psi : psi = fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2 := rfl
  have h_Fpsi : Fpsi = fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t) := rfl
  have gprof_one : ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := @gprof_one
  intro m a s
  simp only [h_Fpsi, h_psi]; rw [gprof_one]; simp

/- inner Huber integral is nonnegative for every level `z ∈ [0, g(0)]` (`z = 0`: the profile vanishes) -/

set_option maxHeartbeats 4000000 in
theorem inner_nonneg :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (ξ z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ gprof m a 0), 0 ≤ ∫ t in (0:ℝ)..1, Fhub m a z t * Real.cos (ξ * t) := by
  intro gprof gprofH hub Fhub HuberCcos Huber
  have h_Fhub : Fhub = fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t) := rfl
  have gprof_HG : gprofH = gprof := @gprof_HG
  have gprof_anti : ∀ {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1), 0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := @gprof_anti
  have hub_low : ∀ {z y : ℝ} (h : z ≤ y), hub z y = z * y - z ^ 2 / 2 := @hub_low
  intro hH m hm a ha hL ξ z hz0 hz
  rcases hz0.lt_or_eq with h | h
  · exact hH m hm a ha hL z h hz ξ
  · have hm0 : 0 < m := by omega
    have hzero : ∀ t ∈ Set.uIcc (0:ℝ) 1, Fhub m a z t * Real.cos (ξ * t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hg := (gprof_anti hm0 ha (s := 0) (u := t) le_rfl ht.1 ht.2).1
      simp only [h_Fhub]
      rw [← h, gprof_HG, hub_low hg]; ring
    rw [intervalIntegral.integral_congr hzero]; simp

/- **P4 (cosine form)**: Huber ⇒ `∫₀¹ F_ψ(t) cos(ξt) dt ≥ 0` for every `s > 0` and `ξ`. -/

set_option maxHeartbeats 4000000 in
theorem Fpsi_cos_nonneg :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let psi : (ℝ) → (ℝ) → ℝ := (fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2);
    let Fpsi : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t));
    ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (s : ℝ) (hs : 0 < s) (ξ : ℝ), 0 ≤ ∫ t in (0:ℝ)..1, Fpsi m a s t * Real.cos (ξ * t) := by
  intro gprof gprofH hub Fhub HuberCcos Huber psi Fpsi
  have h_Fhub : Fhub = fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t) := rfl
  have h_Fpsi : Fpsi = fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t) := rfl
  have gprof_contDiff : ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a), ContDiff ℝ 2 (fun t => gprof m a t) := @gprof_contDiff
  have gprof_HG : gprofH = gprof := @gprof_HG
  have gprof_anti : ∀ {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1), 0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := @gprof_anti
  have hub_cont2 : Continuous (fun p : ℝ × ℝ => hub p.1 p.2) := @hub_cont2
  have layer_cake : ∀ (s : ℝ) (hs : 0 < s) (g0 y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ g0), psi s y = Real.exp (-(s * g0)) * hub g0 y +
          ∫ z in (0:ℝ)..g0, s * Real.exp (-(s * z)) * hub z y := @layer_cake
  have inner_nonneg : ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (ξ z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ gprof m a 0), 0 ≤ ∫ t in (0:ℝ)..1, Fhub m a z t * Real.cos (ξ * t) := @inner_nonneg
  intro hH m hm a ha hL s hs ξ
  have hm0 : 0 < m := by omega
  have hgc : Continuous (fun t => gprof m a t) := (gprof_contDiff m hm0 a ha).continuous
  have hgb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ gprof m a t ∧ gprof m a t ≤ gprof m a 0 :=
    fun t ht => gprof_anti hm0 ha (s := 0) (u := t) le_rfl ht.1 ht.2
  have hg0n : 0 ≤ gprof m a 0 := (hgb 0 ⟨le_rfl, zero_le_one⟩).1
  -- the joint integrand K t z = s e^{-sz} F_z(t) cos(ξt)
  have hhub : Continuous (fun p : ℝ × ℝ => hub p.2 (gprof m a p.1)) :=
    hub_cont2.comp (continuous_snd.prodMk (hgc.comp continuous_fst))
  have hKc : Continuous (fun p : ℝ × ℝ => s * Real.exp (-(s * p.2)) *
      (Fhub m a p.2 p.1 * Real.cos (ξ * p.1))) := by
    simp only [h_Fhub]
    rw [gprof_HG]
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg)).mul
      (((continuous_const.sub (continuous_const.mul continuous_fst)).mul hhub).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
  -- pointwise layer cake
  have hpt : ∀ t ∈ Set.uIcc (0:ℝ) 1, Fpsi m a s t * Real.cos (ξ * t) =
      Real.exp (-(s * gprof m a 0)) * (Fhub m a (gprof m a 0) t * Real.cos (ξ * t)) +
        ∫ z in (0:ℝ)..(gprof m a 0), s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h0, h1⟩ := hgb t ht
    have L := layer_cake s hs (gprof m a 0) (gprof m a t) h0 h1
    have hI : (∫ z in (0:ℝ)..(gprof m a 0), s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t))) =
        (∫ z in (0:ℝ)..(gprof m a 0), s * Real.exp (-(s * z)) * hub z (gprof m a t)) *
          ((1 - (m : ℝ) / ((m : ℝ) + 1) * t) * Real.cos (ξ * t)) := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro z _
      simp only [h_Fhub, gprof_HG]
      ring
    rw [hI]
    simp only [h_Fpsi, h_Fhub]
    rw [L, gprof_HG]
    ring
  have h2 : Continuous (fun t : ℝ => Fhub m a (gprof m a 0) t * Real.cos (ξ * t)) := by
    simp only [h_Fhub]; rw [gprof_HG]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (hub_cont2.comp (continuous_const.prodMk hgc))).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont1 : Continuous (fun t => Real.exp (-(s * gprof m a 0)) *
      (Fhub m a (gprof m a 0) t * Real.cos (ξ * t))) := continuous_const.mul h2
  have hcont2 : Continuous (fun t => ∫ z in (0:ℝ)..(gprof m a 0),
      s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t z =>
      s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t))) hKc _ _
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  -- Fubini
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (a := 0) (b := 1) (c := 0)
    (d := gprof m a 0) (F := fun t z => s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t)))
    ((hKc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  rw [hswap]
  have hA : 0 ≤ ∫ t in (0:ℝ)..1, Fhub m a (gprof m a 0) t * Real.cos (ξ * t) :=
    inner_nonneg hH m hm a ha hL ξ _ hg0n le_rfl
  have hB : 0 ≤ ∫ z in (0:ℝ)..(gprof m a 0), ∫ t in (0:ℝ)..1,
      s * Real.exp (-(s * z)) * (Fhub m a z t * Real.cos (ξ * t)) := by
    apply intervalIntegral.integral_nonneg hg0n
    intro z hz
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) (inner_nonneg hH m hm a ha hL ξ z hz.1 hz.2)
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hA) hB

/- **P4 (Q_τ form)**, `N = m + 1`, `χ(y) = (τ y − 1 + e^{−τ y})/2`, `Ỹ_k = (m/2) g(k/m)`, `τ > 0`:
`N χ(Ỹ_0) + 2 Σ_{k=1}^{m} (N − k) χ(Ỹ_k) cos kθ ≥ 0`. -/

set_option maxHeartbeats 4000000 in
theorem Qcont_form :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (τ : ℝ) (hτ : 0 < τ) (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * ((τ * ((m : ℝ) / 2 * gprof m a 0) - 1 +
              Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a 0)))) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) *
            ((τ * ((m : ℝ) / 2 * gprof m a (k / m)) - 1 +
              Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a (k / m))))) / 2 * Real.cos (k * θ)) := by
  intro gprof gprofH hub Fhub HuberCcos Huber
  let psi : (ℝ) → (ℝ) → ℝ := (fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2)
  have h_psi : psi = fun (s y : ℝ) => (s * y - 1 + Real.exp (-(s * y))) / s ^ 2 := rfl
  let Fpsi : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t))
  have h_Fpsi : Fpsi = fun (m : ℕ) (a s t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * psi s (gprof m a t) := rfl
  have poisson_pd : ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0)
        (hpos : ∀ ξ : ℝ, 0 ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t)) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ), 0 ≤ F 0 + 2 * ∑ k ∈ Finset.Ico 1 m, F (k / m) * Real.cos (k * θ) := @poisson_pd
  have gprof_one : ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := @gprof_one
  have Fpsi_contDiff : ∀ (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (s : ℝ), ContDiff ℝ 2 (fun t => Fpsi m a s t) := @Fpsi_contDiff
  have Fpsi_one : ∀ (m : ℕ) (a s : ℝ), Fpsi m a s 1 = 0 := @Fpsi_one
  have Fpsi_cos_nonneg : ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (s : ℝ) (hs : 0 < s) (ξ : ℝ), 0 ≤ ∫ t in (0:ℝ)..1, Fpsi m a s t * Real.cos (ξ * t) := @Fpsi_cos_nonneg
  intro hH m hm a ha hL τ hτ θ
  have hm0 : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
  have hs : 0 < τ * (m : ℝ) / 2 := by positivity
  have h := poisson_pd (fun t => Fpsi m a (τ * (m : ℝ) / 2) t) (Fpsi_contDiff m hm0 a ha _) (Fpsi_one m a _)
    (fun ξ => Fpsi_cos_nonneg hH m hm a ha hL _ hs ξ) m (by omega) θ
  beta_reduce at h
  -- χ((m/2) y) = (s²/2) ψ_s(y)
  have hchi : ∀ y : ℝ, (τ * ((m : ℝ) / 2 * y) - 1 + Real.exp (-(τ * ((m : ℝ) / 2 * y)))) / 2 =
      (τ * (m : ℝ) / 2) ^ 2 / 2 * psi (τ * (m : ℝ) / 2) y := by
    intro y
    simp only [h_psi]
    have hs0 : τ * (m : ℝ) / 2 ≠ 0 := ne_of_gt hs
    have e1 : τ * ((m : ℝ) / 2 * y) = τ * (m : ℝ) / 2 * y := by ring
    rw [e1]; field_simp
  have hc : 0 ≤ ((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) := by positivity
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
  have hlast : ((m : ℝ) + 1 - (m : ℕ)) * ((τ * ((m : ℝ) / 2 * gprof m a ((m : ℕ) / m)) - 1 +
          Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a ((m : ℕ) / m))))) / 2 * Real.cos ((m : ℕ) * θ)) = 0 := by
    rw [div_self hmne, gprof_one]; simp
  rw [hlast, add_zero]
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((τ * ((m : ℝ) / 2 * gprof m a (k / m)) - 1 +
          Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a (k / m))))) / 2 * Real.cos (k * θ)) =
        ((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) * (Fpsi m a (τ * (m : ℝ) / 2) (k / m) * Real.cos (k * θ)) := by
    intro k _
    rw [hchi]
    simp only [h_Fpsi]
    have hm1 : (m:ℝ) + 1 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hchi]
  have h0 : ((m : ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2 * psi (τ * (m : ℝ) / 2) (gprof m a 0)) =
      ((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) * Fpsi m a (τ * (m : ℝ) / 2) 0 := by
    simp only [h_Fpsi]; ring
  rw [h0]
  have := mul_nonneg hc h
  have e : ((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) *
      (Fpsi m a (τ * (m : ℝ) / 2) 0 + 2 * ∑ k ∈ Finset.Ico 1 m, Fpsi m a (τ * (m : ℝ) / 2) (k / m) * Real.cos (k * θ)) =
      ((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) * Fpsi m a (τ * (m : ℝ) / 2) 0 +
        2 * (((m:ℝ) + 1) * ((τ * (m : ℝ) / 2) ^ 2 / 2) *
          ∑ k ∈ Finset.Ico 1 m, Fpsi m a (τ * (m : ℝ) / 2) (k / m) * Real.cos (k * θ)) := by ring
  linarith

/- ## 8. Path tools (wDH9.6 Q1/Q2): Fejér, variance of a Lipschitz path, Jensen gap of `χ`, FTC for the path means -/

/- `∫₀¹ (1 − t) cos(ξ t) dt ≥ 0` (it equals `(1 − cos ξ)/ξ²`) -/

lemma tent_cos_nonneg (ξ : ℝ) : 0 ≤ ∫ t in (0:ℝ)..1, (1 - t) * Real.cos (ξ * t) := by
  rcases eq_or_ne ξ 0 with h | h
  · subst h; simp only [zero_mul, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp; norm_num
  · have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
        (fun t => (1 - t) * (Real.sin (ξ * t) / ξ) - Real.cos (ξ * t) / ξ ^ 2) ((1 - x) * Real.cos (ξ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have h2 := (hasDerivAt_sin_mul ξ x).div_const ξ
      have h3 := (hasDerivAt_cos_mul ξ x).div_const (ξ ^ 2)
      exact ((h1.mul h2).sub h3).congr_deriv (by first | (field_simp; done) | (field_simp; ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1 - x) * Real.cos (ξ * x))).intervalIntegrable _ _)]
    simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, sub_zero, one_mul, mul_one, Real.sin_zero, zero_div]
    have hc := Real.cos_le_one ξ
    have hξ2 : 0 < ξ ^ 2 := by positivity
    have : 0 ≤ (1 - Real.cos ξ) / ξ ^ 2 := div_nonneg (by linarith) hξ2.le
    have e : -(Real.cos ξ / ξ ^ 2) - -(1 / ξ ^ 2) = (1 - Real.cos ξ) / ξ ^ 2 := by ring
    linarith [e]

/- FEJÉR: `D_N(θ) = N + 2 Σ_{k=1}^{N-1} (N − k) cos kθ ≥ 0` (via the Poisson–PD lemma with the tent `1 − t`). -/

set_option maxHeartbeats 4000000 in
theorem fejer_nonneg :
    ∀ (N : ℕ) (hN : 1 ≤ N) (θ : ℝ), 0 ≤ (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := by
  have poisson_pd : ∀ (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hF1 : F 1 = 0)
        (hpos : ∀ ξ : ℝ, 0 ≤ ∫ t in (0:ℝ)..1, F t * Real.cos (ξ * t)) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ), 0 ≤ F 0 + 2 * ∑ k ∈ Finset.Ico 1 m, F (k / m) * Real.cos (k * θ) := @poisson_pd
  intro N hN θ
  have h := poisson_pd (fun t => 1 - t) (by fun_prop) (by norm_num) tent_cos_nonneg N hN θ
  beta_reduce at h
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have this : ∀ k ∈ Finset.Ico 1 N, (N : ℝ) * ((1 - (k : ℝ) / N) * Real.cos (k * θ)) = ((N : ℝ) - k) * Real.cos (k * θ) := by
    intro k _; have hN0 : (N:ℝ) ≠ 0 := ne_of_gt hNR; field_simp
  have hS : (N : ℝ) * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * Real.cos (k * θ) =
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl this
  have e : (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) =
      (N : ℝ) * (1 - 0 + 2 * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * Real.cos (k * θ)) := by
    rw [← hS]; ring
  rw [e]; exact mul_nonneg hNR.le h

/- VARIANCE of a Lipschitz function on a path: `avg f² − (avg f)² ≤ τ² V² / 12`, `τ = b − a`. -/

theorem var_le (f f' : ℝ → ℝ) (a b V : ℝ) (hab : a < b)
    (hd : ∀ u ∈ Set.Icc a b, HasDerivWithinAt f (f' u) (Set.Icc a b) u) (hV : ∀ u ∈ Set.Icc a b, |f' u| ≤ V)
    (hc : ContinuousOn f (Set.Icc a b)) :
    (∫ u in a..b, f u ^ 2) / (b - a) - ((∫ u in a..b, f u) / (b - a)) ^ 2 ≤ (b - a) ^ 2 * V ^ 2 / 12 := by
  have hτ : 0 < b - a := by linarith
  set c := (a + b) / 2 with hcdef
  have hcI : c ∈ Set.Icc a b := ⟨by rw [hcdef]; linarith, by rw [hcdef]; linarith⟩
  have hfi : IntervalIntegrable f MeasureTheory.volume a b := (hc.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hcf2 : ContinuousOn (fun u => f u ^ 2) (Set.uIcc a b) := by rw [Set.uIcc_of_le hab.le]; exact hc.pow 2
  have hf2i : IntervalIntegrable (fun u => f u ^ 2) MeasureTheory.volume a b := hcf2.intervalIntegrable
  -- Lipschitz bound around the midpoint
  have hlip : ∀ u ∈ Set.Icc a b, (f u - f c) ^ 2 ≤ V ^ 2 * (u - c) ^ 2 := by
    intro u hu
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun x hx => by rw [Real.norm_eq_abs]; exact hV x hx) hcI hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hV0 : 0 ≤ V := le_trans (abs_nonneg _) (hV c hcI)
    have : |f u - f c| ≤ |V * (u - c)| := by rw [abs_mul, abs_of_nonneg hV0]; exact h
    rw [← mul_pow]; exact sq_le_sq.mpr this
  -- ∫ (f − f c)² ≤ V² ∫ (u − c)² = V² τ³/12
  have hcfc : ContinuousOn (fun u => (f u - f c) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]; exact (hc.sub continuousOn_const).pow 2
  have hint1 : ∫ u in a..b, (f u - f c) ^ 2 ≤ ∫ u in a..b, V ^ 2 * (u - c) ^ 2 :=
    intervalIntegral.integral_mono_on hab.le hcfc.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) hlip
  have hpoly : ∫ u in a..b, V ^ 2 * (u - c) ^ 2 = V ^ 2 * (b - a) ^ 3 / 12 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) c, integral_pow]
    rw [hcdef]; ring
  -- expand ∫ (f − K)²
  have hexp : ∫ u in a..b, (f u - f c) ^ 2 =
      (∫ u in a..b, f u ^ 2) - 2 * f c * (∫ u in a..b, f u) + f c ^ 2 * (b - a) := by
    have e : (fun u => (f u - f c) ^ 2) = fun u => (f u ^ 2 - 2 * f c * f u) + f c ^ 2 := by funext u; ring
    rw [e, intervalIntegral.integral_add (hf2i.sub (hfi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2i (hfi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  set I1 := ∫ u in a..b, f u
  set I2 := ∫ u in a..b, f u ^ 2
  have key : I2 / (b - a) - (I1 / (b - a)) ^ 2 =
      (I2 - 2 * f c * I1 + f c ^ 2 * (b - a)) / (b - a) - (I1 / (b - a) - f c) ^ 2 := by
    field_simp; ring
  rw [key]
  have hsq : 0 ≤ (I1 / (b - a) - f c) ^ 2 := sq_nonneg _
  have hle : (I2 - 2 * f c * I1 + f c ^ 2 * (b - a)) / (b - a) ≤ V ^ 2 * (b - a) ^ 3 / 12 / (b - a) := by
    apply div_le_div_of_nonneg_right _ hτ.le
    rw [← hexp, ← hpoly]; exact hint1
  have e2 : V ^ 2 * (b - a) ^ 3 / 12 / (b - a) = (b - a) ^ 2 * V ^ 2 / 12 := by
    have hτ0 : b - a ≠ 0 := ne_of_gt hτ
    first | (field_simp; done) | (field_simp; ring)
  linarith

/- `e^{−d} ≤ 1 − d + d²/2` for `d ≥ 0` -/

lemma exp_neg_le_quad (d : ℝ) (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 - d + d ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hg : ∀ x, HasDerivAt g (-1 + x + Real.exp (-x)) x := by
    intro x
    have := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_id' x).neg.exp)
    exact this.congr_deriv (by first | (simp; done) | (simp; ring))
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hg x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    · intro x _
      rw [(hg x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd
  simp only [g, neg_zero, Real.exp_zero] at this
  linarith

/- `e^{y} − 1 − y ≤ (y²/2) e^{y}` for `y ≥ 0` -/

lemma exp_sub_le_quad (y : ℝ) (hy : 0 ≤ y) : Real.exp y - 1 - y ≤ y ^ 2 / 2 * Real.exp y := by
  let k : ℝ → ℝ := fun x => x ^ 2 / 2 - 1 + (1 + x) * Real.exp (-x)
  have hk : ∀ x, HasDerivAt k (x * (1 - Real.exp (-x))) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_const x (1:ℝ))).add
      (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).neg.exp))
    exact this.congr_deriv (by first | (simp; done) | (simp; ring))
  have hmono : MonotoneOn k (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hk x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hk x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hk x).deriv]
      have h1 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [Set.mem_Ioi.mp hx]
      exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp hx)) (by linarith)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [k, neg_zero, Real.exp_zero] at h0
  -- k y ≥ 0  ⇒  1 − (1+y)e^{−y} ≤ y²/2  ⇒  multiply by e^{y}
  have hey : 0 < Real.exp y := Real.exp_pos y
  have hmul : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith [hmul, hey]

/- `χ_τ(y) = (τ y − 1 + e^{−τ y})/2` -/

/- pointwise Jensen gap: `χ(x) − χ(Y) − χ'(Y)(x − Y) ≤ (τ²/4) e^{−τ ℓ} (x − Y)²` for `x, Y ≥ ℓ`, `τ ≥ 0` -/

set_option maxHeartbeats 4000000 in
theorem chi_gap :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    ∀ (τ ℓ x Y : ℝ) (hτ : 0 ≤ τ) (hx : ℓ ≤ x) (hY : ℓ ≤ Y), chi τ x - chi τ Y - (τ - τ * Real.exp (-(τ * Y))) / 2 * (x - Y) ≤
          τ ^ 2 / 4 * Real.exp (-(τ * ℓ)) * (x - Y) ^ 2 := by
  intro chi
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  intro τ ℓ x Y hτ hx hY
  simp only [h_chi]
  set d := τ * (x - Y) with hd
  have hlhs : (τ * x - 1 + Real.exp (-(τ * x))) / 2 - (τ * Y - 1 + Real.exp (-(τ * Y))) / 2 -
      (τ - τ * Real.exp (-(τ * Y))) / 2 * (x - Y) = Real.exp (-(τ * Y)) * (Real.exp (-d) - 1 + d) / 2 := by
    have : Real.exp (-(τ * x)) = Real.exp (-(τ * Y)) * Real.exp (-d) := by
      rw [← Real.exp_add, hd]; congr 1; ring
    rw [this, hd]; ring
  rw [hlhs]
  have hEY : Real.exp (-(τ * Y)) ≤ Real.exp (-(τ * ℓ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hEx : Real.exp (-(τ * x)) ≤ Real.exp (-(τ * ℓ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hd2 : τ ^ 2 / 4 * Real.exp (-(τ * ℓ)) * (x - Y) ^ 2 = Real.exp (-(τ * ℓ)) * (d ^ 2 / 2) / 2 := by
    rw [hd]; ring
  rw [hd2]
  rcases le_total 0 d with h0 | h0
  · have q := exp_neg_le_quad d h0
    have hpos : 0 ≤ Real.exp (-d) - 1 + d := by have := Real.add_one_le_exp (-d); linarith
    have : Real.exp (-(τ * Y)) * (Real.exp (-d) - 1 + d) ≤ Real.exp (-(τ * ℓ)) * (d ^ 2 / 2) :=
      mul_le_mul hEY (by linarith) hpos (Real.exp_pos _).le
    linarith
  · have q := exp_sub_le_quad (-d) (by linarith)
    have hpos : 0 ≤ Real.exp (-d) - 1 + d := by have := Real.add_one_le_exp (-d); linarith
    have hx' : Real.exp (-(τ * x)) = Real.exp (-(τ * Y)) * Real.exp (-d) := by
      rw [← Real.exp_add, hd]; congr 1; ring
    have : Real.exp (-(τ * Y)) * (Real.exp (-d) - 1 + d) ≤ Real.exp (-(τ * Y)) * ((-d) ^ 2 / 2 * Real.exp (-d)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have e : Real.exp (-(τ * Y)) * ((-d) ^ 2 / 2 * Real.exp (-d)) = Real.exp (-(τ * x)) * (d ^ 2 / 2) := by
      rw [hx']; ring
    have h2 : Real.exp (-(τ * x)) * (d ^ 2 / 2) ≤ Real.exp (-(τ * ℓ)) * (d ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hEx (by positivity)
    linarith

/- ## 9. H3-side objects and the named discrete inputs (wDH10.1 interface: (a) Profile08, (b) Vbound, (c) PathCell)
`N = m + 1`; `Q_k`, `Y` verbatim from H3; `E_k(u) = ((k − m)/2) u + log Q_k(e^u)`, `ν_k = E_k'`. -/

/- H3's `Q_k(x)` -/

/- H3's path mean `Y` -/

/- `E_k(u) = ((k − m)/2) u + log Q_k(e^u)` -/

/- `ν_k(u) = E_k'(u)` (the exact profile) -/

set_option maxHeartbeats 4000000 in
theorem YH_eq :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ (N k : ℕ) (a b : ℝ), YH N k a b = (EH N k b - EH N k a) / (b - a) := by
  intro QH YH EH
  have h_YH : YH = fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a) := rfl
  have h_EH : EH = fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)) := rfl
  intro N k a b
  simp only [h_YH, h_EH]; congr 1; ring

set_option maxHeartbeats 4000000 in
theorem QH_pos :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    ∀ {N k : ℕ} (hk : k + 1 ≤ N) {x : ℝ} (hx : 0 < x), 0 < QH N k x := by
  intro QH
  have h_QH : QH = fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := rfl
  intro N k hk x hx
  simp only [h_QH]
  apply Finset.sum_pos'
  · intro q _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hx.le _)
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have h1 : (0:ℝ) < ((N - 1).choose 0 : ℝ) := by rw [Nat.choose_zero_right]; norm_num
    have h2 : (0:ℝ) < ((N - 1).choose (k + 0) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    exact mul_pos (mul_pos h1 h2) (pow_pos hx _)

set_option maxHeartbeats 4000000 in
theorem QHexp_contDiff :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    ∀ (N k : ℕ), ContDiff ℝ 3 (fun u => QH N k (Real.exp u)) := by
  intro QH
  have h_QH : QH = fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := rfl
  intro N k
  simp only [h_QH]
  apply ContDiff.sum
  intro q _
  exact contDiff_const.mul (Real.contDiff_exp.pow _)

set_option maxHeartbeats 4000000 in
theorem EH_contDiff :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 3 (EH N k) := by
  intro QH EH
  have QH_pos : ∀ {N k : ℕ} (hk : k + 1 ≤ N) {x : ℝ} (hx : 0 < x), 0 < QH N k x := @QH_pos
  have QHexp_contDiff : ∀ (N k : ℕ), ContDiff ℝ 3 (fun u => QH N k (Real.exp u)) := @QHexp_contDiff
  intro N k hk
  have h : ContDiff ℝ 3 (fun u => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u))) :=
    (contDiff_const.mul contDiff_id).add
      ((QHexp_contDiff N k).log (fun u => ne_of_gt (QH_pos hk (Real.exp_pos u))))
  exact h

set_option maxHeartbeats 4000000 in
theorem nuH_contDiff :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := by
  intro QH EH nuH
  have EH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 3 (EH N k) := @EH_contDiff
  intro N k hk
  have h := EH_contDiff hk
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv] at h
  exact h.2.2

/- FTC: the path mean is the average of `ν_k` -/

set_option maxHeartbeats 4000000 in
theorem YH_avg :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ {N k : ℕ} (hk : k + 1 ≤ N) {a b : ℝ}, YH N k a b = (∫ u in a..b, nuH N k u) / (b - a) := by
  intro QH YH EH nuH
  have h_nuH : nuH = fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u := rfl
  have YH_eq : ∀ (N k : ℕ) (a b : ℝ), YH N k a b = (EH N k b - EH N k a) / (b - a) := @YH_eq
  have EH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 3 (EH N k) := @EH_contDiff
  intro N k hk a b
  rw [YH_eq]
  congr 1
  simp only [h_nuH]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (EH_contDiff hk).differentiable (by norm_num) x)
    (((EH_contDiff hk).continuous_deriv (by norm_num)).intervalIntegrable _ _)]

/- the last index `k = m`: `Q_m ≡ 1`, so `E_m ≡ 0`, `ν_m ≡ 0`, `Y_m = 0` -/

set_option maxHeartbeats 4000000 in
theorem QH_last :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    ∀ (m : ℕ) (x : ℝ), QH (m + 1) m x = 1 := by
  intro QH
  have h_QH : QH = fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := rfl
  intro m x
  simp only [h_QH]
  rw [show m + 1 - m = 1 by omega, Finset.sum_range_one]
  simp

set_option maxHeartbeats 4000000 in
theorem EH_last_app :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ (m : ℕ) (u : ℝ), EH (m + 1) m u = 0 := by
  intro QH EH
  have h_EH : EH = fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)) := rfl
  have QH_last : ∀ (m : ℕ) (x : ℝ), QH (m + 1) m x = 1 := @QH_last
  intro m u
  simp only [h_EH]; rw [QH_last]; push_cast; simp

set_option maxHeartbeats 4000000 in
theorem EH_last :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ (m : ℕ), EH (m + 1) m = fun _ => 0 := by
  intro QH EH
  have EH_last_app : ∀ (m : ℕ) (u : ℝ), EH (m + 1) m u = 0 := @EH_last_app
  intro m
  exact (funext (EH_last_app m))

set_option maxHeartbeats 4000000 in
theorem nuH_last :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ (m : ℕ) (u : ℝ), nuH (m + 1) m u = 0 := by
  intro QH EH nuH
  have h_nuH : nuH = fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u := rfl
  have EH_last : ∀ (m : ℕ), EH (m + 1) m = fun _ => 0 := @EH_last
  intro m u
  simp only [h_nuH]; rw [EH_last]; simp

set_option maxHeartbeats 4000000 in
theorem YH_last :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    ∀ (m : ℕ) (a b : ℝ), YH (m + 1) m a b = 0 := by
  intro QH YH
  let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)))
  have YH_eq : ∀ (N k : ℕ) (a b : ℝ), YH N k a b = (EH N k b - EH N k a) / (b - a) := @YH_eq
  have EH_last_app : ∀ (m : ℕ) (u : ℝ), EH (m + 1) m u = 0 := @EH_last_app
  intro m a b
  rw [YH_eq, EH_last_app, EH_last_app]; simp

/- ### the outer variable and the named hypotheses -/

/- `a(u) = 1/sinh(u/2)` -/

set_option maxHeartbeats 4000000 in
theorem aU_pos :
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := by
  intro aU
  have h_aU : aU = fun (u : ℝ) => 1 / Real.sinh (u / 2) := rfl
  intro u hu
  simp only [h_aU]; exact one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith))

set_option maxHeartbeats 4000000 in
theorem aU_anti :
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    ∀ {u v : ℝ} (hu : 0 < u) (huv : u ≤ v), aU v ≤ aU u := by
  intro aU
  have h_aU : aU = fun (u : ℝ) => 1 / Real.sinh (u / 2) := rfl
  intro u v hu huv
  simp only [h_aU]
  have h1 : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)
  exact one_div_le_one_div_of_le h1 (Real.sinh_le_sinh.mpr (by linarith))

/- `Ỹ_k(u) = (m/2) g_{a(u)}(k/m)` (two-term profile, wDH5.11/8.8) -/

/- `R_k(u) = √(a(u)² + (k/m)²)` -/

/- `ε_k(u) = 0.08/(m R_k)` -/

/- `Vb_k(u) = m a² n_k/(4 R_k) + 0.08`, `n_k = √(1+a²) − R_k` -/

/- (a) PROFILE 0.08 (wDH P1; sharp08 interval boxes), `u > 0`, `1 ≤ k ≤ m − 1` -/

/- (b) MONOTONICITY / VARIANCE BOUND (wDH P2): `ν_k ≥ 0` on `u ≥ 0`, `0 ≤ ν_k' ≤ Vb_k` on `u > 0` -/

/- `χ_τ'(y)` -/

/- single-σ `E₁` budget `J₁(u)` (wDH P5) -/

/- single-σ `D_N + Q_τ` budget `J_b(u, τ)` (wDH P6) -/

/- (c) PATH CELL (wDH Q3/Q4) for the path `[a, b]`, `τ = b − a`: DD with upper bounds, or (Pa) ∧ (Pb). -/

/- all path cells needed by H3 -/

/- ### outer regime along the path -/

set_option maxHeartbeats 4000000 in
theorem outer_hL :
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    ∀ {m : ℕ} (hm : 30 ≤ m) {b u : ℝ} (hu : 0 < u) (hub2 : u ≤ b)
        (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)), 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3 := by
  intro aU
  have h_aU : aU = fun (u : ℝ) => 1 / Real.sinh (u / 2) := rfl
  have aU_pos : ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := @aU_pos
  have aU_anti : ∀ {u v : ℝ} (hu : 0 < u) (huv : u ≤ v), aU v ≤ aU u := @aU_anti
  intro m hm b u hu hub2 hout
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < b := by linarith
  have hab : aU b ≤ aU u := aU_anti hu hub2
  have hb0 : 0 < aU b := aU_pos hb
  have hout' : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) * aU b := by
    rw [h_aU, mul_one_div]; exact hout
  have hx0 : 0 ≤ (13 / 25 : ℝ) * (m : ℝ) := by positivity
  have h4 : (((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (13 / 25 : ℝ) * (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hL0 : 0 ≤ (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hpow : ((2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 ≤ ((m : ℝ) * aU u) ^ 4 := by
    apply pow_le_pow_left₀ hL0
    exact hout'.trans (mul_le_mul_of_nonneg_left hab hmR.le)
  rw [mul_pow, h4, mul_pow] at hpow
  have : (208 : ℝ) * m ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3 * m := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hmR

/- ### single-σ budgets (wDH P5, P6) -/

set_option maxHeartbeats 4000000 in
theorem Yt_nonneg :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    ∀ {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≤ m), 0 ≤ Yt m k u := by
  intro gprof aU Yt
  have h_Yt : Yt = fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m) := rfl
  have gprof_anti : ∀ {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1), 0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := @gprof_anti
  have aU_pos : ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := @aU_pos
  intro m hm u hu k hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk
  have := (gprof_anti hm (aU_pos hu) (s := 0) (u := (k : ℝ) / m) le_rfl (by positivity) h1).1
  simp only [h_Yt]; positivity

set_option maxHeartbeats 4000000 in
theorem Yt_le_B :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    ∀ {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≤ m), Yt m k u ≤ Yt m 0 u := by
  intro gprof aU Yt
  have h_Yt : Yt = fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m) := rfl
  have gprof_anti : ∀ {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1), 0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := @gprof_anti
  have aU_pos : ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := @aU_pos
  intro m hm u hu k hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hk
  have := (gprof_anti hm (aU_pos hu) (s := 0) (u := (k : ℝ) / m) le_rfl (by positivity) h1).2
  simp only [h_Yt]
  simp only [Nat.cast_zero, zero_div]
  exact mul_le_mul_of_nonneg_left this (by positivity)

set_option maxHeartbeats 4000000 in
theorem Yt_last :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    ∀ {m : ℕ} (hm : 0 < m) (u : ℝ), Yt m m u = 0 := by
  intro gprof aU Yt
  have h_Yt : Yt = fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m) := rfl
  have gprof_one : ∀ (m : ℕ) (a : ℝ), gprof m a 1 = 0 := @gprof_one
  intro m hm u
  have hmR : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [h_Yt]; rw [div_self hmR, gprof_one]; ring

set_option maxHeartbeats 4000000 in
theorem epsk_nonneg :
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    ∀ (m k : ℕ) (u : ℝ), 0 ≤ epsk m k u := by
  intro aU Rk epsk
  have h_Rk : Rk = fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2) := rfl
  have h_epsk : epsk = fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u) := rfl
  intro m k u
  simp only [h_epsk, h_Rk]; positivity

/- **P5 single σ**: `E₁^{(u)}(θ) ≥ J₁(u)` -/

set_option maxHeartbeats 4000000 in
theorem single_E :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    ∀ (hC : LemmaC) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (u : ℝ) (hu : 0 < u)
        (hL : 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), J1 m u ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ)) := by
  intro gprof Fprof LemmaCcos LemmaC QH EH nuH aU Yt Rk epsk Vb Profile08 Vbound J1
  have h_Yt : Yt = fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m) := rfl
  have h_J1 : J1 = fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2) := rfl
  have E1cont_form : ∀ (hC : LemmaC) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * (((m : ℝ) / 2) * gprof m a 0) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * ((((m : ℝ) / 2) * gprof m a (k / m)) ^ 2 * Real.cos (k * θ)) := @E1cont_form
  have nuH_last : ∀ (m : ℕ) (u : ℝ), nuH (m + 1) m u = 0 := @nuH_last
  have aU_pos : ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := @aU_pos
  have Yt_nonneg : ∀ {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≤ m), 0 ≤ Yt m k u := @Yt_nonneg
  have Yt_last : ∀ {m : ℕ} (hm : 0 < m) (u : ℝ), Yt m m u = 0 := @Yt_last
  have epsk_nonneg : ∀ (m k : ℕ) (u : ℝ), 0 ≤ epsk m k u := @epsk_nonneg
  intro hC hP hV m hm u hu hL θ
  have hm0 : 0 < m := by omega
  have hc := E1cont_form hC m hm (aU u) (aU_pos hu) hL θ
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)] at hc ⊢
  rw [nuH_last]
  have hlast : ((m : ℝ) / 2 * gprof m (aU u) ((m : ℕ) / m)) = 0 := Yt_last hm0 u
  rw [hlast] at hc
  simp only [zero_pow two_ne_zero, zero_mul, mul_zero, add_zero] at hc ⊢
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((((m : ℝ) / 2) * gprof m (aU u) (k / m)) ^ 2 * Real.cos (k * θ)) -
        ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2) ≤
      ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : 0 ≤ (m : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
      linarith
    have hp := hP m hm u hu k hk.1 hk.2
    have hY0 := Yt_nonneg hm0 hu hk.2.le
    have he0 := epsk_nonneg m k u
    set ν := nuH (m + 1) k u
    set Y := Yt m k u
    set ε := epsk m k u
    have hY : (m : ℝ) / 2 * gprof m (aU u) (k / m) = Y := rfl
    rw [hY]
    have h1 := abs_le.mp hp
    have habs : |ν ^ 2 - Y ^ 2| ≤ 2 * Y * ε + ε ^ 2 := by
      have e : ν ^ 2 - Y ^ 2 = (ν - Y) * (ν + Y) := by ring
      rw [e, abs_mul]
      have hs : |ν + Y| ≤ 2 * Y + ε := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      calc |ν - Y| * |ν + Y| ≤ ε * (2 * Y + ε) := mul_le_mul hp hs (abs_nonneg _) he0
        _ = 2 * Y * ε + ε ^ 2 := by ring
    have hcos : |Real.cos (k * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hprod : -(2 * Y * ε + ε ^ 2) ≤ (ν ^ 2 - Y ^ 2) * Real.cos (k * θ) := by
      have := abs_mul (ν ^ 2 - Y ^ 2) (Real.cos (k * θ))
      have h2 : |ν ^ 2 - Y ^ 2| * |Real.cos (k * θ)| ≤ 2 * Y * ε + ε ^ 2 :=
        (mul_le_mul habs hcos (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
      have := neg_abs_le ((ν ^ 2 - Y ^ 2) * Real.cos (k * θ))
      linarith
    have e2 : ((m : ℝ) + 1 - k) * (ν ^ 2 * Real.cos (k * θ)) - (((m : ℝ) + 1 - k) * (Y ^ 2 * Real.cos (k * θ)) -
        ((m : ℝ) + 1 - k) * (2 * Y * ε + ε ^ 2)) = ((m : ℝ) + 1 - k) * ((ν ^ 2 - Y ^ 2) * Real.cos (k * θ) + (2 * Y * ε + ε ^ 2)) := by
      ring
    have : 0 ≤ ((m : ℝ) + 1 - k) * ((ν ^ 2 - Y ^ 2) * Real.cos (k * θ) + (2 * Y * ε + ε ^ 2)) :=
      mul_nonneg hNk (by linarith)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hB : ((m : ℝ) / 2 * gprof m (aU u) 0) = Yt m 0 u := by simp only [h_Yt]; simp
  rw [hB] at hc
  simp only [h_J1]
  linarith

/- ## 10. single-σ `D_N + Q_τ` budget, closure / monotonicity helpers, DD branch -/

set_option maxHeartbeats 4000000 in
theorem chi_hasDerivAt :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    ∀ (τ t : ℝ), HasDerivAt (chi τ) (chid τ t) t := by
  intro chi chid
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  have h_chid : chid = fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2 := rfl
  intro τ t
  simp only [h_chi, h_chid]
  have h := (((hasDerivAt_id' t).const_mul τ).sub (hasDerivAt_const t (1:ℝ))).add
    (((hasDerivAt_id' t).const_mul τ).neg.exp)
  exact (h.div_const 2).congr_deriv (by first | (simp only [Pi.neg_apply]; ring) | (simp; done) | (simp; ring))

set_option maxHeartbeats 4000000 in
theorem chid_nonneg :
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    ∀ {τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y), 0 ≤ chid τ y := by
  intro chid
  have h_chid : chid = fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2 := rfl
  intro τ y hτ hy
  simp only [h_chid]
  have : Real.exp (-(τ * y)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
theorem chid_mono :
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    ∀ {τ x y : ℝ} (hτ : 0 ≤ τ) (hxy : x ≤ y), chid τ x ≤ chid τ y := by
  intro chid
  have h_chid : chid = fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2 := rfl
  intro τ x y hτ hxy
  simp only [h_chid]
  have : Real.exp (-(τ * y)) ≤ Real.exp (-(τ * x)) := Real.exp_le_exp.mpr (by nlinarith)
  nlinarith

set_option maxHeartbeats 4000000 in
theorem chi_zero :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    ∀ (τ : ℝ), chi τ 0 = 0 := by
  intro chi
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  intro τ
  simp only [h_chi]; simp

/- `|χ(x) − χ(y)| ≤ χ'(M) |x − y|` on `[0, M]` -/

set_option maxHeartbeats 4000000 in
theorem chi_lip :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    ∀ {τ M x y : ℝ} (hτ : 0 ≤ τ) (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M), |chi τ x - chi τ y| ≤ chid τ M * |x - y| := by
  intro chi chid
  have chi_hasDerivAt : ∀ (τ t : ℝ), HasDerivAt (chi τ) (chid τ t) t := @chi_hasDerivAt
  have chid_nonneg : ∀ {τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y), 0 ≤ chid τ y := @chid_nonneg
  have chid_mono : ∀ {τ x y : ℝ} (hτ : 0 ≤ τ) (hxy : x ≤ y), chid τ x ≤ chid τ y := @chid_mono
  intro τ M x y hτ hx hy
  have h := (convex_Icc 0 M).norm_image_sub_le_of_norm_hasDerivWithin_le (f := chi τ) (f' := chid τ)
    (fun t _ => (chi_hasDerivAt τ t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (chid_nonneg hτ ht.1)]; exact chid_mono hτ ht.2) hy hx
  simpa [Real.norm_eq_abs] using h

/- **P6 single σ**: `D_N(θ) + Q_τ^{(u)}(θ) ≥ J_b(u, τ)` -/

set_option maxHeartbeats 4000000 in
theorem single_Q :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    ∀ (hH : Huber) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (u : ℝ) (hu : 0 < u)
        (hL : 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3) (τ : ℝ) (hτ : 0 < τ) (θ : ℝ), Jb m u τ ≤ ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
          ((m : ℝ) + 1) * chi τ ((m : ℝ) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ)) := by
  intro gprof gprofH hub Fhub HuberCcos Huber chi QH EH nuH aU Yt Rk epsk Vb Profile08 Vbound chid Jb
  have h_Yt : Yt = fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m) := rfl
  have h_Jb : Jb = fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u) := rfl
  have Qcont_form : ∀ (hH : Huber) (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a)
        (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (τ : ℝ) (hτ : 0 < τ) (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * ((τ * ((m : ℝ) / 2 * gprof m a 0) - 1 +
              Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a 0)))) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) *
            ((τ * ((m : ℝ) / 2 * gprof m a (k / m)) - 1 +
              Real.exp (-(τ * ((m : ℝ) / 2 * gprof m a (k / m))))) / 2 * Real.cos (k * θ)) := @Qcont_form
  have fejer_nonneg : ∀ (N : ℕ) (hN : 1 ≤ N) (θ : ℝ), 0 ≤ (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := @fejer_nonneg
  have nuH_last : ∀ (m : ℕ) (u : ℝ), nuH (m + 1) m u = 0 := @nuH_last
  have aU_pos : ∀ {u : ℝ} (hu : 0 < u), 0 < aU u := @aU_pos
  have Yt_nonneg : ∀ {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≤ m), 0 ≤ Yt m k u := @Yt_nonneg
  have Yt_le_B : ∀ {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≤ m), Yt m k u ≤ Yt m 0 u := @Yt_le_B
  have Yt_last : ∀ {m : ℕ} (hm : 0 < m) (u : ℝ), Yt m m u = 0 := @Yt_last
  have epsk_nonneg : ∀ (m k : ℕ) (u : ℝ), 0 ≤ epsk m k u := @epsk_nonneg
  have chid_nonneg : ∀ {τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y), 0 ≤ chid τ y := @chid_nonneg
  have chi_zero : ∀ (τ : ℝ), chi τ 0 = 0 := @chi_zero
  have chi_lip : ∀ {τ M x y : ℝ} (hτ : 0 ≤ τ) (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M), |chi τ x - chi τ y| ≤ chid τ M * |x - y| := @chi_lip
  intro hH hP hV m hm u hu hL τ hτ θ
  have hm0 : 0 < m := by omega
  have hc := Qcont_form hH m hm (aU u) (aU_pos hu) hL τ hτ θ
  have hF := fejer_nonneg (m + 1) (by omega) θ
  push_cast at hF
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)] at hc
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)
    (fun k : ℕ => ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ)))]
  beta_reduce
  rw [nuH_last, chi_zero]
  have hlast : (τ * ((m : ℝ) / 2 * gprof m (aU u) ((m : ℕ) / m)) - 1 +
      Real.exp (-(τ * ((m : ℝ) / 2 * gprof m (aU u) ((m : ℕ) / m))))) / 2 = 0 := by
    have := Yt_last hm0 u; simp only [h_Yt] at this; rw [this]; simp
  rw [hlast] at hc
  simp only [zero_mul, mul_zero, add_zero] at hc ⊢
  have hB0 : ((m : ℝ) / 2 * gprof m (aU u) 0) = Yt m 0 u := by simp only [h_Yt]; simp
  rw [hB0] at hc
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ((m : ℝ) + 1 - k) * ((τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m)) - 1 +
          Real.exp (-(τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m))))) / 2 * Real.cos (k * θ)) -
        ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u) ≤
      ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : 0 ≤ (m : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
      linarith
    have hp := abs_le.mp (hP m hm u hu k hk.1 hk.2)
    have hν0 := (hV m hm k hk.1 hk.2).1 u hu.le
    have hY0 := Yt_nonneg hm0 hu hk.2.le
    have hYB := Yt_le_B hm0 hu hk.2.le
    have he0 := epsk_nonneg m k u
    have hfold : (τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m)) - 1 +
          Real.exp (-(τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m))))) / 2 = chi τ (Yt m k u) := rfl
    rw [hfold]
    set ν := nuH (m + 1) k u
    set Y := Yt m k u
    set ε := epsk m k u
    set M := Yt m 0 u + ε
    have hl := chi_lip hτ.le (M := M) (x := ν) (y := Y) ⟨hν0, by linarith [hp.2]⟩ ⟨hY0, by linarith⟩
    have hcd : 0 ≤ chid τ M := chid_nonneg hτ.le (by linarith)
    have hdiff : |chi τ ν - chi τ Y| ≤ chid τ M * ε :=
      hl.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩) hcd)
    have hcos := Real.abs_cos_le_one (k * θ)
    have hprod : -(chid τ M * ε) ≤ (chi τ ν - chi τ Y) * Real.cos (k * θ) := by
      have h2 : |chi τ ν - chi τ Y| * |Real.cos (k * θ)| ≤ chid τ M * ε :=
        (mul_le_mul hdiff hcos (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
      have := neg_abs_le ((chi τ ν - chi τ Y) * Real.cos (k * θ))
      rw [abs_mul] at this
      linarith
    have e2 : ((m : ℝ) + 1 - k) * (chi τ ν * Real.cos (k * θ)) - (((m : ℝ) + 1 - k) * (chi τ Y * Real.cos (k * θ)) -
        ((m : ℝ) + 1 - k) * (chid τ M * ε)) = ((m : ℝ) + 1 - k) * ((chi τ ν - chi τ Y) * Real.cos (k * θ) + chid τ M * ε) := by
      ring
    have : 0 ≤ ((m : ℝ) + 1 - k) * ((chi τ ν - chi τ Y) * Real.cos (k * θ) + chid τ M * ε) :=
      mul_nonneg hNk (by linarith)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hc' : 0 ≤ ((m : ℝ) + 1) * chi τ (Yt m 0 u) + 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) *
      ((τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m)) - 1 +
          Real.exp (-(τ * ((m : ℝ) / 2 * gprof m (aU u) (k / m))))) / 2 * Real.cos (k * θ)) := hc
  simp only [h_Jb]
  linarith

/- closure step: a closed condition on `(a, b]` holds on `[a, b]` -/

lemma closed_ext {a b : ℝ} (hab : a < b) {P : ℝ → Prop} (hP : IsClosed {u | P u}) (h : ∀ u, a < u → u ≤ b → P u) :
    ∀ u ∈ Set.Icc a b, P u := by
  have hsub : Set.Ioc a b ⊆ {u | P u} := fun u hu => h u hu.1 hu.2
  have := closure_minimal hsub hP
  rw [closure_Ioc hab.ne] at this
  exact fun u hu => this hu

/- `(avg f)² ≤ avg f²` -/

lemma avg_sq_le (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Set.Icc a b)) :
    ((∫ u in a..b, f u) / (b - a)) ^ 2 ≤ (∫ u in a..b, f u ^ 2) / (b - a) := by
  have hτ : 0 < b - a := by linarith
  have hfi : IntervalIntegrable f MeasureTheory.volume a b := (hc.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hf2i : IntervalIntegrable (fun u => f u ^ 2) MeasureTheory.volume a b :=
    ((hc.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  set M := (∫ u in a..b, f u) / (b - a) with hM
  have hnn : 0 ≤ ∫ u in a..b, (f u - M) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun u _ => sq_nonneg _)
  have hexp : ∫ u in a..b, (f u - M) ^ 2 = (∫ u in a..b, f u ^ 2) - 2 * M * (∫ u in a..b, f u) + M ^ 2 * (b - a) := by
    have e : (fun u => (f u - M) ^ 2) = fun u => (f u ^ 2 - 2 * M * f u) + M ^ 2 := by funext u; ring
    rw [e, intervalIntegral.integral_add (hf2i.sub (hfi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2i (hfi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI : (∫ u in a..b, f u) = M * (b - a) := by rw [hM]; field_simp
  rw [hexp, hI] at hnn
  rw [le_div_iff₀ hτ]
  nlinarith

/- monotone `ν_k` on the path (from `ν' ≥ 0` on `(a, b]`) -/

set_option maxHeartbeats 4000000 in
theorem nu_mono :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ {m : ℕ} (hm : 30 ≤ m) (hV : Vbound) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b), MonotoneOn (nuH (m + 1) k) (Set.Icc a b) := by
  intro QH EH nuH aU Rk Vb Vbound
  have nuH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := @nuH_contDiff
  intro m hm hV k hk1 hk a b ha hab
  have hcd := nuH_contDiff (N := m + 1) (k := k) (by omega)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcd.continuous.continuousOn
    (hcd.differentiable (by norm_num)).differentiableOn
  intro x hx
  rw [interior_Icc] at hx
  exact ((hV m hm k hk1 hk).2 x (by linarith [hx.1])).1

/- **DD branch**: DD with upper bounds ⇒ H3's DD -/

set_option maxHeartbeats 4000000 in
theorem dd_branch :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
        (hDD : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))), 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * YH (m + 1) k a b) <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2)) := by
  intro gprof QH YH EH nuH aU Yt Rk epsk Vb Profile08 Vbound
  have nuH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := @nuH_contDiff
  have YH_avg : ∀ {N k : ℕ} (hk : k + 1 ≤ N) {a b : ℝ}, YH N k a b = (∫ u in a..b, nuH N k u) / (b - a) := @YH_avg
  have YH_last : ∀ (m : ℕ) (a b : ℝ), YH (m + 1) m a b = 0 := @YH_last
  have nu_mono : ∀ {m : ℕ} (hm : 30 ≤ m) (hV : Vbound) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b), MonotoneOn (nuH (m + 1) k) (Set.Icc a b) := @nu_mono
  intro hP hV m hm a b ha hab hDD
  have hτ : 0 < b - a := by linarith
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), YH_last]
  simp only [mul_zero, Real.cosh_zero, mul_one]
  have hterm : ∀ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * YH (m + 1) k a b) ≤
      ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : 0 ≤ (m : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
      linarith
    apply mul_le_mul_of_nonneg_left _ hNk
    rw [Real.cosh_le_cosh]
    have hcd := nuH_contDiff (N := m + 1) (k := k) (by omega)
    have hcont : ContinuousOn (nuH (m + 1) k) (Set.Icc a b) := hcd.continuous.continuousOn
    have hmono := nu_mono hm hV hk.1 hk.2 ha hab
    have hle : ∀ u ∈ Set.Icc a b, nuH (m + 1) k u ≤ nuH (m + 1) k b :=
      fun u hu => hmono hu ⟨hab.le, le_rfl⟩ hu.2
    have hge : ∀ u ∈ Set.Icc a b, 0 ≤ nuH (m + 1) k u := fun u hu => (hV m hm k hk.1 hk.2).1 u (by linarith [hu.1])
    have hint : IntervalIntegrable (nuH (m + 1) k) MeasureTheory.volume a b := hcd.continuous.intervalIntegrable a b
    have hY : YH (m + 1) k a b = (∫ u in a..b, nuH (m + 1) k u) / (b - a) := YH_avg (by omega)
    have hup : (∫ u in a..b, nuH (m + 1) k u) ≤ (b - a) * nuH (m + 1) k b := by
      have := intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const hle
      simpa [mul_comm] using this
    have hlo : 0 ≤ ∫ u in a..b, nuH (m + 1) k u := intervalIntegral.integral_nonneg hab.le hge
    have hY0 : 0 ≤ YH (m + 1) k a b := by rw [hY]; exact div_nonneg hlo hτ.le
    have hYb : YH (m + 1) k a b ≤ nuH (m + 1) k b := by
      rw [hY, div_le_iff₀ hτ]; linarith
    have hpb := abs_le.mp (hP m hm b (by linarith) k hk.1 hk.2)
    rw [abs_of_nonneg (mul_nonneg hτ.le hY0)]
    have : (b - a) * YH (m + 1) k a b ≤ (b - a) * (Yt m k b + epsk m k b) :=
      mul_le_mul_of_nonneg_left (by linarith [hpb.2]) hτ.le
    exact this.trans (le_abs_self _)
  have hsum := Finset.sum_le_sum hterm
  linarith

/- ## 11. path averaging (wDH Q1/Q2) and H3 -/

set_option maxHeartbeats 4000000 in
theorem nu_cont :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ {m k : ℕ} (hk : k ≤ m), Continuous (nuH (m + 1) k) := by
  intro QH EH nuH
  have nuH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := @nuH_contDiff
  intro m k hk
  exact ((nuH_contDiff (N := m + 1) (k := k) (by omega)).continuous)

set_option maxHeartbeats 4000000 in
theorem nu_sq_cont :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ {m k : ℕ} (hk : k ≤ m), Continuous (fun u => nuH (m + 1) k u ^ 2) := by
  intro QH EH nuH
  have nu_cont : ∀ {m k : ℕ} (hk : k ≤ m), Continuous (nuH (m + 1) k) := @nu_cont
  intro m k hk
  exact ((nu_cont hk).pow 2)

/- variance bound on the path: `0 ≤ avg ν² − Y² ≤ τ² Vm² / 12` -/

set_option maxHeartbeats 4000000 in
theorem path_var :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (hV : Vbound) {m : ℕ} (hm : 30 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ} (ha : 0 ≤ a)
        (hab : a < b) (Vmk : ℝ) (hVm : ∀ u, a < u → u ≤ b → Vb m k u ≤ Vmk), 0 ≤ (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ∧
        (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ≤ (b - a) ^ 2 * Vmk ^ 2 / 12 := by
  intro QH YH EH nuH aU Rk Vb Vbound
  have nuH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := @nuH_contDiff
  have YH_avg : ∀ {N k : ℕ} (hk : k + 1 ≤ N) {a b : ℝ}, YH N k a b = (∫ u in a..b, nuH N k u) / (b - a) := @YH_avg
  intro hV m hm k hk1 hk a b ha hab Vmk hVm
  have hcd := nuH_contDiff (N := m + 1) (k := k) (by omega)
  have hY : YH (m + 1) k a b = (∫ u in a..b, nuH (m + 1) k u) / (b - a) := YH_avg (by omega)
  have hcont : ContinuousOn (nuH (m + 1) k) (Set.Icc a b) := hcd.continuous.continuousOn
  rw [hY]
  refine ⟨by linarith [avg_sq_le (nuH (m + 1) k) hab hcont], ?_⟩
  have hd1 : ContDiff ℝ 1 (deriv (nuH (m + 1) k)) := by
    have h := hcd
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h
    exact h.2.2
  have hdc : Continuous (deriv (nuH (m + 1) k)) := hd1.continuous
  have hbound : ∀ u ∈ Set.Icc a b, |deriv (nuH (m + 1) k) u| ≤ Vmk := by
    apply closed_ext hab (P := fun u => |deriv (nuH (m + 1) k) u| ≤ Vmk)
    · exact isClosed_le (continuous_abs.comp hdc) continuous_const
    · intro u hu1 hu2
      have h := (hV m hm k hk1 hk).2 u (by linarith)
      rw [abs_of_nonneg h.1]; exact h.2.trans (hVm u hu1 hu2)
  exact var_le (nuH (m + 1) k) (deriv (nuH (m + 1) k)) a b Vmk hab
    (fun u _ => ((hcd.differentiable (by norm_num)) u).hasDerivAt.hasDerivWithinAt) hbound hcont

/- **(i) on a path** from (Pa) -/

set_option maxHeartbeats 4000000 in
theorem path_E :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    ∀ (hC : LemmaC) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a)
        (hab : a < b) (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2))
        (Vm : ℕ → ℝ) (hVm : ∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k)
        (hJi : IntervalIntegrable (J1 m) MeasureTheory.volume a b)
        (hPa : (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a))
        (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) := by
  intro gprof Fprof LemmaCcos LemmaC QH YH EH nuH aU Yt Rk epsk Vb Profile08 Vbound J1
  have nuH_last : ∀ (m : ℕ) (u : ℝ), nuH (m + 1) m u = 0 := @nuH_last
  have YH_last : ∀ (m : ℕ) (a b : ℝ), YH (m + 1) m a b = 0 := @YH_last
  have outer_hL : ∀ {m : ℕ} (hm : 30 ≤ m) {b u : ℝ} (hu : 0 < u) (hub2 : u ≤ b)
        (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)), 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3 := @outer_hL
  have single_E : ∀ (hC : LemmaC) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (u : ℝ) (hu : 0 < u)
        (hL : 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3) (θ : ℝ), J1 m u ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ)) := @single_E
  have nu_sq_cont : ∀ {m k : ℕ} (hk : k ≤ m), Continuous (fun u => nuH (m + 1) k u ^ 2) := @nu_sq_cont
  have path_var : ∀ (hV : Vbound) {m : ℕ} (hm : 30 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ} (ha : 0 ≤ a)
        (hab : a < b) (Vmk : ℝ) (hVm : ∀ u, a < u → u ≤ b → Vb m k u ≤ Vmk), 0 ≤ (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ∧
        (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ≤ (b - a) ^ 2 * Vmk ^ 2 / 12 := @path_var
  intro hC hP hV m hm a b ha hab hout Vm hVm hJi hPa θ
  have hτ : 0 < b - a := by linarith
  -- the single-σ integrand
  set F : ℝ → ℝ := fun u => ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
      2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ)) with hF
  have hgi : ∀ k ∈ Finset.Ico 1 (m + 1), IntervalIntegrable
      (fun u => ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ))) MeasureTheory.volume a b := by
    intro k hk; rw [Finset.mem_Ico] at hk
    exact (continuous_const.mul ((nu_sq_cont (by omega)).mul continuous_const)).intervalIntegrable _ _
  have hsc : Continuous (fun u => ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (nuH (m + 1) k u ^ 2 * Real.cos (k * θ))) := by
    apply continuous_finsetSum; intro k hk; rw [Finset.mem_Ico] at hk
    exact continuous_const.mul ((nu_sq_cont (by omega)).mul continuous_const)
  have hsi := (hsc.intervalIntegrable (μ := MeasureTheory.volume) a b).const_mul (2 : ℝ)
  have hFi : IntervalIntegrable F MeasureTheory.volume a b := by
    have : Continuous F := continuous_const.add (continuous_const.mul hsc)
    exact this.intervalIntegrable a b
  -- ∫ F = τ c + 2 Σ (N − k) (∫ ν²) cos
  have hIF : ∫ u in a..b, F u = (b - a) * (((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2) +
      2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * ((∫ u in a..b, nuH (m + 1) k u ^ 2) * Real.cos (k * θ)) := by
    simp only [hF]
    rw [intervalIntegral.integral_add intervalIntegrable_const hsi, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hgi, smul_eq_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  -- ∫ J1 ≤ ∫ F (single σ on (a, b])
  have hJF : ∫ u in a..b, J1 m u ≤ ∫ u in a..b, F u := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    apply MeasureTheory.setIntegral_mono_on hJi.1 hFi.1 measurableSet_Ioc
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact single_E hC hP hV m hm u hu0 (outer_hL hm hu0 hu.2 hout) θ
  -- per-k variance terms
  have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
      ((m : ℝ) + 1 - k) * (((∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a)) * Real.cos (k * θ)) -
        (if k < m then ((m : ℝ) + 1 - k) * ((b - a) ^ 2 * Vm k ^ 2 / 12) else 0) ≤
      ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : 0 ≤ (m : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ m := by exact_mod_cast (Nat.lt_succ_iff.mp hk.2)
      linarith
    by_cases hkm : k < m
    · rw [if_pos hkm]
      obtain ⟨h0, h1⟩ := path_var hV hm hk.1 hkm ha hab (Vm k) (fun u hu1 hu2 => hVm k u hk.1 hkm hu1 hu2)
      set D := (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2
      have hcos := Real.abs_cos_le_one (k * θ)
      have hDc : |D * Real.cos (k * θ)| ≤ (b - a) ^ 2 * Vm k ^ 2 / 12 := by
        rw [abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_right h0 hcos).trans h1
      have := (abs_le.mp hDc).2
      have e : ((m : ℝ) + 1 - k) * (((∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a)) * Real.cos (k * θ)) -
          ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) = ((m : ℝ) + 1 - k) * (D * Real.cos (k * θ)) := by
        simp only [D]; ring
      have : ((m : ℝ) + 1 - k) * (D * Real.cos (k * θ)) ≤ ((m : ℝ) + 1 - k) * ((b - a) ^ 2 * Vm k ^ 2 / 12) :=
        mul_le_mul_of_nonneg_left this hNk
      linarith
    · rw [if_neg hkm]
      have hkm' : k = m := by omega
      have h0 : ∫ u in a..b, nuH (m + 1) k u ^ 2 = 0 := by rw [hkm']; simp [nuH_last]
      rw [h0, hkm', YH_last]; simp
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hif : ∑ k ∈ Finset.Ico 1 (m + 1), (if k < m then ((m : ℝ) + 1 - k) * ((b - a) ^ 2 * Vm k ^ 2 / 12) else 0) =
      (b - a) ^ 2 / 12 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    have hfilt : Finset.filter (fun k => k < m) (Finset.Ico 1 (m + 1)) = Finset.Ico 1 m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hif] at hsum
  -- divide ∫ F by τ
  have hτ0 : b - a ≠ 0 := ne_of_gt hτ
  have hdiv : (∫ u in a..b, F u) / (b - a) = ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
      2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (((∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a)) * Real.cos (k * θ)) := by
    rw [hIF, add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    · field_simp
    · apply Finset.sum_congr rfl; intro k _; field_simp
  have hJF' : (∫ u in a..b, J1 m u) / (b - a) ≤ (∫ u in a..b, F u) / (b - a) := div_le_div_of_nonneg_right hJF hτ.le
  rw [hdiv] at hJF'
  have hS0 : 0 ≤ ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 := by
    apply Finset.sum_nonneg; intro k hk; rw [Finset.mem_Ico] at hk
    have : (k : ℝ) ≤ m := by exact_mod_cast hk.2.le
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith [hsum, hJF', hPa, hS0]

/- ## 12. (ii) on a path from (Pb): Jensen gap of `χ` along the path -/

set_option maxHeartbeats 4000000 in
theorem chi_tangent :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    ∀ (τ x Y : ℝ) (hτ : 0 ≤ τ), chi τ Y + chid τ Y * (x - Y) ≤ chi τ x := by
  intro chi chid
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  have h_chid : chid = fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2 := rfl
  intro τ x Y hτ
  simp only [h_chi, h_chid]
  have hx : Real.exp (-(τ * x)) = Real.exp (-(τ * Y)) * Real.exp (-(τ * (x - Y))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.add_one_le_exp (-(τ * (x - Y)))
  have hE := Real.exp_pos (-(τ * Y))
  rw [hx]
  nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]

set_option maxHeartbeats 4000000 in
theorem chi_cont :
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    ∀ (τ : ℝ), Continuous (chi τ) := by
  intro chi
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  intro τ
  simp only [h_chi]; fun_prop

/- Jensen gap of `χ` along the path: `0 ≤ avg χ(ν) − χ(Y) ≤ (τ²/4) e^{−τ ℓ} (avg ν² − Y²)` -/

set_option maxHeartbeats 4000000 in
theorem path_chi :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (hP : Profile08) (hV : Vbound) {m : ℕ} (hm : 30 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ}
        (ha : 0 ≤ a) (hab : a < b) {τ : ℝ} (hτ : 0 ≤ τ) (lok : ℝ)
        (hlo : ∀ u, a < u → u ≤ b → lok ≤ max 0 (Yt m k u - epsk m k u)), 0 ≤ (∫ u in a..b, chi τ (nuH (m + 1) k u)) / (b - a) - chi τ (YH (m + 1) k a b) ∧
        (∫ u in a..b, chi τ (nuH (m + 1) k u)) / (b - a) - chi τ (YH (m + 1) k a b) ≤
          τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2) := by
  intro gprof chi QH YH EH nuH aU Yt Rk epsk Vb Profile08 Vbound
  let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2)
  have h_chid : chid = fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2 := rfl
  have chi_gap : ∀ (τ ℓ x Y : ℝ) (hτ : 0 ≤ τ) (hx : ℓ ≤ x) (hY : ℓ ≤ Y), chi τ x - chi τ Y - (τ - τ * Real.exp (-(τ * Y))) / 2 * (x - Y) ≤
          τ ^ 2 / 4 * Real.exp (-(τ * ℓ)) * (x - Y) ^ 2 := @chi_gap
  have YH_avg : ∀ {N k : ℕ} (hk : k + 1 ≤ N) {a b : ℝ}, YH N k a b = (∫ u in a..b, nuH N k u) / (b - a) := @YH_avg
  have nu_cont : ∀ {m k : ℕ} (hk : k ≤ m), Continuous (nuH (m + 1) k) := @nu_cont
  have chi_tangent : ∀ (τ x Y : ℝ) (hτ : 0 ≤ τ), chi τ Y + chid τ Y * (x - Y) ≤ chi τ x := @chi_tangent
  have chi_cont : ∀ (τ : ℝ), Continuous (chi τ) := @chi_cont
  intro hP hV m hm k hk1 hk a b ha hab τ hτ lok hlo
  have hT : 0 < b - a := by linarith
  have hνc : Continuous (nuH (m + 1) k) := nu_cont (by omega)
  have hY : YH (m + 1) k a b = (∫ u in a..b, nuH (m + 1) k u) / (b - a) := YH_avg (by omega)
  set Y := YH (m + 1) k a b with hYdef
  set ν := nuH (m + 1) k
  have hIν : ∫ u in a..b, ν u = (b - a) * Y := by rw [hY]; field_simp
  have hiν : IntervalIntegrable ν MeasureTheory.volume a b := hνc.intervalIntegrable _ _
  have hiν2 : IntervalIntegrable (fun u => ν u ^ 2) MeasureTheory.volume a b := (hνc.pow 2).intervalIntegrable _ _
  have hiχ : IntervalIntegrable (fun u => chi τ (ν u)) MeasureTheory.volume a b :=
    ((chi_cont τ).comp hνc).intervalIntegrable _ _
  -- lo ≤ ν on [a, b]
  have hloν : ∀ u ∈ Set.Icc a b, lok ≤ ν u := by
    apply closed_ext hab (P := fun u => lok ≤ ν u) (isClosed_le continuous_const hνc)
    intro u hu1 hu2
    have hu0 : 0 < u := by linarith
    have hp := abs_le.mp (hP m hm u hu0 k hk1 hk)
    have hn := (hV m hm k hk1 hk).1 u hu0.le
    exact (hlo u hu1 hu2).trans (max_le hn (by linarith [hp.1]))
  have hloY : lok ≤ Y := by
    have := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hiν hloν
    rw [intervalIntegral.integral_const, smul_eq_mul, hIν] at this
    nlinarith
  -- ∫ of the tangent-line remainder
  have hlin : ∫ u in a..b, (chi τ Y + chid τ Y * (ν u - Y)) = (b - a) * chi τ Y := by
    have e : (fun u => chi τ Y + chid τ Y * (ν u - Y)) = fun u => chid τ Y * ν u + (chi τ Y - chid τ Y * Y) := by
      funext u; ring
    rw [e, intervalIntegral.integral_add (hiν.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hIν]
    ring
  have hsq : ∫ u in a..b, (ν u - Y) ^ 2 = (∫ u in a..b, ν u ^ 2) - (b - a) * Y ^ 2 := by
    have e : (fun u => (ν u - Y) ^ 2) = fun u => (ν u ^ 2 - 2 * Y * ν u) + Y ^ 2 := by funext u; ring
    rw [e, intervalIntegral.integral_add (hiν2.sub (hiν.const_mul _)) intervalIntegrable_const, intervalIntegral.integral_sub hiν2 (hiν.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hIν]
    ring
  have hlinc : IntervalIntegrable (fun u => chi τ Y + chid τ Y * (ν u - Y)) MeasureTheory.volume a b :=
    (continuous_const.add (continuous_const.mul (hνc.sub continuous_const))).intervalIntegrable _ _
  -- lower bound
  have hlow : (b - a) * chi τ Y ≤ ∫ u in a..b, chi τ (ν u) := by
    rw [← hlin]
    exact intervalIntegral.integral_mono_on hab.le hlinc hiχ (fun u _ => chi_tangent τ (ν u) Y hτ)
  -- upper bound
  have hup : ∫ u in a..b, chi τ (ν u) ≤ (b - a) * chi τ Y +
      τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, ν u ^ 2) - (b - a) * Y ^ 2) := by
    have hg : ∀ u ∈ Set.Icc a b, chi τ (ν u) ≤ (chi τ Y + chid τ Y * (ν u - Y)) +
        τ ^ 2 / 4 * Real.exp (-(τ * lok)) * (ν u - Y) ^ 2 := by
      intro u hu
      have := chi_gap τ lok (ν u) Y hτ (hloν u hu) hloY
      simp only [h_chid]; linarith
    have hsqc : Continuous (fun u => (ν u - Y) ^ 2) := (hνc.sub continuous_const).pow 2
    have hsqi := (hsqc.intervalIntegrable (μ := MeasureTheory.volume) a b).const_mul (τ ^ 2 / 4 * Real.exp (-(τ * lok)))
    have hrc : IntervalIntegrable (fun u => (chi τ Y + chid τ Y * (ν u - Y)) +
        τ ^ 2 / 4 * Real.exp (-(τ * lok)) * (ν u - Y) ^ 2) MeasureTheory.volume a b := hlinc.add hsqi
    have hR : ∫ u in a..b, ((chi τ Y + chid τ Y * (ν u - Y)) + τ ^ 2 / 4 * Real.exp (-(τ * lok)) * (ν u - Y) ^ 2) =
        (b - a) * chi τ Y + τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, ν u ^ 2) - (b - a) * Y ^ 2) := by
      rw [intervalIntegral.integral_add hlinc hsqi, intervalIntegral.integral_const_mul, hlin, hsq]
    have := intervalIntegral.integral_mono_on hab.le hiχ hrc hg
    rw [hR] at this
    exact this
  constructor
  · rw [sub_nonneg, le_div_iff₀ hT]; linarith
  · have e : (∫ u in a..b, chi τ (ν u)) / (b - a) - chi τ Y ≤
        τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, ν u ^ 2) - (b - a) * Y ^ 2) / (b - a) := by
      rw [div_sub' (ne_of_gt hT)]
      exact div_le_div_of_nonneg_right (by linarith) hT.le
    have e2 : τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, ν u ^ 2) - (b - a) * Y ^ 2) / (b - a) =
        τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, ν u ^ 2) / (b - a) - Y ^ 2) := by
      field_simp
    linarith

/- ## 13. (ii) on a path, H3 for one path, and H3 (verbatim site text) from the named inputs -/

/- **(ii) on a path** from (Pb) -/

set_option maxHeartbeats 4000000 in
theorem path_Q :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    ∀ (hH : Huber) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a)
        (hab : a < b) (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2))
        (Vm lo : ℕ → ℝ)
        (hVm : ∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u))
        (hPb : ∀ u, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a))
        (θ : ℝ), 0 < ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
          ((m : ℝ) + 1) * chi (b - a) ((m : ℝ) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi (b - a) (YH (m + 1) k a b) * Real.cos (k * θ)) := by
  intro gprof gprofH hub Fhub HuberCcos Huber chi QH YH EH nuH aU Yt Rk epsk Vb Profile08 Vbound chid Jb
  have nuH_last : ∀ (m : ℕ) (u : ℝ), nuH (m + 1) m u = 0 := @nuH_last
  have YH_last : ∀ (m : ℕ) (a b : ℝ), YH (m + 1) m a b = 0 := @YH_last
  have outer_hL : ∀ {m : ℕ} (hm : 30 ≤ m) {b u : ℝ} (hu : 0 < u) (hub2 : u ≤ b)
        (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)), 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3 := @outer_hL
  have chi_zero : ∀ (τ : ℝ), chi τ 0 = 0 := @chi_zero
  have single_Q : ∀ (hH : Huber) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (u : ℝ) (hu : 0 < u)
        (hL : 208 ≤ 2025 * aU u ^ 4 * (m : ℝ) ^ 3) (τ : ℝ) (hτ : 0 < τ) (θ : ℝ), Jb m u τ ≤ ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
          ((m : ℝ) + 1) * chi τ ((m : ℝ) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ)) := @single_Q
  have nu_cont : ∀ {m k : ℕ} (hk : k ≤ m), Continuous (nuH (m + 1) k) := @nu_cont
  have path_var : ∀ (hV : Vbound) {m : ℕ} (hm : 30 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ} (ha : 0 ≤ a)
        (hab : a < b) (Vmk : ℝ) (hVm : ∀ u, a < u → u ≤ b → Vb m k u ≤ Vmk), 0 ≤ (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ∧
        (∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2 ≤ (b - a) ^ 2 * Vmk ^ 2 / 12 := @path_var
  have chi_cont : ∀ (τ : ℝ), Continuous (chi τ) := @chi_cont
  have path_chi : ∀ (hP : Profile08) (hV : Vbound) {m : ℕ} (hm : 30 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) {a b : ℝ}
        (ha : 0 ≤ a) (hab : a < b) {τ : ℝ} (hτ : 0 ≤ τ) (lok : ℝ)
        (hlo : ∀ u, a < u → u ≤ b → lok ≤ max 0 (Yt m k u - epsk m k u)), 0 ≤ (∫ u in a..b, chi τ (nuH (m + 1) k u)) / (b - a) - chi τ (YH (m + 1) k a b) ∧
        (∫ u in a..b, chi τ (nuH (m + 1) k u)) / (b - a) - chi τ (YH (m + 1) k a b) ≤
          τ ^ 2 / 4 * Real.exp (-(τ * lok)) * ((∫ u in a..b, nuH (m + 1) k u ^ 2) / (b - a) - YH (m + 1) k a b ^ 2) := @path_chi
  intro hH hP hV m hm a b ha hab hout Vm lo hVm hPb θ
  have hτ : 0 < b - a := by linarith
  set τ := b - a with hτdef
  set c := τ ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-(τ * lo k)) * Vm k ^ 2 with hc
  set C0 := ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
    ((m : ℝ) + 1) * chi τ ((m : ℝ) / 2) with hC0
  have hgc : ∀ k ∈ Finset.Ico 1 (m + 1),
      Continuous (fun u => ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ))) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    exact continuous_const.mul (((chi_cont τ).comp (nu_cont (by omega))).mul continuous_const)
  set G : ℝ → ℝ := fun u => C0 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ))
    with hG
  have hGc : Continuous G := continuous_const.add (continuous_const.mul (continuous_finsetSum _ hgc))
  have hgi : ∀ k ∈ Finset.Ico 1 (m + 1), IntervalIntegrable
      (fun u => ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ))) MeasureTheory.volume a b :=
    fun k hk => (hgc k hk).intervalIntegrable _ _
  -- G > c on (a, b)
  have hGpos : 0 < ∫ u in a..b, (G u - c) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on ((hGc.sub continuous_const).intervalIntegrable _ _) _ hab
    intro u hu
    show 0 < G u - c
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 := single_Q hH hP hV m hm u hu0 (outer_hL hm hu0 hu.2.le hout) τ hτ θ
    have h2 := hPb u hu.1 hu.2.le
    have : Jb m u τ ≤ G u := by simp only [hG, hC0]; linarith
    linarith
  -- ∫ G
  have hIG : ∫ u in a..b, G u = τ * C0 +
      2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * ((∫ u in a..b, chi τ (nuH (m + 1) k u)) * Real.cos (k * θ)) := by
    have hsc : Continuous (fun u => ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi τ (nuH (m + 1) k u) * Real.cos (k * θ))) :=
      continuous_finsetSum _ hgc
    have hsi := (hsc.intervalIntegrable (μ := MeasureTheory.volume) a b).const_mul (2 : ℝ)
    simp only [hG]
    rw [intervalIntegral.integral_add intervalIntegrable_const hsi, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hgi, smul_eq_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hIGc : ∫ u in a..b, (G u - c) = (∫ u in a..b, G u) - τ * c := by
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  -- per-k Jensen gaps
  have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
      ((m : ℝ) + 1 - k) * (((∫ u in a..b, chi τ (nuH (m + 1) k u)) / τ) * Real.cos (k * θ)) -
        (if k < m then ((m : ℝ) + 1 - k) * (τ ^ 4 / 48 * Real.exp (-(τ * lo k)) * Vm k ^ 2) else 0) ≤
      ((m : ℝ) + 1 - k) * (chi τ (YH (m + 1) k a b) * Real.cos (k * θ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNk : 0 ≤ (m : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ m := by exact_mod_cast (Nat.lt_succ_iff.mp hk.2)
      linarith
    by_cases hkm : k < m
    · rw [if_pos hkm]
      obtain ⟨g0, g1⟩ := path_chi hP hV hm hk.1 hkm ha hab hτ.le (lo k)
        (fun u hu1 hu2 => (hVm k u hk.1 hkm hu1 hu2).2)
      obtain ⟨v0, v1⟩ := path_var hV hm hk.1 hkm ha hab (Vm k) (fun u hu1 hu2 => (hVm k u hk.1 hkm hu1 hu2).1)
      set g := (∫ u in a..b, chi τ (nuH (m + 1) k u)) / τ - chi τ (YH (m + 1) k a b)
      have hE0 : 0 ≤ τ ^ 2 / 4 * Real.exp (-(τ * lo k)) := by positivity
      have hgb : g ≤ τ ^ 4 / 48 * Real.exp (-(τ * lo k)) * Vm k ^ 2 := by
        have := mul_le_mul_of_nonneg_left v1 hE0
        have e : τ ^ 2 / 4 * Real.exp (-(τ * lo k)) * (τ ^ 2 * Vm k ^ 2 / 12) = τ ^ 4 / 48 * Real.exp (-(τ * lo k)) * Vm k ^ 2 := by
          ring
        linarith
      have hcos := Real.abs_cos_le_one (k * θ)
      have hgc' : g * Real.cos (k * θ) ≤ τ ^ 4 / 48 * Real.exp (-(τ * lo k)) * Vm k ^ 2 := by
        have := le_abs_self (g * Real.cos (k * θ))
        rw [abs_mul, abs_of_nonneg g0] at this
        exact this.trans ((mul_le_of_le_one_right g0 hcos).trans hgb)
      have e : ((m : ℝ) + 1 - k) * (((∫ u in a..b, chi τ (nuH (m + 1) k u)) / τ) * Real.cos (k * θ)) -
          ((m : ℝ) + 1 - k) * (chi τ (YH (m + 1) k a b) * Real.cos (k * θ)) = ((m : ℝ) + 1 - k) * (g * Real.cos (k * θ)) := by
        simp only [g]; ring
      have := mul_le_mul_of_nonneg_left hgc' hNk
      linarith
    · rw [if_neg hkm]
      have hkm' : k = m := by omega
      have h0 : ∫ u in a..b, chi τ (nuH (m + 1) k u) = 0 := by rw [hkm']; simp [nuH_last, chi_zero]
      rw [h0, hkm', YH_last, chi_zero]; simp
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum
  have hif : ∑ k ∈ Finset.Ico 1 (m + 1),
      (if k < m then ((m : ℝ) + 1 - k) * (τ ^ 4 / 48 * Real.exp (-(τ * lo k)) * Vm k ^ 2) else 0) = c / 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hc, Finset.mul_sum, Finset.sum_div]
    have hfilt : Finset.filter (fun k => k < m) (Finset.Ico 1 (m + 1)) = Finset.Ico 1 m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hif] at hsum
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hdiv : (∫ u in a..b, G u) / τ = C0 +
      2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (((∫ u in a..b, chi τ (nuH (m + 1) k u)) / τ) * Real.cos (k * θ)) := by
    rw [hIG, add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    · field_simp
    · apply Finset.sum_congr rfl; intro k _; field_simp
  have hpos : c < (∫ u in a..b, G u) / τ := by
    rw [lt_div_iff₀ hτ]; linarith
  rw [hdiv] at hpos
  linarith

/- **H3 for one path** from the named inputs -/

set_option maxHeartbeats 4000000 in
theorem H3core :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    let PathCell : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a b : ℝ) => (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
      ∃ Vm lo : ℕ → ℝ,
        (∀ k : ℕ, ∀ u : ℝ, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u)) ∧
        (IntervalIntegrable (J1 m) MeasureTheory.volume a b ∧
          (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a)) ∧
        (∀ u : ℝ, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a)));
    let PathCells : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
        (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) → PathCell m a b);
    ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound) (hcell : PathCells)
        (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hlog : b - a < 2 * Real.log 3)
        (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)), (∀ θ : ℝ, 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
            2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) ∧
          0 < ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
            ((m : ℝ) + 1) * chi (b - a) ((m : ℝ) / 2) +
            2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi (b - a) (YH (m + 1) k a b) * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * YH (m + 1) k a b) <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2)) := by
  intro gprof Fprof LemmaCcos LemmaC gprofH hub Fhub HuberCcos Huber chi QH YH EH nuH aU Yt Rk epsk Vb Profile08 Vbound chid J1 Jb PathCell PathCells
  have dd_branch : ∀ (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
        (hDD : 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))), 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * YH (m + 1) k a b) <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2)) := @dd_branch
  have path_E : ∀ (hC : LemmaC) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a)
        (hab : a < b) (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2))
        (Vm : ℕ → ℝ) (hVm : ∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k)
        (hJi : IntervalIntegrable (J1 m) MeasureTheory.volume a b)
        (hPa : (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a))
        (θ : ℝ), 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) := @path_E
  have path_Q : ∀ (hH : Huber) (hP : Profile08) (hV : Vbound) (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a)
        (hab : a < b) (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2))
        (Vm lo : ℕ → ℝ)
        (hVm : ∀ k u, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u))
        (hPb : ∀ u, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a))
        (θ : ℝ), 0 < ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
          ((m : ℝ) + 1) * chi (b - a) ((m : ℝ) / 2) +
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi (b - a) (YH (m + 1) k a b) * Real.cos (k * θ)) := @path_Q
  intro hC hH hP hV hcell m hm a b ha hab hlog hout
  rcases hcell m hm a b ha hab hlog hout with hDD | ⟨Vm, lo, hVl, ⟨hJi, hPa⟩, hPb⟩
  · exact Or.inr (dd_branch hP hV m hm a b ha hab hDD)
  · refine Or.inl (fun θ => ⟨?_, ?_⟩)
    · exact path_E hC hP hV m hm a b ha hab hout Vm (fun k u h1 h2 h3 h4 => (hVl k u h1 h2 h3 h4).1) hJi hPa θ
    · exact path_Q hH hP hV m hm a b ha hab hout Vm lo hVl hPb θ

/- verbatim copy of the draft site hypothesis H3 (r11/hyps_body.lean.txt) -/

/- **H3 (site text) ⇐ Lemma C ∧ Huber ∧ Profile08 ∧ Vbound ∧ PathCells** -/

set_option maxHeartbeats 4000000 in
theorem H3_of_parts :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    let PathCell : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a b : ℝ) => (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
      ∃ Vm lo : ℕ → ℝ,
        (∀ k : ℕ, ∀ u : ℝ, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u)) ∧
        (IntervalIntegrable (J1 m) MeasureTheory.volume a b ∧
          (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a)) ∧
        (∀ u : ℝ, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a)));
    let PathCells : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
        (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) → PathCell m a b);
    let H3text : Prop := (∀ N : ℕ, 31 ≤ N →
        let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
          ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
        let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
          ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
        ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
          (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
          (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
            0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
              (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
                (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
            2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
              (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2)));
    ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound) (hcell : PathCells), H3text := by
  intro gprof Fprof LemmaCcos LemmaC gprofH hub Fhub HuberCcos Huber chi QH EH nuH aU Yt Rk epsk Vb Profile08 Vbound chid J1 Jb PathCell PathCells H3text
  have h_chi : chi = fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2 := rfl
  let YH : (ℕ) → (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (N k : ℕ) (a b : ℝ) => ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (QH N k (Real.exp b)) - Real.log (QH N k (Real.exp a))) / (b - a))
  have H3core : ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound) (hcell : PathCells)
        (m : ℕ) (hm : 30 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hlog : b - a < 2 * Real.log 3)
        (hout : (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2)), (∀ θ : ℝ, 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ 2 +
            2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (YH (m + 1) k a b ^ 2 * Real.cos (k * θ)) ∧
          0 < ((m : ℝ) + 1) + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cos (k * θ) +
            ((m : ℝ) + 1) * chi (b - a) ((m : ℝ) / 2) +
            2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * (chi (b - a) (YH (m + 1) k a b) * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 (m + 1), ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * YH (m + 1) k a b) <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2)) := @H3core
  intro hC hH hP hV hcell
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  intro Q Y a b ha hab hlog hout
  have hm : 30 ≤ m := by omega
  have hc1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hc2 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hY : ∀ k, Y k a b = YH (m + 1) k a b := fun k => rfl
  simp only [hY]
  rw [hc2] at hout ⊢
  rw [hc1]
  rcases H3core hC hH hP hV hcell m hm a b ha hab hlog hout with h | h
  · refine Or.inl (fun θ => ⟨(h θ).1, ?_⟩)
    have h2 := (h θ).2
    simp only [h_chi] at h2
    have e : ((m : ℝ) + 1) * ((b - a) * ((m : ℝ) / 2) - 1 + Real.exp (-((b - a) * ((m : ℝ) / 2)))) / 2 =
        ((m : ℝ) + 1) * (((b - a) * ((m : ℝ) / 2) - 1 + Real.exp (-((b - a) * ((m : ℝ) / 2)))) / 2) := by ring
    rw [e]; exact h2
  · exact Or.inr h

/- ## 14. Palindromy: `E_k` is even, so `ν_k(0) = 0` and (b) needs only `0 ≤ ν_k' ≤ Vb_k` on `u > 0` -/

set_option maxHeartbeats 4000000 in
theorem QH_palin :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    ∀ {m k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : 0 < x), x ^ (m - k) * QH (m + 1) k (x⁻¹) = QH (m + 1) k x := by
  intro QH
  have h_QH : QH = fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := rfl
  intro m k hk x hx
  simp only [h_QH]
  simp only [Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  have hn : m + 1 - k = (m - k) + 1 := by omega
  rw [hn, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_range] at hq
  have hq' : q ≤ m - k := by omega
  have e1 : m - k + 1 - 1 - q = m - k - q := by omega
  rw [e1]
  have c1 : m.choose (m - k - q) = m.choose (k + q) := by
    rw [show m - k - q = m - (k + q) by omega, Nat.choose_symm (by omega)]
  have c2 : m.choose (k + (m - k - q)) = m.choose q := by
    rw [show k + (m - k - q) = m - q by omega, Nat.choose_symm (by omega)]
  have e2 : m - k - (m - k - q) = q := by omega
  rw [c1, c2, e2]
  have hx0 : x ≠ 0 := ne_of_gt hx
  have e3 : x ^ (m - k) * (x⁻¹ ^ q) = x ^ (m - k - q) := by
    rw [inv_pow, ← pow_sub₀ x hx0 hq']
  calc x ^ (m - k) * ((m.choose (k + q) : ℝ) * (m.choose q : ℝ) * x⁻¹ ^ q)
      = (m.choose (k + q) : ℝ) * (m.choose q : ℝ) * (x ^ (m - k) * x⁻¹ ^ q) := by ring
    _ = (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * x ^ (m - k - q) := by rw [e3]; ring

set_option maxHeartbeats 4000000 in
theorem EH_even :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ {m k : ℕ} (hk : k ≤ m) (u : ℝ), EH (m + 1) k (-u) = EH (m + 1) k u := by
  intro QH EH
  have h_EH : EH = fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)) := rfl
  have QH_pos : ∀ {N k : ℕ} (hk : k + 1 ≤ N) {x : ℝ} (hx : 0 < x), 0 < QH N k x := @QH_pos
  have QH_palin : ∀ {m k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : 0 < x), x ^ (m - k) * QH (m + 1) k (x⁻¹) = QH (m + 1) k x := @QH_palin
  intro m k hk u
  simp only [h_EH]
  have hx : 0 < Real.exp u := Real.exp_pos u
  have hP := QH_palin hk hx
  rw [Real.exp_neg]
  have hQ : QH (m + 1) k ((Real.exp u)⁻¹) = QH (m + 1) k (Real.exp u) / Real.exp u ^ (m - k) := by
    rw [← hP]; field_simp
  have hpos : 0 < QH (m + 1) k (Real.exp u) := QH_pos (by omega) hx
  rw [hQ, Real.log_div (ne_of_gt hpos) (by positivity), ← Real.exp_nat_mul, Real.log_exp]
  have hc : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hk]
  rw [hc]; push_cast; ring

lemma deriv_zero_of_even (f : ℝ → ℝ) (hf : ∀ u, f (-u) = f u) : deriv f 0 = 0 := by
  have h1 : deriv (fun u => f (-u)) 0 = -deriv f 0 := by rw [deriv_comp_neg]; simp
  have h2 : (fun u => f (-u)) = f := funext hf
  rw [h2] at h1
  linarith

set_option maxHeartbeats 4000000 in
theorem nuH_zero :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    ∀ {m k : ℕ} (hk : k ≤ m), nuH (m + 1) k 0 = 0 := by
  intro QH EH nuH
  have h_nuH : nuH = fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u := rfl
  have EH_even : ∀ {m k : ℕ} (hk : k ≤ m) (u : ℝ), EH (m + 1) k (-u) = EH (m + 1) k u := @EH_even
  intro m k hk
  simp only [h_nuH]
  exact deriv_zero_of_even _ (EH_even hk)

/- (b) as stated by wDH: `0 ≤ ν_k' ≤ Vb_k` on `u > 0` -/

set_option maxHeartbeats 4000000 in
theorem vbound_of :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    let Vbound' : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (hV : Vbound'), Vbound := by
  intro QH EH nuH aU Rk Vb Vbound Vbound'
  have nuH_contDiff : ∀ {N k : ℕ} (hk : k + 1 ≤ N), ContDiff ℝ 2 (nuH N k) := @nuH_contDiff
  have nuH_zero : ∀ {m k : ℕ} (hk : k ≤ m), nuH (m + 1) k 0 = 0 := @nuH_zero
  intro hV
  intro m hm k hk1 hk
  refine ⟨fun u hu => ?_, hV m hm k hk1 hk⟩
  rcases hu.lt_or_eq with hu | hu
  · have hcd := nuH_contDiff (N := m + 1) (k := k) (by omega)
    have hmono : MonotoneOn (nuH (m + 1) k) (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcd.continuous.continuousOn
        (hcd.differentiable (by norm_num)).differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      exact (hV m hm k hk1 hk x hx.1).1
    have := hmono ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu.le
    rw [nuH_zero hk.le] at this
    exact this
  · rw [← hu, nuH_zero hk.le]

/- **H3 (site text) ⇐ Lemma C ∧ Huber ∧ (a) ∧ (b) ∧ (c)** with (b) exactly as stated by wDH -/

set_option maxHeartbeats 4000000 in
theorem H3_of_parts' :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    let PathCell : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a b : ℝ) => (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
      ∃ Vm lo : ℕ → ℝ,
        (∀ k : ℕ, ∀ u : ℝ, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u)) ∧
        (IntervalIntegrable (J1 m) MeasureTheory.volume a b ∧
          (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a)) ∧
        (∀ u : ℝ, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a)));
    let PathCells : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
        (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) → PathCell m a b);
    let H3text : Prop := (∀ N : ℕ, 31 ≤ N →
        let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
          ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
        let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
          ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
        ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
          (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
          (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
            0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
              (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
                (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
            2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
              (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2)));
    let Vbound' : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound') (hcell : PathCells), H3text := by
  intro gprof Fprof LemmaCcos LemmaC gprofH hub Fhub HuberCcos Huber chi QH EH nuH aU Yt Rk epsk Vb Profile08 chid J1 Jb PathCell PathCells H3text Vbound'
  let Vbound : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        (∀ u : ℝ, 0 ≤ u → 0 ≤ nuH (m + 1) k u) ∧
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u)
  have H3_of_parts : ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound) (hcell : PathCells), H3text := @H3_of_parts
  have vbound_of : ∀ (hV : Vbound'), Vbound := @vbound_of
  intro hC hH hP hV hcell
  exact (H3_of_parts hC hH hP (vbound_of hV) hcell)

/- ## 15. Bridge to the def-free R2.H3.R1 hypothesis texts (r12/r2h3r1_hyps.lean.txt, copied verbatim as KH1..KH4) -/

/- LEMMA C (τ → 0), actual outer profile `g(t) = (√(1+a²) − √(a²+t²))(1 + a²/(2m(a²+t²)))`: in the outer regime
`a·m ≥ L0(m) = (2/3)(0.52 m)^{1/4}` (⟺ `2025 a⁴ m³ ≥ 208`) the cosine transform of `(1 − (m/(m+1)) t) g(t)²` on `[0,1]` is
nonnegative. -/

/- HUBER LEMMA (finite τ): the same for the Huber profiles `(1 − (m/(m+1)) t) h_z(g(t))`, every level `0 < z ≤ g(0)`,
`h_z(y) = y²/2` (`y ≤ z`), `z y − z²/2` (`y > z`). -/

/- TWO-TERM PROFILE (constant 0.08) and the bound on `ν_k'`, `ν_k = E_k'`, `E_k(u) = ((k − m)/2) u + log Q_k(e^u)`
(`Q_k` as in the statement, `N = m + 1`), `a = 1/sinh(u/2)`, `R = √(a² + (k/m)²)`, for `u > 0`, `1 ≤ k < m`:
`|ν_k − (m/2) g(k/m)| ≤ 0.08/(m R)` and `0 ≤ ν_k' ≤ m a² (√(1+a²) − R)/(4R) + 0.08`. -/

/- OUTER PATH CELLS (`τ = b − a`): diagonal dominance with the profile upper bounds, or the two path budgets (Pa), (Pb). -/

set_option maxHeartbeats 4000000 in
theorem lemmaC_of_K :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2);
    let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t));
    let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ);
    ∀ (h : H1), LemmaC := by
  intro gprof Fprof LemmaCcos LemmaC
  intro h
  exact (h)

set_option maxHeartbeats 4000000 in
theorem huber_of_K :
    let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2);
    let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t));
    let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t));
    let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ);
    ∀ (h : H2), Huber := by
  intro gprofH hub Fhub HuberCcos Huber
  intro h
  intro m hm a ha hL z hz0 hz ξ
  exact h m hm a ha hL z hz0 hz ξ

set_option maxHeartbeats 4000000 in
theorem EH_text :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    ∀ (m k : ℕ), EH (m + 1) k = fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
        (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q)) := by
  intro QH EH
  have h_QH : QH = fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := rfl
  have h_EH : EH = fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)) := rfl
  intro m k
  funext u
  simp only [h_EH, h_QH, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

set_option maxHeartbeats 4000000 in
theorem prof_of_K :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u);
    ∀ (h : H3), Profile08 := by
  intro gprof QH EH nuH aU Yt Rk epsk Profile08
  have h_nuH : nuH = fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u := rfl
  have EH_text : ∀ (m k : ℕ), EH (m + 1) k = fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
        (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q)) := @EH_text
  intro h
  intro m hm u hu k hk1 hk
  have h' := (h m hm k hk1 hk u hu).1
  simp only [h_nuH]; rw [EH_text]
  exact h'

set_option maxHeartbeats 4000000 in
theorem vb_of_K :
    let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q));
    let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)));
    let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let Vbound' : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u);
    ∀ (h : H3), Vbound' := by
  intro QH EH nuH aU Rk Vb Vbound'
  have h_nuH : nuH = fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u := rfl
  have EH_text : ∀ (m k : ℕ), EH (m + 1) k = fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
        (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q)) := @EH_text
  intro h
  intro m hm k hk1 hk u hu
  have h' := (h m hm k hk1 hk u hu).2
  have e : nuH (m + 1) k = deriv (fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
      (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q))) := by
    funext v; simp only [h_nuH]; rw [EH_text]
  rw [e]
  exact h'

set_option maxHeartbeats 4000000 in
theorem cells_of_K :
    let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))));
    let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2);
    let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2));
    let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m));
    let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2));
    let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u));
    let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25);
    let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2);
    let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2));
    let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u));
    let PathCell : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a b : ℝ) => (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
      ∃ Vm lo : ℕ → ℝ,
        (∀ k : ℕ, ∀ u : ℝ, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u)) ∧
        (IntervalIntegrable (J1 m) MeasureTheory.volume a b ∧
          (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a)) ∧
        (∀ u : ℝ, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a)));
    let PathCells : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
        (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) → PathCell m a b);
    ∀ (h : H4), PathCells := by
  intro gprof chi aU Yt Rk epsk Vb chid J1 Jb PathCell PathCells
  intro h
  intro m hm a b ha hab hlog hout
  rcases h m hm a b ha hab hlog hout with hDD | ⟨Vm, lo, h1, h2, h3, h4⟩
  · exact Or.inl hDD
  · exact Or.inr ⟨Vm, lo, h1, ⟨h2, h3⟩, h4⟩

/- **main of the def-free reduction R2.H3.R1** (here with the local copies KH1..KH4 and H3text) -/

set_option maxHeartbeats 4000000 in
theorem main_K :
    let H3text : Prop := (∀ N : ℕ, 31 ≤ N →
        let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
          ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
        let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
          ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
        ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
          (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
          (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
            0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
              (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
              2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
                (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
            2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
              (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2)));
    ∀ (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4), H3text := by
  intro H3text
  let gprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))))
  let Fprof : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2)
  let LemmaCcos : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t))
  let LemmaC : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ)
  let gprofH : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a t : ℝ) => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))))
  let hub : (ℝ) → (ℝ) → ℝ := (fun (z y : ℝ) => if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2)
  let Fhub : (ℕ) → (ℝ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (a z t : ℝ) => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * hub z (gprofH m a t))
  let HuberCcos : (ℕ) → (ℝ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a z ξ : ℝ) => 0 ≤ ∫ t in (0 : ℝ)..1, Fhub m a z t * Real.cos (ξ * t))
  let Huber : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
        ∀ z : ℝ, 0 < z → z ≤ gprofH m a 0 → ∀ ξ : ℝ, HuberCcos m a z ξ)
  let chi : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ * y - 1 + Real.exp (-(τ * y))) / 2)
  let QH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (x : ℝ) => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q))
  let EH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => (((k : ℝ) - ((N : ℝ) - 1)) / 2) * u + Real.log (QH N k (Real.exp u)))
  let nuH : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (N k : ℕ) (u : ℝ) => deriv (EH N k) u)
  let aU : (ℝ) → ℝ := (fun (u : ℝ) => 1 / Real.sinh (u / 2))
  let Yt : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) / 2 * gprof m (aU u) ((k : ℝ) / m))
  let Rk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => Real.sqrt (aU u ^ 2 + ((k : ℝ) / m) ^ 2))
  let epsk : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (2 / 25) / ((m : ℝ) * Rk m k u))
  let Vb : (ℕ) → (ℕ) → (ℝ) → ℝ := (fun (m k : ℕ) (u : ℝ) => (m : ℝ) * aU u ^ 2 * (Real.sqrt (1 + aU u ^ 2) - Rk m k u) / (4 * Rk m k u) + 2 / 25)
  let Profile08 : Prop := (∀ m : ℕ, 30 ≤ m → ∀ u : ℝ, 0 < u → ∀ k : ℕ, 1 ≤ k → k < m → |nuH (m + 1) k u - Yt m k u| ≤ epsk m k u)
  let chid : (ℝ) → (ℝ) → ℝ := (fun (τ y : ℝ) => (τ - τ * Real.exp (-(τ * y))) / 2)
  let J1 : (ℕ) → (ℝ) → ℝ := (fun (m : ℕ) (u : ℝ) => ((m : ℝ) + 1) * (((m : ℝ) / 2) ^ 2 - Yt m 0 u ^ 2) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (2 * Yt m k u * epsk m k u + epsk m k u ^ 2))
  let Jb : (ℕ) → (ℝ) → (ℝ) → ℝ := (fun (m : ℕ) (u τ : ℝ) => ((m : ℝ) + 1) * (chi τ ((m : ℝ) / 2) - chi τ (Yt m 0 u)) -
        2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * (chid τ (Yt m 0 u + epsk m k u) * epsk m k u))
  let PathCell : (ℕ) → (ℝ) → (ℝ) → Prop := (fun (m : ℕ) (a b : ℝ) => (2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.cosh ((b - a) * (Yt m k b + epsk m k b)) + 2 <
          ((m : ℝ) + 1) * Real.cosh ((b - a) * ((m : ℝ) / 2))) ∨
      ∃ Vm lo : ℕ → ℝ,
        (∀ k : ℕ, ∀ u : ℝ, 1 ≤ k → k < m → a < u → u ≤ b → Vb m k u ≤ Vm k ∧ lo k ≤ max 0 (Yt m k u - epsk m k u)) ∧
        (IntervalIntegrable (J1 m) MeasureTheory.volume a b ∧
          (b - a) ^ 2 / 6 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Vm k ^ 2 < (∫ u in a..b, J1 m u) / (b - a)) ∧
        (∀ u : ℝ, a < u → u ≤ b →
          (b - a) ^ 4 / 24 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) + 1 - k) * Real.exp (-((b - a) * lo k)) * Vm k ^ 2 <
            Jb m u (b - a)))
  let PathCells : Prop := (∀ m : ℕ, 30 ≤ m → ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
        (2 / 3 : ℝ) * ((13 / 25 : ℝ) * (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (m : ℝ) / Real.sinh (b / 2) → PathCell m a b)
  let Vbound' : Prop := (∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
        ∀ u : ℝ, 0 < u → 0 ≤ deriv (nuH (m + 1) k) u ∧ deriv (nuH (m + 1) k) u ≤ Vb m k u)
  have H3_of_parts' : ∀ (hC : LemmaC) (hH : Huber) (hP : Profile08) (hV : Vbound') (hcell : PathCells), H3text := @H3_of_parts'
  have lemmaC_of_K : ∀ (h : H1), LemmaC := @lemmaC_of_K
  have huber_of_K : ∀ (h : H2), Huber := @huber_of_K
  have prof_of_K : ∀ (h : H3), Profile08 := @prof_of_K
  have vb_of_K : ∀ (h : H3), Vbound' := @vb_of_K
  have cells_of_K : ∀ (h : H4), PathCells := @cells_of_K
  intro h1 h2 h3 h4
  exact (H3_of_parts' (lemmaC_of_K h1) (huber_of_K h2) (prof_of_K h3) (vb_of_K h3) (cells_of_K h4))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2.H3 := fun h1 h2 h3 h4 =>
  (main_K : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2.H3) h1 h2 h3 h4

end OMA.R_mo_234062_R2_H3_R1
