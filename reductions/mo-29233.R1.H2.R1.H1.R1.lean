import OMAReductions.R_mo_29233_R1_H2_R1
import Mathlib

/-!
Reduction of `OMA.R_mo_29233_R1_H2_R1.H1` (Sections 8 and 9 primary and secondary peak estimates)
to complex region `S` / Beta-integral bounds (`H1`) and power-sum / derivative bounds (`H2`).
-/

noncomputable section

namespace OMA.R_mo_29233_R1_H2_R1_H1_R1

open Finset BigOperators Real Complex MeasureTheory

/-- Complex region `S` rational bounds (`J1, J2, H, H2`) and Beta-type Gaussian integral bounds. -/
def H1 : Prop :=
  (∀ r θ : ℝ, 0 < r → r ≤ 1 →
    |θ| ≤ (1 / 3) * (if r = 1 then 1 else (-Real.log r) / (1 - r)) →
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (1 + z + z ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1002 / 1000) ∧
    ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1005 / 1000 ∧
    ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 7 / 5 ∧
    ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 5 / 3) ∧
  (∀ u v : ℝ, 0 < u → 0 < v →
    (∫ x in (0 : ℝ)..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) <
      (11 / 10 : ℝ) * (v / u ^ 2)) ∧
    (∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)),
      Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) <
      (1 / (3 * Real.sqrt 3)) * (Real.sqrt v / (u * Real.sqrt u))))

/-- Power-sum inequalities (`X_0 .. X_4`) and derivative bounds `leRDerivative1`. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r → r ≤ 1 →
    let X : ℕ → ℝ := fun p => ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ p * r ^ k
    X 0 ^ 3 ≤ 3 * r ^ 2 * X 2 ∧
    r ^ 3 * X 2 ≤ 2 * X 0 ^ 3 ∧
    r * (r + 1) * X 3 ≤ (r ^ 2 + 4 * r + 1) * X 0 * X 2 ∧
    r ^ 2 * X 4 ≤ (r ^ 2 + 10 * r + 1) * X 0 ^ 2 * X 2 ∧
    (r + 1) * X 4 * X 0 ≤ (r ^ 2 + 10 * r + 1) * X 2 ^ 2 ∧
    (r + 1) ^ 3 * X 3 ^ 2 * X 0 ≤ (r ^ 2 + 4 * r + 1) ^ 2 * X 2 ^ 3) ∧
  (∀ r x : ℝ, 0 < r → r < 1 → 1 ≤ x →
    ((1 - r ^ x) * (1 - r ^ ((x - 1) / 2))) / (1 - r) ^ 2 ≤ deriv (fun t => (1 - t ^ x) / (1 - t)) r ∧
    deriv (fun t => (1 - t ^ x) / (1 - t)) r ≤ (1 - r ^ x) ^ 2 / (1 - r) ^ 2)

-- ### Part 1: Region `S` positivity (`Re(1 + z + z^2) > 0`) and `qk_in_regionS`

lemma one_add_add_re_pos_on_S {R Θ : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hΘ : |Θ| ≤ (1 / 3) * (if R = 1 then 1 else (-Real.log R) / (1 - R))) :
    let z : ℂ := (R : ℂ) * Complex.exp ((Θ : ℂ) * Complex.I)
    0 < (1 + z + z ^ 2).re := by
  intro z
  have hre : (1 + z + z ^ 2).re = 1 + R * Real.cos Θ + R ^ 2 * Real.cos (2 * Θ) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * ((Θ : ℂ) * Complex.I) = ((2 * Θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  by_cases hRh : R ≤ 1 / 2
  · have hc1 : -1 ≤ Real.cos Θ := Real.neg_one_le_cos Θ
    have hc2 : -1 ≤ Real.cos (2 * Θ) := Real.neg_one_le_cos (2 * Θ)
    have h1 : -R ≤ R * Real.cos Θ := by nlinarith
    have h2 : -(R ^ 2) ≤ R ^ 2 * Real.cos (2 * Θ) := by nlinarith
    nlinarith
  · push Not at hRh
    have hΘ_half : |Θ| ≤ 1 / 2 := by
      by_cases hReq : R = 1
      · rw [if_pos hReq] at hΘ; linarith
      · rw [if_neg hReq] at hΘ
        set u := 1 - R
        have hu0 : 0 < u := by dsimp only [u]; linarith [lt_of_le_of_ne hR1 hReq]
        have hu1 : u < 1 / 2 := by dsimp only [u]; linarith
        have hexp : 1 + (3 / 2 : ℝ) * u + (9 / 8) * u ^ 2 ≤ Real.exp ((3 / 2) * u) := by
          have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2) * u) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
          linarith
        have hpoly : 1 ≤ (1 - u) * (1 + (3 / 2) * u + (9 / 8) * u ^ 2) := by
          have hid : (1 - u) * (1 + (3 / 2) * u + (9 / 8) * u ^ 2) - 1 =
              u * (1 / 2 - (3 / 8) * u - (9 / 8) * u ^ 2) := by ring
          have hfac : 0 ≤ 1 / 2 - (3 / 8) * u - (9 / 8) * u ^ 2 := by nlinarith
          have : 0 ≤ u * (1 / 2 - (3 / 8) * u - (9 / 8) * u ^ 2) := mul_nonneg (le_of_lt hu0) hfac
          linarith
        have hR_ge : Real.exp (-(3 / 2) * u) ≤ R := by
          have hmul : 1 ≤ R * Real.exp ((3 / 2) * u) := by
            calc (1 : ℝ) ≤ (1 - u) * (1 + (3 / 2) * u + (9 / 8) * u ^ 2) := hpoly
              _ = R * (1 + (3 / 2) * u + (9 / 8) * u ^ 2) := by dsimp only [u]; ring
              _ ≤ R * Real.exp ((3 / 2) * u) := mul_le_mul_of_nonneg_left hexp (le_of_lt hR0)
          have hpos : 0 < Real.exp ((3 / 2) * u) := Real.exp_pos _
          calc Real.exp (-(3 / 2) * u) = (Real.exp ((3 / 2) * u))⁻¹ := by
                rw [← Real.exp_neg]; congr 1; ring
            _ ≤ R := by rw [inv_le_comm₀ hpos hR0]; exact (inv_le_iff_one_le_mul₀' hR0).mpr hmul
        have hlog : -(3 / 2) * u ≤ Real.log R := by
          calc -(3 / 2) * u = Real.log (Real.exp (-(3 / 2) * u)) := (Real.log_exp _).symm
            _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) hR_ge
        have hdiv : (-Real.log R) / (1 - R) ≤ 3 / 2 := by
          rw [div_le_iff₀ hu0]; dsimp only [u] at hlog; linarith
        linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcos1 : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hΘ_half).1], by linarith [(abs_le.mp hΘ_half).2]⟩
    have hcos2 : 0 < Real.cos (2 * Θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hΘ_half).1], by linarith [(abs_le.mp hΘ_half).2]⟩
    have h1 : 0 < R * Real.cos Θ := mul_pos hR0 hcos1
    have h2 : 0 < R ^ 2 * Real.cos (2 * Θ) := mul_pos (sq_pos_of_pos hR0) hcos2
    linarith

lemma sum_Icc_pow_geom (n : ℕ) {r : ℝ} (hr1 : r < 1) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k = r * (1 - r ^ n) / (1 - r) := by
  have h1mr : 1 - r ≠ 0 := by linarith
  rw [eq_div_iff h1mr]
  induction n with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), add_mul, ih, pow_succ]
    ring

lemma qk_in_regionS {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ r / (3 * ∑ j ∈ Finset.Icc 1 n, r ^ j)) :
    0 < r ^ k ∧ r ^ k ≤ 1 ∧
      |((k : ℝ) * θ)| ≤ (1 / 3) * (if r ^ k = 1 then 1 else (-Real.log (r ^ k)) / (1 - r ^ k)) := by
  refine ⟨pow_pos hr0 k, pow_le_one₀ (le_of_lt hr0) hr1, ?_⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  by_cases hreq : r = 1
  · subst hreq
    simp only [one_pow, ↓reduceIte, mul_one, Finset.sum_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega, nsmul_eq_mul] at hθ ⊢
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (k : ℝ) * |θ| ≤ (k : ℝ) * (1 / (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg k)
      _ = ((k : ℝ) / (n : ℝ)) * (1 / 3) := by ring
      _ ≤ 1 * (1 / 3) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          rw [div_le_one hn_pos]; exact_mod_cast hkn
      _ = 1 / 3 := one_mul _
  · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hreq
    have hrk_lt : r ^ k < 1 := pow_lt_one₀ (le_of_lt hr0) hr_lt (by omega)
    rw [if_neg (ne_of_lt hrk_lt)]
    rw [sum_Icc_pow_geom n hr_lt] at hθ
    have h1mr : 0 < 1 - r := by linarith
    have h1mrn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr_lt (by omega))
    have h1mrk : 0 < 1 - r ^ k := sub_pos.mpr hrk_lt
    have hθ' : |θ| ≤ (1 / 3) * ((1 - r) / (1 - r ^ n)) := by
      have hsimp : r / (3 * (r * (1 - r ^ n) / (1 - r))) = (1 / 3) * ((1 - r) / (1 - r ^ n)) := by
        have hrne : r ≠ 0 := ne_of_gt hr0
        have h1ne : 1 - r ^ n ≠ 0 := ne_of_gt h1mrn
        have h2ne : 1 - r ≠ 0 := ne_of_gt h1mr
        field_simp
      rwa [hsimp] at hθ
    have hlog : 1 - r ≤ -Real.log r := by linarith [Real.log_le_sub_one_of_pos hr0]
    have hpow_le : r ^ n ≤ r ^ k := pow_le_pow_of_le_one (le_of_lt hr0) hr1 hkn
    have hden_le : 1 - r ^ k ≤ 1 - r ^ n := by linarith
    have hfrac : (1 - r) / (1 - r ^ n) ≤ (-Real.log r) / (1 - r ^ k) :=
      div_le_div₀ (by linarith) hlog h1mrk hden_le
    calc (k : ℝ) * |θ| ≤ (k : ℝ) * ((1 / 3) * ((1 - r) / (1 - r ^ n))) :=
          mul_le_mul_of_nonneg_left hθ' (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) * ((1 / 3) * ((-Real.log r) / (1 - r ^ k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (by norm_num)) (Nat.cast_nonneg k)
      _ = (1 / 3) * ((-Real.log (r ^ k)) / (1 - r ^ k)) := by rw [Real.log_pow]; ring

-- ### Part 2: Complex 3-step & Real 4-step FTC Taylor Remainders and `norm_cexp_sub_one_le`

lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hftc : ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) = Complex.exp z - 1 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      exact ((Complex.hasDerivAt_exp ((t : ℂ) * z)).comp t h1).congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    simpa using this
  rw [← hftc]
  have hle1 : ‖∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖z * Complex.exp ((t : ℂ) * z)‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hle2 : ∫ t in (0 : ℝ)..1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤
      ∫ t in (0 : ℝ)..1, ‖z‖ * Real.exp (t * ‖z‖) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (Continuous.norm (by fun_prop)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => ‖z‖ * Real.exp (t * ‖z‖)).intervalIntegrable _ _
    · intro t ht
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      apply Real.exp_le_exp.mpr
      calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
        _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = t * ‖z‖ := by rw [abs_of_nonneg ht.1]
  have hrhs : ∫ t in (0 : ℝ)..1, ‖z‖ * Real.exp (t * ‖z‖) = Real.exp ‖z‖ - 1 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * ‖z‖)) (‖z‖ * Real.exp (t * ‖z‖)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * ‖z‖) ‖z‖ t := by simpa using (hasDerivAt_id' t).mul_const ‖z‖
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (t * ‖z‖)).comp t h1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => ‖z‖ * Real.exp (t * ‖z‖)).intervalIntegrable _ _)
    simpa only [one_mul, zero_mul, Real.exp_zero] using this
  linarith

lemma norm_taylor2_nonneg_le {x0 g H : ℝ} (_hx0 : 0 ≤ x0) (_hH : 0 ≤ H)
    {f f1 f2 f3 : ℝ → ℂ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -(g : ℂ))
    (hd1 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f2 (f3 t) t)
    (hc3 : ContinuousOn f3 (Set.Icc 0 x0))
    (hb3 : ∀ t ∈ Set.Icc 0 x0, ‖f3 t‖ ≤ H) :
    ∀ x ∈ Set.Icc 0 x0, ‖f x + (g : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ H * x ^ 3 / 6 := by
  have hc2 : ContinuousOn f2 (Set.Icc 0 x0) := fun t ht => (hd3 t ht).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f1 (Set.Icc 0 x0) := fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  have hstep1 : ∀ t ∈ Set.Icc 0 x0, ‖f2 t + (g : ℂ)‖ ≤ H * t := fun t ht => by
    have hftc : ∫ s in (0 : ℝ)..t, f3 s = f2 t - f2 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hd3 s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩))
        (hc3.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hf20, sub_neg_eq_add] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..t, f3 s‖ ≤ H * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
            hb3 s (by rw [Set.uIoc_of_le ht.1] at hs; exact ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩)
      _ = H * t := by rw [sub_zero, abs_of_nonneg ht.1]
  have hstep2 : ∀ t ∈ Set.Icc 0 x0, ‖f1 t + (g : ℂ) * (t : ℂ)‖ ≤ H * t ^ 2 / 2 := fun t ht => by
    have hftc : ∫ s in (0 : ℝ)..t, (f2 s + (g : ℂ)) = (f1 t + (g : ℂ) * (t : ℂ)) - (f1 0 + (g : ℂ) * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs
          have h1 := hd2 s ⟨hs.1, le_trans hs.2 ht.2⟩
          have h2 : HasDerivAt (fun u : ℝ => (g : ℂ) * (u : ℂ)) (g : ℂ) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (g : ℂ)
          exact h1.add h2)
        ((hc2.add continuousOn_const).mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hf10, mul_zero, add_zero, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..t, (f2 s + (g : ℂ))‖ ≤ ∫ s in (0 : ℝ)..t, ‖f2 s + (g : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, H * s :=
          intervalIntegral.integral_mono_on ht.1
            ((hc2.add continuousOn_const).norm.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
            ((by fun_prop : Continuous fun s : ℝ => H * s).intervalIntegrable _ _)
            (fun s hs => hstep1 s ⟨hs.1, le_trans hs.2 ht.2⟩)
      _ = H * t ^ 2 / 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  intro x hx
  have hftc : ∫ s in (0 : ℝ)..x, (f1 s + (g : ℂ) * (s : ℂ)) =
      (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - (f 0 + (g : ℂ) * (0 : ℂ) ^ 2 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hx.1] at hs
        have h1 := hd1 s ⟨hs.1, le_trans hs.2 hx.2⟩
        have h2 : HasDerivAt (fun u : ℝ => (g : ℂ) * (u : ℂ) ^ 2 / 2) ((g : ℂ) * (s : ℂ)) s := by
          have hs' : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (s : ℂ)) s := by
            have := (hasDerivAt_pow 2 (s : ℂ)).comp s (Complex.ofRealCLM.hasDerivAt (x := s))
            simpa [Function.comp_def] using this
          exact ((hs'.const_mul (g : ℂ)).div_const (2 : ℂ)).congr_deriv (by ring)
        exact h1.add h2)
      ((hc1.add (by fun_prop : ContinuousOn (fun s : ℝ => (g : ℂ) * (s : ℂ)) _)).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  rw [hf0, zero_pow (by decide), mul_zero, zero_div, add_zero, sub_zero] at hftc
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..x, (f1 s + (g : ℂ) * (s : ℂ))‖
      ≤ ∫ s in (0 : ℝ)..x, ‖f1 s + (g : ℂ) * (s : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, H * s ^ 2 / 2 :=
        intervalIntegral.integral_mono_on hx.1
          ((hc1.add (by fun_prop : ContinuousOn (fun s : ℝ => (g : ℂ) * (s : ℂ)) _)).norm.mono
            (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
          ((by fun_prop : Continuous fun s : ℝ => H * s ^ 2 / 2).intervalIntegrable _ _)
          (fun s hs => hstep2 s ⟨hs.1, le_trans hs.2 hx.2⟩)
    _ = H * x ^ 3 / 6 := by
        have hfun : (fun s : ℝ => H * s ^ 2 / 2) = (fun s : ℝ => (H / 2) * s ^ 2) := by ext s; ring
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

lemma norm_taylor2_le {x0 g H : ℝ} (hx0 : 0 ≤ x0) (hH : 0 ≤ H)
    {f f1 f2 f3 : ℝ → ℂ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -(g : ℂ))
    (hd1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hc3 : ContinuousOn f3 (Set.Icc (-x0) x0))
    (hb3 : ∀ t ∈ Set.Icc (-x0) x0, ‖f3 t‖ ≤ H) :
    ∀ x ∈ Set.Icc (-x0) x0, ‖f x + (g : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ H * |x| ^ 3 / 6 := by
  intro x hx
  rcases le_total 0 x with hx_nn | hx_np
  · rw [abs_of_nonneg hx_nn]
    exact norm_taylor2_nonneg_le hx0 hH hf0 hf10 hf20
      (fun t ht => hd1 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hd2 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hd3 t ⟨by linarith [ht.1], ht.2⟩)
      (hc3.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hb3 t ⟨by linarith [ht.1], ht.2⟩) x ⟨hx_nn, hx.2⟩
  · have hneg := norm_taylor2_nonneg_le (g := g) hx0 hH (f := fun t => f (-t))
      (f1 := fun t => -f1 (-t)) (f2 := fun t => f2 (-t)) (f3 := fun t => -f3 (-t))
      (by simp [hf0]) (by simp [hf10]) (by simp [hf20])
      (fun t ht => ((hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)).congr_deriv (by simp))
      (fun t ht => (((hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)).neg).congr_deriv (by simp))
      (fun t ht => ((hd3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)).congr_deriv (by simp))
      ((hc3.comp continuousOn_neg fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg)
      (fun t ht => by rw [norm_neg]; exact hb3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (-x) ⟨by linarith, by linarith [hx.1]⟩
    rw [abs_of_nonpos hx_np]
    simpa [neg_neg, Complex.ofReal_neg] using hneg

lemma abs_taylor3_nonneg_le {x0 g H : ℝ} (_hx0 : 0 ≤ x0) (_hH : 0 ≤ H)
    {f f1 f2 f3 f4 : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -g) (hf30 : f3 0 = 0)
    (hd1 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f2 (f3 t) t)
    (hd4 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Set.Icc 0 x0))
    (hb4 : ∀ t ∈ Set.Icc 0 x0, |f4 t| ≤ H) :
    ∀ x ∈ Set.Icc 0 x0, |f x + g * x ^ 2 / 2| ≤ H * x ^ 4 / 24 := by
  have hc3 : ContinuousOn f3 (Set.Icc 0 x0) := fun t ht => (hd4 t ht).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn f2 (Set.Icc 0 x0) := fun t ht => (hd3 t ht).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f1 (Set.Icc 0 x0) := fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  have hstep1 : ∀ t ∈ Set.Icc 0 x0, |f3 t| ≤ H * t := fun t ht => by
    have hftc : ∫ s in (0 : ℝ)..t, f4 s = f3 t - f3 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hd4 s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩))
        (hc4.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hf30, sub_zero] at hftc
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..t, f4 s‖ ≤ H * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
            rw [Real.norm_eq_abs]
            exact hb4 s (by rw [Set.uIoc_of_le ht.1] at hs; exact ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩)
      _ = H * t := by rw [sub_zero, abs_of_nonneg ht.1]
  have hstep2 : ∀ t ∈ Set.Icc 0 x0, |f2 t + g| ≤ H * t ^ 2 / 2 := fun t ht => by
    have hftc : ∫ s in (0 : ℝ)..t, f3 s = f2 t - f2 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hd3 s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩))
        (hc3.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hf20, sub_neg_eq_add] at hftc
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..t, f3 s‖ ≤ ∫ s in (0 : ℝ)..t, ‖f3 s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, H * s :=
          intervalIntegral.integral_mono_on ht.1
            (hc3.norm.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
            ((by fun_prop : Continuous fun s : ℝ => H * s).intervalIntegrable _ _)
            (fun s hs => by rw [Real.norm_eq_abs]; exact hstep1 s ⟨hs.1, le_trans hs.2 ht.2⟩)
      _ = H * t ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hstep3 : ∀ t ∈ Set.Icc 0 x0, |f1 t + g * t| ≤ H * t ^ 3 / 6 := fun t ht => by
    have hftc : ∫ s in (0 : ℝ)..t, (f2 s + g) = (f1 t + g * t) - (f1 0 + g * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs
          exact (hd2 s ⟨hs.1, le_trans hs.2 ht.2⟩).add (by simpa using (hasDerivAt_id' s).const_mul g))
        ((hc2.add continuousOn_const).mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [hf10, mul_zero, add_zero, sub_zero] at hftc
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..t, (f2 s + g)‖ ≤ ∫ s in (0 : ℝ)..t, ‖f2 s + g‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, H * s ^ 2 / 2 :=
          intervalIntegral.integral_mono_on ht.1
            ((hc2.add continuousOn_const).norm.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
            ((by fun_prop : Continuous fun s : ℝ => H * s ^ 2 / 2).intervalIntegrable _ _)
            (fun s hs => by rw [Real.norm_eq_abs]; exact hstep2 s ⟨hs.1, le_trans hs.2 ht.2⟩)
      _ = H * t ^ 3 / 6 := by
          have : (fun s : ℝ => H * s ^ 2 / 2) = (fun s : ℝ => (H / 2) * s ^ 2) := by ext s; ring
          rw [this, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  intro x hx
  have hftc : ∫ s in (0 : ℝ)..x, (f1 s + g * s) = (f x + g * x ^ 2 / 2) - (f 0 + g * 0 ^ 2 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hx.1] at hs
        have h1 := hd1 s ⟨hs.1, le_trans hs.2 hx.2⟩
        have h2 : HasDerivAt (fun u : ℝ => g * u ^ 2 / 2) (g * s) s :=
          (((hasDerivAt_pow 2 s).const_mul g).div_const 2).congr_deriv (by ring)
        exact h1.add h2)
      ((hc1.add (by fun_prop : ContinuousOn (fun s : ℝ => g * s) _)).mono
        (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  rw [hf0, zero_pow (by decide), mul_zero, zero_div, add_zero, sub_zero] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..x, (f1 s + g * s)‖ ≤ ∫ s in (0 : ℝ)..x, ‖f1 s + g * s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, H * s ^ 3 / 6 :=
        intervalIntegral.integral_mono_on hx.1
          ((hc1.add (by fun_prop : ContinuousOn (fun s : ℝ => g * s) _)).norm.mono
            (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
          ((by fun_prop : Continuous fun s : ℝ => H * s ^ 3 / 6).intervalIntegrable _ _)
          (fun s hs => by rw [Real.norm_eq_abs]; exact hstep3 s ⟨hs.1, le_trans hs.2 hx.2⟩)
    _ = H * x ^ 4 / 24 := by
        have : (fun s : ℝ => H * s ^ 3 / 6) = (fun s : ℝ => (H / 6) * s ^ 3) := by ext s; ring
        rw [this, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

lemma abs_taylor3_le {x0 g H : ℝ} (hx0 : 0 ≤ x0) (hH : 0 ≤ H)
    {f f1 f2 f3 f4 : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -g) (hf30 : f3 0 = 0)
    (hd1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hd4 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Set.Icc (-x0) x0))
    (hb4 : ∀ t ∈ Set.Icc (-x0) x0, |f4 t| ≤ H) :
    ∀ x ∈ Set.Icc (-x0) x0, |f x + g * x ^ 2 / 2| ≤ H * x ^ 4 / 24 := by
  intro x hx
  rcases le_total 0 x with hx_nn | hx_np
  · exact abs_taylor3_nonneg_le hx0 hH hf0 hf10 hf20 hf30
      (fun t ht => hd1 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hd2 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hd3 t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hd4 t ⟨by linarith [ht.1], ht.2⟩)
      (hc4.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hb4 t ⟨by linarith [ht.1], ht.2⟩) x ⟨hx_nn, hx.2⟩
  · have hneg := abs_taylor3_nonneg_le (g := g) hx0 hH (f := fun t => f (-t))
      (f1 := fun t => -f1 (-t)) (f2 := fun t => f2 (-t)) (f3 := fun t => -f3 (-t))
      (f4 := fun t => f4 (-t))
      (by simp [hf0]) (by simp [hf10]) (by simp [hf20]) (by simp [hf30])
      (fun t ht => ((hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t ht => (((hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring))
      (fun t ht => ((hd3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t ht => (((hd4 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring))
      (hc4.comp continuousOn_neg fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => hb4 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (-x) ⟨by linarith, by linarith [hx.1]⟩
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    simpa [neg_neg, neg_sq, h4] using hneg

-- ### Part 3: `leGaussian`, `leGaussian2`, and elementary `erfc(√(77/84))` bound

lemma integral_even_symm {f : ℝ → ℝ} (hcont : Continuous f) (heven : ∀ x, f (-x) = f x) (x0 : ℝ) :
    ∫ x in (-x0)..x0, f x = 2 * ∫ x in (0 : ℝ)..x0, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-x0) 0) (hcont.intervalIntegrable 0 x0)]
  have hneg : ∫ x in (-x0)..0, f x = ∫ x in (0 : ℝ)..x0, f x := by
    have h1 := intervalIntegral.integral_comp_neg (f := f) (a := -x0) (b := 0)
    simp only [neg_zero, neg_neg, heven] at h1
    exact h1
  linarith

lemma gaussian_symm_interval (g x0 : ℝ) (hg : 0 < g) (_hx0 : 0 ≤ x0) :
    Real.sqrt (g / (2 * Real.pi)) * ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) =
      (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(x0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2) := by
  have heven : ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) =
      2 * ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) :=
    integral_even_symm (by fun_prop) (fun x => by congr 1; ring) x0
  rw [heven]
  set c := Real.sqrt (g / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = g / 2 := Real.sq_sqrt (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_left (fun t : ℝ => Real.exp (-t ^ 2))
    (ne_of_gt hc_pos) (a := (0 : ℝ)) (b := x0)
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcomp : ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) =
      c⁻¹ * ∫ t in (0 : ℝ)..(x0 * c), Real.exp (-t ^ 2) := by
    rw [mul_comm x0 c, ← hsub]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    congr 1; rw [mul_pow, hc2]; ring
  rw [hcomp]
  have hcoef : Real.sqrt (g / (2 * Real.pi)) * (2 * c⁻¹) = 2 / Real.sqrt Real.pi := by
    dsimp only [c]
    rw [show g / (2 * Real.pi) = (g / 2) / Real.pi by ring, Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (g / 2) ≠ 0 := ne_of_gt hc_pos
    have h2 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
  calc Real.sqrt (g / (2 * Real.pi)) * (2 * (c⁻¹ * ∫ t in (0 : ℝ)..(x0 * c), Real.exp (-t ^ 2)))
      = (Real.sqrt (g / (2 * Real.pi)) * (2 * c⁻¹)) * ∫ t in (0 : ℝ)..(x0 * c), Real.exp (-t ^ 2) := by ring
    _ = (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(x0 * c), Real.exp (-t ^ 2) := by rw [hcoef]

lemma gaussian_Icc_le_one (a : ℝ) (ha : 0 ≤ a) :
    (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2) ≤ 1 := by
  have h1 : ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_of_le ha]
    apply setIntegral_mono_set
    · have := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).integrableOn (s := Set.Ioi (0 : ℝ))
      exact this.congr_fun (fun t _ => by simp) measurableSet_Ioi
    · exact Filter.Eventually.of_forall fun t => le_of_lt (Real.exp_pos _)
    · exact Filter.Eventually.of_forall fun t ht => ht.1
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    have := integral_gaussian_Ioi (1 : ℝ)
    simpa [div_one] using this
  rw [h2] at h1
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

/-- **Chen Wang Lemma `leGaussian`:** complex Gaussian peak error bound via `H1`'s `leIneqBeta`. -/
lemma leGaussian (h1 : H1) {x0 g H : ℝ} (hx0 : 0 < x0) (hg : 0 < g) (hH : 0 < H)
    (hcut : x0 ≤ 9 * g / (4 * H))
    {f f1 f2 f3 : ℝ → ℂ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -(g : ℂ))
    (hd1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hc3 : ContinuousOn f3 (Set.Icc (-x0) x0))
    (hb3 : ∀ t ∈ Set.Icc (-x0) x0, ‖f3 t‖ ≤ H) :
    ‖((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) * (∫ x in (-x0)..x0, Complex.exp (f x)) - 1‖ ≤
      (1 - (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(x0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2)) +
      (11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) * (H / (g * Real.sqrt g)) := by
  have hcf : ContinuousOn f (Set.Icc (-x0) x0) := fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have h_int_eq : ∫ x in (-x0)..x0, Complex.exp (f x) =
      (∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ)) +
      (∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)) := by
    rw [← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      have hexp_eq : ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) = Complex.exp (-(g : ℂ) * (x : ℂ) ^ 2 / 2) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [hexp_eq, mul_sub, mul_one, ← Complex.exp_add]
      have : -(g : ℂ) * (x : ℂ) ^ 2 / 2 + (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) = f x := by ring
      rw [this]; ring
    · exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2))).intervalIntegrable _ _
    · have hcont : ContinuousOn (fun x : ℝ => ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
          (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)) (Set.Icc (-x0) x0) :=
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2))).continuousOn.mul
          ((Complex.continuous_exp.comp_continuousOn (hcf.add (by fun_prop))).sub continuousOn_const)
      exact (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  rw [h_int_eq, mul_add]
  have hreal_int : ∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) =
      ((∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hreal_int, ← Complex.ofReal_mul, gaussian_symm_interval g x0 hg (le_of_lt hx0)]
  set A : ℝ := (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(x0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2)
  have hA_le : A ≤ 1 := gaussian_Icc_le_one _ (by positivity)
  have hsplit : (A : ℂ) + ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
      (∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)) - 1 =
      (((A - 1 : ℝ) : ℂ)) + ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
      (∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)) := by push_cast; ring
  rw [hsplit]
  have htri := norm_add_le (((A - 1 : ℝ) : ℂ)) (((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
      (∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)))
  have hA_norm : ‖((A - 1 : ℝ) : ℂ)‖ = 1 - A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  rw [hA_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
  have hrem_le : ‖∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖ ≤
      2 * ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1) := by
    have h1' : ‖∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
          (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖ ≤
        ∫ x in (-x0)..x0, ‖((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
          (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have h2' : ∫ x in (-x0)..x0, ‖((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
          (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖ ≤
        ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * |x| ^ 3 / 6) - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · have hcont : ContinuousOn (fun x : ℝ => ‖((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
            (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖) (Set.Icc (-x0) x0) :=
          ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2))).continuousOn.mul
            ((Complex.continuous_exp.comp_continuousOn (hcf.add (by fun_prop))).sub continuousOn_const)).norm
        exact (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * |x| ^ 3 / 6) - 1)).intervalIntegrable _ _
      · intro x hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        calc ‖Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1‖
            ≤ Real.exp ‖f x + (g : ℂ) * (x : ℂ) ^ 2 / 2‖ - 1 := norm_cexp_sub_one_le _
          _ ≤ Real.exp (H * |x| ^ 3 / 6) - 1 := by
              gcongr
              exact norm_taylor2_le (le_of_lt hx0) (le_of_lt hH) hf0 hf10 hf20 hd1 hd2 hd3 hc3 hb3 x hx
    have h3' : ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * |x| ^ 3 / 6) - 1) =
        2 * ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1) := by
      have hev := integral_even_symm (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * |x| ^ 3 / 6) - 1))
        (fun x => by rw [abs_neg]; congr 1; congr 1; ring) x0
      have hpos : ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * |x| ^ 3 / 6) - 1) =
          ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le (le_of_lt hx0)] at hx; rw [abs_of_nonneg hx.1]
      linarith
    linarith
  -- Extend `[0, x0]` to `[0, 3u/(4v)]` with `u = g/2, v = H/6` and apply `H1.2` (`leIneqBeta`)!
  set u := g / 2
  set v := H / 6
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hcut' : x0 ≤ 3 * u / (4 * v) := by dsimp only [u, v]; linarith [show 3 * (g / 2) / (4 * (H / 6)) = 9 * g / (4 * H) by ring]
  have hext : ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1) ≤
      ∫ x in (0 : ℝ)..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) := by
    have hfun : ∀ x : ℝ, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1) =
        Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) := fun x => by
      dsimp only [u, v]; congr 1 <;> congr 1 <;> ring
    simp_rw [hfun]
    have hcont : Continuous (fun x : ℝ => Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x0)
      (hcont.intervalIntegrable x0 (3 * u / (4 * v)))]
    have htail_nn : 0 ≤ ∫ x in x0..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) :=
      intervalIntegral.integral_nonneg hcut' fun x hx =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (Real.one_le_exp (by
          have : 0 ≤ x := le_trans (le_of_lt hx0) hx.1; positivity)))
    linarith
  have hbeta := (h1.2 u v hu hv).1
  have hfinal_mul : Real.sqrt (g / (2 * Real.pi)) * (2 * ((11 / 10 : ℝ) * (v / u ^ 2))) =
      (11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) * (H / (g * Real.sqrt g)) := by
    dsimp only [u, v]
    rw [Real.sqrt_div (le_of_lt hg), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    set sg := Real.sqrt g
    set s2 := Real.sqrt 2
    set spi := Real.sqrt Real.pi
    have hsg : sg ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hsg2 : g = sg ^ 2 := (Real.sq_sqrt (le_of_lt hg)).symm
    have hs2 : s2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs22 : (2 : ℝ) = s2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have h6 : (6 : ℝ) = 3 * s2 ^ 2 := by rw [← hs22]; norm_num
    have hspi : spi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    rw [hsg2, h6, hs22]; field_simp
  have hcomb : Real.sqrt (g / (2 * Real.pi)) *
      ‖∫ x in (-x0)..x0, ((Real.exp (-g * x ^ 2 / 2) : ℝ) : ℂ) *
        (Complex.exp (f x + (g : ℂ) * (x : ℂ) ^ 2 / 2) - 1)‖ ≤
      (11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) * (H / (g * Real.sqrt g)) := by
    calc _ ≤ Real.sqrt (g / (2 * Real.pi)) *
            (2 * ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 3 / 6) - 1)) :=
          mul_le_mul_of_nonneg_left hrem_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (g / (2 * Real.pi)) * (2 * ((11 / 10 : ℝ) * (v / u ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hext (le_of_lt hbeta)) (by norm_num))
            (Real.sqrt_nonneg _)
      _ = _ := hfinal_mul
  linarith

/-- **Chen Wang Lemma `leGaussian2`:** real even peak bound via `H1`'s `leIneqBeta2`. -/
lemma leGaussian2 (h1 : H1) {x0 g H : ℝ} (hx0 : 0 < x0) (hg : 0 < g) (hH : 0 < H)
    (hcut : x0 ^ 2 ≤ 27 * g / (8 * H))
    {f f1 f2 f3 f4 : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -g) (hf30 : f3 0 = 0)
    (hd1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (hd2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (hd3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hd4 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f3 (f4 t) t)
    (hc4 : ContinuousOn f4 (Set.Icc (-x0) x0))
    (hb4 : ∀ t ∈ Set.Icc (-x0) x0, |f4 t| ≤ H) :
    Real.sqrt (g / (2 * Real.pi)) * ∫ x in (-x0)..x0, Real.exp (f x) ≤
      1 + (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * (Real.sqrt H / g) := by
  have hcf : ContinuousOn f (Set.Icc (-x0) x0) := fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hpt : ∀ x ∈ Set.Icc (-x0) x0, Real.exp (f x) ≤
      Real.exp (-g * x ^ 2 / 2) + Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) := fun x hx => by
    have htay := (abs_le.mp (abs_taylor3_le (le_of_lt hx0) (le_of_lt hH) hf0 hf10 hf20 hf30
      hd1 hd2 hd3 hd4 hc4 hb4 x hx)).2
    have hf_le : f x ≤ -g * x ^ 2 / 2 + H * x ^ 4 / 24 := by linarith
    calc Real.exp (f x) ≤ Real.exp (-g * x ^ 2 / 2 + H * x ^ 4 / 24) := Real.exp_le_exp.mpr hf_le
      _ = Real.exp (-g * x ^ 2 / 2) * Real.exp (H * x ^ 4 / 24) := Real.exp_add _ _
      _ = _ := by ring
  have hint_le : ∫ x in (-x0)..x0, Real.exp (f x) ≤
      (∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2)) +
      (∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1)) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact ((Real.continuous_exp.comp_continuousOn hcf).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-g * x ^ 2 / 2) +
        Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1)).intervalIntegrable _ _
    · exact hpt
  have hmain1 : Real.sqrt (g / (2 * Real.pi)) * ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) ≤ 1 := by
    rw [gaussian_symm_interval g x0 hg (le_of_lt hx0)]
    exact gaussian_Icc_le_one _ (by positivity)
  have heven : ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) =
      2 * ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) :=
    integral_even_symm (by fun_prop) (fun x => by congr 1; congr 1; ring; congr 1; congr 1; ring) x0
  set u := g / 2
  set v := H / 24
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hcut' : x0 ≤ 3 / (4 * Real.sqrt 2) * Real.sqrt (u / v) := by
    have hsq : (3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)) ^ 2 = 27 * g / (8 * H) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u / v)]
      dsimp only [u, v]; field_simp; ring
    have hrhs_nn : 0 ≤ 3 / (4 * Real.sqrt 2) * Real.sqrt (u / v) := by positivity
    nlinarith [sq_nonneg (x0 - 3 / (4 * Real.sqrt 2) * Real.sqrt (u / v))]
  have hext : ∫ x in (0 : ℝ)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) ≤
      ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) := by
    have hfun : ∀ x : ℝ, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) =
        Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) := fun x => by
      dsimp only [u, v]; congr 1 <;> congr 1 <;> ring
    simp_rw [hfun]
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (0 : ℝ) x0)
      (hc.intervalIntegrable x0 (3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)))]
    have htail_nn : 0 ≤ ∫ x in x0..(3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)),
        Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) :=
      intervalIntegral.integral_nonneg hcut' fun x _ =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    linarith
  have hbeta2 := (h1.2 u v hu hv).2
  have hfinal_mul : Real.sqrt (g / (2 * Real.pi)) * (2 * ((1 / (3 * Real.sqrt 3)) * (Real.sqrt v / (u * Real.sqrt u)))) =
      (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * (Real.sqrt H / g) := by
    dsimp only [u, v]
    have hv_eq : Real.sqrt (H / 24) = Real.sqrt H / (2 * Real.sqrt 2 * Real.sqrt 3) := by
      rw [Real.sqrt_div (le_of_lt hH), show (24 : ℝ) = 4 * 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hu_eq : Real.sqrt (g / 2) = Real.sqrt g / Real.sqrt 2 := Real.sqrt_div (le_of_lt hg) 2
    have hgp_eq : Real.sqrt (g / (2 * Real.pi)) = Real.sqrt g / (Real.sqrt 2 * Real.sqrt Real.pi) := by
      rw [Real.sqrt_div (le_of_lt hg), Real.sqrt_mul (by norm_num)]
    rw [hv_eq, hu_eq, hgp_eq]
    set sg := Real.sqrt g
    set s2 := Real.sqrt 2
    set s3 := Real.sqrt 3
    set spi := Real.sqrt Real.pi
    have hsg : sg ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hs2 : s2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs3 : s3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hspi : spi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hg0 : g ≠ 0 := ne_of_gt hg
    have hs22 : (2 : ℝ) = s2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hs32 : (3 : ℝ) = s3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have h9 : (9 : ℝ) = s3 ^ 4 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, hs32]; ring
    rw [h9, hs22, hs32]; field_simp
  have hcomb : Real.sqrt (g / (2 * Real.pi)) *
      ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1) ≤
      (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * (Real.sqrt H / g) := by
    rw [heven]
    calc _ ≤ Real.sqrt (g / (2 * Real.pi)) * (2 * ((1 / (3 * Real.sqrt 3)) * (Real.sqrt v / (u * Real.sqrt u)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hext (le_of_lt hbeta2)) (by norm_num))
            (Real.sqrt_nonneg _)
      _ = _ := hfinal_mul
  calc Real.sqrt (g / (2 * Real.pi)) * ∫ x in (-x0)..x0, Real.exp (f x)
      ≤ Real.sqrt (g / (2 * Real.pi)) * ((∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2)) +
          ∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (g / (2 * Real.pi)) * (∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2)) +
        Real.sqrt (g / (2 * Real.pi)) * (∫ x in (-x0)..x0, Real.exp (-g * x ^ 2 / 2) * (Real.exp (H * x ^ 4 / 24) - 1)) :=
        mul_add _ _ _
    _ ≤ 1 + (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * (Real.sqrt H / g) := add_le_add hmain1 hcomb

/-- Elementary 6-term alternating Taylor lower bound for `exp(-u)` on `[0, ∞)`. -/
lemma exp_neg_ge_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  have step : ∀ {p q : ℝ → ℝ}, (∀ t ≥ 0, HasDerivAt p (q t) t) → p 0 = 0 → (∀ t ≥ 0, 0 ≤ q t) →
      ∀ t ≥ 0, 0 ≤ p t := fun {p q} hd hp0 hq t ht => by
    have hm : MonotoneOn p (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s (le_of_lt (by simpa using hs))).deriv]; exact hq s (le_of_lt (by simpa using hs)))
    have := hm (le_refl (0 : ℝ)) ht ht; linarith
  have h1 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t) := fun t ht => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step (p := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (q := fun t => Real.exp (-t) - (1 - t))
      (fun t _ => (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2))).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv (by ring))
      (by simp) h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step (p := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (q := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      (by simp) h2
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    step (p := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (q := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t _ => ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv (by ring))
      (by simp) h3
  have h5 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    step (p := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (q := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub
        (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24) |>.sub ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv (by ring))
      (by simp) h4
  linarith [h5 u hu]

lemma erfc_sqrt_77_84_lt :
    1 - (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(Real.sqrt (77 / 84)), Real.exp (-t ^ 2) < 1763 / 10000 := by
  set a := Real.sqrt (77 / 84)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 11 / 12 := by
    dsimp only [a]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hint_ge : ∫ t in (0 : ℝ)..a, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) ≤
      ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2) := by
    apply intervalIntegral.integral_mono_on ha0
    · exact (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
    · intro t _
      have h := exp_neg_ge_taylor5 (sq_nonneg t)
      have e4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
      have e6 : (t ^ 2) ^ 3 = t ^ 6 := by ring
      have e8 : (t ^ 2) ^ 4 = t ^ 8 := by ring
      have e10 : (t ^ 2) ^ 5 = t ^ 10 := by ring
      rw [e4, e6, e8, e10] at h; exact h
  have hpoly_int : ∫ t in (0 : ℝ)..a, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) =
      a * (1 - a ^ 2 / 3 + (a ^ 2) ^ 2 / 10 - (a ^ 2) ^ 3 / 42 + (a ^ 2) ^ 4 / 216 - (a ^ 2) ^ 5 / 1320) := by
    let P : ℝ → ℝ := fun t => t - t ^ 3 / 3 + t ^ 5 / 10 - t ^ 7 / 42 + t ^ 9 / 216 - t ^ 11 / 1320
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt P (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) t := fun t _ => by
      have h1 := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 10)).sub ((hasDerivAt_pow 7 t).div_const 42)).add
        ((hasDerivAt_pow 9 t).div_const 216)).sub ((hasDerivAt_pow 11 t).div_const 1320)
      exact h1.congr_deriv (by norm_num; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120).intervalIntegrable _ _)
    rw [hftc]; dsimp only [P]; ring
  rw [hpoly_int, ha2] at hint_ge
  have ha_lb : (9574 / 10000 : ℝ) < a := by
    calc (9574 / 10000 : ℝ) = Real.sqrt ((9574 / 10000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (77 / 84) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hspi_ub : Real.sqrt Real.pi < 17725 / 10000 := by
    have hpi : Real.pi < (17725 / 10000 : ℝ) ^ 2 := by linarith [Real.pi_lt_d4]
    calc Real.sqrt Real.pi < Real.sqrt ((17725 / 10000) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt Real.pi_pos) hpi
      _ = 17725 / 10000 := Real.sqrt_sq (by norm_num)
  have hcoef_lb : (7629 / 10000 : ℝ) <
      1 - (11 / 12 : ℝ) / 3 + (11 / 12) ^ 2 / 10 - (11 / 12) ^ 3 / 42 + (11 / 12) ^ 4 / 216 - (11 / 12) ^ 5 / 1320 := by
    norm_num
  have hdiv_lb : (2 / (17725 / 10000) : ℝ) < 2 / Real.sqrt Real.pi :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) hspi_ub
  have hprod_lb : (8238 / 10000 : ℝ) < (2 / Real.sqrt Real.pi) * (a * (7629 / 10000)) := by
    have h1 : (2 / (17725 / 10000) : ℝ) * ((9574 / 10000) * (7629 / 10000)) <
        (2 / Real.sqrt Real.pi) * (a * (7629 / 10000)) := by
      apply mul_lt_mul'' hdiv_lb (mul_lt_mul_of_pos_right ha_lb (by norm_num)) (by positivity) (by positivity)
    linarith [show (8238 / 10000 : ℝ) < (2 / (17725 / 10000)) * ((9574 / 10000) * (7629 / 10000)) by norm_num]
  have hprod_le : (2 / Real.sqrt Real.pi) * (a * (7629 / 10000)) ≤
      (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc a * (7629 / 10000) ≤ a * (1 - (11 / 12 : ℝ) / 3 + (11 / 12) ^ 2 / 10 - (11 / 12) ^ 3 / 42 +
            (11 / 12) ^ 4 / 216 - (11 / 12) ^ 5 / 1320) := mul_le_mul_of_nonneg_left (le_of_lt hcoef_lb) ha0
      _ ≤ ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2) := hint_ge
  linarith

-- ### Part 4: `lambda > 77`, `g_P` bounds, and 4 derivatives of `log(1 + q^k + q^(2k))`

lemma exp_le_one_add_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + (2 / 3) * u ^ 2 := by
  have hb3 := Real.exp_bound (x := u) (n := 3) (by rw [abs_of_nonneg hu0]; linarith) (by decide)
  rw [abs_of_nonneg hu0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty] at hb3
  simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hb3
  have h3 := (abs_sub_le_iff.mp hb3).1
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h3
  have hrem : u ^ 3 * ((3 + 1 : ℝ) / (6 * 3)) ≤ (1 / 6) * u ^ 2 := by nlinarith
  linarith

lemma lambda_gt_77 {n : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (_hr1 : r ≤ 1) :
    (77 : ℝ) < ∑ k ∈ Finset.Icc 1 n, r ^ k := by
  set u := Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hs3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    calc (1732 / 1000 : ℝ) = Real.sqrt ((1732 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_ub : Real.sqrt 3 < 1733 / 1000 := by
    calc Real.sqrt 3 < Real.sqrt ((1733 / 1000) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1733 / 1000 := Real.sqrt_sq (by norm_num)
  have hu_ub : u < 100 / 7785 := by
    have hsq : (2 / Real.sqrt 3) / (7000 : ℝ) < (100 / 7785 : ℝ) ^ 2 := by
      have h1 : 2 / Real.sqrt 3 < 2 / (1732 / 1000) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_lb
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7000)]
      nlinarith
    calc u < Real.sqrt ((100 / 7785) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 100 / 7785 := Real.sqrt_sq (by norm_num)
  have hu_lb : (1 / 100 : ℝ) < u := by
    have hsq : (1 / 100 : ℝ) ^ 2 < (2 / Real.sqrt 3) / (7000 : ℝ) := by
      have h1 : 2 / (1733 / 1000) < 2 / Real.sqrt 3 := div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hs3_ub
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 7000)]
      nlinarith
    calc (1 / 100 : ℝ) = Real.sqrt ((1 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < u := Real.sqrt_lt_sqrt (by norm_num) hsq
  set r7 := Real.exp (-u)
  have hr7_pos : 0 < r7 := Real.exp_pos _
  have hr7_lt1 : r7 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr7_lt_r : r7 < r := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
    rw [neg_le_neg_iff]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast le_of_lt hn)
  have hsum_ge : ∑ k ∈ Finset.Icc 1 7000, r7 ^ k ≤ ∑ k ∈ Finset.Icc 1 n, r ^ k := by
    calc ∑ k ∈ Finset.Icc 1 7000, r7 ^ k
        ≤ ∑ k ∈ Finset.Icc 1 7000, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (le_of_lt hr7_pos) (le_of_lt hr7_lt_r) k
      _ ≤ ∑ k ∈ Finset.Icc 1 n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_of_lt hn))
            (fun k _ _ => pow_nonneg (le_of_lt (lt_trans hr7_pos hr7_lt_r)) k)
  rw [sum_Icc_pow_geom 7000 hr7_lt1] at hsum_ge
  -- Compute lower bound on `r7 * (1 - r7^7000) / (1 - r7) = (1 - exp(-7000 u)) / (exp u - 1)`!
  have hnum_ge : (999 / 1000 : ℝ) < 1 - r7 ^ 7000 := by
    have heq : r7 ^ 7000 = Real.exp (-(7000 * u)) := by
      dsimp only [r7]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq]
    have h70 : (70 : ℝ) < 7000 * u := by linarith
    have hexp_ge : (1000 : ℝ) < Real.exp (7000 * u) := by
      have h1 : 1 + 7000 * u + (7000 * u) ^ 2 / 2 ≤ Real.exp (7000 * u) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 7000 * u) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
        linarith
      nlinarith
    have hlt : Real.exp (-(7000 * u)) < 1 / 1000 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hden_le : Real.exp u - 1 < 100 / 7785 + (2 / 3) * (100 / 7785) ^ 2 := by
    have h1 := exp_le_one_add_quad (le_of_lt hu_pos) (by linarith)
    have h2 : u ^ 2 < (100 / 7785 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu_ub
    linarith
  have heq_frac : r7 * (1 - r7 ^ 7000) / (1 - r7) = (1 - r7 ^ 7000) / (Real.exp u - 1) := by
    dsimp only [r7]
    have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 - Real.exp (-u) ≠ 0 := by linarith [hr7_lt1]
    have h3 : Real.exp u - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos))
    rw [div_eq_div_iff h2 h3]
    linear_combination (1 - Real.exp (-u) ^ 7000) * h1
  rw [heq_frac] at hsum_ge
  have hden_pos : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)
  have hgt77 : (77 : ℝ) < (1 - r7 ^ 7000) / (Real.exp u - 1) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  linarith

lemma gP_bounds (h2 : H2) {n : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1) :
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    let X2 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k
    (2 / 3 - 1 / 360 : ℝ) * X2 < g ∧ g < (6 / 5 : ℝ) * X2 := by
  intro g X2
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hX2_pos : 0 < X2 := by
    apply Finset.sum_pos (fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  -- Elementary bounds on `(1 + 4 t + t^2) / (1 + t + t^2)^2` for `t ∈ (0, 1]`: `2/3 ≤ · < 6/5`!
  have hrat_ub : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 < 6 / 5 := fun t ht0 _ht1 => by
    have hd : 0 < (1 + t + t ^ 2) ^ 2 := by positivity
    rw [div_lt_iff₀ hd]
    have hid2 : (6 / 5 : ℝ) * (1 + t + t ^ 2) ^ 2 - (1 + 4 * t + t ^ 2) =
        (1 / 5) * ((1 - 4 * t - (3 / 2) * t ^ 2) ^ 2 + (15 / 4) * t ^ 4) := by ring
    have hpos : 0 < (1 / 5 : ℝ) * ((1 - 4 * t - (3 / 2) * t ^ 2) ^ 2 + (15 / 4) * t ^ 4) := by positivity
    linarith
  have hrat_lb : ∀ t : ℝ, 0 < t → t ≤ 1 → (2 / 3 : ℝ) ≤ (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 := fun t ht0 ht1 => by
    have hd : 0 < (1 + t + t ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hd]
    have hid : (1 + 4 * t + t ^ 2) - (2 / 3 : ℝ) * (1 + t + t ^ 2) ^ 2 =
        (1 / 3) * (1 - t) * (1 + 9 * t + 6 * t ^ 2 + 2 * t ^ 3) := by ring
    have h1mt : 0 ≤ 1 - t := by linarith
    have hnn : 0 ≤ (1 / 3 : ℝ) * (1 - t) * (1 + 9 * t + 6 * t ^ 2 + 2 * t ^ 3) := by positivity
    linarith
  constructor
  · -- Lower bound: `g ≥ (2/3) * (X2 - r - n^2 * r^n) > (2/3 - 1/360) * X2`!
    have hg_ge : (2 / 3 : ℝ) * (X2 - r - (n : ℝ) ^ 2 * r ^ n) ≤ g := by
      have hsplit : X2 = r + (∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k) + (n : ℝ) ^ 2 * r ^ n := by
        dsimp only [X2]
        have h1 : Finset.Icc 1 n = insert 1 (insert n (Finset.Ico 2 n)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        simp; ring
      have hsub : X2 - r - (n : ℝ) ^ 2 * r ^ n = ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k := by linarith
      rw [hsub, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have h1 := hrat_lb (r ^ k) (pow_pos hr_pos k) (pow_le_one₀ (le_of_lt hr_pos) hr1)
      have hpow : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
      rw [hpow] at h1
      have hfac : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
      calc (2 / 3 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
          ≤ ((1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2) * ((k : ℝ) ^ 2 * r ^ k) :=
            mul_le_mul_of_nonneg_right h1 hfac
        _ = (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 := by ring
    -- Bound 1: `n^2 * r^n ≤ (3 / n) * X2`!
    have hb_top : (n : ℝ) ^ 2 * r ^ n ≤ (3 / (n : ℝ)) * X2 := by
      have hsq_sum : (n : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
        have hind : ∀ N : ℕ, (N : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 := fun N => by
          induction N with
          | zero => simp
          | succ m ih =>
            have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp)]
            push_cast
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
        exact hind n
      have hX2_ge : (n : ℝ) ^ 3 / 3 * r ^ n ≤ X2 := by
        calc (n : ℝ) ^ 3 / 3 * r ^ n ≤ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) * r ^ n :=
              mul_le_mul_of_nonneg_right hsq_sum (pow_nonneg (le_of_lt hr_pos) n)
          _ = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ n := Finset.sum_mul _ _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k :=
              Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (le_of_lt hr_pos) hr1 (Finset.mem_Icc.mp hk).2) (sq_nonneg _)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (n : ℝ) ^ 2 * r ^ n = (3 / (n : ℝ)) * ((n : ℝ) ^ 3 / 3 * r ^ n) := by field_simp
        _ ≤ (3 / (n : ℝ)) * X2 := mul_le_mul_of_nonneg_left hX2_ge (by positivity)
    -- Bound 2: `r ≤ (2 / n) * X2`!
    have hb_bot : r ≤ (2 / (n : ℝ)) * X2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hreq : r = 1
      · subst hreq
        have hX2_ge : (n : ℝ) ≤ X2 := by
          calc (n : ℝ) = ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_one]
            _ ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * (1 : ℝ) ^ k := Finset.sum_le_sum fun k hk => by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                rw [one_pow, mul_one]; nlinarith
        calc (1 : ℝ) ≤ 2 := by norm_num
          _ = (2 / (n : ℝ)) * (n : ℝ) := by field_simp
          _ ≤ (2 / (n : ℝ)) * X2 := mul_le_mul_of_nonneg_left hX2_ge (by positivity)
      · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hreq
        have h1mr : 0 < 1 - r := by linarith
        -- `X2 ≥ X1 ≥ r * ((1 - r^(n/2)) / (1 - r))^2`!
        have hX1_le_X2 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * r ^ k ≤ X2 :=
          Finset.sum_le_sum fun k hk => by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right this (pow_nonneg (le_of_lt hr_pos) k)
        have hX1_closed : (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * r ^ k =
            r * (1 + r ^ n - r ^ n * (2 + (n : ℝ) * (1 - r))) := by
          have hind : ∀ N : ℕ, (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * r ^ k =
              r * (1 + r ^ N - r ^ N * (2 + (N : ℝ) * (1 - r))) := fun N => by
            induction N with
            | zero => simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, Nat.cast_zero, pow_zero]; ring
            | succ m ih =>
              have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp), mul_add, ih, pow_succ]
              push_cast; ring
          exact hind n
        have hX1_lb : r * ((1 - r ^ ((n : ℝ) / 2)) / (1 - r)) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * r ^ k := by
          rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos h1mr), mul_comm _ ((1 - r) ^ 2), hX1_closed]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hr_pos)
          -- Show `2 + n * (1 - r) ≤ 2 * r^(-n/2)`, so `r^n * (2 + n*(1 - r)) ≤ 2 * r^(n/2)`!
          set u := -Real.log r
          have hu : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr_pos hr_lt]
          have h1 : 1 - r ≤ u := by dsimp only [u]; linarith [Real.log_le_sub_one_of_pos hr_pos]
          have h2 : 1 + (n : ℝ) / 2 * (1 - r) ≤ Real.exp ((n : ℝ) * u / 2) := by
            calc 1 + (n : ℝ) / 2 * (1 - r) ≤ 1 + (n : ℝ) * u / 2 := by nlinarith
              _ ≤ Real.exp ((n : ℝ) * u / 2) := by linarith [Real.add_one_le_exp ((n : ℝ) * u / 2)]
          have hrn_eq : r ^ n = Real.exp (-(n : ℝ) * u) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]; dsimp only [u]; congr 1; ring
          have hrn2_eq : r ^ ((n : ℝ) / 2) = Real.exp (-((n : ℝ) * u / 2)) := by
            rw [Real.rpow_def_of_pos hr_pos]; dsimp only [u]; congr 1; ring
          have hprod : Real.exp (-(n : ℝ) * u) * Real.exp ((n : ℝ) * u / 2) = Real.exp (-((n : ℝ) * u / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hsq : (r ^ ((n : ℝ) / 2)) ^ 2 = r ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos), ← Real.rpow_natCast]; congr 1; push_cast; ring
          have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (-(n : ℝ) * u)))
          rw [hprod, ← hrn_eq, ← hrn2_eq] at hmul
          nlinarith [hsq]
        -- Monotonicity of `t ↦ (1 - t^(n/2)) / (1 - t)` on `[r0, r]` via `H2.2.2.1` (`leRDerivative1`)!
        set r_lo := Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))
        have hrlo_pos : 0 < r_lo := Real.exp_pos _
        have hmono : (1 - r_lo ^ ((n : ℝ) / 2)) / (1 - r_lo) ≤ (1 - r ^ ((n : ℝ) / 2)) / (1 - r) := by
          have hm : MonotoneOn (fun t : ℝ => (1 - t ^ ((n : ℝ) / 2)) / (1 - t)) (Set.Icc r_lo r) :=
            monotoneOn_of_deriv_nonneg (convex_Icc r_lo r)
              (fun t ht => by
                have ht0 : 0 < t := lt_of_lt_of_le hrlo_pos ht.1
                have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
                exact ((continuousAt_const.sub (Real.continuousAt_rpow_const t ((n : ℝ) / 2) (Or.inl (ne_of_gt ht0)))).div
                  (continuousAt_const.sub continuousAt_id) ht1).continuousWithinAt)
              (fun t ht => by
                have ht' : t ∈ Set.Ioo r_lo r := by simpa [interior_Icc] using ht
                have ht0 : 0 < t := lt_trans hrlo_pos ht'.1
                have ht1 : 1 - t ≠ 0 := by linarith [ht'.2]
                have hd1 : DifferentiableAt ℝ (fun s : ℝ => 1 - s ^ ((n : ℝ) / 2)) t :=
                  (differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2) (Or.inl (ne_of_gt ht0))).differentiableAt)
                exact (hd1.div ((differentiableAt_const _).sub differentiableAt_id) ht1).differentiableWithinAt)
              (fun t ht => by
                have ht' : t ∈ Set.Ioo r_lo r := by simpa [interior_Icc] using ht
                have ht0 : 0 < t := lt_trans hrlo_pos ht'.1
                have ht1 : t < 1 := lt_trans ht'.2 hr_lt
                have hder := (h2.2 t ((n : ℝ) / 2) ht0 ht1 (by
                  have : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                  linarith)).1
                have hnn : 0 ≤ (1 - t ^ ((n : ℝ) / 2)) * (1 - t ^ (((n : ℝ) / 2 - 1) / 2)) / (1 - t) ^ 2 := by
                  have h1 : t ^ ((n : ℝ) / 2) < 1 := Real.rpow_lt_one (le_of_lt ht0) ht1 (by positivity)
                  have h2' : t ^ (((n : ℝ) / 2 - 1) / 2) < 1 := Real.rpow_lt_one (le_of_lt ht0) ht1 (by
                    have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                    linarith)
                  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
                exact le_trans hnn hder)
          exact hm ⟨le_refl _, le_of_lt hr0⟩ ⟨le_of_lt hr0, le_refl _⟩ (le_of_lt hr0)
        -- Lower bound `(1 - r_lo^(n/2)) / (1 - r_lo) ≥ √(n / 2)`!
        have hlo_ge : Real.sqrt ((n : ℝ) / 2) ≤ (1 - r_lo ^ ((n : ℝ) / 2)) / (1 - r_lo) := by
          set u := Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))
          have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
          have h1mlo : 1 - r_lo ≤ u := by
            dsimp only [r_lo]; linarith [Real.add_one_le_exp (-u)]
          have hrlo_lt1 : r_lo < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have hpow_le : r_lo ^ ((n : ℝ) / 2) ≤ 1 / 10 := by
            rw [show r_lo ^ ((n : ℝ) / 2) = Real.exp (-((n : ℝ) / 2 * u)) by
              dsimp only [r_lo]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring]
            have hnu_ge : (10 : ℝ) ≤ (n : ℝ) / 2 * u := by
              have hsq : (10 : ℝ) ^ 2 ≤ ((n : ℝ) / 2 * u) ^ 2 := by
                rw [mul_pow, show u ^ 2 = (2 / Real.sqrt 3) / (n : ℝ) by exact Real.sq_sqrt (by positivity)]
                have hs3 : Real.sqrt 3 < 2 := by
                  calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
                    _ = 2 := Real.sqrt_sq (by norm_num)
                have h1 : 1 < 2 / Real.sqrt 3 := (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr hs3
                have h2' : ((n : ℝ) / 2) ^ 2 * ((2 / Real.sqrt 3) / (n : ℝ)) = (n : ℝ) / 4 * (2 / Real.sqrt 3) := by
                  field_simp; ring
                rw [h2']
                have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                nlinarith
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) (le_of_lt hu)]
            have hexp : (10 : ℝ) ≤ Real.exp ((n : ℝ) / 2 * u) := by linarith [Real.add_one_le_exp ((n : ℝ) / 2 * u)]
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          have hnum : (9 / 10 : ℝ) ≤ 1 - r_lo ^ ((n : ℝ) / 2) := by linarith
          have h1mlo_pos : 0 < 1 - r_lo := by linarith
          have hfrac_ge : (9 / 10 : ℝ) / u ≤ (1 - r_lo ^ ((n : ℝ) / 2)) / (1 - r_lo) :=
            div_le_div₀ (by linarith) hnum h1mlo_pos h1mlo
          have hsq_le : Real.sqrt ((n : ℝ) / 2) ≤ (9 / 10) / u := by
            rw [le_div_iff₀ hu]
            have hsq : (Real.sqrt ((n : ℝ) / 2) * u) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), show u ^ 2 = (2 / Real.sqrt 3) / (n : ℝ) by exact Real.sq_sqrt (by positivity)]
              have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
                calc (17 / 10 : ℝ) = Real.sqrt ((17 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
                  _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
              have hsimp : (n : ℝ) / 2 * ((2 / Real.sqrt 3) / (n : ℝ)) = 1 / Real.sqrt 3 := by field_simp
              rw [hsimp]
              have h1 : 1 / Real.sqrt 3 < 1 / (17 / 10) := one_div_lt_one_div_of_lt (by norm_num) hs3
              linarith [show (1 / (17 / 10) : ℝ) < (9 / 10) ^ 2 by norm_num]
            nlinarith [mul_nonneg (Real.sqrt_nonneg ((n : ℝ) / 2)) (le_of_lt hu)]
          exact le_trans hsq_le hfrac_ge
        have hsq_ge : (n : ℝ) / 2 ≤ ((1 - r ^ ((n : ℝ) / 2)) / (1 - r)) ^ 2 := by
          calc (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ ((1 - r ^ ((n : ℝ) / 2)) / (1 - r)) ^ 2 :=
                sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) / 2)]) (le_trans hlo_ge hmono)
        have hX2_ge : r * ((n : ℝ) / 2) ≤ X2 :=
          le_trans (mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hr_pos)) (le_trans hX1_lb hX1_le_X2)
        have hmul := mul_le_mul_of_nonneg_left hX2_ge (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
        have : (2 / (n : ℝ)) * (r * ((n : ℝ) / 2)) = r := by field_simp
        linarith
    have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h5n : (5 / (n : ℝ)) < 1 / 240 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hsum_err : r + (n : ℝ) ^ 2 * r ^ n ≤ (5 / (n : ℝ)) * X2 := by
      have : (2 / (n : ℝ)) * X2 + (3 / (n : ℝ)) * X2 = (5 / (n : ℝ)) * X2 := by ring
      linarith
    have hstrict : (2 / 3 : ℝ) * ((5 / (n : ℝ)) * X2) < (1 / 360 : ℝ) * X2 := by
      have : (2 / 3 : ℝ) * (5 / (n : ℝ)) < 1 / 360 := by linarith
      nlinarith
    linarith
  · -- Upper bound: `g < (6/5) * X2`!
    have h1 : g < (6 / 5 : ℝ) * ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Ico.mpr ⟨le_refl 2, by omega⟩⟩
      intro k hk
      have hrat := hrat_ub (r ^ k) (pow_pos hr_pos k) (pow_le_one₀ (le_of_lt hr_pos) hr1)
      have hpow : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
      rw [hpow] at hrat
      have hk_pos : 0 < (k : ℝ) ^ 2 * r ^ k := by
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      calc (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
          = ((1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2) * ((k : ℝ) ^ 2 * r ^ k) := by ring
        _ < (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) := mul_lt_mul_of_pos_right hrat hk_pos
    have h2' : ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k ≤ X2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega) (fun _ _ _ => by positivity)
    linarith

/-- Explicit 1st, 2nd, 3rd, and 4th derivatives of `θ ↦ Complex.log (1 + q^k + q^(2k))` where
    `q = r * exp(I * θ)` whenever `1 + q^k + q^(2k) ∈ Complex.slitPlane`. -/
lemma log_one_add_add_derivs (k : ℕ) {r θ : ℝ}
    (hslit : (1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * k) ∈ Complex.slitPlane) :
    let z : ℝ → ℂ := fun t => ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k
    let D : ℝ → ℂ := fun t => 1 + z t + z t ^ 2
    let f0 : ℝ → ℂ := fun t => Complex.log (D t)
    let f1 : ℝ → ℂ := fun t => Complex.I * (k : ℂ) * z t * (1 + 2 * z t) / D t
    let f2 : ℝ → ℂ := fun t => -((k : ℂ) ^ 2) * z t * (1 + 4 * z t + z t ^ 2) / D t ^ 2
    let f3 : ℝ → ℂ := fun t => -Complex.I * (k : ℂ) ^ 3 * z t * (1 - z t ^ 2) * (1 + 7 * z t + z t ^ 2) / D t ^ 3
    let f4 : ℝ → ℂ := fun t => (k : ℂ) ^ 4 * z t *
      (1 + 12 * z t - 12 * z t ^ 2 - 56 * z t ^ 3 - 12 * z t ^ 4 + 12 * z t ^ 5 + z t ^ 6) / D t ^ 4
    HasDerivAt f0 (f1 θ) θ ∧ HasDerivAt f1 (f2 θ) θ ∧ HasDerivAt f2 (f3 θ) θ ∧ HasDerivAt f3 (f4 θ) θ := by
  intro z D f0 f1 f2 f3 f4
  have hD_eq : D θ = 1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * k) := by
    dsimp only [D, z]; rw [← pow_mul, mul_comm k 2]
  have hD_slit : D θ ∈ Complex.slitPlane := by rwa [hD_eq]
  have hD_ne : D θ ≠ 0 := Complex.slitPlane_ne_zero hD_slit
  have hz : HasDerivAt z (Complex.I * (k : ℂ) * z θ) θ := by
    have hfun : z = fun t : ℝ => (r : ℂ) ^ k * Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) := by
      ext t; dsimp only [z]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => (Complex.I * (k : ℂ)) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
    have hexp := (Complex.hasDerivAt_exp _).comp θ hlin
    exact (hexp.const_mul ((r : ℂ) ^ k)).congr_deriv (by ring)
  have hz2 : HasDerivAt (fun t => z t ^ 2) (2 * z θ * (Complex.I * (k : ℂ) * z θ)) θ := by
    simpa [Function.comp_def] using ((hasDerivAt_pow 2 (z θ)).comp θ hz).congr_deriv (by ring)
  have hD : HasDerivAt D (Complex.I * (k : ℂ) * z θ * (1 + 2 * z θ)) θ :=
    (((hasDerivAt_const θ (1 : ℂ)).add hz).add hz2).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1st derivative
    exact hD.clog_real hD_slit
  · -- 2nd derivative
    have hnum : HasDerivAt (fun t => Complex.I * (k : ℂ) * z t * (1 + 2 * z t))
        (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * z θ) * (1 + 4 * z θ)) θ := by
      have h1 := hz.const_mul (Complex.I * (k : ℂ))
      have h2 := (hasDerivAt_const θ (1 : ℂ)).add (hz.const_mul (2 : ℂ))
      exact (h1.mul h2).congr_deriv (by simp only [Pi.add_apply]; ring)
    refine (hnum.div hD hD_ne).congr_deriv ?_
    dsimp only [f2, D]
    field_simp [show (1 : ℂ) + z θ + z θ ^ 2 ≠ 0 from hD_ne]
    ring_nf; simp only [Complex.I_sq]; ring
  · -- 3rd derivative
    have hnum : HasDerivAt (fun t => -((k : ℂ) ^ 2) * z t * (1 + 4 * z t + z t ^ 2))
        (-((k : ℂ) ^ 2) * (Complex.I * (k : ℂ) * z θ) * (1 + 8 * z θ + 3 * z θ ^ 2)) θ := by
      have h1 := hz.const_mul (-((k : ℂ) ^ 2))
      have h2 := ((hasDerivAt_const θ (1 : ℂ)).add (hz.const_mul (4 : ℂ))).add hz2
      exact (h1.mul h2).congr_deriv (by simp only [Pi.add_apply]; ring)
    have hden : HasDerivAt (fun t => D t ^ 2) (2 * D θ * (Complex.I * (k : ℂ) * z θ * (1 + 2 * z θ))) θ := by
      simpa [Function.comp_def] using ((hasDerivAt_pow 2 (D θ)).comp θ hD).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 2 hD_ne)).congr_deriv ?_
    dsimp only [f3, D]
    have hne : (1 : ℂ) + z θ + z θ ^ 2 ≠ 0 := hD_ne
    field_simp [hne]; ring
  · -- 4th derivative
    have hnum : HasDerivAt (fun t => -Complex.I * (k : ℂ) ^ 3 * z t * (1 - z t ^ 2) * (1 + 7 * z t + z t ^ 2))
        (-Complex.I * (k : ℂ) ^ 3 * (Complex.I * (k : ℂ) * z θ) *
          (1 + 14 * z θ - 28 * z θ ^ 3 - 5 * z θ ^ 4)) θ := by
      have h1 := hz.const_mul (-Complex.I * (k : ℂ) ^ 3)
      have h2 := (hasDerivAt_const θ (1 : ℂ)).sub hz2
      have h3 := ((hasDerivAt_const θ (1 : ℂ)).add (hz.const_mul (7 : ℂ))).add hz2
      exact ((h1.mul h2).mul h3).congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
    have hden : HasDerivAt (fun t => D t ^ 3) (3 * D θ ^ 2 * (Complex.I * (k : ℂ) * z θ * (1 + 2 * z θ))) θ := by
      simpa [Function.comp_def] using ((hasDerivAt_pow 3 (D θ)).comp θ hD).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 3 hD_ne)).congr_deriv ?_
    dsimp only [f4, D]
    have hne : (1 : ℂ) + z θ + z θ ^ 2 ≠ 0 := hD_ne
    field_simp [hne]
    ring_nf; simp only [Complex.I_sq]; ring

-- ### Part 5: `leIneqMainTerm` (`ε_{0,P} < 0.544`) and `leIneqSmallJPeak2` (`< 1.05`)

set_option maxHeartbeats 400000 in
/-- **Section 8 Main Theorem (`leIneqMainTerm` + `λ > 77`):** for `n > 7000`, `r ∈ (r_0, 1]` with `fP0 n r = m`,
    the primary-peak error is strictly `< 544 / 1000`! -/
theorem eps0_lt (h1 : H1) (h2 : H2) {n m : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hsaddle : ∑ k ∈ Finset.Ico 2 n, (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k)) = (m : ℝ)) :
    let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
    let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
    ‖((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
      (∫ θ in (-θ0)..θ0, (P0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / P0 (r : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) - 1‖ < 544 / 1000 := by
  intro lam θ0 g P0
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hlam_gt : (77 : ℝ) < lam := lambda_gt_77 hn hr0 hr1
  have hlam_pos : 0 < lam := by linarith
  have hθ0_pos : 0 < θ0 := by positivity
  set X2 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k
  set X3 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 * r ^ k
  have hX2_pos : 0 < X2 := Finset.sum_pos (fun k hk => by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hX3_pos : 0 < X3 := Finset.sum_pos (fun k hk => by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hg_b := gP_bounds h2 hn hr0 hr1
  have hg_pos : 0 < g := lt_trans (mul_pos (by norm_num) hX2_pos) hg_b.1
  set H := (7 / 5 : ℝ) * X3
  have hH_pos : 0 < H := by positivity
  -- Define `F, F1, F2, F3` as finite sums over `k ∈ Ico 2 n`!
  let zk : ℕ → ℝ → ℂ := fun k t => ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k
  let Dk : ℕ → ℝ → ℂ := fun k t => 1 + zk k t + zk k t ^ 2
  let F : ℝ → ℂ := fun t => (∑ k ∈ Finset.Ico 2 n, (Complex.log (Dk k t) - Complex.log (Dk k 0))) - Complex.I * (m : ℂ) * (t : ℂ)
  let F1 : ℝ → ℂ := fun t => (∑ k ∈ Finset.Ico 2 n, Complex.I * (k : ℂ) * zk k t * (1 + 2 * zk k t) / Dk k t) - Complex.I * (m : ℂ)
  let F2 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Ico 2 n, -((k : ℂ) ^ 2) * zk k t * (1 + 4 * zk k t + zk k t ^ 2) / Dk k t ^ 2
  let F3 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Ico 2 n, -Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / Dk k t ^ 3
  -- Helper: for `t ∈ [-θ0, θ0]` and `k ∈ Ico 2 n`, `(r^k, k*t)` is in Region `S`, so `Dk k t ∈ slitPlane`!
  have hreg : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n,
      0 < r ^ k ∧ r ^ k ≤ 1 ∧ |((k : ℝ) * t)| ≤ (1 / 3) * (if r ^ k = 1 then 1 else (-Real.log (r ^ k)) / (1 - r ^ k)) :=
    fun t ht k hk => qk_in_regionS (by have := (Finset.mem_Ico.mp hk).1; omega)
      (by have := (Finset.mem_Ico.mp hk).2; omega) hr_pos hr1 (abs_le.mpr ht)
  have hzk_eq : ∀ k t, zk k t = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := fun k t => by
    dsimp only [zk]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
  have hslit : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n,
      (1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) ∈ Complex.slitPlane := fun t ht k hk => by
    have hr' := hreg t ht k hk
    have hre := one_add_add_re_pos_on_S hr'.1 hr'.2.1 hr'.2.2
    rw [Complex.mem_slitPlane_iff]; left
    have heq : (1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) =
        1 + ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) +
          (((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      rw [← hzk_eq k t]; dsimp only [zk]; rw [← pow_mul, mul_comm k 2]
    rwa [heq]
  have hDk_ne : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n, Dk k t ≠ 0 := fun t ht k hk => by
    have hs := hslit t ht k hk
    have heq : Dk k t = 1 + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) := by
      dsimp only [Dk, zk]; rw [← pow_mul, mul_comm k 2]
    rw [heq]; exact Complex.slitPlane_ne_zero hs
  -- Verify `Complex.exp (F t)` equals the integrand!
  have hexp_F : ∀ t ∈ Set.Icc (-θ0) θ0,
      Complex.exp (F t) = (P0 ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) / P0 (r : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) := fun t ht => by
    dsimp only [F, P0]
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_sum, ← Finset.prod_div_distrib]
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      rw [Complex.exp_sub, Complex.exp_log (hDk_ne t ht k hk),
        Complex.exp_log (hDk_ne 0 ⟨by linarith, le_of_lt hθ0_pos⟩ k hk)]
      dsimp only [Dk, zk]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← pow_mul, mul_comm k 2]
    · congr 1; ring
  have hint_eq : ∫ θ in (-θ0)..θ0, (P0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / P0 (r : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) = ∫ θ in (-θ0)..θ0, Complex.exp (F θ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact (hexp_F t ht).symm
  rw [hint_eq]
  -- Initial values `F 0 = 0, F1 0 = 0, F2 0 = -g`!
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  have hF10 : F1 0 = 0 := by
    dsimp only [F1, Dk, zk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsum : ∑ k ∈ Finset.Ico 2 n, Complex.I * (k : ℂ) * (r : ℂ) ^ k * (1 + 2 * (r : ℂ) ^ k) /
          (1 + (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) = Complex.I * (m : ℂ) := by
      have hmC : ((m : ℝ) : ℂ) = ∑ k ∈ Finset.Ico 2 n,
          (((k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k)) : ℝ) : ℂ) := by
        rw [← hsaddle, Complex.ofReal_sum]
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, hmC, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      push_cast; rw [← pow_mul, mul_comm k 2]; ring
    rw [hsum, sub_self]
  have hF20 : F2 0 = -(g : ℂ) := by
    dsimp only [F2, Dk, zk, g]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    push_cast; rw [← pow_mul, mul_comm k 2]; ring
  -- Derivatives on `[-θ0, θ0]`!
  have hd1 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt F (F1 t) t := fun t ht => by
    have hsum := HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk =>
      ((log_one_add_add_derivs k (hslit t ht k hk)).1.sub_const (Complex.log (Dk k 0)))
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (m : ℂ) * (s : ℂ)) (Complex.I * (m : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
    exact hsum.sub hlin
  have hd2 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt F1 (F2 t) t := fun t ht =>
    (HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk => (log_one_add_add_derivs k (hslit t ht k hk)).2.1).sub_const
      (Complex.I * (m : ℂ))
  have hd3 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt F2 (F3 t) t := fun t ht =>
    HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk => (log_one_add_add_derivs k (hslit t ht k hk)).2.2.1
  have hc3 : ContinuousOn F3 (Set.Icc (-θ0) θ0) :=
    continuousOn_finsetSum _ fun k hk => by
      apply ContinuousOn.div
      · have : Continuous (fun t : ℝ => -Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2)) := by
          dsimp only [zk]; fun_prop
        exact this.continuousOn
      · have : Continuous (fun t : ℝ => Dk k t ^ 3) := by dsimp only [Dk, zk]; fun_prop
        exact this.continuousOn
      · intro t ht; exact pow_ne_zero 3 (hDk_ne t ht k hk)
  -- Bound `‖F3 t‖ ≤ H = (7/5) * X3` using `H1.1` (`leComplexIneq_H`)!
  have hb3 : ∀ t ∈ Set.Icc (-θ0) θ0, ‖F3 t‖ ≤ H := fun t ht => by
    dsimp only [F3, H, X3]
    rw [Finset.mul_sum]
    calc ‖∑ k ∈ Finset.Ico 2 n, -Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / Dk k t ^ 3‖
        ≤ ∑ k ∈ Finset.Ico 2 n, ‖-Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / Dk k t ^ 3‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 n, (7 / 5 : ℝ) * ((k : ℝ) ^ 3 * r ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hr' := hreg t ht k hk
          have hH_k := (h1.1 (r ^ k) ((k : ℝ) * t) hr'.1 hr'.2.1 hr'.2.2).2.2.1
          rw [← hzk_eq k t] at hH_k
          have hrew : -Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / Dk k t ^ 3 =
              (-Complex.I * (k : ℂ) ^ 3 * zk k t) * ((1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / (1 + zk k t + zk k t ^ 2) ^ 3) := by
            dsimp only [Dk]; ring
          rw [hrew, norm_mul]
          have hzn : ‖-Complex.I * (k : ℂ) ^ 3 * zk k t‖ = (k : ℝ) ^ 3 * r ^ k := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_natCast,
              hzk_eq k t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (le_of_lt hr_pos) k),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hzn]
          have : 0 ≤ (k : ℝ) ^ 3 * r ^ k := by positivity
          nlinarith
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (7 / 5 : ℝ) * ((k : ℝ) ^ 3 * r ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ => by positivity)
  -- Verify cutoff `θ0 ≤ 9 * g / (4 * H)` using `H2.1` (`eqIneqR02_3`)!
  have hX_ineq := h2.1 n (by omega) r hr_pos hr1
  dsimp only at hX_ineq
  simp only [pow_zero, one_mul] at hX_ineq
  have hcut : θ0 ≤ 9 * g / (4 * H) := by
    have hR023 : r * (r + 1) * X3 ≤ (r ^ 2 + 4 * r + 1) * lam * X2 := hX_ineq.2.2.1
    have hrat3 : (r ^ 2 + 4 * r + 1) / (r + 1) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hθ_le : θ0 ≤ X2 / X3 := by
      dsimp only [θ0]
      rw [div_le_div_iff₀ (by positivity) hX3_pos]
      have h1' : r * (r + 1) * X3 ≤ 3 * (r + 1) * lam * X2 := by
        have : r ^ 2 + 4 * r + 1 ≤ 3 * (r + 1) := by nlinarith
        have hnn : 0 ≤ lam * X2 := by positivity
        nlinarith
      nlinarith
    have hcmp : X2 / X3 ≤ 9 * g / (4 * H) := by
      dsimp only [H]
      rw [div_le_div_iff₀ hX3_pos (by positivity)]
      have hg_lo : (2 / 3 - 1 / 360 : ℝ) * X2 < g := hg_b.1
      nlinarith
    exact le_trans hθ_le hcmp
  have hG := leGaussian h1 hθ0_pos hg_pos hH_pos hcut hF0 hF10 hF20 hd1 hd2 hd3 hc3 hb3
  -- Bound the two terms of `hG`!
  -- Term 1: `θ0 * √(g/2) ≥ √(77/84)` (via `H2.1.1`: `lam^3 ≤ 3 * r^2 * X2`)!
  have harg_ge : Real.sqrt (77 / 84) ≤ θ0 * Real.sqrt (g / 2) := by
    have hsq : (77 / 84 : ℝ) ≤ (θ0 * Real.sqrt (g / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hR2 : lam ^ 3 ≤ 3 * r ^ 2 * X2 := hX_ineq.1
      have h1 : lam / 42 ≤ g * θ0 ^ 2 := by
        have hstep : (2 / 3 - 1 / 360 : ℝ) * (lam ^ 3 / (3 * r ^ 2)) * (r / (3 * lam)) ^ 2 ≤ g * θ0 ^ 2 := by
          have hX2_ge : lam ^ 3 / (3 * r ^ 2) ≤ X2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hg_ge : (2 / 3 - 1 / 360 : ℝ) * (lam ^ 3 / (3 * r ^ 2)) ≤ g :=
            le_trans (mul_le_mul_of_nonneg_left hX2_ge (by norm_num)) (le_of_lt hg_b.1)
          exact mul_le_mul_of_nonneg_right hg_ge (sq_nonneg θ0)
        have hsimp : (2 / 3 - 1 / 360 : ℝ) * (lam ^ 3 / (3 * r ^ 2)) * (r / (3 * lam)) ^ 2 =
            (239 / 9720 : ℝ) * lam := by field_simp; ring
        rw [hsimp] at hstep
        have : (1 / 42 : ℝ) * lam ≤ (239 / 9720 : ℝ) * lam := by linarith
        linarith
      linarith
    calc Real.sqrt (77 / 84) ≤ Real.sqrt ((θ0 * Real.sqrt (g / 2)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = θ0 * Real.sqrt (g / 2) := Real.sqrt_sq (by positivity)
  have hterm1 : 1 - (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(θ0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2) < 1763 / 10000 := by
    have hmono : ∫ t in (0 : ℝ)..(Real.sqrt (77 / 84)), Real.exp (-t ^ 2) ≤
        ∫ t in (0 : ℝ)..(θ0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2) := by
      have hc : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (0 : ℝ) (Real.sqrt (77 / 84)))
        (hc.intervalIntegrable (Real.sqrt (77 / 84)) (θ0 * Real.sqrt (g / 2)))]
      have htail : 0 ≤ ∫ t in (Real.sqrt (77 / 84))..(θ0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2) :=
        intervalIntegral.integral_nonneg harg_ge fun t _ => le_of_lt (Real.exp_pos _)
      linarith
    have h1' : (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(Real.sqrt (77 / 84)), Real.exp (-t ^ 2) ≤
        (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(θ0 * Real.sqrt (g / 2)), Real.exp (-t ^ 2) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith [erfc_sqrt_77_84_lt]
  -- Term 2: `(11/10) * (2√2 / (3√π)) * H / (g * √g) < 3677 / 10000` (via `H2.1.2.2.2.2.2`: `eqIneqR222_033`)!
  have hterm2 : (11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) * (H / (g * Real.sqrt g)) < 3677 / 10000 := by
    have hR222 : (r + 1) ^ 3 * X3 ^ 2 * lam ≤ (r ^ 2 + 4 * r + 1) ^ 2 * X2 ^ 3 := hX_ineq.2.2.2.2.2
    -- `(r^2 + 4r + 1)^2 / (r + 1)^3 ≤ 9/2` for `r ∈ (0, 1]`!
    have h92 : (r ^ 2 + 4 * r + 1) ^ 2 ≤ (9 / 2 : ℝ) * (r + 1) ^ 3 := by
      have hid : (9 / 2 : ℝ) * (r + 1) ^ 3 - (r ^ 2 + 4 * r + 1) ^ 2 =
          (1 / 2) * (1 - r) * (7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3) := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - r) * (7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3) := by
        have : 0 ≤ 1 - r := by linarith
        positivity
      linarith
    have hX3_ratio : X3 / (X2 * Real.sqrt X2) ≤ Real.sqrt (9 / (2 * lam)) := by
      have hsq : (X3 / (X2 * Real.sqrt X2)) ^ 2 ≤ 9 / (2 * lam) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hX2_pos), div_le_div_iff₀ (by positivity) (by positivity)]
        have h1' : (r + 1) ^ 3 * (X3 ^ 2 * (2 * lam)) ≤ (r + 1) ^ 3 * (9 * (X2 ^ 2 * X2)) := by
          have hmul1 : 2 * ((r + 1) ^ 3 * X3 ^ 2 * lam) ≤ 2 * ((r ^ 2 + 4 * r + 1) ^ 2 * X2 ^ 3) :=
            mul_le_mul_of_nonneg_left hR222 (by norm_num)
          have hmul2 : 2 * ((r ^ 2 + 4 * r + 1) ^ 2 * X2 ^ 3) ≤ 2 * ((9 / 2 : ℝ) * (r + 1) ^ 3 * X2 ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h92 (by positivity)) (by norm_num)
          have hL : (r + 1) ^ 3 * (X3 ^ 2 * (2 * lam)) = 2 * ((r + 1) ^ 3 * X3 ^ 2 * lam) := by ring
          have hR : (r + 1) ^ 3 * (9 * (X2 ^ 2 * X2)) = 2 * ((9 / 2 : ℝ) * (r + 1) ^ 3 * X2 ^ 3) := by ring
          linarith
        exact le_of_mul_le_mul_left h1' (by positivity)
      calc X3 / (X2 * Real.sqrt X2) = Real.sqrt ((X3 / (X2 * Real.sqrt X2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (9 / (2 * lam)) := Real.sqrt_le_sqrt hsq
    have hHg : H / (g * Real.sqrt g) < (7 / 5 : ℝ) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360)) *
        Real.sqrt (9 / (2 * lam)) := by
      have hdg : (2 / 3 - 1 / 360 : ℝ) * Real.sqrt (2 / 3 - 1 / 360) * (X2 * Real.sqrt X2) < g * Real.sqrt g := by
        have hsq_lt : Real.sqrt ((2 / 3 - 1 / 360) * X2) < Real.sqrt g := Real.sqrt_lt_sqrt (by positivity) hg_b.1
        rw [Real.sqrt_mul (by norm_num)] at hsq_lt
        have hm := mul_lt_mul'' hg_b.1 hsq_lt (by positivity) (by positivity)
        linarith
      calc H / (g * Real.sqrt g)
          < ((7 / 5 : ℝ) * X3) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360) * (X2 * Real.sqrt X2)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hdg
        _ = (7 / 5 : ℝ) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360)) * (X3 / (X2 * Real.sqrt X2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hX3_ratio (by positivity)
    have hsq_bound : ((11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) *
        ((7 / 5 : ℝ) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360)) * Real.sqrt (9 / (2 * lam)))) ^ 2 <
        (3677 / 10000 : ℝ) ^ 2 := by
      simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (le_of_lt Real.pi_pos),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 360),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 9 / (2 * lam))]
      have hpi_lb : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hprod_lb : (31415 / 10000 : ℝ) * 77 < Real.pi * lam := mul_lt_mul'' hpi_lb hlam_gt (by positivity) (by positivity)
      have hinv : 1 / (Real.pi * lam) < 1 / ((31415 / 10000) * 77) :=
        one_div_lt_one_div_of_lt (by norm_num) hprod_lb
      have hrew : (11 : ℝ) ^ 2 / 10 ^ 2 * (2 ^ 2 * 2 / (3 ^ 2 * Real.pi)) *
          (7 ^ 2 / 5 ^ 2 / ((2 / 3 - 1 / 360) ^ 2 * (2 / 3 - 1 / 360)) * (9 / (2 * lam))) =
          ((11 / 10) ^ 2 * 4 * (7 / 5) ^ 2 / (2 / 3 - 1 / 360) ^ 3) * (1 / (Real.pi * lam)) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hl0 : lam ≠ 0 := ne_of_gt hlam_pos
        field_simp; ring
      rw [hrew]
      have hconst_pos : (0 : ℝ) < (11 / 10) ^ 2 * 4 * (7 / 5) ^ 2 / (2 / 3 - 1 / 360) ^ 3 := by norm_num
      calc _ < ((11 / 10 : ℝ) ^ 2 * 4 * (7 / 5) ^ 2 / (2 / 3 - 1 / 360) ^ 3) * (1 / ((31415 / 10000) * 77)) :=
            mul_lt_mul_of_pos_left hinv hconst_pos
        _ < 3677 ^ 2 / 10000 ^ 2 := by norm_num
    have hlt_mid : (11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) *
        ((7 / 5 : ℝ) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360)) * Real.sqrt (9 / (2 * lam))) < 3677 / 10000 := by
      calc _ = Real.sqrt (((11 / 10 : ℝ) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)) *
            ((7 / 5 : ℝ) / ((2 / 3 - 1 / 360) * Real.sqrt (2 / 3 - 1 / 360)) * Real.sqrt (9 / (2 * lam)))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt ((3677 / 10000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_bound
        _ = 3677 / 10000 := Real.sqrt_sq (by norm_num)
    have h1' := mul_lt_mul_of_pos_left hHg (by positivity : (0 : ℝ) < (11 / 10) * (2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi)))
    linarith
  linarith

set_option maxHeartbeats 400000 in
/-- **Section 9 Second Factor (`leIneqSmallJPeak2` + `λ > 77`):** for `n > 7000`, `r ∈ (r_0, 1]`,
    `√(g / (2π)) * ∫_{-θ0}^{θ0} ‖P0(q) / P0(r)‖ dθ < 105 / 100`! -/
theorem smallJPeak2_lt (h1 : H1) (h2 : H2) {n : ℕ} (hn : 7000 < n) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1) :
    let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
    let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
    Real.sqrt (g / (2 * Real.pi)) *
      ∫ θ in (-θ0)..θ0, ‖P0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / P0 (r : ℂ)‖ < 105 / 100 := by
  intro lam θ0 g P0
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hlam_gt : (77 : ℝ) < lam := lambda_gt_77 hn hr0 hr1
  have hlam_pos : 0 < lam := by linarith
  have hθ0_pos : 0 < θ0 := by positivity
  set X2 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k
  set X4 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 * r ^ k
  have hX2_pos : 0 < X2 := Finset.sum_pos (fun k hk => by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hX4_pos : 0 < X4 := Finset.sum_pos (fun k hk => by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hg_b := gP_bounds h2 hn hr0 hr1
  have hg_pos : 0 < g := lt_trans (mul_pos (by norm_num) hX2_pos) hg_b.1
  set H := (5 / 3 : ℝ) * X4
  have hH_pos : 0 < H := by positivity
  let zk : ℕ → ℝ → ℂ := fun k t => ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k
  let Dk : ℕ → ℝ → ℂ := fun k t => 1 + zk k t + zk k t ^ 2
  let G : ℝ → ℝ := fun t => (∑ k ∈ Finset.Ico 2 n, (Complex.log (Dk k t) - Complex.log (Dk k 0))).re
  let G1 : ℝ → ℝ := fun t => (∑ k ∈ Finset.Ico 2 n, Complex.I * (k : ℂ) * zk k t * (1 + 2 * zk k t) / Dk k t).re
  let G2 : ℝ → ℝ := fun t => (∑ k ∈ Finset.Ico 2 n, -((k : ℂ) ^ 2) * zk k t * (1 + 4 * zk k t + zk k t ^ 2) / Dk k t ^ 2).re
  let G3 : ℝ → ℝ := fun t => (∑ k ∈ Finset.Ico 2 n, -Complex.I * (k : ℂ) ^ 3 * zk k t * (1 - zk k t ^ 2) * (1 + 7 * zk k t + zk k t ^ 2) / Dk k t ^ 3).re
  let G4 : ℝ → ℝ := fun t => (∑ k ∈ Finset.Ico 2 n, (k : ℂ) ^ 4 * zk k t *
      (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) / Dk k t ^ 4).re
  have hreg : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n,
      0 < r ^ k ∧ r ^ k ≤ 1 ∧ |((k : ℝ) * t)| ≤ (1 / 3) * (if r ^ k = 1 then 1 else (-Real.log (r ^ k)) / (1 - r ^ k)) :=
    fun t ht k hk => qk_in_regionS (by have := (Finset.mem_Ico.mp hk).1; omega)
      (by have := (Finset.mem_Ico.mp hk).2; omega) hr_pos hr1 (abs_le.mpr ht)
  have hzk_eq : ∀ k t, zk k t = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := fun k t => by
    dsimp only [zk]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
  have hslit : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n,
      (1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) ∈ Complex.slitPlane := fun t ht k hk => by
    have hr' := hreg t ht k hk
    have hre := one_add_add_re_pos_on_S hr'.1 hr'.2.1 hr'.2.2
    rw [Complex.mem_slitPlane_iff]; left
    have heq : (1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) =
        1 + ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) +
          (((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)) ^ 2 := by
      rw [← hzk_eq k t]; dsimp only [zk]; rw [← pow_mul, mul_comm k 2]
    rwa [heq]
  have hDk_ne : ∀ t ∈ Set.Icc (-θ0) θ0, ∀ k ∈ Finset.Ico 2 n, Dk k t ≠ 0 := fun t ht k hk => by
    have hs := hslit t ht k hk
    have heq : Dk k t = 1 + ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ (2 * k) := by
      dsimp only [Dk, zk]; rw [← pow_mul, mul_comm k 2]
    rw [heq]; exact Complex.slitPlane_ne_zero hs
  have hexp_G : ∀ t ∈ Set.Icc (-θ0) θ0,
      Real.exp (G t) = ‖P0 ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) / P0 (r : ℂ)‖ := fun t ht => by
    dsimp only [G, P0]
    rw [← Complex.norm_exp, Complex.exp_sum, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl; intro k hk
    rw [Complex.exp_sub, Complex.exp_log (hDk_ne t ht k hk),
      Complex.exp_log (hDk_ne 0 ⟨by linarith, le_of_lt hθ0_pos⟩ k hk)]
    dsimp only [Dk, zk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← pow_mul, mul_comm k 2]
  have hint_eq : ∫ θ in (-θ0)..θ0, ‖P0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / P0 (r : ℂ)‖ =
      ∫ θ in (-θ0)..θ0, Real.exp (G θ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact (hexp_G t ht).symm
  rw [hint_eq]
  have hG0 : G 0 = 0 := by dsimp only [G]; simp
  have hG10 : G1 0 = 0 := by
    dsimp only [G1, Dk, zk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum]
    apply Finset.sum_eq_zero; intro k _
    have : Complex.I * (k : ℂ) * (r : ℂ) ^ k * (1 + 2 * (r : ℂ) ^ k) / (1 + (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) =
        Complex.I * (((k : ℝ) * r ^ k * (1 + 2 * r ^ k) / (1 + r ^ k + (r ^ k) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hG20 : G2 0 = -g := by
    dsimp only [G2, Dk, zk, g]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    have : -((k : ℂ) ^ 2) * (r : ℂ) ^ k * (1 + 4 * (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) /
          (1 + (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) ^ 2 =
        ((-(k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [← pow_mul, mul_comm k 2]
    rw [this, Complex.ofReal_re]; ring
  have hG30 : G3 0 = 0 := by
    dsimp only [G3, Dk, zk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.re_sum]
    apply Finset.sum_eq_zero; intro k _
    have : -Complex.I * (k : ℂ) ^ 3 * (r : ℂ) ^ k * (1 - ((r : ℂ) ^ k) ^ 2) * (1 + 7 * (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) /
          (1 + (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) ^ 3 =
        Complex.I * (((-((k : ℝ) ^ 3 * r ^ k * (1 - (r ^ k) ^ 2) * (1 + 7 * r ^ k + (r ^ k) ^ 2) /
          (1 + r ^ k + (r ^ k) ^ 2) ^ 3) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [this, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hd1 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt G (G1 t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk =>
      (log_one_add_add_derivs k (hslit t ht k hk)).1.sub_const (Complex.log (Dk k 0)))
  have hd2 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt G1 (G2 t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk =>
      (log_one_add_add_derivs k (hslit t ht k hk)).2.1)
  have hd3 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt G2 (G3 t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk =>
      (log_one_add_add_derivs k (hslit t ht k hk)).2.2.1)
  have hd4 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt G3 (G4 t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum (u := Finset.Ico 2 n) fun k hk =>
      (log_one_add_add_derivs k (hslit t ht k hk)).2.2.2)
  have hc4 : ContinuousOn G4 (Set.Icc (-θ0) θ0) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun k hk => by
      apply ContinuousOn.div
      · have : Continuous (fun t : ℝ => (k : ℂ) ^ 4 * zk k t *
            (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6)) := by
          dsimp only [zk]; fun_prop
        exact this.continuousOn
      · have : Continuous (fun t : ℝ => Dk k t ^ 4) := by dsimp only [Dk, zk]; fun_prop
        exact this.continuousOn
      · intro t ht; exact pow_ne_zero 4 (hDk_ne t ht k hk))
  have hb4 : ∀ t ∈ Set.Icc (-θ0) θ0, |G4 t| ≤ H := fun t ht => by
    dsimp only [G4, H, X4]
    rw [Finset.mul_sum]
    calc |(∑ k ∈ Finset.Ico 2 n, (k : ℂ) ^ 4 * zk k t *
            (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) / Dk k t ^ 4).re|
        ≤ ‖∑ k ∈ Finset.Ico 2 n, (k : ℂ) ^ 4 * zk k t *
            (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) / Dk k t ^ 4‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ Finset.Ico 2 n, ‖(k : ℂ) ^ 4 * zk k t *
            (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) / Dk k t ^ 4‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 n, (5 / 3 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hr' := hreg t ht k hk
          have hH2_k := (h1.1 (r ^ k) ((k : ℝ) * t) hr'.1 hr'.2.1 hr'.2.2).2.2.2
          rw [← hzk_eq k t] at hH2_k
          have hrew : (k : ℂ) ^ 4 * zk k t *
              (1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) / Dk k t ^ 4 =
              ((k : ℂ) ^ 4 * zk k t) *
              ((1 + 12 * zk k t - 12 * zk k t ^ 2 - 56 * zk k t ^ 3 - 12 * zk k t ^ 4 + 12 * zk k t ^ 5 + zk k t ^ 6) /
                (1 + zk k t + zk k t ^ 2) ^ 4) := by dsimp only [Dk]; ring
          rw [hrew, norm_mul]
          have hzn : ‖(k : ℂ) ^ 4 * zk k t‖ = (k : ℝ) ^ 4 * r ^ k := by
            rw [norm_mul, norm_pow, Complex.norm_natCast, hzk_eq k t, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (pow_nonneg (le_of_lt hr_pos) k), Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hzn]
          have : 0 ≤ (k : ℝ) ^ 4 * r ^ k := by positivity
          nlinarith
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (5 / 3 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ => by positivity)
  have hX_ineq := h2.1 n (by omega) r hr_pos hr1
  dsimp only at hX_ineq
  simp only [pow_zero, one_mul] at hX_ineq
  -- Cutoff: `θ0^2 ≤ 27 * g / (8 * H)` via `H2.1` (`eqIneqR002_4`)!
  have hcut : θ0 ^ 2 ≤ 27 * g / (8 * H) := by
    have hR0024 : r ^ 2 * X4 ≤ (r ^ 2 + 10 * r + 1) * lam ^ 2 * X2 := hX_ineq.2.2.2.1
    have h12 : r ^ 2 + 10 * r + 1 ≤ 12 := by nlinarith
    have hθ2_le : θ0 ^ 2 ≤ (4 / 3 : ℝ) * (X2 / X4) := by
      dsimp only [θ0]
      rw [div_pow, mul_pow, show (4 / 3 : ℝ) * (X2 / X4) = (4 * X2) / (3 * X4) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : r ^ 2 * X4 ≤ 12 * lam ^ 2 * X2 := by
        have hnn : 0 ≤ lam ^ 2 * X2 := by positivity
        nlinarith
      nlinarith
    have hcmp : (4 / 3 : ℝ) * (X2 / X4) ≤ 27 * g / (8 * H) := by
      dsimp only [H]
      rw [show (4 / 3 : ℝ) * (X2 / X4) = (4 * X2) / (3 * X4) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hg_lo : (2 / 3 - 1 / 360 : ℝ) * X2 < g := hg_b.1
      nlinarith
    exact le_trans hθ2_le hcmp
  have hG2 := leGaussian2 h1 hθ0_pos hg_pos hH_pos hcut hG0 hG10 hG20 hG30 hd1 hd2 hd3 hd4 hc4 hb4
  -- Bound `(√2 / (9 * √π)) * √H / g < 5 / 100` via `H2.1` (`eqIneqR22_04`)!
  have hR2204 : (r + 1) * X4 * lam ≤ (r ^ 2 + 10 * r + 1) * X2 ^ 2 := hX_ineq.2.2.2.2.1
  have h6 : r ^ 2 + 10 * r + 1 ≤ 6 * (r + 1) := by nlinarith
  have hratio : Real.sqrt X4 / X2 ≤ Real.sqrt (6 / lam) := by
    have hsq : (Real.sqrt X4 / X2) ^ 2 ≤ 6 / lam := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hX4_pos), div_le_div_iff₀ (by positivity) hlam_pos]
      have h1' : (r + 1) * (X4 * lam) ≤ (r + 1) * (6 * X2 ^ 2) := by
        have : (r ^ 2 + 10 * r + 1) * X2 ^ 2 ≤ 6 * (r + 1) * X2 ^ 2 :=
          mul_le_mul_of_nonneg_right h6 (sq_nonneg X2)
        nlinarith
      exact le_of_mul_le_mul_left h1' (by linarith)
    calc Real.sqrt X4 / X2 = Real.sqrt ((Real.sqrt X4 / X2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (6 / lam) := Real.sqrt_le_sqrt hsq
  have hterm_lt : (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * (Real.sqrt H / g) < 5 / 100 := by
    have hHg : Real.sqrt H / g < (Real.sqrt (5 / 3) / (2 / 3 - 1 / 360)) * Real.sqrt (6 / lam) := by
      dsimp only [H]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      calc Real.sqrt (5 / 3) * Real.sqrt X4 / g
          < Real.sqrt (5 / 3) * Real.sqrt X4 / ((2 / 3 - 1 / 360) * X2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hg_b.1
        _ = (Real.sqrt (5 / 3) / (2 / 3 - 1 / 360)) * (Real.sqrt X4 / X2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
    have hsq : ((Real.sqrt 2 / (9 * Real.sqrt Real.pi)) *
        ((Real.sqrt (5 / 3) / (2 / 3 - 1 / 360)) * Real.sqrt (6 / lam))) ^ 2 < (5 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (le_of_lt Real.pi_pos),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 / lam)]
      have hpi_lb : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hprod_lb : (314 / 100 : ℝ) * 77 < Real.pi * lam := mul_lt_mul'' hpi_lb hlam_gt (by positivity) (by positivity)
      have hinv : 1 / (Real.pi * lam) < 1 / ((314 / 100) * 77) := one_div_lt_one_div_of_lt (by norm_num) hprod_lb
      have hrew : 2 / (9 ^ 2 * Real.pi) * (5 / 3 / (2 / 3 - 1 / 360) ^ 2 * (6 / lam)) =
          (20 / (81 * (2 / 3 - 1 / 360) ^ 2)) * (1 / (Real.pi * lam)) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hl0 : lam ≠ 0 := ne_of_gt hlam_pos
        field_simp; ring
      rw [hrew]
      calc _ < (20 / (81 * (2 / 3 - 1 / 360) ^ 2)) * (1 / ((314 / 100) * 77)) :=
            mul_lt_mul_of_pos_left hinv (by norm_num)
        _ < (5 / 100 : ℝ) ^ 2 := by norm_num
    have hlt_mid : (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) *
        ((Real.sqrt (5 / 3) / (2 / 3 - 1 / 360)) * Real.sqrt (6 / lam)) < 5 / 100 := by
      calc _ = Real.sqrt (((Real.sqrt 2 / (9 * Real.sqrt Real.pi)) *
            ((Real.sqrt (5 / 3) / (2 / 3 - 1 / 360)) * Real.sqrt (6 / lam))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt ((5 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = 5 / 100 := Real.sqrt_sq (by norm_num)
    have h1' := mul_lt_mul_of_pos_left hHg (by positivity : (0 : ℝ) < Real.sqrt 2 / (9 * Real.sqrt Real.pi))
    linarith
  linarith

-- ### Part 6: `leIneqSinh`, `leIneqPQuotient`, and `leIneqSmallJPeak1`

/-- **Chen Wang Lemma `leIneqSinh` (cross-multiplied, valid even at `z = 0`!):**
    for `0 < a ≤ b`, `0 < c < π / b`, and `z.im^2 ≤ z.re^2 + c^2`,
    `‖Complex.sinh (a * z)‖ * Real.sin (b * c) ≤ ‖Complex.sinh (b * z)‖ * Real.sin (a * c)`. -/
lemma leIneqSinh_mul {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc0 : 0 < c) (hbc : b * c < Real.pi)
    {z : ℂ} (hz : z.im ^ 2 ≤ z.re ^ 2 + c ^ 2) :
    ‖Complex.sinh ((a : ℂ) * z)‖ * Real.sin (b * c) ≤ ‖Complex.sinh ((b : ℂ) * z)‖ * Real.sin (a * c) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- Euler product for `‖sinh(α * z)‖`:
  have hsinh_lim : ∀ α : ℝ, 0 < α →
      Filter.Tendsto (fun N : ℕ => α * ‖z‖ *
        ∏ j ∈ Finset.range N, ‖(1 : ℂ) + ((α : ℂ) * z) ^ 2 / ((((j : ℝ) + 1) * Real.pi : ℝ) : ℂ) ^ 2‖)
        Filter.atTop (nhds ‖Complex.sinh ((α : ℂ) * z)‖) := fun α hα => by
    have h := (Complex.tendsto_euler_sin_prod (Complex.I * (α : ℂ) * z / (Real.pi : ℂ))).norm
    have hlim_eq : ‖Complex.sin ((Real.pi : ℂ) * (Complex.I * (α : ℂ) * z / (Real.pi : ℂ)))‖ =
        ‖Complex.sinh ((α : ℂ) * z)‖ := by
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [mul_div_cancel₀ _ hpi0, show Complex.I * (α : ℂ) * z = ((α : ℂ) * z) * Complex.I by ring,
        Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one]
    rw [hlim_eq] at h
    refine h.congr fun N => ?_
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [norm_mul, norm_prod, mul_div_cancel₀ _ hpi0, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα)]
    congr 1
    apply Finset.prod_congr rfl; intro j _
    congr 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    have hjp : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp [hpi0, hjp]
    linear_combination -((α : ℂ) ^ 2 * z ^ 2) * hI2
  -- Euler product for `sin(α * c)`:
  have hsin_lim : ∀ α : ℝ,
      Filter.Tendsto (fun N : ℕ => α * c *
        ∏ j ∈ Finset.range N, (1 - (α * c) ^ 2 / (((j : ℝ) + 1) * Real.pi) ^ 2))
        Filter.atTop (nhds (Real.sin (α * c))) := fun α => by
    have h := Real.tendsto_euler_sin_prod (α * c / Real.pi)
    rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
    refine h.congr fun N => ?_
    congr 1
    apply Finset.prod_congr rfl; intro j _
    field_simp [Real.pi_ne_zero, show (j : ℝ) + 1 ≠ 0 by positivity]
  have hL := (hsinh_lim a ha).mul (hsin_lim b)
  have hR := (hsinh_lim b hb).mul (hsin_lim a)
  apply le_of_tendsto_of_tendsto hL hR
  refine Filter.Eventually.of_forall fun N => ?_
  -- Factor-by-factor inequality for every `j ∈ range N`!
  set x := (z ^ 2).re
  set y := (z ^ 2).im
  have hx_ge : -c ^ 2 ≤ x := by
    dsimp only [x]; rw [sq z, Complex.mul_re]; nlinarith
  have hfac : ∀ j : ℕ,
      ‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((((j : ℝ) + 1) * Real.pi : ℝ) : ℂ) ^ 2‖ *
        (1 - (b * c) ^ 2 / (((j : ℝ) + 1) * Real.pi) ^ 2) ≤
      ‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((((j : ℝ) + 1) * Real.pi : ℝ) : ℂ) ^ 2‖ *
        (1 - (a * c) ^ 2 / (((j : ℝ) + 1) * Real.pi) ^ 2) := fun j => by
    set u := ((j : ℝ) + 1) * Real.pi
    have hu_ge_pi : Real.pi ≤ u := by
      dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) j, Real.pi_pos]
    have hu_pos : 0 < u := lt_of_lt_of_le Real.pi_pos hu_ge_pi
    have hbc_lt_u : b * c < u := lt_of_lt_of_le hbc hu_ge_pi
    have hac_lt_u : a * c < u := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab (le_of_lt hc0)) hbc_lt_u
    have h1a : 0 < 1 - (a * c) ^ 2 / u ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hu_pos)]; nlinarith [mul_pos ha hc0]
    have h1b : 0 < 1 - (b * c) ^ 2 / u ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hu_pos)]; nlinarith [mul_pos hb hc0]
    have hnorm_sq : ∀ α : ℝ,
        ‖(1 : ℂ) + ((α : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ ^ 2 =
          ((u ^ 2 + α ^ 2 * x) ^ 2 + α ^ 4 * y ^ 2) / u ^ 4 := fun α => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((1 : ℂ) + ((α : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2).re = (u ^ 2 + α ^ 2 * x) / u ^ 2 := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.add_re, Complex.one_re,
          div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        dsimp only [x]; field_simp [ne_of_gt hu_pos]
      have him : ((1 : ℂ) + ((α : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2).im = (α ^ 2 * y) / u ^ 2 := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.add_im, Complex.one_im, zero_add,
          div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
        dsimp only [y]; field_simp [ne_of_gt hu_pos]
      rw [hre, him]; ring
    -- Prove squared inequality via Wang's exact positive factorization (lines 761-764)!
    have hsq_le : (‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (b * c) ^ 2 / u ^ 2)) ^ 2 ≤
        (‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (a * c) ^ 2 / u ^ 2)) ^ 2 := by
      rw [mul_pow ‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖,
        mul_pow ‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖, hnorm_sq a, hnorm_sq b]
      have hdiff : ((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2) * (u ^ 2 - a ^ 2 * c ^ 2) ^ 2 -
          ((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) * (u ^ 2 - b ^ 2 * c ^ 2) ^ 2 =
          u ^ 2 * (b ^ 2 - a ^ 2) *
            ((u ^ 2 - a ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + b ^ 2 * x) + b ^ 2 * y ^ 2) +
             (u ^ 2 - b ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + a ^ 2 * x) + a ^ 2 * y ^ 2)) := by ring
      have hba : 0 ≤ b ^ 2 - a ^ 2 := by
        rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]; exact mul_nonneg (by linarith) (by linarith)
      have hua : 0 ≤ u ^ 2 - a ^ 2 * c ^ 2 := by
        rw [show u ^ 2 - a ^ 2 * c ^ 2 = (u - a * c) * (u + a * c) by ring]
        exact mul_nonneg (by linarith) (by positivity)
      have hub : 0 ≤ u ^ 2 - b ^ 2 * c ^ 2 := by
        rw [show u ^ 2 - b ^ 2 * c ^ 2 = (u - b * c) * (u + b * c) by ring]
        exact mul_nonneg (by linarith) (by positivity)
      have huxa : 0 ≤ u ^ 2 + a ^ 2 * x := by
        have h1' : a ^ 2 * (-c ^ 2) ≤ a ^ 2 * x := mul_le_mul_of_nonneg_left hx_ge (sq_nonneg a)
        linarith
      have huxb : 0 ≤ u ^ 2 + b ^ 2 * x := by
        have h1' : b ^ 2 * (-c ^ 2) ≤ b ^ 2 * x := mul_le_mul_of_nonneg_left hx_ge (sq_nonneg b)
        linarith
      have hxc : 0 ≤ x + c ^ 2 := by linarith
      have hpos_diff : 0 ≤ ((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2) * (u ^ 2 - a ^ 2 * c ^ 2) ^ 2 -
          ((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) * (u ^ 2 - b ^ 2 * c ^ 2) ^ 2 := by
        rw [hdiff]
        exact mul_nonneg (mul_nonneg (sq_nonneg u) hba)
          (add_nonneg (mul_nonneg hua (add_nonneg (mul_nonneg hxc huxb) (by positivity)))
            (mul_nonneg hub (add_nonneg (mul_nonneg hxc huxa) (by positivity))))
      have heq1 : ((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) / u ^ 4 * (1 - (b * c) ^ 2 / u ^ 2) ^ 2 =
          (((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) * (u ^ 2 - b ^ 2 * c ^ 2) ^ 2) / u ^ 8 := by
        field_simp [ne_of_gt hu_pos]
      have heq2 : ((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2) / u ^ 4 * (1 - (a * c) ^ 2 / u ^ 2) ^ 2 =
          (((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2) * (u ^ 2 - a ^ 2 * c ^ 2) ^ 2) / u ^ 8 := by
        field_simp [ne_of_gt hu_pos]
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc ‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (b * c) ^ 2 / u ^ 2)
        = Real.sqrt ((‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (b * c) ^ 2 / u ^ 2)) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (le_of_lt h1b))).symm
      _ ≤ Real.sqrt ((‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (a * c) ^ 2 / u ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = ‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((u : ℝ) : ℂ) ^ 2‖ * (1 - (a * c) ^ 2 / u ^ 2) :=
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (le_of_lt h1a))
  have hprod_le : (∏ j ∈ Finset.range N, ‖(1 : ℂ) + ((a : ℂ) * z) ^ 2 / ((((j : ℝ) + 1) * Real.pi : ℝ) : ℂ) ^ 2‖) *
        (∏ j ∈ Finset.range N, (1 - (b * c) ^ 2 / (((j : ℝ) + 1) * Real.pi) ^ 2)) ≤
      (∏ j ∈ Finset.range N, ‖(1 : ℂ) + ((b : ℂ) * z) ^ 2 / ((((j : ℝ) + 1) * Real.pi : ℝ) : ℂ) ^ 2‖) *
        (∏ j ∈ Finset.range N, (1 - (a * c) ^ 2 / (((j : ℝ) + 1) * Real.pi) ^ 2)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => mul_nonneg (norm_nonneg _) ?_) (fun j _ => hfac j)
    have hu : Real.pi ≤ ((j : ℝ) + 1) * Real.pi := by nlinarith [Nat.cast_nonneg (α := ℝ) j, Real.pi_pos]
    have hbc' : b * c < ((j : ℝ) + 1) * Real.pi := lt_of_lt_of_le hbc hu
    rw [sub_nonneg, div_le_one (sq_pos_of_pos (lt_of_lt_of_le Real.pi_pos hu))]
    nlinarith [mul_pos hb hc0]
  have hpref : 0 ≤ a * b * c * ‖z‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hprod_le hpref
  linarith

/-- Alternate form of `leIneqSinh` for `1 - q^a` vs `1 - q^b` when `q = r * exp(I * θ)` and `|θ| ≤ θ0`. -/
lemma leIneqSinh_pow {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b < 3 * n)
    {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hθ : |θ| ≤ r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k)) :
    let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    r ^ (((b : ℝ) - (a : ℝ)) / 2) * ‖(1 : ℂ) - q ^ a‖ ≤
      (Real.sin ((a : ℝ) / (3 * (n : ℝ))) / Real.sin ((b : ℝ) / (3 * (n : ℝ)))) * ‖(1 : ℂ) - q ^ b‖ := by
  intro q
  set c : ℝ := 1 / (3 * (n : ℝ))
  have hc0 : 0 < c := by positivity
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hbc : (b : ℝ) * c < Real.pi := by
    dsimp only [c]
    have hb_lt : (b : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hbn
    have h1 : (b : ℝ) * (1 / (3 * (n : ℝ))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; exact hb_lt
    linarith [Real.pi_gt_three]
  set z : ℂ := ((Real.log r / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ)
  -- Show `z.im^2 ≤ z.re^2 + c^2` via Wang's eq (790)!
  have hz_cond : z.im ^ 2 ≤ z.re ^ 2 + c ^ 2 := by
    have hre : z.re = Real.log r / 2 := by dsimp only [z]; simp
    have him : z.im = θ / 2 := by dsimp only [z]; simp
    rw [hre, him]
    set u := -Real.log r / 2
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Real.log_nonpos (le_of_lt hr0) hr1]
    have hre2 : (Real.log r / 2) ^ 2 = u ^ 2 := by dsimp only [u]; ring
    rw [hre2]
    suffices hmax : |θ / 2| ≤ max u c by
      rcases le_max_iff.mp hmax with h1 | h2
      · have : (θ / 2) ^ 2 ≤ u ^ 2 := by nlinarith [abs_le.mp h1]
        nlinarith [sq_nonneg c]
      · have : (θ / 2) ^ 2 ≤ c ^ 2 := by nlinarith [abs_le.mp h2]
        nlinarith [sq_nonneg u]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases hreq : r = 1
    · subst hreq
      simp only [one_pow, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
        mul_one] at hθ
      exact le_trans (by dsimp only [c]; linarith) (le_max_right u c)
    · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hreq
      have hu_pos : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr0 hr_lt]
      rw [sum_Icc_pow_geom n hr_lt] at hθ
      have h1mr : 0 < 1 - r := by linarith
      have h1mrn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr_lt (by omega))
      have hθ' : |θ| / 2 ≤ (1 - r) / (6 * (1 - r ^ n)) := by
        have hsimp : r / (3 * (r * (1 - r ^ n) / (1 - r))) = (1 - r) / (3 * (1 - r ^ n)) := by
          field_simp [ne_of_gt hr0, ne_of_gt h1mr, ne_of_gt h1mrn]
        have hhalf : ((1 - r) / (3 * (1 - r ^ n))) / 2 = (1 - r) / (6 * (1 - r ^ n)) := by rw [div_div]; ring
        rw [hsimp] at hθ; linarith
      have hr_exp : r = Real.exp (-2 * u) := by dsimp only [u]; rw [show -2 * (-Real.log r / 2) = Real.log r by ring, Real.exp_log hr0]
      have hrn_exp : r ^ n = Real.exp (-2 * (n : ℝ) * u) := by
        rw [hr_exp, ← Real.exp_nat_mul]; congr 1; ring
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      by_cases hu_big : 1 / (2 * (n : ℝ)) < u
      · -- `u > 1/(2n)`: `(1 - e^{-2u}) / (6 * (1 - e^{-2nu})) < (2u) / (6 * (1 - e^{-1})) ≤ (2u) / 3 < u`!
        have hnum : 1 - r ≤ 2 * u := by rw [hr_exp]; linarith [Real.add_one_le_exp (-2 * u)]
        have hden : 1 / 2 ≤ 1 - r ^ n := by
          rw [hrn_exp]
          have h2nu : (1 : ℝ) < 2 * (n : ℝ) * u := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hu_big; linarith
          have : Real.exp (-2 * (n : ℝ) * u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          linarith
        have hbound : (1 - r) / (6 * (1 - r ^ n)) ≤ u := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact le_trans (le_trans hθ' hbound) (le_max_left u c)
      · -- `u ≤ 1/(2n)`: `(1 - e^{-2u}) / (6 * (1 - e^{-2nu})) ≤ 1 / (3 * n) = c`!
        push Not at hu_big
        have h2u_le : 2 * u ≤ 1 / (n : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hu_big
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]; linarith
        have h1 : 1 - r ≤ 2 * u := by rw [hr_exp]; linarith [Real.add_one_le_exp (-2 * u)]
        -- Also `1 - e^{-2nu} ≥ (1 - e^{-1}) * (2nu) ≥ (1/2) * (2nu) = nu` (concavity of `1 - e^{-t}` on `[0, 1]`)!
        have hconc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ 1 - Real.exp (-t) := fun t ht0 ht1 => by
          have h2 := Real.exp_bound (x := -t) (n := 2) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (by decide)
          rw [abs_neg, abs_of_nonneg ht0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
          simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h2
          -- Actually use `exp(t) ≥ 1 + t`: `1 - exp(-t) = (exp(t) - 1) / exp(t) ≥ t / exp(1)`? Wait: `t / (1 + t) ≤ 1 - exp(-t)`!
          -- For `t ∈ [0, 1]`, `1 + t ≤ 2`, so `t / 2 ≤ t / (1 + t) ≤ 1 - exp(-t)`!!
          have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have hinv : Real.exp (-t) ≤ 1 / (1 + t) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp
          have hhalf : 1 / (1 + t) ≤ 1 - t / 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        have h2nu_le1 : 2 * (n : ℝ) * u ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hu_big; linarith
        have hden : (n : ℝ) * u ≤ 1 - r ^ n := by
          rw [hrn_exp, show -2 * (n : ℝ) * u = -(2 * (n : ℝ) * u) by ring]
          have := hconc (2 * (n : ℝ) * u) (by positivity) h2nu_le1
          linarith
        have hbound : (1 - r) / (6 * (1 - r ^ n)) ≤ c := by
          dsimp only [c]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact le_trans (le_trans hθ' hbound) (le_max_right u c)
  -- Relate `‖1 - q^k‖ = 2 * r^(k/2) * ‖sinh(k * z)‖`!
  have hnorm_sub : ∀ k : ℕ, ‖(1 : ℂ) - q ^ k‖ = 2 * r ^ ((k : ℝ) / 2) * ‖Complex.sinh ((k : ℂ) * z)‖ := fun k => by
    have hq_exp : q = Complex.exp (2 * z) := by
      dsimp only [q, z]
      rw [show 2 * (((Real.log r / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        ((Real.log r : ℝ) : ℂ) + Complex.I * (θ : ℂ) by push_cast; ring, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hr0]
    have hqk : q ^ k = Complex.exp (2 * ((k : ℂ) * z)) := by
      rw [hq_exp, ← Complex.exp_nat_mul]; congr 1; ring
    have h1 : (1 : ℂ) - q ^ k = -(2 * Complex.exp ((k : ℂ) * z) * Complex.sinh ((k : ℂ) * z)) := by
      rw [hqk, Complex.sinh]
      have hprod : Complex.exp ((k : ℂ) * z) * Complex.exp (-((k : ℂ) * z)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsq : Complex.exp ((k : ℂ) * z) * Complex.exp ((k : ℂ) * z) = Complex.exp (2 * ((k : ℂ) * z)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination hsq - hprod
    rw [h1, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
    have hre : ((k : ℂ) * z).re = (k : ℝ) * Real.log r / 2 := by
      dsimp only [z]; simp; ring
    rw [hre, Real.rpow_def_of_pos hr0, show Real.log r * ((k : ℝ) / 2) = (k : ℝ) * Real.log r / 2 by ring]
  have hsinh := leIneqSinh_mul haR habR hc0 hbc hz_cond
  have hsin_pos : 0 < Real.sin ((b : ℝ) * c) := Real.sin_pos_of_pos_of_lt_pi (mul_pos (lt_of_lt_of_le haR habR) hc0) hbc
  rw [hnorm_sub a, hnorm_sub b]
  have hrpow : r ^ (((b : ℝ) - (a : ℝ)) / 2) * r ^ ((a : ℝ) / 2) = r ^ ((b : ℝ) / 2) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hL : r ^ (((b : ℝ) - (a : ℝ)) / 2) * (2 * r ^ ((a : ℝ) / 2) * ‖Complex.sinh ((a : ℂ) * z)‖) =
      2 * r ^ ((b : ℝ) / 2) * ‖Complex.sinh ((a : ℂ) * z)‖ := by
    calc _ = 2 * (r ^ (((b : ℝ) - (a : ℝ)) / 2) * r ^ ((a : ℝ) / 2)) * ‖Complex.sinh ((a : ℂ) * z)‖ := by ring
      _ = _ := by rw [hrpow]
  rw [hL, show (a : ℝ) / (3 * (n : ℝ)) = (a : ℝ) * c by dsimp only [c]; ring,
    show (b : ℝ) / (3 * (n : ℝ)) = (b : ℝ) * c by dsimp only [c]; ring,
    div_mul_eq_mul_div, le_div_iff₀ hsin_pos]
  have hfac_nn : 0 ≤ 2 * r ^ ((b : ℝ) / 2) := by positivity
  calc 2 * r ^ ((b : ℝ) / 2) * ‖Complex.sinh ((a : ℂ) * z)‖ * Real.sin ((b : ℝ) * c)
      = (2 * r ^ ((b : ℝ) / 2)) * (‖Complex.sinh ((a : ℂ) * z)‖ * Real.sin ((b : ℝ) * c)) := by ring
    _ ≤ (2 * r ^ ((b : ℝ) / 2)) * (‖Complex.sinh ((b : ℂ) * z)‖ * Real.sin ((a : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hsinh hfac_nn
    _ = Real.sin ((a : ℝ) * c) * (2 * r ^ ((b : ℝ) / 2) * ‖Complex.sinh ((b : ℂ) * z)‖) := by ring

/-- Elementary sine-ratio bound: for `1 ≤ a ≤ b` and `1000 * b < 18 * n`,
    `sin(a / (3n)) / sin(b / (3n)) ≤ (a / b) * (10001 / 10000)`. -/
lemma sin_ratio_le {n a b : ℕ} (hn : 1 ≤ n) (ha_1 : 1 ≤ a) (hab : a ≤ b) (hb_le : 1000 * b < 18 * n) :
    Real.sin ((a : ℝ) / (3 * (n : ℝ))) / Real.sin ((b : ℝ) / (3 * (n : ℝ))) ≤
      ((a : ℝ) / (b : ℝ)) * (10001 / 10000) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  set xa := (a : ℝ) / (3 * (n : ℝ))
  set xb := (b : ℝ) / (3 * (n : ℝ))
  have hxa_pos : 0 < xa := by positivity
  have hxb_pos : 0 < xb := by positivity
  have hxb_ub : xb < 6 / 1000 := by
    dsimp only [xb]; rw [div_lt_iff₀ (by positivity)]
    have h1R : (1000 : ℝ) * (b : ℝ) < 18 * (n : ℝ) := by exact_mod_cast hb_le
    linarith
  have hsin_a : Real.sin xa ≤ xa := Real.sin_le (le_of_lt hxa_pos)
  have hsin_b : xb * (1 - xb ^ 2 / 6) ≤ Real.sin xb := by
    have hm1 : ∀ t ≥ 0, 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
      have h1' : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).continuousAt.continuousWithinAt)
          (fun s _ => ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
            have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (s - Real.sin s) s :=
              ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)
            rw [hd.deriv]; linarith [Real.sin_le hs0])
      have := h1' (le_refl (0 : ℝ)) ht ht; simp at this; linarith
    have hm2 : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))).continuousAt.continuousWithinAt)
        (fun s _ => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
          have hd : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6)) (Real.cos s - (1 - s ^ 2 / 2)) s :=
            ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)
          rw [hd.deriv]; linarith [hm1 s hs0])
    have := hm2 (le_refl (0 : ℝ)) (le_of_lt hxb_pos) (le_of_lt hxb_pos); simp at this; linarith
  have hfac_lb : (10000 / 10001 : ℝ) ≤ 1 - xb ^ 2 / 6 := by nlinarith
  have hsin_b_pos : 0 < Real.sin xb := by nlinarith
  have hxa_div_xb : xa / xb = (a : ℝ) / (b : ℝ) := by
    dsimp only [xa, xb]; field_simp [ne_of_gt hn_pos, ne_of_gt hb_pos]
  rw [div_le_iff₀ hsin_b_pos]
  calc Real.sin xa ≤ xa := hsin_a
    _ = ((a : ℝ) / (b : ℝ)) * xb := by rw [← hxa_div_xb]; field_simp [ne_of_gt hxb_pos]
    _ ≤ ((a : ℝ) / (b : ℝ)) * (10001 / 10000 * (xb * (1 - xb ^ 2 / 6))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ ((a : ℝ) / (b : ℝ)) * (10001 / 10000) * Real.sin xb := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsin_b (by norm_num)

set_option maxHeartbeats 400000 in
/-- **Chen Wang Lemma `leIneqPQuotient` (factor `D` & `E` combined, using `c = 1/(3n)` — even sharper than Wang!):**
    for `n > 7000`, `1 ≤ j ≤ 20`, `r ∈ (r_0, 1]`, `|θ| ≤ θ0`, and any complex values `D_j, D_{j-1}`
    satisfying the exact ratio identity (727) (or (728) for `E`),
    `‖D_j‖ ≤ (1006 / 1000) * ((3j+1)(3j-1) / (18 j (2j+1))) * ‖D_{j-1}‖` (and for `E`, with extra `10003/10000`). -/
lemma leIneqPQuotient_core (h1 : H1) (_h2 : H2) {n j : ℕ} (hn : 7000 < n) (hj1 : 1 ≤ j) (hj_ub : 1000 * (2 * j + 1) < 6 * n)
    {r θ : ℝ} (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k))
    (hqr : ∀ k : ℕ, 1 ≤ k → k ≤ 3 * n → ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k ≠ 1)
    {val_j val_jm1 : ℂ} (isE : Bool)
    (hratio : val_j * (((1 : ℂ) - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (3 * n - 3 * j)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (6 * j + 3)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (6 * j))) =
      val_jm1 * (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (6 * j) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n - 3 * j)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n - 3 * j + 1)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n - 3 * j + 2)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (3 * j - 1)) *
        (1 - ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (if isE then 3 * j - 2 else 3 * j + 1)))) :
    ‖val_j‖ ≤ (if isE then (1027 / 1000 : ℝ) * ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
      else (1006 / 1000 : ℝ) * ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))) * ‖val_jm1‖ := by
  set q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hq_norm : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  set k := n - 3 * j + 1
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hreg := qk_in_regionS hk1 hkn hr_pos hr1 hθ
  have hJ1 := (h1.1 (r ^ k) ((k : ℝ) * θ) hreg.1 hreg.2.1 hreg.2.2).1
  have hJ2 := (h1.1 (r ^ k) ((k : ℝ) * θ) hreg.1 hreg.2.1 hreg.2.2).2.1
  have hqk_eq : q ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
  rw [← hqk_eq] at hJ1 hJ2
  have hden1_ne : (1 : ℂ) - q ^ (3 * n - 3 * j) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hqr (3 * n - 3 * j) (by omega) (by omega)))
  have hden2_ne : (1 : ℂ) - q ^ (6 * j + 3) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hqr (6 * j + 3) (by omega) (by omega)))
  have hden3_ne : (1 : ℂ) - q ^ (6 * j) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hqr (6 * j) (by omega) (by omega)))
  have hcyc_ne : (1 : ℂ) + q ^ k + (q ^ k) ^ 2 ≠ 0 := hJ1.1
  -- Factor 3 (lines 824-829): `‖(1 - q^(k-1)) * (1 - q^(k+1)) / (1 + q^k + q^(2k))‖ < 1.005 + 1.3/n`!
  have hfac3 : ‖((1 : ℂ) - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + (q ^ k) ^ 2)‖ < 10053 / 10000 := by
    have hid : ((1 : ℂ) - q ^ (k - 1)) * (1 - q ^ (k + 1)) = (1 - q ^ k) ^ 2 - q ^ (k - 1) * (1 - q) ^ 2 := by
      have hp1 : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hp2 : q ^ (k + 1) = q ^ (k - 1) * q ^ 2 := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      rw [hp2, hp1]; ring
    rw [hid, sub_div]
    have htri := norm_sub_le ((1 - q ^ k) ^ 2 / (1 + q ^ k + (q ^ k) ^ 2)) (q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + (q ^ k) ^ 2))
    have hpart2 : ‖q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + (q ^ k) ^ 2)‖ ≤ (1002 / 1000 : ℝ) * ‖(1 : ℂ) - q‖ ^ 2 := by
      rw [show q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + (q ^ k) ^ 2) =
          q ^ (k - 1) * (1 - q) ^ 2 * (1 / (1 + q ^ k + (q ^ k) ^ 2)) by ring, norm_mul, norm_mul, norm_pow, norm_pow, hq_norm]
      have hrk1 : r ^ (k - 1) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) hr1
      calc r ^ (k - 1) * ‖(1 : ℂ) - q‖ ^ 2 * ‖(1 : ℂ) / (1 + q ^ k + (q ^ k) ^ 2)‖
          ≤ 1 * ‖(1 : ℂ) - q‖ ^ 2 * (1002 / 1000) := by
            have h1' : r ^ (k - 1) * ‖(1 : ℂ) - q‖ ^ 2 ≤ 1 * ‖(1 : ℂ) - q‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hrk1 (sq_nonneg _)
            exact mul_le_mul h1' (le_of_lt hJ1.2) (norm_nonneg _) (by positivity)
        _ = (1002 / 1000 : ℝ) * ‖(1 : ℂ) - q‖ ^ 2 := by ring
    -- Bound `‖1 - q‖^2 ≤ (1 - r)^2 + θ^2 < 1.3 / 7000`!
    have h1mq_sq : ‖(1 : ℂ) - q‖ ^ 2 ≤ (1 - r) ^ 2 + θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((1 : ℂ) - q).re = 1 - r * Real.cos θ := by
        dsimp only [q]; rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_re]
      have him : ((1 : ℂ) - q).im = -(r * Real.sin θ) := by
        dsimp only [q]; rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im]; ring
      rw [hre, him]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hsin_half : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
        have h1' : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
          have := Real.sin_sq_add_cos_sq (θ / 2); linarith
        have h2' : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        have h3' : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
          exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) h2'
        linarith
      have hid2 : (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + -(r * Real.sin θ) * -(r * Real.sin θ) =
          (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
        linear_combination r ^ 2 * hcs
      rw [hid2]
      have : 2 * r * (1 - Real.cos θ) ≤ 2 * (1 - Real.cos θ) := by
        have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
        nlinarith
      linarith
    -- `(1 - r)^2 + θ^2 ≤ (1 - r0)^2 + (1 / (3 * 77))^2` (since `lam > 77` gives `|θ| ≤ 1 / (3 * 77)`!!)!
    have hlam_gt : (77 : ℝ) < ∑ k ∈ Finset.Icc 1 n, r ^ k := lambda_gt_77 hn hr0 hr1
    have hθ_ub : |θ| ≤ 1 / 231 := by
      calc |θ| ≤ r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k) := hθ
        _ ≤ 1 / (3 * 77) := div_le_div₀ zero_le_one hr1 (by norm_num) (by linarith)
        _ = 1 / 231 := by norm_num
    have h1mr_ub : 1 - r ≤ Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ)) := by
      have h1' : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ))) < r := by
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
        rw [neg_le_neg_iff]; apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast le_of_lt hn)
      have h2' : 1 - Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ)) ≤ Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ))) := by
        linarith [Real.add_one_le_exp (-Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ)))]
      linarith
    have h1mr_sq : (1 - r) ^ 2 ≤ (2 / Real.sqrt 3) / 7000 := by
      calc (1 - r) ^ 2 ≤ Real.sqrt ((2 / Real.sqrt 3) / 7000) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((2 / Real.sqrt 3) / 7000)]) h1mr_ub
        _ = (2 / Real.sqrt 3) / 7000 := Real.sq_sqrt (by positivity)
    have hs3_lb : (173 / 100 : ℝ) < Real.sqrt 3 := by
      calc (173 / 100 : ℝ) = Real.sqrt ((173 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1mr_num : (1 - r) ^ 2 < 2 / (173 / 100 * 7000) := by
      have : 2 / Real.sqrt 3 < 2 / (173 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_lb
      calc (1 - r) ^ 2 ≤ (2 / Real.sqrt 3) / 7000 := h1mr_sq
        _ < (2 / (173 / 100)) / 7000 := div_lt_div_of_pos_right this (by norm_num)
        _ = 2 / (173 / 100 * 7000) := by ring
    have hθ_sq : θ ^ 2 ≤ (1 / 231 : ℝ) ^ 2 := by nlinarith [abs_le.mp hθ_ub]
    have h1mq_num : ‖(1 : ℂ) - q‖ ^ 2 < 2 / (173 / 100 * 7000) + (1 / 231) ^ 2 := by linarith
    have hnum_fin : (1005 / 1000 : ℝ) + (1002 / 1000) * (2 / (173 / 100 * 7000) + (1 / 231) ^ 2) < 10053 / 10000 := by norm_num
    linarith [hJ2]
  -- Factor 1: `r^((6j - 3)/2) * ‖1 - q^(3k)‖ ≤ ‖1 - q^(3n - 3j)‖` via `leIneqSinh_pow`!
  have hfac1 : r ^ (((3 * n - 3 * j : ℕ) - (3 * k : ℕ) : ℝ) / 2) * ‖(1 : ℂ) - q ^ (3 * k)‖ ≤ ‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ := by
    have h := leIneqSinh_pow (by omega) (by omega : 1 ≤ 3 * k) (by omega : 3 * k ≤ 3 * n - 3 * j)
      (by omega : 3 * n - 3 * j < 3 * n) hr_pos hr1 hθ
    have hsin_le : Real.sin ((3 * k : ℕ) / (3 * (n : ℝ))) ≤ Real.sin ((3 * n - 3 * j : ℕ) / (3 * (n : ℝ))) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : (0 : ℝ) ≤ (3 * k : ℕ) / (3 * (n : ℝ)) := by positivity
        linarith [Real.pi_pos]
      · have h1' : ((3 * n - 3 * j : ℕ) : ℝ) / (3 * (n : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 3 * n - 3 * j < 3 * n)
        linarith [Real.pi_gt_three]
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 3 * k ≤ 3 * n - 3 * j)) (by positivity)
    have hsin_pos : 0 < Real.sin ((3 * n - 3 * j : ℕ) / (3 * (n : ℝ))) := by
      have hnum_pos : (0 : ℝ) < ((3 * n - 3 * j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have h1' : ((3 * n - 3 * j : ℕ) : ℝ) / (3 * (n : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 3 * n - 3 * j < 3 * n)
      linarith [Real.pi_gt_three]
    have hquot_le : Real.sin ((3 * k : ℕ) / (3 * (n : ℝ))) / Real.sin ((3 * n - 3 * j : ℕ) / (3 * (n : ℝ))) ≤ 1 :=
      (div_le_one hsin_pos).mpr hsin_le
    calc _ ≤ _ := h
      _ ≤ 1 * ‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ := mul_le_mul_of_nonneg_right hquot_le (norm_nonneg _)
      _ = ‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ := one_mul _
  -- Factor 2: `leIneqSinh_pow` on `(a1, 6j+3)` and `(a2, 6j)` where `a1 = 3j - 1`, `a2 = if isE then 3j - 2 else 3j + 1`!
  set a1 : ℕ := 3 * j - 1
  set a2 : ℕ := if isE then 3 * j - 2 else 3 * j + 1
  have ha1_pos : 1 ≤ a1 := by omega
  have ha2_pos : 1 ≤ a2 := by dsimp only [a2]; split_ifs <;> omega
  have ha1_le : a1 ≤ 6 * j + 3 := by omega
  have ha2_le : a2 ≤ 6 * j := by dsimp only [a2]; split_ifs <;> omega
  have hsinh1 := leIneqSinh_pow (by omega) ha1_pos ha1_le (by omega : 6 * j + 3 < 3 * n) hr_pos hr1 hθ
  have hsinh2 := leIneqSinh_pow (by omega) ha2_pos ha2_le (by omega : 6 * j < 3 * n) hr_pos hr1 hθ
  have hsr1 := sin_ratio_le (n := n) (by omega) ha1_pos ha1_le (by omega)
  have hsr2 := sin_ratio_le (n := n) (by omega) ha2_pos ha2_le (by omega)
  -- Take norms of `hratio`, rewrite `(1 - q^k) = (1 - q^(3k)) / (1 + q^k + q^(2k))`, and combine!
  have h1mq3k : (1 : ℂ) - q ^ (3 * k) = (1 - q ^ k) * (1 + q ^ k + (q ^ k) ^ 2) := by
    have : q ^ (3 * k) = (q ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [this]; ring
  have hratio_norm := congr_arg norm hratio
  simp only [norm_mul, norm_pow, hq_norm] at hratio_norm
  have hden_pos : 0 < ‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ * ‖(1 : ℂ) - q ^ (6 * j)‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr hden1_ne) (norm_pos_iff.mpr hden2_ne)) (norm_pos_iff.mpr hden3_ne)
  -- Express `‖1 - q^(n - 3j)‖ * ‖1 - q^(n - 3j + 1)‖ * ‖1 - q^(n - 3j + 2)‖` using `h1mq3k`!
  have hmid_eq : ‖(1 : ℂ) - q ^ (n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 1)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 2)‖ =
      ‖(1 : ℂ) - q ^ (3 * k)‖ * ‖((1 : ℂ) - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + (q ^ k) ^ 2)‖ := by
    have he1 : n - 3 * j = k - 1 := by omega
    have he2 : n - 3 * j + 1 = k := by omega
    have he3 : n - 3 * j + 2 = k + 1 := by omega
    rw [he3, he2, he1, h1mq3k, norm_div, norm_mul, norm_mul]
    have hcn : ‖(1 : ℂ) + q ^ k + (q ^ k) ^ 2‖ ≠ 0 := norm_ne_zero_iff.mpr hcyc_ne
    field_simp [hcn]
  -- Bound `r ^ (-(3/2)) < 102 / 100`!
  have hr_m32 : r ^ (-(3 / 2 : ℝ)) < 102 / 100 := by
    have hu : Real.sqrt ((2 / Real.sqrt 3) / (7000 : ℝ)) < 13 / 1000 := by
      have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
        calc (173 / 100 : ℝ) = Real.sqrt ((173 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1' : 2 / Real.sqrt 3 < 2 / (173 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3
      have hsq : (2 / Real.sqrt 3) / (7000 : ℝ) < (13 / 1000 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7000)]; nlinarith
      calc Real.sqrt ((2 / Real.sqrt 3) / 7000) < Real.sqrt ((13 / 1000) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = 13 / 1000 := Real.sqrt_sq (by norm_num)
    have hr_gt : Real.exp (-(13 / 1000 : ℝ)) < r := by
      refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
      rw [neg_le_neg_iff]
      exact le_trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast le_of_lt hn))) (le_of_lt hu)
    have hrp_lt : r ^ (-(3 / 2 : ℝ)) < Real.exp (195 / 10000) := by
      have h1 : Real.exp (-(13 / 1000 : ℝ)) ^ (-(3 / 2 : ℝ)) = Real.exp (195 / 10000) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; norm_num
      rw [← h1]
      exact Real.rpow_lt_rpow_of_neg (Real.exp_pos _) hr_gt (by norm_num)
    have hq := exp_le_one_add_quad (by norm_num : (0 : ℝ) ≤ 195 / 10000) (by norm_num)
    linarith [show (1 : ℝ) + 195 / 10000 + (2 / 3) * (195 / 10000) ^ 2 < 102 / 100 by norm_num]
  -- Combine all factors!
  set e1 : ℝ := (((3 * n - 3 * j : ℕ) : ℝ) - ((3 * k : ℕ) : ℝ)) / 2
  set e2 : ℝ := (((6 * j + 3 : ℕ) : ℝ) - (a1 : ℝ)) / 2
  set e3 : ℝ := (((6 * j : ℕ) : ℝ) - (a2 : ℝ)) / 2
  have hrpow_split : r ^ (6 * j) = (if isE then r ^ (-(3 / 2 : ℝ)) else 1) * (r ^ e1 * r ^ e2 * r ^ e3) := by
    rw [← Real.rpow_natCast r (6 * j)]
    cases isE
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; dsimp only [e1, e2, e3, a1, a2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hk_cast : (k : ℝ) = (n : ℝ) - 3 * (j : ℝ) + 1 := by
        dsimp only [k]; rw [Nat.cast_add, Nat.cast_sub (by omega : 3 * j ≤ n)]; push_cast; ring
      have h1c : ((3 * n - 3 * j : ℕ) : ℝ) = 3 * (n : ℝ) - 3 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega : 3 * j ≤ 3 * n)]; push_cast; ring
      have h2c : ((3 * j - 1 : ℕ) : ℝ) = 3 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; ring
      push_cast; rw [h1c, hk_cast, h2c]; ring
    · simp only [↓reduceIte]
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; dsimp only [e1, e2, e3, a1, a2]
      simp only [↓reduceIte]
      have hk_cast : (k : ℝ) = (n : ℝ) - 3 * (j : ℝ) + 1 := by
        dsimp only [k]; rw [Nat.cast_add, Nat.cast_sub (by omega : 3 * j ≤ n)]; push_cast; ring
      have h1c : ((3 * n - 3 * j : ℕ) : ℝ) = 3 * (n : ℝ) - 3 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega : 3 * j ≤ 3 * n)]; push_cast; ring
      have h2c : ((3 * j - 1 : ℕ) : ℝ) = 3 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; ring
      have h3c : ((3 * j - 2 : ℕ) : ℝ) = 3 * (j : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 3 * j)]; push_cast; ring
      push_cast; rw [h1c, hk_cast, h2c, h3c]; ring
  -- Combine `hfac1`, `hsinh1`, `hsinh2`, `hfac3`!
  have hprod_bound : r ^ (6 * j) * (‖(1 : ℂ) - q ^ (n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 1)‖ *
        ‖(1 : ℂ) - q ^ (n - 3 * j + 2)‖) * ‖(1 : ℂ) - q ^ a1‖ * ‖(1 : ℂ) - q ^ a2‖ ≤
      ((if isE then (102 / 100 : ℝ) else 1) * (10053 / 10000) *
        (((a1 : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) * (10001 / 10000)) *
        (((a2 : ℝ) / ((6 * j : ℕ) : ℝ)) * (10001 / 10000))) *
      (‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ * ‖(1 : ℂ) - q ^ (6 * j)‖) := by
    rw [hmid_eq, hrpow_split]
    have hrearr : (if isE then r ^ (-(3 / 2 : ℝ)) else 1) * (r ^ e1 * r ^ e2 * r ^ e3) *
        (‖(1 : ℂ) - q ^ (3 * k)‖ * ‖((1 : ℂ) - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + (q ^ k) ^ 2)‖) *
        ‖(1 : ℂ) - q ^ a1‖ * ‖(1 : ℂ) - q ^ a2‖ =
        (if isE then r ^ (-(3 / 2 : ℝ)) else 1) *
        ‖((1 : ℂ) - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + (q ^ k) ^ 2)‖ *
        (r ^ e1 * ‖(1 : ℂ) - q ^ (3 * k)‖) *
        (r ^ e2 * ‖(1 : ℂ) - q ^ a1‖) *
        (r ^ e3 * ‖(1 : ℂ) - q ^ a2‖) := by ring
    rw [hrearr]
    have hpre_le : (if isE then r ^ (-(3 / 2 : ℝ)) else 1) ≤ (if isE then (102 / 100 : ℝ) else 1) := by
      cases isE <;> simp [le_of_lt hr_m32]
    have hpre_nn : 0 ≤ (if isE then r ^ (-(3 / 2 : ℝ)) else 1) := by
      cases isE <;> simp [Real.rpow_nonneg (le_of_lt hr_pos)]
    have h1' : r ^ e2 * ‖(1 : ℂ) - q ^ a1‖ ≤
        (((a1 : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) * (10001 / 10000)) * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ := by
      calc r ^ e2 * ‖(1 : ℂ) - q ^ a1‖
          ≤ (Real.sin ((a1 : ℝ) / (3 * (n : ℝ))) / Real.sin (((6 * j + 3 : ℕ) : ℝ) / (3 * (n : ℝ)))) *
              ‖(1 : ℂ) - q ^ (6 * j + 3)‖ := hsinh1
        _ ≤ (((a1 : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) * (10001 / 10000)) * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ :=
            mul_le_mul_of_nonneg_right hsr1 (norm_nonneg _)
    have h2' : r ^ e3 * ‖(1 : ℂ) - q ^ a2‖ ≤
        (((a2 : ℝ) / ((6 * j : ℕ) : ℝ)) * (10001 / 10000)) * ‖(1 : ℂ) - q ^ (6 * j)‖ := by
      calc r ^ e3 * ‖(1 : ℂ) - q ^ a2‖
          ≤ (Real.sin ((a2 : ℝ) / (3 * (n : ℝ))) / Real.sin (((6 * j : ℕ) : ℝ) / (3 * (n : ℝ)))) *
              ‖(1 : ℂ) - q ^ (6 * j)‖ := hsinh2
        _ ≤ (((a2 : ℝ) / ((6 * j : ℕ) : ℝ)) * (10001 / 10000)) * ‖(1 : ℂ) - q ^ (6 * j)‖ :=
            mul_le_mul_of_nonneg_right hsr2 (norm_nonneg _)
    have hm1 := mul_le_mul hpre_le (le_of_lt hfac3) (norm_nonneg _) (by cases isE <;> norm_num)
    have hm2 := mul_le_mul hm1 hfac1 (by positivity) (by cases isE <;> norm_num)
    have hm3 := mul_le_mul hm2 h1' (by positivity) (by cases isE <;> positivity)
    have hm4 := mul_le_mul hm3 h2' (by positivity) (by cases isE <;> positivity)
    linarith
  have hconst_le : (if isE then (102 / 100 : ℝ) else 1) * (10053 / 10000) *
        (((a1 : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) * (10001 / 10000)) *
        (((a2 : ℝ) / ((6 * j : ℕ) : ℝ)) * (10001 / 10000)) ≤
      (if isE then (1027 / 1000 : ℝ) * ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
        else (1006 / 1000 : ℝ) * ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))) := by
    have h1c : (a1 : ℝ) = 3 * (j : ℝ) - 1 := by dsimp only [a1]; rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; ring
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    cases isE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2c : (a2 : ℝ) = 3 * (j : ℝ) + 1 := by
        dsimp only [a2]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [h1c, h2c]
      have heq : 1 * (10053 / 10000 : ℝ) * ((3 * (j : ℝ) - 1) / ((6 * j + 3 : ℕ) : ℝ) * (10001 / 10000)) *
          ((3 * (j : ℝ) + 1) / ((6 * j : ℕ) : ℝ) * (10001 / 10000)) =
          ((10053 / 10000 : ℝ) * (10001 / 10000) ^ 2) *
          ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1))) := by
        push_cast
        have hj0 : (j : ℝ) ≠ 0 := ne_of_gt hjR
        have h2j1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        have h6j3 : 6 * (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hj0, h2j1, h6j3]; ring
      rw [heq]
      have hnn : 0 ≤ (3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)) := by
        have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    · simp only [↓reduceIte]
      have h2c : (a2 : ℝ) = 3 * (j : ℝ) - 2 := by
        dsimp only [a2]; simp only [↓reduceIte]; rw [Nat.cast_sub (by omega : 2 ≤ 3 * j)]; push_cast; ring
      rw [h1c, h2c]
      have heq : (102 / 100 : ℝ) * (10053 / 10000) * ((3 * (j : ℝ) - 1) / ((6 * j + 3 : ℕ) : ℝ) * (10001 / 10000)) *
          ((3 * (j : ℝ) - 2) / ((6 * j : ℕ) : ℝ) * (10001 / 10000)) =
          ((102 / 100 : ℝ) * (10053 / 10000) * (10001 / 10000) ^ 2) *
          ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1))) := by
        push_cast
        have hj0 : (j : ℝ) ≠ 0 := ne_of_gt hjR
        have h2j1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        have h6j3 : 6 * (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hj0, h2j1, h6j3]; ring
      rw [heq]
      have hnn : 0 ≤ (3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have hmul_le : ‖val_j‖ * (‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ * ‖(1 : ℂ) - q ^ (6 * j)‖) ≤
      (if isE then (1027 / 1000 : ℝ) * ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
        else (1006 / 1000 : ℝ) * ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))) *
      ‖val_jm1‖ * (‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ * ‖(1 : ℂ) - q ^ (6 * j)‖) := by
    have hrhs_rearr : ‖val_jm1‖ * (r ^ (6 * j) * ‖(1 : ℂ) - q ^ (n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 1)‖ *
        ‖(1 : ℂ) - q ^ (n - 3 * j + 2)‖ * ‖(1 : ℂ) - q ^ a1‖ * ‖(1 : ℂ) - q ^ a2‖) =
        ‖val_jm1‖ * (r ^ (6 * j) * (‖(1 : ℂ) - q ^ (n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 1)‖ *
        ‖(1 : ℂ) - q ^ (n - 3 * j + 2)‖) * ‖(1 : ℂ) - q ^ a1‖ * ‖(1 : ℂ) - q ^ a2‖) := by ring
    change ‖val_j‖ * (‖(1 : ℂ) - q ^ (3 * n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (6 * j + 3)‖ * ‖(1 : ℂ) - q ^ (6 * j)‖) =
        ‖val_jm1‖ * (r ^ (6 * j) * ‖(1 : ℂ) - q ^ (n - 3 * j)‖ * ‖(1 : ℂ) - q ^ (n - 3 * j + 1)‖ *
        ‖(1 : ℂ) - q ^ (n - 3 * j + 2)‖ * ‖(1 : ℂ) - q ^ a1‖ * ‖(1 : ℂ) - q ^ a2‖) at hratio_norm
    rw [hratio_norm, hrhs_rearr]
    have hstep2 := mul_le_mul_of_nonneg_left hprod_bound (norm_nonneg val_jm1)
    have hstep3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le (norm_nonneg val_jm1)) (le_of_lt hden_pos)
    linarith
  exact le_of_mul_le_mul_right hmul_le hden_pos

/-- Continuous extension of `leIneqPQuotient_core` to ALL `r ∈ (r_0, 1]` and `|θ| ≤ θ0` (including `q = 1`!). -/
lemma leIneqPQuotient_cont (h1 : H1) (h2 : H2) {n j : ℕ} (hn : 7000 < n) (hj1 : 1 ≤ j) (hj_ub : 1000 * (2 * j + 1) < 6 * n)
    {r θ : ℝ} (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k))
    {P_j P_jm1 : ℂ → ℂ} (hcj : Continuous P_j) (hcjm1 : Continuous P_jm1) (isE : Bool)
    (hratio : ∀ q : ℂ, P_j q * ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j))) =
      P_jm1 q * (q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) *
        (1 - q ^ (n - 3 * j + 2)) * (1 - q ^ (3 * j - 1)) * (1 - q ^ (if isE then 3 * j - 2 else 3 * j + 1)))) :
    ‖P_j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
      (if isE then (1027 / 1000 : ℝ) * ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
        else (1006 / 1000 : ℝ) * ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))) *
      ‖P_jm1 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  set C : ℝ := if isE then (1027 / 1000 : ℝ) * ((3 * (j : ℝ) - 1) * (3 * (j : ℝ) - 2) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
    else (1006 / 1000 : ℝ) * ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1)))
  -- Helper: whenever `r < 1` OR `θ ≠ 0`, `q^k ≠ 1` for all `1 ≤ k ≤ 3n`!
  have hqr_of : ∀ θ' : ℝ, |θ'| ≤ r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k) → (r < 1 ∨ θ' ≠ 0) →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 * n → ((r : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ k ≠ 1 := by
    intro θ' hθ' hcond k hk1 hkn heq
    rcases hcond with hrlt | hθne
    · have hn1 := congr_arg norm heq
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn1
      have : r ^ k < 1 := pow_lt_one₀ (le_of_lt hr_pos) hrlt (by omega)
      linarith
    · by_cases hrlt : r < 1
      · have hn1 := congr_arg norm heq
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn1
        have : r ^ k < 1 := pow_lt_one₀ (le_of_lt hr_pos) hrlt (by omega)
        linarith
      · have hreq : r = 1 := le_antisymm hr1 (not_lt.mp hrlt)
        subst hreq
        simp only [one_pow, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
          nsmul_eq_mul, mul_one, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul] at hθ' heq
        have harg : (k : ℂ) * (Complex.I * (θ' : ℂ)) = (((k : ℝ) * θ' : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg] at heq
        have hre := congr_arg Complex.re heq
        rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
        have hkt_ne : (k : ℝ) * θ' ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hθne
        have hkt_le : |(k : ℝ) * θ'| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          calc (k : ℝ) * |θ'| ≤ (3 * (n : ℝ)) * (1 / (3 * (n : ℝ))) :=
                mul_le_mul (by exact_mod_cast hkn) hθ' (abs_nonneg _) (by positivity)
            _ = 1 := by field_simp [show (n : ℝ) ≠ 0 by positivity]
        have hcos_lt : Real.cos ((k : ℝ) * θ') < 1 := by
          have h1 : Real.cos |(k : ℝ) * θ'| < Real.cos 0 :=
            Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_gt_three]) (abs_pos.mpr hkt_ne)
          rwa [Real.cos_abs, Real.cos_zero] at h1
        linarith
  by_cases hcond : r < 1 ∨ θ ≠ 0
  · exact leIneqPQuotient_core h1 h2 hn hj1 hj_ub hr0 hr1 hθ (hqr_of θ hθ hcond) isE (hratio _)
  · push Not at hcond
    have hθ0 : θ = 0 := hcond.2
    subst hθ0
    set θ_lim := r / (3 * ∑ k ∈ Finset.Icc 1 n, r ^ k)
    have hθ_lim_pos : 0 < θ_lim := by
      have : 0 < ∑ k ∈ Finset.Icc 1 n, r ^ k := Finset.sum_pos (fun k _ => pow_pos hr_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
      positivity
    have hseq : Filter.Tendsto (fun m : ℕ => θ_lim / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have h2' := h1'.const_mul θ_lim
      rw [mul_zero] at h2'
      refine h2'.congr fun m => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
    have hL : Filter.Tendsto (fun m : ℕ => ‖P_j ((r : ℂ) * Complex.exp (Complex.I * ((θ_lim / ((m : ℝ) + 2) : ℝ) : ℂ)))‖)
        Filter.atTop (nhds ‖P_j ((r : ℂ) * Complex.exp (Complex.I * (0 : ℂ)))‖) := by
      have hc : Continuous (fun t : ℝ => ‖P_j ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) :=
        continuous_norm.comp (hcj.comp (by fun_prop))
      exact hc.continuousAt.tendsto.comp hseq
    have hR : Filter.Tendsto (fun m : ℕ => C * ‖P_jm1 ((r : ℂ) * Complex.exp (Complex.I * ((θ_lim / ((m : ℝ) + 2) : ℝ) : ℂ)))‖)
        Filter.atTop (nhds (C * ‖P_jm1 ((r : ℂ) * Complex.exp (Complex.I * (0 : ℂ)))‖)) := by
      have hc : Continuous (fun t : ℝ => C * ‖P_jm1 ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) :=
        continuous_const.mul (continuous_norm.comp (hcjm1.comp (by fun_prop)))
      exact hc.continuousAt.tendsto.comp hseq
    apply le_of_tendsto_of_tendsto hL hR
    refine Filter.Eventually.of_forall fun m => ?_
    have hm_pos : 0 < θ_lim / ((m : ℝ) + 2) := by positivity
    have hm_le : |θ_lim / ((m : ℝ) + 2)| ≤ θ_lim := by
      rw [abs_of_pos hm_pos, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact leIneqPQuotient_core h1 h2 hn hj1 hj_ub hr0 hr1 hm_le
      (hqr_of _ hm_le (Or.inr (ne_of_gt hm_pos))) isE (hratio _)

/-- Exact binomial telescoping product for `D`:
    `∏_{k=1}^j (3k+1)(3k-1) / (18 k (2k+1)) = C(3j+1, j) / 27^j`. -/
lemma prod_ratio_D (j : ℕ) :
    ∏ k ∈ Finset.Icc 1 j, ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) - 1) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1))) =
      (Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.prod_insert (by simp), ih]
    -- Use `Nat.choose_mul_factorial_mul_factorial` to prove the binomial step!
    have hch : Nat.choose (3 * (m + 1) + 1) (m + 1) * ((m + 1) * (2 * m + 3) * (2 * m + 2)) =
        Nat.choose (3 * m + 1) m * ((3 * m + 4) * (3 * m + 3) * (3 * m + 2)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) + 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m + 1 by omega)
      have hsub1 : 3 * (m + 1) + 1 - (m + 1) = 2 * m + 3 := by omega
      have hsub2 : 3 * m + 1 - m = 2 * m + 1 := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hf1 : (3 * (m + 1) + 1).factorial = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).factorial := by
        rw [show 3 * (m + 1) + 1 = (3 * m + 1) + 3 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hf3 : (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
        rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hprod_pos : 0 < m.factorial * (2 * m + 1).factorial := mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hprod_pos
      calc Nat.choose (3 * (m + 1) + 1) (m + 1) * ((m + 1) * (2 * m + 3) * (2 * m + 2)) *
              (m.factorial * (2 * m + 1).factorial)
          = Nat.choose (3 * (m + 1) + 1) (m + 1) * ((m + 1) * m.factorial) *
              ((2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial) := by ring
        _ = (3 * (m + 1) + 1).factorial := by rw [← hf2, ← hf3, h1]
        _ = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).factorial := hf1
        _ = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (Nat.choose (3 * m + 1) m * m.factorial * (2 * m + 1).factorial) := by
            rw [← h2]
        _ = Nat.choose (3 * m + 1) m * ((3 * m + 4) * (3 * m + 3) * (3 * m + 2)) *
              (m.factorial * (2 * m + 1).factorial) := by ring
    have hch2 : Nat.choose (3 * (m + 1) + 1) (m + 1) * (2 * (m + 1) * (2 * m + 3)) =
        Nat.choose (3 * m + 1) m * (3 * (3 * m + 4) * (3 * m + 2)) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
      have h1 : Nat.choose (3 * (m + 1) + 1) (m + 1) * (2 * (m + 1) * (2 * m + 3)) * (m + 1) =
          Nat.choose (3 * (m + 1) + 1) (m + 1) * ((m + 1) * (2 * m + 3) * (2 * m + 2)) := by ring
      have h2 : Nat.choose (3 * m + 1) m * (3 * (3 * m + 4) * (3 * m + 2)) * (m + 1) =
          Nat.choose (3 * m + 1) m * ((3 * m + 4) * (3 * m + 3) * (3 * m + 2)) := by ring
      rw [h1, h2, hch]
    have hchR : (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) * (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) =
        (Nat.choose (3 * m + 1) m : ℝ) * (3 * (3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2)) := by
      exact_mod_cast hch2
    push_cast; rw [pow_succ]
    have hstep : (3 * ((m : ℝ) + 1) + 1) * (3 * ((m : ℝ) + 1) - 1) / (18 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1)) *
        (Nat.choose (3 * m + 1) m : ℝ) = (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) / 27 := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      linear_combination -(9 : ℝ) * hchR
    calc (3 * ((m : ℝ) + 1) + 1) * (3 * ((m : ℝ) + 1) - 1) / (18 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1)) *
            ((Nat.choose (3 * m + 1) m : ℝ) / (27 : ℝ) ^ m)
        = ((3 * ((m : ℝ) + 1) + 1) * (3 * ((m : ℝ) + 1) - 1) / (18 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1)) *
            (Nat.choose (3 * m + 1) m : ℝ)) / (27 : ℝ) ^ m := by ring
      _ = ((Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) / 27) / (27 : ℝ) ^ m := by rw [hstep]
      _ = (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) / ((27 : ℝ) ^ m * 27) := by ring

/-- Exact binomial telescoping product for `E`:
    `∏_{k=1}^j (3k-1)(3k-2) / (18 k (2k+1)) = C(3j+1, j) / (27^j * (3j+1))`. -/
lemma prod_ratio_E (j : ℕ) :
    ∏ k ∈ Finset.Icc 1 j, ((3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1))) =
      (Nat.choose (3 * j + 1) j : ℝ) / ((27 : ℝ) ^ j * (3 * (j : ℝ) + 1)) := by
  have hrel : (∏ k ∈ Finset.Icc 1 j, ((3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1)))) *
      (3 * (j : ℝ) + 1) =
      ∏ k ∈ Finset.Icc 1 j, ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) - 1) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1))) := by
    induction j with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      push_cast; rw [← ih]; ring
  rw [prod_ratio_D j] at hrel
  have hne : 3 * (j : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  have h27 : ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j) * (27 : ℝ) ^ j = (Nat.choose (3 * j + 1) j : ℝ) := by
    field_simp
  calc (∏ k ∈ Finset.Icc 1 j, (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1))) *
          ((27 : ℝ) ^ j * (3 * (j : ℝ) + 1))
      = ((∏ k ∈ Finset.Icc 1 j, (3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1))) *
          (3 * (j : ℝ) + 1)) * (27 : ℝ) ^ j := by ring
    _ = ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j) * (27 : ℝ) ^ j := by rw [hrel]
    _ = _ := h27

/-- Elementary ratio bound: `C(3*(j+1)+1, j+1) / 27^(j+1) ≤ (1/4) * C(3*j+1, j) / 27^j`. -/
lemma binom3_step_le_quarter (j : ℕ) :
    (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) / (27 : ℝ) ^ (j + 1) ≤
      (1 / 4 : ℝ) * ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j) := by
  have h1 := prod_ratio_D (j + 1)
  have h2 := prod_ratio_D j
  have hs : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.prod_insert (by simp), h2] at h1
  rw [← h1]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

/-- Finite geometric sum bound: `∑ k ∈ range m, q ^ k ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
lemma sum_geom_le_inv (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ k ∈ Finset.range m, q ^ k ≤ 1 / (1 - q) := by
  rw [geom_sum_eq (ne_of_lt hq1)]
  have : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
    have hne : q - 1 ≠ 0 := by linarith
    have hne2 : 1 - q ≠ 0 := by linarith
    rw [div_eq_div_iff hne hne2]; ring
  rw [this, div_le_div_iff_of_pos_right (by linarith)]
  linarith [pow_nonneg hq0 m]

/-- Explicit finite sum bound for `D`: for EVERY `J : ℕ`,
    `∑ j ∈ Icc 1 J, (1006 / 1000)^j * (C(3j+1, j) / 27^j) < 187 / 1000`! -/
lemma sum_smallJ_D_lt (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1006 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j) < 187 / 1000 := by
  let a : ℕ → ℝ := fun j => (1006 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j)
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by dsimp only [a]; positivity
  -- Split at `5`: `Icc 1 J ⊆ Icc 1 5 ∪ Icc 6 (max J 5)`!
  have hstep : ∀ k : ℕ, a (5 + k) ≤ (1006 / 4000 : ℝ) ^ k * a 5 := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show 5 + (m + 1) = (5 + m) + 1 by omega, pow_succ]
      have h1 : a ((5 + m) + 1) ≤ (1006 / 4000 : ℝ) * a (5 + m) := by
        dsimp only [a]; rw [pow_succ (1006 / 1000 : ℝ)]
        have hb := binom3_step_le_quarter (5 + m)
        have h1' := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (1006 / 1000) ^ (5 + m) * (1006 / 1000))
        linarith
      calc a ((5 + m) + 1) ≤ (1006 / 4000) * a (5 + m) := h1
        _ ≤ (1006 / 4000) * ((1006 / 4000) ^ m * a 5) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1006 / 4000) ^ m * (1006 / 4000) * a 5 := by ring
  set M := max J 5
  have hsub : ∑ j ∈ Finset.Icc 1 J, a j ≤ ∑ j ∈ Finset.Icc 1 M, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left J 5)) (fun j _ _ => ha_nn j)
  have hsplit : ∑ j ∈ Finset.Icc 1 M, a j = (∑ j ∈ Finset.Icc 1 5, a j) + ∑ k ∈ Finset.range (M - 5), a (6 + k) := by
    have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 M = Finset.Icc 1 5 ∪ Finset.Icc 6 M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    apply Finset.sum_nbij (fun x => x - 6)
    · intro x hx; simp only [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_coe, Finset.mem_Icc] at hx1 hx2; dsimp only at h; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨6 + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega
  have htail : ∑ k ∈ Finset.range (M - 5), a (6 + k) ≤ (1006 / 4000 : ℝ) / (1 - 1006 / 4000) * a 5 := by
    have h1 : ∑ k ∈ Finset.range (M - 5), a (6 + k) ≤
        ∑ k ∈ Finset.range (M - 5), (1006 / 4000 : ℝ) ^ (k + 1) * a 5 :=
      Finset.sum_le_sum fun k _ => by rw [show 6 + k = 5 + (k + 1) by omega]; exact hstep (k + 1)
    have h2 : ∑ k ∈ Finset.range (M - 5), (1006 / 4000 : ℝ) ^ (k + 1) * a 5 =
        ((1006 / 4000 : ℝ) * ∑ k ∈ Finset.range (M - 5), (1006 / 4000 : ℝ) ^ k) * a 5 := by
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    have h3 := sum_geom_le_inv (M - 5) (by norm_num : (0 : ℝ) ≤ 1006 / 4000) (by norm_num)
    calc ∑ k ∈ Finset.range (M - 5), a (6 + k)
        ≤ ((1006 / 4000 : ℝ) * ∑ k ∈ Finset.range (M - 5), (1006 / 4000 : ℝ) ^ k) * a 5 := by linarith
      _ ≤ ((1006 / 4000 : ℝ) * (1 / (1 - 1006 / 4000))) * a 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (ha_nn 5)
      _ = (1006 / 4000 : ℝ) / (1 - 1006 / 4000) * a 5 := by ring
  have hhead : (∑ j ∈ Finset.Icc 1 5, a j) + (1006 / 4000 : ℝ) / (1 - 1006 / 4000) * a 5 < 187 / 1000 := by
    have h5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [h5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, a]
    norm_num [Nat.choose]
  change ∑ j ∈ Finset.Icc 1 J, a j < 187 / 1000
  linarith

/-- Explicit finite sum bound for `E` (and `F`!): for EVERY `J : ℕ`,
    `∑ j ∈ Icc 1 J, (1027 / 1000)^j * (C(3j+1, j) / (27^j * (3j+1))) < 44 / 1000`! -/
lemma sum_smallJ_E_lt (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1027 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / ((27 : ℝ) ^ j * (3 * (j : ℝ) + 1))) <
      44 / 1000 := by
  let a : ℕ → ℝ := fun j => (1027 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / ((27 : ℝ) ^ j * (3 * (j : ℝ) + 1)))
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by dsimp only [a]; positivity
  have hstep : ∀ k : ℕ, a (4 + k) ≤ (1027 / 4000 : ℝ) ^ k * a 4 := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ]
      have h1 : a ((4 + m) + 1) ≤ (1027 / 4000 : ℝ) * a (4 + m) := by
        dsimp only [a]; rw [pow_succ (1027 / 1000 : ℝ)]
        have hb := binom3_step_le_quarter (4 + m)
        have hden : (3 * ((4 + m : ℕ) : ℝ) + 1) ≤ (3 * (((4 + m) + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
        have hinv : 1 / (3 * (((4 + m) + 1 : ℕ) : ℝ) + 1) ≤ 1 / (3 * ((4 + m : ℕ) : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hden
        have hcomb : (Nat.choose (3 * ((4 + m) + 1) + 1) ((4 + m) + 1) : ℝ) /
              ((27 : ℝ) ^ ((4 + m) + 1) * (3 * (((4 + m) + 1 : ℕ) : ℝ) + 1)) ≤
            (1 / 4 : ℝ) * ((Nat.choose (3 * (4 + m) + 1) (4 + m) : ℝ) /
              ((27 : ℝ) ^ (4 + m) * (3 * ((4 + m : ℕ) : ℝ) + 1))) := by
          rw [div_mul_eq_div_div, div_mul_eq_div_div, div_eq_mul_one_div _ (3 * (((4 + m) + 1 : ℕ) : ℝ) + 1),
            div_eq_mul_one_div _ (3 * ((4 + m : ℕ) : ℝ) + 1)]
          have hm := mul_le_mul hb hinv (by positivity) (by positivity)
          linarith
        have h1' := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (1027 / 1000) ^ (4 + m) * (1027 / 1000))
        linarith
      calc a ((4 + m) + 1) ≤ (1027 / 4000) * a (4 + m) := h1
        _ ≤ (1027 / 4000) * ((1027 / 4000) ^ m * a 4) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1027 / 4000) ^ m * (1027 / 4000) * a 4 := by ring
  set M := max J 4
  have hsub : ∑ j ∈ Finset.Icc 1 J, a j ≤ ∑ j ∈ Finset.Icc 1 M, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left J 4)) (fun j _ _ => ha_nn j)
  have hsplit : ∑ j ∈ Finset.Icc 1 M, a j = (∑ j ∈ Finset.Icc 1 4, a j) + ∑ k ∈ Finset.range (M - 4), a (5 + k) := by
    have hdisj : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 M = Finset.Icc 1 4 ∪ Finset.Icc 5 M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    apply Finset.sum_nbij (fun x => x - 5)
    · intro x hx; simp only [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_coe, Finset.mem_Icc] at hx1 hx2; dsimp only at h; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨5 + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega
  have htail : ∑ k ∈ Finset.range (M - 4), a (5 + k) ≤ (1027 / 4000 : ℝ) / (1 - 1027 / 4000) * a 4 := by
    have h1 : ∑ k ∈ Finset.range (M - 4), a (5 + k) ≤
        ∑ k ∈ Finset.range (M - 4), (1027 / 4000 : ℝ) ^ (k + 1) * a 4 :=
      Finset.sum_le_sum fun k _ => by rw [show 5 + k = 4 + (k + 1) by omega]; exact hstep (k + 1)
    have h2 : ∑ k ∈ Finset.range (M - 4), (1027 / 4000 : ℝ) ^ (k + 1) * a 4 =
        ((1027 / 4000 : ℝ) * ∑ k ∈ Finset.range (M - 4), (1027 / 4000 : ℝ) ^ k) * a 4 := by
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    have h3 := sum_geom_le_inv (M - 4) (by norm_num : (0 : ℝ) ≤ 1027 / 4000) (by norm_num)
    calc ∑ k ∈ Finset.range (M - 4), a (5 + k)
        ≤ ((1027 / 4000 : ℝ) * ∑ k ∈ Finset.range (M - 4), (1027 / 4000 : ℝ) ^ k) * a 4 := by linarith
      _ ≤ ((1027 / 4000 : ℝ) * (1 / (1 - 1027 / 4000))) * a 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (ha_nn 4)
      _ = (1027 / 4000 : ℝ) / (1 - 1027 / 4000) * a 4 := by ring
  have hhead : (∑ j ∈ Finset.Icc 1 4, a j) + (1027 / 4000 : ℝ) / (1 - 1027 / 4000) * a 4 < 44 / 1000 := by
    have h4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, a]
    norm_num [Nat.choose]
  change ∑ j ∈ Finset.Icc 1 J, a j < 44 / 1000
  linarith

/-- **Section 9 Combined Secondary-Peak Bound (`leIneqSmallJPeak`):**
    for `n > 7000`, `r ∈ (r_0, 1]`, any `j0 ≤ 20`, and a family `Pj : ℕ → ℂ → ℂ` of continuous functions
    with `Pj 0 q = ∏ k ∈ Ico 2 n, (1 + q^k + q^(2k))` satisfying the exact ratio identity (727) (`isE = false`, `D`)
    or (728) (`isE = true`, `E`) for `1 ≤ j ≤ j0`,
    `√(g / (2π)) * ∑_{j=1}^{j0} ∫_{-θ0}^{θ0} ‖Pj j (r e^{iθ}) / Pj 0 r‖ dθ` is `< 197 / 1000` (`D`) or `< 47 / 1000` (`E`)! -/
theorem eps1_lt (h1 : H1) (h2 : H2) {n j0 : ℕ} (hn : 7000 < n) (hj0 : 1000 * (2 * j0 + 1) < 6 * n) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1)
    {Pj : ℕ → ℂ → ℂ} (isE : Bool)
    (hc : ∀ j ≤ j0, Continuous (Pj j))
    (h0 : ∀ q : ℂ, Pj 0 q = ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k)))
    (hratio : ∀ j, 1 ≤ j → j ≤ j0 → ∀ q : ℂ,
      Pj j q * ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j))) =
      Pj (j - 1) q * (q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) *
        (1 - q ^ (n - 3 * j + 2)) * (1 - q ^ (3 * j - 1)) * (1 - q ^ (if isE then 3 * j - 2 else 3 * j + 1)))) :
    let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
    let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    Real.sqrt (g / (2 * Real.pi)) *
      ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Pj j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ <
      if isE then 47 / 1000 else 197 / 1000 := by
  intro lam θ0 g
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hlam_gt : (77 : ℝ) < lam := lambda_gt_77 hn hr0 hr1
  have hθ0_pos : 0 < θ0 := by positivity
  -- Pointwise bound by induction on `j`: `‖Pj j q‖ ≤ coeff(j) * ‖Pj 0 q‖` for all `|θ| ≤ θ0`!
  let fac : ℕ → ℝ := fun k =>
    if isE then (1027 / 1000 : ℝ) * ((3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1)))
    else (1006 / 1000 : ℝ) * ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) - 1) / (18 * (k : ℝ) * (2 * (k : ℝ) + 1)))
  have hpt : ∀ j ≤ j0, ∀ θ ∈ Set.Icc (-θ0) θ0,
      ‖Pj j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        (∏ k ∈ Finset.Icc 1 j, fac k) * ‖Pj 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
    intro j hj
    induction j with
    | zero => intro θ _; simp
    | succ m ih =>
      intro θ hθ
      have hstep := leIneqPQuotient_cont h1 h2 hn (by omega : 1 ≤ m + 1) (by omega : 1000 * (2 * (m + 1) + 1) < 6 * n) hr0 hr1
        (abs_le.mpr hθ) (hc (m + 1) hj) (hc m (by omega)) isE (hratio (m + 1) (by omega) hj)
      have hfac_nn : 0 ≤ fac (m + 1) := by
        dsimp only [fac]; cases isE <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
        · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.prod_insert (by simp), mul_assoc]
      exact le_trans hstep (mul_le_mul_of_nonneg_left (ih (by omega) θ hθ) hfac_nn)
  -- Integrate each `j ∈ Icc 1 j0` and pull out `∏ k ∈ Icc 1 j, fac k`!
  have hP0_r_pos : 0 < ‖Pj 0 (r : ℂ)‖ := by
    rw [h0 (r : ℂ), norm_prod]
    apply Finset.prod_pos; intro k _
    have h1' : (1 : ℂ) + (r : ℂ) ^ k + (r : ℂ) ^ (2 * k) = ((1 + r ^ k + r ^ (2 * k) : ℝ) : ℂ) := by push_cast; ring
    rw [h1', Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
  have hint_j : ∀ j ∈ Finset.Icc 1 j0,
      ∫ θ in (-θ0)..θ0, ‖Pj j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ ≤
        (∏ k ∈ Finset.Icc 1 j, fac k) *
        ∫ θ in (-θ0)..θ0, ‖Pj 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ := fun j hj => by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (continuous_norm.comp (((hc j (Finset.mem_Icc.mp hj).2).comp (by fun_prop)).div_const _)).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_norm.comp (((hc 0 (Nat.zero_le j0)).comp (by fun_prop)).div_const _))).intervalIntegrable _ _
    · intro θ hθ
      rw [norm_div, norm_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hpt j (Finset.mem_Icc.mp hj).2 θ hθ) (le_of_lt hP0_r_pos)
  have hsum_le : ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Pj j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ ≤
      (∑ j ∈ Finset.Icc 1 j0, ∏ k ∈ Finset.Icc 1 j, fac k) *
      ∫ θ in (-θ0)..θ0, ‖Pj 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hint_j
  -- Bound `∑ j ∈ Icc 1 j0, ∏ k ∈ Icc 1 j, fac k` via `sum_smallJ_D_lt` / `sum_smallJ_E_lt`!
  have hsum_fac : ∑ j ∈ Finset.Icc 1 j0, ∏ k ∈ Finset.Icc 1 j, fac k < if isE then 44 / 1000 else 187 / 1000 := by
    cases isE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ j : ℕ, ∏ k ∈ Finset.Icc 1 j, fac k =
          (1006 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j) := fun j => by
        dsimp only [fac]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, show j + 1 - 1 = j by omega, prod_ratio_D j]
      simp_rw [hterm]
      exact sum_smallJ_D_lt j0
    · simp only [↓reduceIte]
      have hterm : ∀ j : ℕ, ∏ k ∈ Finset.Icc 1 j, fac k =
          (1027 / 1000 : ℝ) ^ j * ((Nat.choose (3 * j + 1) j : ℝ) / ((27 : ℝ) ^ j * (3 * (j : ℝ) + 1))) := fun j => by
        dsimp only [fac]; simp only [↓reduceIte]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, show j + 1 - 1 = j by omega, prod_ratio_E j]
      simp_rw [hterm]
      exact sum_smallJ_E_lt j0
  -- Combine with `smallJPeak2_lt` (`< 105 / 100`)!
  have hpeak2 := smallJPeak2_lt h1 h2 hn hr0 hr1
  dsimp only at hpeak2
  have hP0_eq : ∫ θ in (-θ0)..θ0, ‖Pj 0 ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖ =
      ∫ θ in (-θ0)..θ0, ‖(∏ k ∈ Finset.Ico 2 n, (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * k))) /
        (∏ k ∈ Finset.Ico 2 n, (1 + (r : ℂ) ^ k + (r : ℂ) ^ (2 * k)))‖ := by
    apply intervalIntegral.integral_congr; intro θ _; dsimp only; rw [h0, h0]
  rw [hP0_eq] at hsum_le
  have hint_nn : 0 ≤ Real.sqrt (g / (2 * Real.pi)) *
      ∫ θ in (-θ0)..θ0, ‖(∏ k ∈ Finset.Ico 2 n, (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * k))) /
        (∏ k ∈ Finset.Ico 2 n, (1 + (r : ℂ) ^ k + (r : ℂ) ^ (2 * k)))‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
  have hfac_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 j0, ∏ k ∈ Finset.Icc 1 j, fac k :=
    Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun k hk => by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      dsimp only [fac]; cases isE <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      · exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
  calc Real.sqrt (g / (2 * Real.pi)) *
        ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Pj j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / Pj 0 (r : ℂ)‖
      ≤ (∑ j ∈ Finset.Icc 1 j0, ∏ k ∈ Finset.Icc 1 j, fac k) *
        (Real.sqrt (g / (2 * Real.pi)) *
          ∫ θ in (-θ0)..θ0, ‖(∏ k ∈ Finset.Ico 2 n, (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * k))) /
            (∏ k ∈ Finset.Ico 2 n, (1 + (r : ℂ) ^ k + (r : ℂ) ^ (2 * k)))‖) := by
          have := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg (g / (2 * Real.pi)))
          linarith
    _ < (if isE then (44 / 1000 : ℝ) else 187 / 1000) * (105 / 100) :=
        mul_lt_mul'' hsum_fac hpeak2 hfac_nn hint_nn
    _ < if isE then 47 / 1000 else 197 / 1000 := by cases isE <;> norm_num


set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_mo_29233_R1_H2_R1.H1 := by
  intro h1 h2 n hn r hr0 hr1
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have hX2_pos : 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k :=
    Finset.sum_pos (fun k hk => by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  refine ⟨⟨lambda_gt_77 hn hr0 hr1, lt_trans (mul_pos (by norm_num) hX2_pos) (gP_bounds h2 hn hr0 hr1).1⟩, ?_, ?_⟩
  · intro m hsad
    exact eps0_lt h1 h2 hn hr0 hr1 hsad
  · intro j0 isE Pj hj0 hc h0 hratio
    have h := eps1_lt h1 h2 hn hj0 hr0 hr1 isE hc h0 hratio
    simpa only [h0 (r : ℂ)] using h

end OMA.R_mo_29233_R1_H2_R1_H1_R1
end
