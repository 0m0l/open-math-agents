import OMAReductions.R_mo_29233_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1_H2_R1.H2`: `leRDerivative1`, `leRRational1`, and `leIneqChebyshev`.
-/

noncomputable section

namespace WangMod3b

open Finset BigOperators Real

-- ### Part 3: `leRDerivative1` and `leRRational1` (`cwang11.tex` lines 1846–1884)

/-- **Chen Wang Lemma `leRDerivative1`:** for `r ∈ (0, 1)` and real `x ≥ 1`,
    `((1 - r^x)*(1 - r^((x-1)/2))) / (1 - r)^2 ≤ deriv (fun t => (1 - t^x)/(1 - t)) r ≤ (1 - r^x)^2 / (1 - r)^2`. -/
theorem leRDerivative1 {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 1 ≤ x) :
    let d := deriv (fun t : ℝ => (1 - t ^ x) / (1 - t)) r
    (1 - r ^ x) * (1 - r ^ ((x - 1) / 2)) / (1 - r) ^ 2 ≤ d ∧ d ≤ (1 - r ^ x) ^ 2 / (1 - r) ^ 2 := by
  intro d
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hd_val : HasDerivAt (fun t : ℝ => (1 - t ^ x) / (1 - t))
      ((-x * r ^ (x - 1) * (1 - r) + (1 - r ^ x)) / (1 - r) ^ 2) r := by
    have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ x) (-(x * r ^ (x - 1))) r := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr0))).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    exact (hnum.div hden h1mr).congr_deriv (by ring)
  have hd_eq : d = ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) / (1 - r) ^ 2 := by
    dsimp only [d]; rw [hd_val.deriv]; ring
  rw [hd_eq]
  set u := -Real.log r
  have hu : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr0 hr1]
  have hr_exp : r = Real.exp (-u) := by dsimp only [u]; rw [neg_neg, Real.exp_log hr0]
  have hrp_exp : ∀ a : ℝ, r ^ a = Real.exp (-a * u) := fun a => by
    rw [Real.rpow_def_of_pos hr0]; congr 1; dsimp only [u]; ring
  constructor
  · -- Lower bound: `x * sinh(u/2) ≤ sinh(x * u / 2)`!
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    -- Check algebra: `((1 - r^x) - x r^(x-1) (1 - r)) - (1 - r^x)(1 - r^((x-1)/2))`
    -- `= r^(x - 1/2) * (r^(-x/2) - r^(x/2) - x * (r^(-1/2) - r^(1/2)))`
    -- `= 2 * r^(x - 1/2) * (sinh(x*u/2) - x * sinh(u/2))`!
    have hsinh_ineq : x * Real.sinh (u / 2) ≤ Real.sinh (x * (u / 2)) := by
      set v := u / 2
      have hv : 0 < v := by positivity
      -- First prove `sinh v ≤ v * cosh v`:
      have hvc : Real.sinh v ≤ v * Real.cosh v := by
        have hm : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun s _ => ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).continuousAt.continuousWithinAt)
            (fun s _ => ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
              have hd : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (s * Real.sinh s) s :=
                ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
              rw [hd.deriv]; exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
        have := hm (le_refl (0 : ℝ)) (le_of_lt hv) (le_of_lt hv)
        simp only [zero_mul, Real.sinh_zero, sub_zero] at this
        linarith
      -- Next `s ↦ sinh(s * v) - s * sinh v` is monotone on `[1, ∞)`:
      have hm2 : MonotoneOn (fun s => Real.sinh (s * v) - s * Real.sinh v) (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s _ => (by
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            exact (d1.sub d2).continuousAt.continuousWithinAt))
          (fun s _ => (by
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            exact (d1.sub d2).differentiableAt.differentiableWithinAt))
          (fun s hs => by
            have hs1 : 1 ≤ s := le_of_lt (by simpa using hs)
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            have hd : HasDerivAt (fun t => Real.sinh (t * v) - t * Real.sinh v) (v * Real.cosh (s * v) - Real.sinh v) s :=
              d1.sub d2
            rw [hd.deriv]
            have hcm : Real.cosh v ≤ Real.cosh (s * v) := by
              rw [Real.cosh_le_cosh, abs_of_pos hv, abs_of_pos (by nlinarith)]
              nlinarith
            nlinarith)
      have := hm2 (le_refl (1 : ℝ)) hx hx
      simp only [one_mul, sub_self] at this
      linarith
    have hid : ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) - (1 - r ^ x) * (1 - r ^ ((x - 1) / 2)) =
        2 * Real.exp (-(x - 1 / 2) * u) * (Real.sinh (x * (u / 2)) - x * Real.sinh (u / 2)) := by
      rw [hrp_exp x, hrp_exp (x - 1), hrp_exp ((x - 1) / 2), hr_exp, Real.sinh_eq, Real.sinh_eq]
      have e1 : Real.exp (-(x - 1 / 2) * u) * Real.exp (x * (u / 2)) = Real.exp (-((x - 1) / 2) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(x - 1 / 2) * u) * Real.exp (-(x * (u / 2))) = Real.exp (-x * u) * Real.exp (-((x - 1) / 2) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-(x - 1 / 2) * u) * Real.exp (u / 2) = Real.exp (-(x - 1) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (-(x - 1 / 2) * u) * Real.exp (-(u / 2)) = Real.exp (-(x - 1) * u) * Real.exp (-u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination -e1 + e2 + x * e3 - x * e4
    have hnn : 0 ≤ 2 * Real.exp (-(x - 1 / 2) * u) * (Real.sinh (x * (u / 2)) - x * Real.sinh (u / 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · -- Upper bound: `r * (1 - r^x) ≤ x * (1 - r)`!
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h1 : 1 - r ^ x ≤ x * u := by
      rw [hrp_exp x]
      have := Real.add_one_le_exp (-x * u)
      linarith
    have h2 : r * u ≤ 1 - r := by
      rw [hr_exp]
      have h3 := Real.add_one_le_exp u
      have hmul : Real.exp (-u) * (u + 1) ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos _))
      have he1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hrx_le : r * (1 - r ^ x) ≤ x * (1 - r) := by
      calc r * (1 - r ^ x) ≤ r * (x * u) := mul_le_mul_of_nonneg_left h1 (le_of_lt hr0)
        _ = x * (r * u) := by ring
        _ ≤ x * (1 - r) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have hrxm1 : r ^ (x - 1) * r = r ^ x := by
      rw [← Real.rpow_add_one (ne_of_gt hr0), sub_add_cancel]
    have hid : (1 - r ^ x) ^ 2 - ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) =
        r ^ (x - 1) * (x * (1 - r) - r * (1 - r ^ x)) := by
      linear_combination (1 - r ^ x) * hrxm1
    have hnn : 0 ≤ r ^ (x - 1) * (x * (1 - r) - r * (1 - r ^ x)) :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hr0 _)) (by linarith)
    linarith

/-- **Chen Wang Lemma `leRRational1`:** for `n ≥ 6924` (real) and `r ∈ (exp(-√((2/√3)/n)), 1)`,
    `24 ≤ ((1 - r^(n/12)) * (1 - r^((n-12)/24))) / ((1 - r) * (1 - r^n))`. -/
theorem leRRational1 {n r : ℝ} (hn : 6924 ≤ n) (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / n)) < r) (hr1 : r < 1) :
    (24 : ℝ) ≤ (1 - r ^ (n / 12)) * (1 - r ^ ((n - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have h1mr : 0 < 1 - r := by linarith
  have hr_lb : Real.exp (-(1 / 72 : ℝ)) < r := by
    refine lt_trans (Real.exp_lt_exp.mpr ?_) hr0
    rw [neg_lt_neg_iff]
    have hsq : ((2 / Real.sqrt 3) / n) < (1 / 72 : ℝ) ^ 2 := by
      have hs3 : (1.73 : ℝ) < Real.sqrt 3 := by
        calc (1.73 : ℝ) = Real.sqrt (1.73 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1 : 2 / Real.sqrt 3 < 2 / 1.73 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    calc Real.sqrt ((2 / Real.sqrt 3) / n) < Real.sqrt ((1 / 72 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 1 / 72 := Real.sqrt_sq (by norm_num)
  -- Step 1: `1 - r^((n-12)/24) ≥ 1 - r^288` (since `(n-12)/24 ≥ 288`)
  have hstep1 : 1 - r ^ (288 : ℝ) ≤ 1 - r ^ ((n - 12) / 24) := by
    have : r ^ ((n - 12) / 24) ≤ r ^ (288 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pos (le_of_lt hr1) (by linarith)
    linarith
  -- Step 2: `t ↦ (1 - r^(t/12)) / (1 - r^t)` is increasing for `t > 0` (let `y = r^(t/12) ∈ (0, 1)`,
  -- `(1 - y) / (1 - y^12) = 1 / (∑_{k=0}^{11} y^k)`, which is decreasing in `y`, hence increasing in `t`!)
  have hstep2 : (1 - r ^ (48 : ℝ)) / (1 - r ^ (576 : ℝ)) ≤ (1 - r ^ (n / 12)) / (1 - r ^ n) := by
    set y1 := r ^ (n / 12)
    set y2 := r ^ (48 : ℝ)
    have hy1_pos : 0 < y1 := Real.rpow_pos_of_pos hr_pos _
    have hy2_pos : 0 < y2 := Real.rpow_pos_of_pos hr_pos _
    have hy1_le_y2 : y1 ≤ y2 := Real.rpow_le_rpow_of_exponent_ge hr_pos (le_of_lt hr1) (by linarith)
    have hy2_lt1 : y2 < 1 := Real.rpow_lt_one (le_of_lt hr_pos) hr1 (by norm_num)
    have hy1_lt1 : y1 < 1 := lt_of_le_of_lt hy1_le_y2 hy2_lt1
    have hpow12 : ∀ y : ℝ, (1 - y) * ∑ k ∈ range 12, y ^ k = 1 - y ^ 12 := fun y => by
      simp only [sum_range_succ, range_zero, sum_empty]; ring
    have he1 : r ^ n = y1 ^ 12 := by
      dsimp only [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]; congr 1; ring
    have he2 : r ^ (576 : ℝ) = y2 ^ 12 := by
      dsimp only [y2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]; congr 1; norm_num
    rw [he1, he2, ← hpow12 y1, ← hpow12 y2]
    have h1my1 : 1 - y1 ≠ 0 := by linarith
    have h1my2 : 1 - y2 ≠ 0 := by linarith
    rw [div_mul_eq_div_div, div_self h1my2, div_mul_eq_div_div, div_self h1my1]
    have hs1_pos : 0 < ∑ k ∈ range 12, y1 ^ k := by
      apply sum_pos (fun k _ => pow_pos hy1_pos k) ⟨0, mem_range.mpr (by decide)⟩
    apply one_div_le_one_div_of_le hs1_pos
    exact sum_le_sum fun k _ => pow_le_pow_left₀ (le_of_lt hy1_pos) hy1_le_y2 k
  -- Combine Steps 1 & 2: LHS ≥ (1 - r^48) * (1 - r^288) / ((1 - r) * (1 - r^576)) = (1 - r^48) / ((1 - r) * (1 + r^288))!
  have hcomb : (1 - r ^ 48) / ((1 - r) * (1 + r ^ 288)) ≤
      (1 - r ^ (n / 12)) * (1 - r ^ ((n - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
    have h576 : 1 - r ^ (576 : ℝ) = (1 - r ^ (288 : ℝ)) * (1 + r ^ (288 : ℝ)) := by
      have : r ^ (576 : ℝ) = (r ^ (288 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]; congr 1; norm_num
      rw [this]; ring
    have h288_pos : 0 < 1 - r ^ (288 : ℝ) := sub_pos.mpr (Real.rpow_lt_one (le_of_lt hr_pos) hr1 (by norm_num))
    have h48_eq : r ^ (48 : ℝ) = r ^ (48 : ℕ) := Real.rpow_natCast r 48
    have h288_eq : r ^ (288 : ℝ) = r ^ (288 : ℕ) := Real.rpow_natCast r 288
    have hleft_eq : (1 - r ^ 48) / ((1 - r) * (1 + r ^ 288)) =
        ((1 - r ^ (48 : ℝ)) / (1 - r ^ (576 : ℝ))) * ((1 - r ^ (288 : ℝ)) / (1 - r)) := by
      rw [h576, h48_eq, h288_eq]
      have h1 : 1 - r ^ (288 : ℕ) ≠ 0 := by rw [← h288_eq]; exact ne_of_gt h288_pos
      have h2 : 1 + r ^ (288 : ℕ) ≠ 0 := by positivity
      have h3 : 1 - r ≠ 0 := ne_of_gt h1mr
      field_simp
    have hright_eq : (1 - r ^ (n / 12)) * (1 - r ^ ((n - 12) / 24)) / ((1 - r) * (1 - r ^ n)) =
        ((1 - r ^ (n / 12)) / (1 - r ^ n)) * ((1 - r ^ ((n - 12) / 24)) / (1 - r)) := by
      rw [mul_comm (1 - r) (1 - r ^ n), mul_div_mul_comm]
    rw [hleft_eq, hright_eq]
    have hq_nn : 0 ≤ (1 - r ^ (48 : ℝ)) / (1 - r ^ (576 : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (le_of_lt (Real.rpow_lt_one (le_of_lt hr_pos) hr1 (by norm_num))))
        (sub_nonneg.mpr (le_of_lt (Real.rpow_lt_one (le_of_lt hr_pos) hr1 (by norm_num))))
    have hd_le : (1 - r ^ (288 : ℝ)) / (1 - r) ≤ (1 - r ^ ((n - 12) / 24)) / (1 - r) :=
      div_le_div_of_nonneg_right hstep1 (le_of_lt h1mr)
    exact mul_le_mul hstep2 hd_le (div_nonneg (le_of_lt h288_pos) (le_of_lt h1mr)) (le_trans hq_nn hstep2)
  -- Step 3: Prove `24 * (1 - r) * (1 + r^288) ≤ 1 - r^48` for `r ∈ (exp(-1/72), 1]` (Wang lines 1878-1883)!
  suffices h3 : 24 * (1 - r) * (1 + r ^ 288) ≤ 1 - r ^ 48 by
    have hden_pos : 0 < (1 - r) * (1 + r ^ 288) := by positivity
    have : (24 : ℝ) ≤ (1 - r ^ 48) / ((1 - r) * (1 + r ^ 288)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    exact le_trans this hcomb
  let F : ℝ → ℝ := fun t => (1 - t ^ 48) - 24 * (1 - t) * (1 + t ^ 288)
  have hF_anti : AntitoneOn F (Set.Icc (Real.exp (-(1 / 72 : ℝ))) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (by fun_prop : Continuous F).continuousOn
    · exact (by fun_prop : Differentiable ℝ F).differentiableOn
    · intro t ht
      have ht' : Real.exp (-(1 / 72 : ℝ)) < t ∧ t < 1 := by simpa [interior_Icc] using ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos _) ht'.1
      have hd : HasDerivAt F (24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287)) t := by
        have h1 := (hasDerivAt_pow 48 t).const_sub (1 : ℝ)
        have h2 := ((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul (24 : ℝ)
        have h3 := (hasDerivAt_pow 288 t).const_add (1 : ℝ)
        exact (h1.sub (h2.mul h3)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      -- Drop `-48 * (1 - t) * (t^47 + 144 * t^287) ≤ 0`, and prove `1 - 2*t^48 + t^288 ≤ 0`!
      -- Notice `t ∈ (exp(-1/72), 1)`, write `s = t^48 ∈ (exp(-2/3), 1)`:
      -- `1 - 2*s + s^6 = (1 - s) * (1 - s - s^2 - s^3 - s^4 - s^5)`!
      -- Since `s > exp(-2/3) > 1/2` (as `exp(2/3) < 2`, check: `1 + 2/3 + ... < 2`), wait `s > 0.513`:
      -- `1 - s - s^2 - s^3 - s^4 - s^5` at `s = 0.51`: `1 - 0.51 - 0.2601 - 0.1327 - 0.0677 - 0.0345 = -0.005 < 0`!!
      -- Even cleaner: check `exp(2/3) < 195/100` (since `exp(2/3) = (exp(1/3))^2`, `exp(1/3) ≤ 1 + 1/3 + 1/18 + 1/162 + ... < 1.396`, `1.396^2 = 1.949 < 1.95`, so `s > 100/195 = 20/39 > 0.5128`!):
      -- At `s ≥ 20/39`: `s + s^2 + s^3 + s^4 + s^5 ≥ (20/39) + (20/39)^2 + ... = 1.012 > 1`!
      have hs_gt : (20 / 39 : ℝ) < t ^ 48 := by
        have h1 : Real.exp (-(2 / 3 : ℝ)) < t ^ 48 := by
          have : Real.exp (-(2 / 3 : ℝ)) = Real.exp (-(1 / 72 : ℝ)) ^ 48 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          rw [this]
          exact pow_lt_pow_left₀ ht'.1 (le_of_lt (Real.exp_pos _)) (by decide)
        have h2 : Real.exp (2 / 3 : ℝ) < 39 / 20 := by
          have hb := Real.exp_bound (x := (2 / 3 : ℝ)) (n := 4) (by norm_num) (by decide)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty] at hb
          simp only [Nat.factorial, Nat.succ_eq_add_one] at hb
          have hle := (abs_sub_le_iff.mp hb).1
          norm_num at hle
          linarith
        have h3 : (20 / 39 : ℝ) < Real.exp (-(2 / 3 : ℝ)) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          norm_num at h2 ⊢; linarith
        linarith
      set s := t ^ 48
      have hs6 : t ^ 288 = s ^ 6 := by dsimp only [s]; rw [← pow_mul]
      rw [hs6]
      have hfac : 1 - 2 * s + s ^ 6 = (1 - s) * (1 - (s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5)) := by ring
      have hs_lt1 : s < 1 := pow_lt_one₀ (le_of_lt ht_pos) ht'.2 (by decide)
      have hsum_gt1 : 1 < s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5 := by
        have h2 : (20 / 39 : ℝ) ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs_gt (by norm_num) (by decide)
        have h3 : (20 / 39 : ℝ) ^ 3 < s ^ 3 := pow_lt_pow_left₀ hs_gt (by norm_num) (by decide)
        have h4 : (20 / 39 : ℝ) ^ 4 < s ^ 4 := pow_lt_pow_left₀ hs_gt (by norm_num) (by decide)
        have h5 : (20 / 39 : ℝ) ^ 5 < s ^ 5 := pow_lt_pow_left₀ hs_gt (by norm_num) (by decide)
        norm_num at h2 h3 h4 h5; linarith
      have h126 : 1 - 2 * s + s ^ 6 ≤ 0 := by rw [hfac]; nlinarith
      have h1mt : 0 ≤ 1 - t := by linarith [ht'.2]
      have hrem : 0 ≤ 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) := by positivity
      linarith
  have hF_ge : F 1 ≤ F r := hF_anti ⟨le_of_lt hr_lb, le_of_lt hr1⟩ ⟨le_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)), le_rfl⟩ (le_of_lt hr1)
  simp only [F, one_pow, sub_self, mul_zero, zero_mul] at hF_ge
  linarith

-- ### Part 4: `leIneqChebyshev` (`cwang11.tex` lines 1887–1951, NO `cot`!)

/-- Elementary `sin^2` upper bound: `sin^2 t ≤ t^2 - t^4/3 + 2 t^6/45` for all `t ≥ 0`
    (equivalently `1 - 2 t^2 + 2 t^4/3 - 4 t^6/45 ≤ cos(2 t)`!). -/
private lemma sin_sq_le_poly {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ^ 2 ≤ t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45 := by
  -- Use `cos (2 t) = 1 - 2 sin^2 t` and prove `1 - y^2/2 + y^4/24 - y^6/720 ≤ cos y` for all `y ≥ 0`!
  have hcos6 : ∀ y ≥ 0, 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
    have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
        (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' h0 hd hpos x hx => by
      have hm : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hd s).continuousAt.continuousWithinAt)
          (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hd s).deriv]; exact hpos s (le_of_lt (by simpa using hs)))
      have := hm (le_refl (0 : ℝ)) hx hx; linarith
    have f0 : ∀ x ≥ 0, 0 ≤ 1 - Real.cos x := fun x _ => by linarith [Real.cos_le_one x]
    have f1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
      nonneg_of_deriv _ _ (by simp) (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) f0
    have f2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
      nonneg_of_deriv _ _ (by simp) (fun x => ((Real.hasDerivAt_cos x).sub
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)) f1
    have f3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
      nonneg_of_deriv _ _ (by simp) (fun x => ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)) f2
    have f4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
      nonneg_of_deriv _ _ (by simp) (fun x => ((((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)) f3
    have f5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
      nonneg_of_deriv _ _ (by simp) (fun x => ((((hasDerivAt_id x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)) f4
    have f6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
      nonneg_of_deriv _ _ (by simp) (fun x => ((Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv (by ring)) f5
    intro y hy; linarith [f6 y hy]
  have h1 := hcos6 (2 * t) (by linarith)
  have hcos2 : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
    have := Real.cos_two_mul' t; have := Real.sin_sq_add_cos_sq t; linarith
  linarith

private lemma sin_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' h0 hd hpos x hx => by
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; exact hpos s (le_of_lt (by simpa using hs)))
    have := hm (le_refl (0 : ℝ)) hx hx; linarith
  have f0 : ∀ x ≥ 0, 0 ≤ 1 - Real.cos x := fun x _ => by linarith [Real.cos_le_one x]
  have f1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
    nonneg_of_deriv _ _ (by simp) (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) f0
  have f2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_deriv _ _ (by simp) (fun x => ((Real.hasDerivAt_cos x).sub
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)) f1
  have f3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_deriv _ _ (by simp) (fun x => ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)) f2
  linarith [f3 u hu]

/-- Helper polynomial positivity for `leIneqChebyshev` (factored out for low heartbeat count). -/
private lemma chebyshev_poly_nonneg {m x0 : ℝ} (hm4 : 4 ≤ m) (hx0_nn : 0 ≤ x0) (hx0_le : x0 ≤ 15 / 8) :
    let S_hi := x0 - x0 ^ 2 / 3 + 2 * x0 ^ 3 / 45
    let s_lo := x0 / m - x0 ^ 2 / (3 * m ^ 2) + x0 ^ 3 / (36 * m ^ 3)
    0 ≤ m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo) := by
  intro S_hi s_lo
  set c0 := (1 : ℝ) / 5 - 2 / (3 * m) + 5 / (12 * m ^ 2)
  set c1 := -(2 : ℝ) / 45 + 1 / (45 * m) + 11 / (36 * m ^ 2) - 1 / (4 * m ^ 3)
  set c2 := (2 : ℝ) / (135 * m) - 19 / (540 * m ^ 2) - 1 / (36 * m ^ 3) + 1 / (27 * m ^ 4)
  set c3 := -(1 : ℝ) / (810 * m ^ 2) + 1 / (270 * m ^ 3) - 1 / (648 * m ^ 5)
  have hm0 : m ≠ 0 := by linarith
  have hexpand : m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo) =
      x0 ^ 3 * (c0 + c1 * x0 + c2 * x0 ^ 2 + c3 * x0 ^ 3) := by
    dsimp only [S_hi, s_lo, c0, c1, c2, c3]
    field_simp; ring
  rw [hexpand]
  apply mul_nonneg (pow_nonneg hx0_nn 3)
  set d := m - 4
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hm_eq : m = d + 4 := by dsimp only [d]; ring
  have hd4 : d + 4 ≠ 0 := by linarith
  have hc1_neg : c1 ≤ 0 := by
    have hmul : -c1 * (180 * m ^ 3) = 273 + 297 * d + 92 * d ^ 2 + 8 * d ^ 3 := by
      dsimp only [c1]; rw [hm_eq]; field_simp [hd4]; ring
    have hpos : 0 ≤ 273 + 297 * d + 92 * d ^ 2 + 8 * d ^ 3 := by positivity
    have hm3 : 0 < 180 * m ^ 3 := by positivity
    have : 0 ≤ -c1 := nonneg_of_mul_nonneg_left (by linarith) hm3
    linarith
  have hc2_pos : 0 ≤ c2 := by
    have hmul : c2 * (540 * m ^ 4) = 168 + 217 * d + 77 * d ^ 2 + 8 * d ^ 3 := by
      dsimp only [c2]; rw [hm_eq]; field_simp [hd4]; ring
    have hpos : 0 ≤ 168 + 217 * d + 77 * d ^ 2 + 8 * d ^ 3 := by positivity
    have hm4' : 0 < 540 * m ^ 4 := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith) hm4'
  have hc3_neg : c3 ≤ 0 := by
    have hmul : -c3 * (3240 * m ^ 5) = 69 + 96 * d + 36 * d ^ 2 + 4 * d ^ 3 := by
      dsimp only [c3]; rw [hm_eq]; field_simp [hd4]; ring
    have hpos : 0 ≤ 69 + 96 * d + 36 * d ^ 2 + 4 * d ^ 3 := by positivity
    have hm5 : 0 < 3240 * m ^ 5 := by positivity
    have : 0 ≤ -c3 := nonneg_of_mul_nonneg_left (by linarith) hm5
    linarith
  have hcomb_pos : 0 ≤ c0 + c1 * (15 / 8) + c3 * (15 / 8) ^ 3 := by
    have hmul : (c0 + c1 * (15 / 8) + c3 * (15 / 8) ^ 3) * (122880 * m ^ 5) =
        1862814 + 4041280 * d + 3194840 * d ^ 2 + 1185560 * d ^ 3 + 209920 * d ^ 4 + 14336 * d ^ 5 := by
      dsimp only [c0, c1, c3]; rw [hm_eq]; field_simp [hd4]; ring
    have hpos : 0 ≤ 1862814 + 4041280 * d + 3194840 * d ^ 2 + 1185560 * d ^ 3 + 209920 * d ^ 4 + 14336 * d ^ 5 := by
      positivity
    have hm5 : 0 < 122880 * m ^ 5 := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith) hm5
  have hx03_le : x0 ^ 3 ≤ (15 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hx0_nn hx0_le 3
  have h1 : c1 * (15 / 8) ≤ c1 * x0 := mul_le_mul_of_nonpos_left hx0_le hc1_neg
  have h2 : 0 ≤ c2 * x0 ^ 2 := mul_nonneg hc2_pos (sq_nonneg x0)
  have h3 : c3 * (15 / 8) ^ 3 ≤ c3 * x0 ^ 3 := mul_le_mul_of_nonpos_left hx03_le hc3_neg
  linarith

/-- **Chen Wang Lemma `leIneqChebyshev`:** for all `θ : ℝ` and `n ≥ 1`, letting `x = cos θ`,
    `cos(n * θ) ≥ (-n^2 * (1 - x) * (2*x + 3) + 3*(1 + x)) / (n^2 * (1 - x) + 3*(1 + x))`! -/
theorem leIneqChebyshev (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    let x := Real.cos θ
    (-(n : ℝ) ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) / ((n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x)) ≤
      Real.cos ((n : ℝ) * θ) := by
  intro x
  have hx1 : -1 ≤ x := Real.neg_one_le_cos θ
  have hx2 : x ≤ 1 := Real.cos_le_one θ
  have hden_pos : 0 < (n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  by_cases hn1 : n = 1
  · subst hn1; simp only [Nat.cast_one, one_pow, one_mul] at hden_pos ⊢
    rw [div_le_iff₀ hden_pos]
    have : (-(1 - x) * (2 * x + 3) + 3 * (1 + x)) = x * ((1 - x) + 3 * (1 + x)) := by ring
    linarith
  have hn2 : 2 ≤ n := by omega
  have hnr2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  -- Case 1: `x ≤ 1 - 3 / n^2`: RHS of fraction is `≤ -1 ≤ cos(n θ)`!
  by_cases hx_low : x ≤ 1 - 3 / (n : ℝ) ^ 2
  · have hle_m1 : (-(n : ℝ) ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) / ((n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x)) ≤ -1 := by
      rw [div_le_iff₀ hden_pos]
      have hn2p : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have h3 : (3 : ℝ) ≤ (n : ℝ) ^ 2 * (1 - x) := by
        have := (div_le_iff₀ hn2p).mp (by linarith : 3 / (n : ℝ) ^ 2 ≤ 1 - x)
        linarith
      nlinarith
    exact le_trans hle_m1 (Real.neg_one_le_cos _)
  -- Case 2: `1 - 3 / n^2 < x ≤ 1`:
  -- Let `φ = arccos x ∈ [0, π]`, so `cos φ = x = cos θ`, hence `cos(n * θ) = cos(n * φ)`!
  push Not at hx_low
  set φ := Real.arccos x
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg x
  have hφpi : φ ≤ Real.pi := Real.arccos_le_pi x
  have hcos_φ : Real.cos φ = x := Real.cos_arccos hx1 hx2
  -- Show `cos(n * θ) = cos(n * φ)` via `Polynomial.Chebyshev.T_real_cos`!
  have hcos_eq : Real.cos ((n : ℝ) * θ) = Real.cos ((n : ℝ) * φ) := by
    have h1 := Polynomial.Chebyshev.T_real_cos θ n
    have h2 := Polynomial.Chebyshev.T_real_cos φ n
    dsimp only [x] at hcos_φ
    rw [hcos_φ] at h2
    exact h1.symm.trans h2
  rw [hcos_eq]
  set u := φ / 2
  set t := (n : ℝ) * u
  have hu0 : 0 ≤ u := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hsin_u_sq : Real.sin u ^ 2 = (1 - x) / 2 := by
    have h1 := Real.cos_two_mul' u
    have h2 := Real.sin_sq_add_cos_sq u
    rw [show 2 * u = φ by dsimp only [u]; ring, hcos_φ] at h1
    linarith
  have hsin_u_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by dsimp only [u]; linarith)
  have hcos_nt : Real.cos ((n : ℝ) * φ) = 1 - 2 * Real.sin t ^ 2 := by
    rw [show (n : ℝ) * φ = 2 * t by dsimp only [t, u]; ring]
    have h1 := Real.cos_two_mul' t; have h2 := Real.sin_sq_add_cos_sq t; linarith
  rw [hcos_nt, div_le_iff₀ hden_pos]
  -- Algebraic equivalence with our NO-`cot` inequality in `s = sin^2 u` and `S = sin^2 t`!
  set s := Real.sin u ^ 2
  set S := Real.sin t ^ 2
  set m : ℝ := (n : ℝ) ^ 2
  have hm4 : 4 ≤ m := by dsimp only [m]; nlinarith
  have hx_eq : x = 1 - 2 * s := by linarith [hsin_u_sq]
  have hgoal_eq : (1 - 2 * S) * (m * (1 - x) + 3 * (1 + x)) - (-m * (1 - x) * (2 * x + 3) + 3 * (1 + x)) =
      4 * (m * s * (3 - 2 * s) - S * (3 + (m - 3) * s)) := by
    rw [hx_eq]; ring
  suffices hmain : S * (3 + (m - 3) * s) ≤ m * s * (3 - 2 * s) by linarith [hgoal_eq]
  -- Bound `t^2 ≤ 15 / 8` directly via `sin(√(15/8) / n) ≥ √(3 / (2 n^2)) ≥ sin u`!
  have hs_le : s ≤ 3 / (2 * m) := by
    rw [show s = (1 - x) / 2 from hsin_u_sq]
    have hm_pos : 0 < m := by linarith
    have h1 : 1 - x < 3 / m := by dsimp only [m]; linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    have h2 : (1 - x) * m < 3 := (lt_div_iff₀ hm_pos).mp h1
    linarith
  have ht2_le : t ^ 2 ≤ 15 / 8 := by
    set v := Real.sqrt (15 / 8) / (n : ℝ)
    have hv0 : 0 ≤ v := by positivity
    have hv_pi2 : v ≤ Real.pi / 2 := by
      have hsq : Real.sqrt (15 / 8) ≤ 1.4 := by
        calc Real.sqrt (15 / 8) ≤ Real.sqrt (1.4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 1.4 := Real.sqrt_sq (by norm_num)
      have hv_le : v ≤ 0.7 := by dsimp only [v]; rw [div_le_iff₀ (by linarith)]; linarith
      linarith [Real.pi_gt_three]
    have hsin_v_ge : Real.sin u ≤ Real.sin v := by
      have h1 : Real.sin u ≤ Real.sqrt (3 / (2 * m)) := by
        calc Real.sin u = Real.sqrt s := (Real.sqrt_sq hsin_u_nn).symm
          _ ≤ Real.sqrt (3 / (2 * m)) := Real.sqrt_le_sqrt hs_le
      have h2 : Real.sqrt (3 / (2 * m)) ≤ v - v ^ 3 / 6 := by
        have hvv : v - v ^ 3 / 6 = (Real.sqrt (15 / 8) / (n : ℝ)) * (1 - 5 / (16 * m)) := by
          dsimp only [v, m]
          have hsq : Real.sqrt (15 / 8) ^ 2 = 15 / 8 := Real.sq_sqrt (by norm_num)
          have : Real.sqrt (15 / 8) ^ 3 = (15 / 8) * Real.sqrt (15 / 8) := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq]
          rw [div_pow, this]; field_simp; ring
        rw [hvv]
        have hsq_le : (Real.sqrt (3 / (2 * m))) ^ 2 ≤ ((Real.sqrt (15 / 8) / (n : ℝ)) * (1 - 5 / (16 * m))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
          have hm_pos : 0 < m := by linarith
          have : 3 / (2 * m) = (12 / (8 * m)) := by ring
          rw [show (n : ℝ) ^ 2 = m by rfl]
          have h59 : (59 / 64 : ℝ) ≤ 1 - 5 / (16 * m) := by
            have : 5 / (16 * m) ≤ 5 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            linarith
          have h59sq : (59 / 64 : ℝ) ^ 2 ≤ (1 - 5 / (16 * m)) ^ 2 := sq_le_sq' (by linarith) h59
          have : (15 / 8 / m) * (59 / 64) ^ 2 ≥ 3 / (2 * m) := by
            rw [ge_iff_le, div_le_iff₀ (by positivity)]
            have : (15 / 8 / m) * (59 / 64) ^ 2 * (2 * m) = 15 / 4 * (59 / 64) ^ 2 := by field_simp; ring
            rw [this]; norm_num
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 15 / 8) hm_pos]
        have hrhs_nn : 0 ≤ (Real.sqrt (15 / 8) / (n : ℝ)) * (1 - 5 / (16 * m)) := by
          have : 5 / (16 * m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have : 0 ≤ 1 - 5 / (16 * m) := by linarith
          positivity
        nlinarith [Real.sqrt_nonneg (3 / (2 * m))]
      exact le_trans (le_trans h1 h2) (sin_ge_sub_cube hv0)
    have hu_le_v : u ≤ v := by
      have hu_pi2 : u ≤ Real.pi / 2 := by dsimp only [u]; linarith
      have h1 := Real.arcsin_le_arcsin hsin_v_ge
      rwa [Real.arcsin_sin (by linarith) hu_pi2, Real.arcsin_sin (by linarith) hv_pi2] at h1
    have ht_le : t ≤ Real.sqrt (15 / 8) := by
      dsimp only [t, v] at hu_le_v ⊢
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp hu_le_v
      linarith
    calc t ^ 2 ≤ Real.sqrt (15 / 8) ^ 2 := sq_le_sq' (by linarith) ht_le
      _ = 15 / 8 := Real.sq_sqrt (by norm_num)
  -- Now plug in `S ≤ S_hi = t^2 - t^4/3 + 2 t^6/45` and `s ≥ s_lo = (u - u^3/6)^2`!
  set x0 := t ^ 2
  have hx0_nn : 0 ≤ x0 := sq_nonneg t
  have hx0_le : x0 ≤ 15 / 8 := ht2_le
  set S_hi := x0 - x0 ^ 2 / 3 + 2 * x0 ^ 3 / 45
  set s_lo := (u - u ^ 3 / 6) ^ 2
  have hS_le : S ≤ S_hi := by
    have := sin_sq_le_poly ht0
    dsimp only [S, S_hi, x0]
    have h4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
    have h6 : (t ^ 2) ^ 3 = t ^ 6 := by ring
    rw [h4, h6]; exact this
  have hs_ge : s_lo ≤ s := by
    have hu_le1 : u ^ 2 ≤ 15 / 32 := by
      have hu2_eq' : u ^ 2 = x0 / m := by
        dsimp only [x0, t, m]
        rw [mul_pow]
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp
      rw [hu2_eq', div_le_iff₀ (by linarith)]
      linarith
    have hlin_nn : 0 ≤ u - u ^ 3 / 6 := by
      have : u ^ 3 = u * u ^ 2 := by ring
      have hmul : u * u ^ 2 ≤ u * (15 / 32) := mul_le_mul_of_nonneg_left hu_le1 hu0
      linarith
    exact sq_le_sq' (by linarith [hsin_u_nn]) (sin_ge_sub_cube hu0)
  -- Monotonicity of `f(s, S) = m * s * (3 - 2*s) - S * (3 + (m - 3) * s)`:
  -- Increasing in `s` on `[0, 3/(2m)]` and decreasing in `S`!
  have hf_mono : m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo) ≤
      m * s * (3 - 2 * s) - S * (3 + (m - 3) * s) := by
    have hS_le1 : S ≤ 1 := Real.sin_sq_le_one t
    have hs_lo_nn : 0 ≤ s_lo := sq_nonneg _
    have hstep1 : m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo) ≤
        m * s_lo * (3 - 2 * s_lo) - S * (3 + (m - 3) * s_lo) := by
      have hfac : 0 ≤ 3 + (m - 3) * s_lo := by
        have : 0 ≤ (m - 3) * s_lo := mul_nonneg (by linarith) hs_lo_nn
        linarith
      have hmul : S * (3 + (m - 3) * s_lo) ≤ S_hi * (3 + (m - 3) * s_lo) :=
        mul_le_mul_of_nonneg_right hS_le hfac
      linarith
    have hstep2 : m * s_lo * (3 - 2 * s_lo) - S * (3 + (m - 3) * s_lo) ≤
        m * s * (3 - 2 * s) - S * (3 + (m - 3) * s) := by
      have hdiff : (m * s * (3 - 2 * s) - S * (3 + (m - 3) * s)) -
          (m * s_lo * (3 - 2 * s_lo) - S * (3 + (m - 3) * s_lo)) =
          (s - s_lo) * (3 * m - 2 * m * (s + s_lo) - (m - 3) * S) := by ring
      have h1 : m * s ≤ 3 / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp hs_le
        linarith
      have h2 : m * s_lo ≤ m * s := mul_le_mul_of_nonneg_left hs_ge (by linarith)
      have hsum_le : m * (s + s_lo) ≤ 3 := by linarith
      have hS_bound : (m - 3) * S ≤ m - 3 := by
        calc (m - 3) * S ≤ (m - 3) * 1 := mul_le_mul_of_nonneg_left hS_le1 (by linarith)
          _ = m - 3 := mul_one _
      have hfac : 0 ≤ 3 * m - 2 * m * (s + s_lo) - (m - 3) * S := by linarith
      have hprod : 0 ≤ (s - s_lo) * (3 * m - 2 * m * (s + s_lo) - (m - 3) * S) :=
        mul_nonneg (by linarith) hfac
      linarith
    linarith
  -- Finally prove `0 ≤ m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo)` via our exact positive shifted-`d` polynomial!
  suffices hpoly : 0 ≤ m * s_lo * (3 - 2 * s_lo) - S_hi * (3 + (m - 3) * s_lo) by linarith
  have hu2_eq : u ^ 2 = x0 / m := by
    dsimp only [x0, t, m]
    rw [mul_pow]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hs_lo_eq : s_lo = x0 / m - x0 ^ 2 / (3 * m ^ 2) + x0 ^ 3 / (36 * m ^ 3) := by
    dsimp only [s_lo]
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    have h6 : u ^ 6 = (u ^ 2) ^ 3 := by ring
    have : (u - u ^ 3 / 6) ^ 2 = u ^ 2 - u ^ 4 / 3 + u ^ 6 / 36 := by ring
    rw [this, h4, h6, hu2_eq]; field_simp
  rw [hs_lo_eq]
  exact chebyshev_poly_nonneg hm4 hx0_nn hx0_le

end WangMod3b

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1_H2_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x hr0 hr1 hx; exact WangMod3b.leRDerivative1 hr0 hr1 hx
  · intro n r hn hr0 hr1; exact WangMod3b.leRRational1 hn hr0 hr1
  · intro n hn θ; exact WangMod3b.leIneqChebyshev n hn θ
