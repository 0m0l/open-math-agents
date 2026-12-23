import OMAStatements.S_mo_401447
import Mathlib.Data.Finset.Slice
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

open Filter FormalMultilinearSeries
open scoped ENNReal Topology

namespace OMA.P_mo_401447

open OMA.S_mo_401447

private theorem prime_reflect (x : ℝ) : primeLog (1 - x) = primeLog x := by
  unfold primeLog primeXi
  push_cast
  rw [completedRiemannZeta₀_one_sub]
  congr 2
  ring

private theorem integer_reflect (x : ℝ) : integerLog (-x) = integerLog x := by
  unfold integerLog
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg (neg_ne_zero.mpr hx), if_neg hx, neg_div, Real.sinh_neg, mul_neg,
      neg_div_neg_eq]

private theorem reflected_deriv {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ x, f (c - x) = f x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f x = (-1 : ℝ) ^ n * iteratedDeriv n f (c - x) := by
  have heq : (fun y ↦ f (c - y)) = f := funext h
  simpa [heq, smul_eq_mul] using
    congrFun (iteratedDeriv_comp_const_sub (n := n) (f := f) (s := c)) x

private theorem deriv_coefficient {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x : ℝ} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p x r) (n : ℕ) :
    iteratedDeriv n f x = (n.factorial : ℝ) * p.coeff n := by
  have hd := h.factorial_smul (1 : ℝ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at hd
  change n.factorial • p.coeff n = (∏ i : Fin n, (1 : ℝ)) • iteratedDeriv n f x at hd
  simpa only [Finset.prod_const_one, one_smul, nsmul_eq_mul] using hd.symm

private theorem card_subsets (n l : ℕ) :
    Fintype.card {u : Finset (Fin n) // u.card = l} = n.choose l := by
  classical
  have h := Fintype.card_coe (Finset.powersetCard l (Finset.univ : Finset (Fin n)))
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  simpa only [Finset.mem_powersetCard_univ] using h

private theorem change_coefficient (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (hr : 1 < p.radius) (j : ℕ) :
    HasSum (fun l : ℕ ↦ ((j + l).choose j : ℝ) * p.coeff (j + l))
      ((p.changeOrigin 1).coeff j) := by
  have h := (p.hasFPowerSeriesOnBall_changeOrigin j hr.pos).hasSum
    (y := (1 : ℝ)) (by simpa [Metric.mem_eball] using hr)
  simp only [zero_add] at h
  have hh := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ) ℝ
    (fun _ ↦ (1 : ℝ))).hasSum h
  change HasSum (fun l ↦ p.changeOriginSeries j l (fun _ ↦ 1) (fun _ ↦ 1))
    ((p.changeOrigin 1).coeff j) at hh
  have hterm (l : ℕ) : p.changeOriginSeries j l (fun _ ↦ 1) (fun _ ↦ 1) =
      ((j + l).choose j : ℝ) * p.coeff (j + l) := by
    simp only [changeOriginSeries, sum_apply,
      changeOriginSeriesTerm_apply, Finset.piecewise_same]
    change (∑ _ : {u : Finset (Fin (j + l)) // u.card = l}, p.coeff (j + l)) = _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_subsets]
    rw [Nat.choose_symm_of_eq_add (Nat.add_comm j l)]
  simpa only [hterm] using hh

private theorem first_value {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (logSeries a) 0 r) (hr : 1 < r) :
    valueSum a = -f 1 := by
  have hsum := h.hasSum (y := (1 : ℝ)) (by simpa [Metric.mem_eball] using hr)
  simp only [zero_add] at hsum
  change HasSum (fun n ↦ (logSeries a).coeff n) (f 1) at hsum
  simp only [logSeries, coeff_ofScalars] at hsum
  have ht := hsum.summable.tsum_eq_zero_add
  rw [hsum.tsum_eq] at ht
  simp only [Nat.cast_zero, div_zero, zero_add, neg_div, tsum_neg] at ht
  simpa [valueSum] using congrArg Neg.neg ht.symm

private theorem shifted {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (logSeries a) 0 r) (hr : 1 < r) (j : ℕ) :
    HasSum (fun l : ℕ ↦ ((j + l).choose j : ℝ) * a (j + l + 1))
      (-iteratedDeriv (j + 1) f 1 / j.factorial) := by
  have hn : (‖(1 : ℝ)‖₊ : ℝ≥0∞) < r := by simpa using hr
  have hder := deriv_coefficient (h.changeOrigin hn) (j + 1)
  simp only [zero_add] at hder
  have hs := (change_coefficient (logSeries a) (hr.trans_le h.r_le) (j + 1)).mul_left
    (-(j + 1 : ℕ) : ℝ)
  have hseq (l : ℕ) : ((j + l).choose j : ℝ) * a (j + l + 1) =
      -(j + 1 : ℕ) * (((j + 1 + l).choose (j + 1) : ℝ) *
        (logSeries a).coeff (j + 1 + l)) := by
    have hcast : (0 : ℝ) < ((j + l + 1 : ℕ) : ℝ) := by positivity
    have hc := Nat.choose_succ_right_eq (j + l + 1) j
    rw [show j + l + 1 - j = l + 1 by omega] at hc
    have hc' := Nat.choose_mul_succ_eq (j + l) j
    rw [show j + l + 1 - j = l + 1 by omega] at hc'
    have he : (j + l + 1).choose (j + 1) * (j + 1) =
        (j + l).choose j * (j + l + 1) := hc.trans hc'.symm
    have he' : ((j + l + 1).choose (j + 1) : ℝ) * (↑j + 1) =
        ((j + l).choose j : ℝ) * (↑j + ↑l + 1) := by exact_mod_cast he
    simp only [logSeries, coeff_ofScalars, Nat.cast_add, Nat.cast_one] at *
    rw [show j + 1 + l = j + l + 1 by omega]
    field_simp
    linear_combination -a (j + l + 1) * he'
  have hval : -iteratedDeriv (j + 1) f 1 / (j.factorial : ℝ) =
      -(j + 1 : ℕ) * ((logSeries a).changeOrigin 1).coeff (j + 1) := by
    rw [hder, Nat.factorial_succ]
    push_cast
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hval]
  simpa only [hseq] using hs

private theorem original_coeff {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (logSeries a) 0 r) (j : ℕ) :
    iteratedDeriv (j + 1) f 0 = -(j.factorial : ℝ) * a (j + 1) := by
  rw [deriv_coefficient h, logSeries, coeff_ofScalars, Nat.factorial_succ]
  push_cast
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  field_simp

private theorem normalized_at_positive {x : ℝ} (hx : 0 < x) :
    normalizedLog x = Real.log (Real.exp x - 1) - Real.log x := by
  have he : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hex : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos : 0 < Real.exp x - 1 := by
    simpa using sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hfactor : 2 * Real.sinh (x / 2) / x =
      (Real.exp x - 1) / (Real.exp (x / 2) * x) := by
    rw [Real.sinh_eq, Real.exp_neg, hex]
    field_simp
  rw [normalizedLog, integerLog, if_neg hx.ne', hfactor,
    Real.log_div hpos.ne' (mul_ne_zero he hx.ne'), Real.log_mul he hx.ne', Real.log_exp]
  ring

private theorem normalized_deriv {x : ℝ} (hx : 0 < x) :
    deriv normalizedLog x = normalizedSlope x := by
  have he : Real.exp x - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have hd := (((Real.hasDerivAt_exp x).sub_const 1).log he).sub
    (Real.hasDerivAt_log hx.ne')
  change HasDerivAt (fun y ↦ Real.log (Real.exp y - 1) - Real.log y) _ _ at hd
  have hn : normalizedLog =ᶠ[𝓝 x] (fun y ↦ Real.log (Real.exp y - 1) - Real.log y) :=
    (eventually_gt_nhds hx).mono fun _ hy ↦ normalized_at_positive hy
  rw [hn.deriv_eq, hd.deriv, normalizedSlope]
  field_simp
  ring

private theorem normalized_iters (j : ℕ) :
    iteratedDeriv (j + 1) normalizedLog 1 = iteratedDeriv j normalizedSlope 1 := by
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  exact (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).mono
    fun _ hx ↦ normalized_deriv hx

private theorem height_pos (n : ℕ) : 0 < integerHeight n := by
  unfold integerHeight
  positivity

private theorem integer_odd (k : ℕ) (hk : Odd k) : integerPower k = 0 := by
  simp [integerPower, inv_neg, hk.neg_pow]

private theorem pair_even (m n : ℕ) :
    (integerZero n)⁻¹ ^ (2 * m) + (-integerZero n)⁻¹ ^ (2 * m) =
      ((2 * (-1 : ℝ) ^ m / (integerHeight n) ^ (2 * m) : ℝ) : ℂ) := by
  have he : Even (2 * m) := even_two.mul_right _
  have hi : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
    rw [pow_mul, Complex.I_sq]
  push_cast
  have hminus : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
    rw [← inv_pow]
    simp
  rw [inv_neg, he.neg_pow, ← two_mul, integerZero, mul_inv, mul_pow]
  simp only [inv_pow, hi, hminus]
  ring

private theorem special_one : specialValue 1 = -1 / 2 := by
  norm_num [specialValue, riemannZeta_zero, Complex.Gamma_one]

private theorem special_even (m : ℕ) (hm : 0 < m) :
    specialValue (2 * m) = integerPower (2 * m) := by
  have h := riemannZeta_one_sub (s := ((2 * m : ℕ) : ℂ))
    (fun n ↦ by
      intro hn
      have hr := congrArg Complex.re hn
      norm_num at hr
      have hp : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
      have hn : (0 : ℝ) ≤ n := by positivity
      push_cast at hp
      linarith)
    (by exact_mod_cast (show 2 * m ≠ 1 by omega))
  have hg : Complex.Gamma ((2 * m : ℕ) : ℂ) ≠ 0 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * m ≠ 0 by omega)
    rw [hl, Nat.cast_succ, Complex.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_ne_zero l
  have hc : Complex.cos (Real.pi * ((2 * m : ℕ) : ℂ) / 2) = (-1 : ℂ) ^ m := by
    rw [show (Real.pi : ℂ) * ((2 * m : ℕ) : ℂ) / 2 = ((m * Real.pi : ℝ) : ℂ) by
      push_cast
      ring, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  rw [Complex.cpow_neg, Complex.cpow_natCast, hc] at h
  have hre : 1 < (((2 * m : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < 2 * m by omega)
  rw [specialValue, h, integerPower, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  simp only [Complex.cpow_natCast]
  have hfactor (n : ℕ) :
      (integerZero n)⁻¹ ^ (2 * m) + (-integerZero n)⁻¹ ^ (2 * m) =
        (2 * (((2 : ℂ) * Real.pi) ^ (2 * m))⁻¹ * (-1 : ℂ) ^ m) *
          (1 / (n + 1 : ℂ) ^ (2 * m)) := by
    rw [pair_even]
    push_cast [integerHeight, mul_pow]
    ring
  rw [tsum_congr hfactor, tsum_mul_left]
  field_simp

private theorem special_agrees (k : ℕ) (hk : 2 ≤ k) : specialValue k = integerPower k := by
  rcases Nat.even_or_odd k with h | h
  · obtain ⟨m, rfl⟩ := h
    rw [← two_mul] at hk ⊢
    exact special_even m (by omega)
  · rw [integer_odd k h, specialValue]
    obtain ⟨m, rfl⟩ := h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [show 1 - ((2 * (l + 1) + 1 : ℕ) : ℂ) = -2 * (l + 1) by push_cast; ring,
      riemannZeta_neg_two_mul_nat_add_one, zero_div]

/-- Terms of the ordinary logarithm series for the real factor of each zero pair. -/
private noncomputable def logTerm (x : ℝ) (m n : ℕ) : ℝ :=
  - (-(x / integerHeight n) ^ 2) ^ (m + 1) / (m + 1 : ℕ)

private theorem height_bound (n : ℕ) : 4 * (n + 1 : ℝ) ≤ integerHeight n := by
  unfold integerHeight
  have := Real.pi_gt_three
  gcongr
  linarith

private theorem ratio_bound {x : ℝ} (hx : |x| ≤ 2) (n : ℕ) :
    |x / integerHeight n| ≤ 1 / (2 * (n + 1 : ℝ)) := by
  rw [abs_div, abs_of_pos (height_pos n)]
  calc
    _ ≤ 2 / (4 * (n + 1 : ℝ)) := by
      gcongr
      exact height_bound n
    _ = _ := by field_simp; norm_num

private theorem summable_log_matrix {x : ℝ} (hx : |x| ≤ 2) :
    Summable (fun p : ℕ × ℕ ↦ ‖logTerm x p.1 p.2‖) := by
  have hn : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) := by
    simpa using summable_pow_div_add (1 : ℝ) 2 1 Nat.one_lt_two
  have hm : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  refine (hm.mul_of_nonneg hn (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) ?_
  rintro ⟨m, n⟩
  have ha : 1 ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq := ratio_bound hx n
  have hq1 : |x / integerHeight n| ≤ 1 / 2 := hq.trans (by gcongr; linarith)
  have hq2 : |x / integerHeight n| ≤ 1 / (n + 1 : ℝ) := hq.trans (by gcongr; linarith)
  have hden : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hsq : |x / integerHeight n| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  rw [logTerm, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_neg, abs_pow, Nat.abs_cast,
    pow_succ]
  change (|x / integerHeight n| ^ 2) ^ m * |x / integerHeight n| ^ 2 / ↑(m + 1) ≤ _
  calc
    _ ≤ (|x / integerHeight n| ^ 2) ^ m * |x / integerHeight n| ^ 2 :=
      div_le_self (by positivity) hden
    _ ≤ (1 / 2 : ℝ) ^ m * (1 / (n + 1 : ℝ)) ^ 2 := by
      gcongr
      exact hsq.trans (by norm_num)
    _ = _ := by simp only [div_pow, one_pow]

private theorem hasSum_logTerm {x : ℝ} (hx : |x| ≤ 2) (n : ℕ) :
    HasSum (fun m ↦ logTerm x m n) (Real.log (1 + (x / integerHeight n) ^ 2)) := by
  have hq : |x / integerHeight n| ≤ 1 / 2 := (ratio_bound hx n).trans (by
    have : 1 ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    gcongr
    linarith)
  have hd : |-(x / integerHeight n) ^ 2| < 1 := by
    rw [abs_neg, abs_pow]
    nlinarith [abs_nonneg (x / integerHeight n)]
  simpa [logTerm, sub_neg_eq_add, neg_div] using
    (Real.hasSum_pow_div_log_of_abs_lt_one hd).neg

private theorem integer_log_product (x : ℝ)
    (hs : Summable (fun n ↦ Real.log (1 + (x / integerHeight n) ^ 2))) :
    (∑' n : ℕ, Real.log (1 + (x / integerHeight n) ^ 2)) = integerLog x := by
  by_cases hx : x = 0
  · simp [hx, integerLog]
  let z : ℂ := ((x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (by
    exact_mod_cast (div_ne_zero hx (by positivity : (2 * Real.pi : ℝ) ≠ 0))) Complex.I_ne_zero
  have hπ : (Real.pi : ℂ) * z = ((x / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_euler_sin_prod' hz)
  have hmain : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
      (1 + (x / integerHeight n) ^ 2)) atTop (𝓝 (2 * Real.sinh (x / 2) / x)) := by
    convert hlim using 1
    · funext N
      rw [Function.comp_apply, ← Complex.ofReal_re (∏ n ∈ Finset.range N,
        (1 + (x / integerHeight n) ^ 2))]
      congr 1
      push_cast
      apply Finset.prod_congr rfl
      intro n _
      simp only [sineTerm, z, mul_pow, Complex.I_sq]
      push_cast [integerHeight]
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      field_simp
    · rw [hπ, Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero,
        ← Complex.ofReal_sinh, ← Complex.ofReal_div, Complex.ofReal_re]
      ring
  have hp := Real.hasProd_of_hasSum_log (fun n ↦ by positivity :
    ∀ n : ℕ, 0 < 1 + (x / integerHeight n) ^ 2) hs.hasSum
  have he := tendsto_nhds_unique (hp.tendsto_prod_nat) hmain
  rw [integerLog, if_neg hx, ← he, Real.log_exp]

private theorem even_coeff (x : ℝ) (m : ℕ) :
    -integerCoeff (2 * (m + 1)) / (2 * (m + 1 : ℕ) : ℕ) * x ^ (2 * (m + 1)) =
      ∑' n : ℕ, logTerm x m n := by
  have h (n : ℕ) :
      (integerZero n)⁻¹ ^ (2 * (m + 1)) + (-integerZero n)⁻¹ ^ (2 * (m + 1)) =
        ((2 * (-1 : ℝ) ^ (m + 1) / integerHeight n ^ (2 * (m + 1)) : ℝ) : ℂ) :=
    pair_even (m + 1) n
  rw [integerCoeff, integerPower, tsum_congr h, ← Complex.ofReal_tsum, Complex.ofReal_re]
  set a : ℕ → ℝ := fun n ↦ 2 * (-1) ^ (m + 1) / integerHeight n ^ (2 * (m + 1))
  have hh : (-(∑' n, a n) / (2 * (m + 1 : ℕ) : ℕ) * x ^ (2 * (m + 1))) =
      (-x ^ (2 * (m + 1)) / (2 * (m + 1 : ℕ) : ℕ)) * (∑' n, a n) := by ring
  rw [hh, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hpow : ((x / integerHeight n) ^ 2) ^ (m + 1) =
      x ^ (2 * (m + 1)) / integerHeight n ^ (2 * (m + 1)) := by
    rw [← pow_mul, div_pow]
  rw [logTerm, neg_pow, hpow]
  simp only [a, Nat.cast_mul, Nat.cast_two]
  ring

private theorem integer_hasSum {x : ℝ} (hx : |x| ≤ 2) :
    HasSum (fun k : ℕ ↦ -integerCoeff k / (k : ℝ) * x ^ k) (integerLog x) := by
  let f : ℕ → ℝ := fun k ↦ -integerCoeff k / (k : ℝ) * x ^ k
  change HasSum f _
  have hM := (summable_log_matrix hx).of_norm
  have hF : HasSum (fun m ↦ f (2 * (m + 1)))
      (∑' n : ℕ, Real.log (1 + (x / integerHeight n) ^ 2)) := by
    have he : (fun m ↦ f (2 * (m + 1))) = fun m ↦ ∑' n : ℕ, logTerm x m n :=
      funext (even_coeff x)
    rw [he]
    have hswap : (∑' m : ℕ, ∑' n : ℕ, logTerm x m n) =
        ∑' n : ℕ, Real.log (1 + (x / integerHeight n) ^ 2) :=
      hM.prod_symm.tsum_comm.trans (tsum_congr fun n ↦ (hasSum_logTerm hx n).tsum_eq)
    exact hswap ▸ hM.prod.hasSum
  have hs : Summable (fun n ↦ Real.log (1 + (x / integerHeight n) ^ 2)) :=
    hM.prod_symm.prod.congr fun n ↦ (hasSum_logTerm hx n).tsum_eq
  have hE : HasSum (fun m ↦ f (2 * m)) (integerLog x) := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
    rwa [← integer_log_product x hs]
  have hO : HasSum (fun m ↦ f (2 * m + 1)) 0 := by
    have hz (m : ℕ) : f (2 * m + 1) = 0 := by
      simp [f, integerCoeff, integer_odd _ (⟨m, rfl⟩ : Odd (2 * m + 1))]
    simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  simpa using hE.even_add_odd hO

private theorem integer_expansion :
    HasFPowerSeriesOnBall integerLog (logSeries integerCoeff) 0 2 := by
  refine ⟨?_, by norm_num, ?_⟩
  · have h := (integer_hasSum (x := 2) (by norm_num)).summable.norm
    have hh := (logSeries integerCoeff).le_radius_of_summable (r := 2) (by
      simpa [logSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul] using h)
    simpa using hh
  · intro x hx
    have h : |x| ≤ 2 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mp
        (by simpa [Real.norm_eq_abs] using hx) |>.le
    simpa only [logSeries, ofScalars_apply_eq, smul_eq_mul, zero_add] using integer_hasSum h

private theorem normalized_expansion :
    HasFPowerSeriesOnBall normalizedLog (logSeries normalizedCoeff) 0 2 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun k ↦ if k = 1 then (1 / 2 : ℝ) else 0)
  have h : HasFPowerSeriesOnBall (fun x : ℝ ↦ x / 2) p 0 2 := by
    refine ⟨?_, by norm_num, ?_⟩
    · have hp : p.radius = ⊤ := by
        apply p.radius_eq_top_of_forall_image_add_eq_zero 2
        intro m
        simp [p, show m + 2 ≠ 1 by omega]
      rw [hp]
      exact le_top
    · intro x _
      rw [zero_add]
      have he : (fun k : ℕ ↦ p k (fun _ ↦ x)) =
          (fun k : ℕ ↦ if k = 1 then x / 2 else 0) := by
        funext k
        simp only [p, ofScalars_apply_eq, smul_eq_mul]
        split_ifs with hk
        · subst k
          ring
        · simp
      rw [he]
      exact hasSum_ite_eq 1 (x / 2)
  have he : logSeries integerCoeff + p = logSeries normalizedCoeff := by
    rw [logSeries, ← ofScalars_add]
    unfold logSeries
    congr 1
    funext k
    change -integerCoeff k / (k : ℝ) + (if k = 1 then (1 / 2 : ℝ) else 0) = _
    rcases k with _ | _ | k
    · simp
    · norm_num [integerCoeff, normalizedCoeff, special_one, integer_odd 1 (by decide)]
    · simp only [if_neg (by omega : k + 1 + 1 ≠ 1), add_zero,
        normalizedCoeff, integerCoeff, special_agrees _ (by omega : 2 ≤ k + 1 + 1)]
  exact he ▸ integer_expansion.add h

private noncomputable def reciprocalExp (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

private noncomputable def stirlingPoly (j : ℕ) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1),
    (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * u ^ (l + 1)

private theorem stirlingPoly_succ (j : ℕ) (u : ℝ) :
    stirlingPoly (j + 1) u = ∑ l ∈ Finset.range (j + 1),
      (l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
        (l + 1 : ℝ) * (u ^ (l + 1) + u ^ (l + 2)) := by
  let A : ℕ → ℝ := fun l ↦ (l.factorial : ℝ) *
    (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * (l + 1 : ℝ) * u ^ (l + 1)
  let B : ℕ → ℝ := fun l ↦ (l.factorial : ℝ) *
    (Nat.stirlingSecond (j + 1) l : ℝ) * u ^ (l + 1)
  have hA : (∑ l ∈ Finset.range (j + 2), A l) =
      ∑ l ∈ Finset.range (j + 1), A l := by
    rw [Finset.sum_range_succ]
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (j + 1))]
  have hB : (∑ l ∈ Finset.range (j + 2), B l) =
      ∑ l ∈ Finset.range (j + 1), B (l + 1) := by
    rw [Finset.sum_range_succ']
    simp [B, Nat.stirlingSecond_succ_zero]
  calc
    stirlingPoly (j + 1) u = ∑ l ∈ Finset.range (j + 2), (A l + B l) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [A, B, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    _ = (∑ l ∈ Finset.range (j + 1), A l) + ∑ l ∈ Finset.range (j + 1), B (l + 1) := by
      rw [Finset.sum_add_distrib, hA, hB]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      simp only [A, B, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem hasDerivAt_reciprocalExp {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalExp (-(reciprocalExp x + (reciprocalExp x) ^ 2)) x := by
  have h : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  apply (((hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_exp x).sub_const 1) h)).congr_deriv
  dsimp [reciprocalExp]
  field_simp
  ring

private theorem iterated_reciprocalExp (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j reciprocalExp x = (-1 : ℝ) ^ j * stirlingPoly j (reciprocalExp x) := by
  induction j generalizing x with
  | zero => simp [stirlingPoly, Nat.stirlingSecond_self]
  | succ j ih =>
    have he : iteratedDeriv j reciprocalExp =ᶠ[𝓝 x]
        fun y ↦ (-1 : ℝ) ^ j * stirlingPoly j (reciprocalExp y) :=
      (eventually_gt_nhds hx).mono fun y hy ↦ ih hy
    have hterm (l : ℕ) :
        HasDerivAt (fun y ↦ (l.factorial : ℝ) *
          (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) * (reciprocalExp y) ^ (l + 1))
          (-((l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ) *
            (l + 1 : ℝ) * ((reciprocalExp x) ^ (l + 1) + (reciprocalExp x) ^ (l + 2)))) x := by
      apply (((hasDerivAt_reciprocalExp hx).pow (l + 1)).const_mul
        ((l.factorial : ℝ) * (Nat.stirlingSecond (j + 1) (l + 1) : ℝ))).congr_deriv
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have hd := (HasDerivAt.fun_sum (u := Finset.range (j + 1))
      (fun l _ ↦ hterm l)).const_mul ((-1 : ℝ) ^ j)
    rw [iteratedDeriv_succ, he.deriv_eq]
    change deriv (fun y ↦ (-1 : ℝ) ^ j * stirlingPoly j (reciprocalExp y)) x = _
    rw [show deriv (fun y ↦ (-1 : ℝ) ^ j * stirlingPoly j (reciprocalExp y)) x = _ from
      hd.deriv, Finset.sum_neg_distrib, pow_succ, stirlingPoly_succ]
    ring

private theorem iterated_inv (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ ↦ 1 / y) x =
      (-1 : ℝ) ^ j * (j.factorial : ℝ) * x⁻¹ ^ (j + 1) := by
  induction j generalizing x with
  | zero => simp [one_div]
  | succ j ih =>
    have he : iteratedDeriv j (fun y : ℝ ↦ 1 / y) =ᶠ[𝓝 x]
        fun y ↦ (-1 : ℝ) ^ j * (j.factorial : ℝ) * y⁻¹ ^ (j + 1) :=
      (eventually_gt_nhds hx).mono fun y hy ↦ ih hy
    have hd := ((((hasDerivAt_id x).inv hx.ne').pow (j + 1)).const_mul
      ((-1 : ℝ) ^ j * (j.factorial : ℝ))).deriv
    change deriv (fun y : ℝ ↦ (-1 : ℝ) ^ j * (j.factorial : ℝ) * y⁻¹ ^ (j + 1)) x =
      (-1 : ℝ) ^ j * (j.factorial : ℝ) * (↑(j + 1) * x⁻¹ ^ (j + 1 - 1) *
        (-(1 : ℝ) / x ^ 2)) at hd
    rw [iteratedDeriv_succ, he.deriv_eq, hd]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv, pow_succ]
    ring

private theorem normalized_stirling (j : ℕ) (hj : 0 < j) :
    (-1 : ℝ) ^ j * iteratedDeriv j normalizedSlope 1 / (j.factorial : ℝ) = stirlingValue j := by
  have hone : (0 : ℝ) < 1 := by norm_num
  have he : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hone)).ne'
  have h1 : ContDiffAt ℝ j (fun x ↦ 1 + reciprocalExp x) 1 := by
    unfold reciprocalExp
    fun_prop (disch := exact he)
  have h2 : ContDiffAt ℝ j (fun x : ℝ ↦ 1 / x) 1 := by fun_prop (disch := norm_num)
  have hd := iteratedDeriv_sub h1 h2
  change iteratedDeriv j (fun x ↦ (1 + reciprocalExp x) - 1 / x) 1 = _ at hd
  change (-1 : ℝ) ^ j * iteratedDeriv j (fun x ↦ (1 + reciprocalExp x) - 1 / x) 1 /
    (j.factorial : ℝ) = _
  rw [hd, iteratedDeriv_const_add hj 1, iterated_reciprocalExp j hone, iterated_inv j hone]
  have hs : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  simp only [inv_one, one_pow, mul_one, mul_sub, ← mul_assoc, hs, one_mul]
  unfold stirlingValue
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [sub_div, div_self hf]
  change _ - 1 = -1 + stirlingPoly j (reciprocalExp 1) / (j.factorial : ℝ)
  ring

end OMA.P_mo_401447

open OMA.S_mo_401447 OMA.P_mo_401447 in
theorem OMA.solution : type_of% @OMA.S_mo_401447.main := by
  intro ρ r hr hp
  let σ := primePower ρ
  let τ := integerCoeff
  let υ := normalizedCoeff
  have hs : (1 : ℝ≥0∞) < 2 := by norm_num
  have hi := integer_expansion
  have hb := normalized_expansion
  have hpzero : primeLog 1 = 0 := by norm_num [primeLog, primeXi]
  have hbval := normalized_at_positive (by norm_num : (0 : ℝ) < 1)
  rw [Real.log_one, sub_zero] at hbval
  have hbder : deriv normalizedLog 1 = 1 / (Real.exp 1 - 1) := by
    rw [normalized_deriv (by norm_num : (0 : ℝ) < 1), normalizedSlope, div_one]
    ring
  have tauOne : τ 1 = 0 := by simp [τ, integerCoeff, integer_odd 1 (by decide)]
  have upsFirst : υ 1 = -1 / 2 := by norm_num [υ, normalizedCoeff, special_one]
  have same (j : ℕ) : υ (j + 2) = τ (j + 2) := by
    simp [υ, τ, normalizedCoeff, integerCoeff, special_agrees _ (by omega : 2 ≤ j + 2)]
  have primeRec (j : ℕ) : σ (j + 1) = (-1 : ℝ) ^ (j + 1) * binomialSum σ j := by
    have hd := reflected_deriv prime_reflect (j + 1) 0
    rw [sub_zero, original_coeff hp] at hd
    rw [binomialSum, (shifted hp hr j).tsum_eq]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination -hd
  have hnormalizedFirst : -binomialSum normalizedCoeff 0 = 1 / (Real.exp 1 - 1) := by
    rw [binomialSum, (shifted hb hs 0).tsum_eq]
    simpa [iteratedDeriv_one] using hbder
  refine ⟨prime_reflect, integer_reflect, hi, hb, ⟨?_, ?_, primeRec⟩,
    ⟨integer_odd, special_one, fun j ↦ special_agrees _ (by omega)⟩, ⟨?_, hnormalizedFirst, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [first_value hp hr, hpzero, neg_zero]
  · simpa using primeRec 0
  · rw [first_value hb hs, hbval]
  · intro j
    by_cases hj : j = 0
    · subst j
      norm_num [stirlingValue, Nat.stirlingSecond_self, hnormalizedFirst]
    · rw [if_neg hj, add_zero, binomialSum, (shifted hb hs j).tsum_eq, normalized_iters,
        ← normalized_stirling j (Nat.pos_of_ne_zero hj), pow_succ]
      ring
  · rw [first_value hi hs]
    have hadd : normalizedLog 1 = integerLog 1 + (1 : ℝ) / 2 := rfl
    linarith [hbval, hadd]
  · intro j
    by_cases hj : j = 0
    · subst j
      have he (l : ℕ) :
          ((0 + l).choose 0 : ℝ) * τ (0 + l + 1) =
            ((0 + l).choose 0 : ℝ) * υ (0 + l + 1) + if l = 0 then 1 / 2 else 0 := by
        cases l with
        | zero => norm_num [tauOne, upsFirst]
        | succ l => simpa [Nat.succ_eq_add_one, Nat.add_assoc] using (same l).symm
      rw [binomialSum, tsum_congr he,
        (shifted hb hs 0).summable.tsum_add (hasSum_ite_eq (0 : ℕ) (1 / 2 : ℝ)).summable]
      simp [binomialSum, tsum_ite_eq]
    · rw [if_neg hj, add_zero]
      apply tsum_congr
      intro l
      have hn : j + l + 1 = j + l - 1 + 2 := by omega
      change _ * τ (j + l + 1) = _ * υ (j + l + 1)
      rw [hn, same]
