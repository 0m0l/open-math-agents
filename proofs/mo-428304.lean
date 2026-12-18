import OMAStatements.S_mo_428304

open OMA.S_mo_428304 Polynomial Filter Set
open scoped Topology ContDiff

private theorem den_ne (u : ℝ) (h : |u| < 1) : den.eval u ≠ 0 := by
  have h₁ := abs_lt.mp h
  have hleft : 0 < 1 - u := by linarith [h₁.2]
  have hright : 0 < 1 + u := by linarith [h₁.1]
  have h₂ : 0 < 1 - u ^ 2 := by nlinarith only [mul_pos hleft hright]
  simpa [den] using pow_ne_zero 2 h₂.ne'

private theorem kernel_ode (x y u : ℝ) (h : |u| < 1) :
    den.eval u * deriv (kernel x y) u = (num x y).eval u * kernel x y u := by
  have hu := abs_lt.mp h
  have ha : 1 + u ≠ 0 := by linarith [hu.1]
  have hb : 1 - u ^ 2 ≠ 0 := by
    have he := den_ne u h
    simp [den] at he
    exact he
  have ht : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  have h₁ := (ht.pow 2).const_sub (1 : ℝ)
  have h₂ := ht.const_add (1 : ℝ)
  have hp := (((h₁.log hb).const_mul (-(1 / 2 : ℝ))).add
    ((((ht.const_mul (2 : ℝ)).mul_const x).mul_const y).div h₂ ha)).sub
    (((ht.pow 2).mul_const ((x - y) ^ 2)).div h₁ hb)
  rw [show deriv (kernel x y) u = _ from hp.exp.deriv]
  simp only [den, num, eval_sub, eval_add, eval_pow, eval_mul, eval_one, eval_X, eval_C]
  change (1 - u ^ 2) ^ 2 * (kernel x y u * _) = _
  rw [mul_comm (kernel x y u), ← mul_assoc]
  congr 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  (field_simp [ha, hb]; ring)

private theorem kernel_smooth (x y u : ℝ) (h : |u| < 1) : ContDiffAt ℝ ∞ (kernel x y) u := by
  have hu := abs_lt.mp h
  have ha : 1 + u ≠ 0 := by linarith [hu.1]
  have hb : 1 - u ^ 2 ≠ 0 := by
    have he := den_ne u h
    simp [den] at he
    exact he
  unfold kernel
  fun_prop (disch := assumption)

private theorem iterated_eval (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => p.eval t) = fun t => polyDeriv p n t := by
  induction n with
  | zero => simp [polyDeriv]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [polyDeriv, Function.iterate_succ_apply'] using
      (Polynomial.deriv (p := Polynomial.derivative^[n] p) (x := t))

private theorem degree_den : den.natDegree ≤ 4 := by
  have hh : ((1 : Polynomial ℝ) - X ^ 2).natDegree ≤ 2 :=
    (natDegree_sub_le (1 : Polynomial ℝ) (X ^ 2)).trans
      (max_le (by simp) (natDegree_X_pow_le 2))
  simpa [den] using natDegree_pow_le_of_le 2 hh

private theorem degree_num (x y : ℝ) : (num x y).natDegree ≤ 3 := by
  unfold num
  have hh : ((1 : Polynomial ℝ) + X ^ 2).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (by simp) (natDegree_X_pow_le 2)
  have hc : (C (2 * x * y) * ((1 : Polynomial ℝ) + X ^ 2)).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans hh
  have hx : (X : Polynomial ℝ).natDegree ≤ 3 :=
    natDegree_X_le.trans (by decide : 1 ≤ 3)
  have hd : (C (2 * (x ^ 2 + y ^ 2)) * (X : Polynomial ℝ)).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans hx
  have he : (X - X ^ 3 : Polynomial ℝ).natDegree ≤ 3 :=
    (natDegree_sub_le (X : Polynomial ℝ) (X ^ 3)).trans (max_le hx (natDegree_X_pow_le 3))
  have hf : (X - X ^ 3 + C (2 * x * y) * (1 + X ^ 2)).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le he (hc.trans (by decide : 2 ≤ 3))
  exact (natDegree_sub_le _ _).trans (max_le hf hd)

private theorem sum_range_cut (f : ℕ → ℝ) (a b : ℕ)
    (ha : ∀ i, a ≤ i → f i = 0) (hb : ∀ i, b ≤ i → f i = 0) :
    (∑ i ∈ Finset.range a, f i) = ∑ i ∈ Finset.range b, f i := by
  rcases le_total a b with hab | hba
  · exact Finset.sum_subset (Finset.range_mono hab)
      (fun i _ hi => ha i (by simpa using hi))
  · symm
    exact Finset.sum_subset (Finset.range_mono hba)
      (fun i _ hi => hb i (by simpa using hi))

private theorem deriv_mem (x y u : ℝ) (h : |u| < 1) (n : ℕ) :
    den.eval u * iteratedDeriv (n + 1) (kernel x y) u =
      (∑ i ∈ Finset.range 4, (n.choose i : ℝ) *
        polyDeriv (num x y) i u * iteratedDeriv (n - i) (kernel x y) u) -
      (∑ i ∈ Finset.range 4, (n.choose (i + 1) : ℝ) *
        polyDeriv den (i + 1) u * iteratedDeriv (n - i) (kernel x y) u) := by
  let m := kernel x y
  have hm := kernel_smooth x y u h
  have heq : (fun t => den.eval t * deriv m t) =ᶠ[𝓝 u] (fun t => (num x y).eval t * m t) := by
    filter_upwards [(isOpen_lt (continuous_abs) continuous_const).mem_nhds h]
      with t ht
    exact kernel_ode x y t ht
  have hh := heq.iteratedDeriv_eq n
  have hm₀ : ContDiffAt ℝ (n : ℕ∞ω) m u := hm.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
  have hm₁ : ContDiffAt ℝ (n : ℕ∞ω) (deriv m) u := hm.derivWithin (by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast (show ((n + 1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))
  have hp (p : Polynomial ℝ) : ContDiffAt ℝ (n : ℕ∞ω) (fun t => p.eval t) u := by
    have heval : (fun t : ℝ => aeval t p) = fun t => p.eval t := by
      funext t
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [← heval]
    exact (p.contDiff_aeval (n : ℕ∞ω)).contDiffAt
  rw [iteratedDeriv_fun_mul (hp den) hm₁, iteratedDeriv_fun_mul (hp (num x y)) hm₀] at hh
  simp_rw [iterated_eval, ← iteratedDeriv_succ'] at hh
  rw [Finset.sum_range_succ'] at hh
  have hd :
      (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * polyDeriv den (i + 1) u *
          iteratedDeriv ((n - (i + 1)) + 1) m u) =
        ∑ i ∈ Finset.range 4, (n.choose (i + 1) : ℝ) * polyDeriv den (i + 1) u *
          iteratedDeriv (n - i) m u := by
    calc
      _ = ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * polyDeriv den (i + 1) u *
          iteratedDeriv (n - i) m u := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin := Finset.mem_range.mp hi
        rw [show n - (i + 1) + 1 = n - i by omega]
      _ = _ := by
        apply sum_range_cut
        · intro i hi
          simp [Nat.choose_eq_zero_of_lt (show n < i + 1 by omega)]
        · intro i hi
          have hz := iterate_derivative_eq_zero (p := den)
            (show den.natDegree < i + 1 from lt_of_le_of_lt degree_den (by omega))
          simp [polyDeriv, hz]
  have hn :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * polyDeriv (num x y) i u *
          iteratedDeriv (n - i) m u) =
        ∑ i ∈ Finset.range 4, (n.choose i : ℝ) * polyDeriv (num x y) i u *
          iteratedDeriv (n - i) m u := by
    apply sum_range_cut
    · intro i hi
      simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]
    · intro i hi
      have hz := iterate_derivative_eq_zero (p := num x y)
        (show (num x y).natDegree < i from lt_of_le_of_lt (degree_num x y) (by omega))
      simp [polyDeriv, hz]
  rw [hd, hn] at hh
  change den.eval u * iteratedDeriv (n + 1) m u = _
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, polyDeriv,
    Function.iterate_zero_apply, Nat.sub_zero] at hh ⊢
  linarith only [hh]

private theorem deriv_eq_ratio (x y u : ℝ) (h : |u| < 1) (s : ℕ) :
    iteratedDeriv s (kernel x y) u = kernel x y u * ratio x y u s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simp [ratio]
    | succ n =>
      have hh := deriv_mem x y u h n
      have ih' (i : ℕ) := ih (n - i) (by omega)
      simp_rw [ih'] at hh
      simp only [ratio]
      rw [← mul_div_assoc, mul_sub]
      simp_rw [Finset.mul_sum]
      apply (eq_div_iff (den_ne u h)).mpr
      rw [mul_comm _ (den.eval u), hh]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

open FormalMultilinearSeries

private theorem shiftedFactorialSeries (a : ℕ → ℝ) (f : ℝ → ℝ)
    (h : ∀ t : ℝ, |t| < 1 → HasSum (fun n : ℕ ↦ a n / n.factorial * t ^ n) (f t))
    (s : ℕ) (u : ℝ) (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ a (n + s) / n.factorial * u ^ (n + s))
      (u ^ s * iteratedDeriv s f u) := by
  let c (k n : ℕ) : ℝ := a (n + k) / n.factorial
  have base : HasFPowerSeriesOnBall f (ofScalars ℝ (c 0)) 0 1 := by
    refine ⟨?_, zero_lt_one, ?_⟩
    · apply ENNReal.le_of_forall_pos_nnreal_lt
      intro r _ hr
      apply FormalMultilinearSeries.le_radius_of_tendsto
      have hr' : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.mp hr
      have hs := (h (r : ℝ) (by simpa [abs_of_nonneg r.coe_nonneg] using hr')).summable
      simpa only [ofScalars_norm, c, Nat.add_zero, norm_mul, norm_pow, Real.norm_of_nonneg r.coe_nonneg,
        norm_zero] using hs.tendsto_atTop_zero.norm
    · intro t ht
      have ht' : |t| < 1 := by
        simpa [Real.enorm_eq_ofReal_abs] using mem_eball_zero_iff.mp ht
      simpa only [ofScalars_apply_eq, smul_eq_mul, c, Nat.add_zero, zero_add] using h t ht'
  have series (k : ℕ) : HasFPowerSeriesOnBall (iteratedDeriv k f) (ofScalars ℝ (c k)) 0 1 := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [iteratedDeriv_succ]
      convert! (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall ih.fderiv
      ext n
      simp [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_assoc]
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      rw [Nat.add_comm k 1]
  have hu' : u ∈ Metric.eball (0 : ℝ) 1 := by
    apply mem_eball_zero_iff.mpr
    simpa [Real.enorm_eq_ofReal_abs] using hu
  have hs : HasSum (fun n : ℕ ↦ a (n + s) / n.factorial * u ^ n) (iteratedDeriv s f u) := by
    simpa only [ofScalars_apply_eq, smul_eq_mul, c, zero_add] using (series s).hasSum hu'
  have terms (n : ℕ) :
      a (n + s) / n.factorial * u ^ (n + s) =
        u ^ s * (a (n + s) / n.factorial * u ^ n) := by
    rw [pow_add]
    ring
  simpa only [terms] using hs.mul_left (u ^ s)

theorem OMA.solution : type_of% @OMA.S_mo_428304.main := by
  intro x y u s hu
  dsimp only
  have hderiv := deriv_eq_ratio x y u hu s
  have hv : u ^ s * iteratedDeriv s (kernel x y) u =
      u ^ s * kernel x y u * ratio x y u s := by
    rw [hderiv, mul_assoc]
  refine ⟨hderiv, ?_⟩
  intro hm
  rw [← hv]
  let a (n : ℕ) := hermiteValue n x * hermiteValue n y / (2 : ℝ) ^ n
  have scale (n k : ℕ) (v : ℝ) :
      a n / (k.factorial : ℝ) * v ^ n =
        hermiteValue n x * hermiteValue n y / (k.factorial : ℝ) * (v / 2) ^ n := by
    rw [div_pow]
    simp only [a, div_eq_mul_inv]
    ring
  have hb : ∀ v : ℝ, |v| < 1 →
      HasSum (fun n : ℕ => a n / (n.factorial : ℝ) * v ^ n) (kernel x y v) := by
    intro v hz
    simpa only [scale] using hm v hz
  simpa only [scale] using shiftedFactorialSeries a (kernel x y) hb s u hu
