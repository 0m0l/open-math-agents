import OMAStatements.S_mo_428304

open OMA.S_mo_428304
open Polynomial Finset Filter
open scoped Topology ContDiff ENNReal NNReal

namespace OMA.P_mo_428304

lemma nz (u : ℝ) (h : |u| < 1) : 1 - u^2 ≠ 0 := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  nlinarith

lemma np (u : ℝ) (h : |u| < 1) : 1 + u ≠ 0 := by
  have := (abs_lt.mp h).1
  linarith

lemma smooth (x y u : ℝ) (h : |u| < 1) (n : ℕ∞ω) :
    ContDiffAt ℝ n (kernel x y) u := by
  have h₁ := nz u h
  have h₂ := np u h
  unfold kernel
  apply ContDiffAt.exp
  have hl : ContDiffAt ℝ n (fun v : ℝ => Real.log (1-v^2)) u :=
    (by fun_prop : ContDiffAt ℝ n (fun v : ℝ => 1-v^2) u).log h₁
  fun_prop

lemma ode (x y u : ℝ) (h : |u| < 1) :
    den.eval u * deriv (kernel x y) u = (num x y).eval u * kernel x y u := by
  have h₁ := nz u h
  have h₂ := np u h
  have A := hasDerivAt_id' u
  have B := (hasDerivAt_const u (1 : ℝ)).sub (A.pow 2)
  have C := (hasDerivAt_const u (1 : ℝ)).add A
  have D := (((A.const_mul 2).mul_const x).mul_const y).div C h₂
  have E := ((A.pow 2).mul_const ((x-y)^2)).div B h₁
  have F := (((B.log h₁).const_mul (-(1/2 : ℝ))).add D).sub E
  have G := F.exp.deriv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply] at G
  unfold kernel
  rw [G]
  simp [den, num]
  field_simp
  <;> ring

lemma pd (p : Polynomial ℝ) (i : ℕ) :
    iteratedDeriv i (fun v => p.eval v) = fun v => polyDeriv p i v := by
  induction i generalizing p with
  | zero => simp [polyDeriv]
  | succ i ih =>
    rw [iteratedDeriv_succ', show deriv (fun v => p.eval v) = fun v => p.derivative.eval v from
      funext fun v => (p.hasDerivAt v).deriv, ih]
    simp [polyDeriv, Function.iterate_succ_apply]

lemma trunc (f : ℕ → ℝ) (a b : ℕ) (ha : ∀ i, a ≤ i → f i = 0)
    (hb : ∀ i, b ≤ i → f i = 0) :
    ∑ i ∈ range a, f i = ∑ i ∈ range b, f i := by
  by_cases h : a ≤ b
  · exact sum_subset (range_mono h) fun i hi hn => ha i (by simpa using hn)
  · symm
    exact sum_subset (range_mono (by omega)) fun i hi hn => hb i (by simpa using hn)

lemma cd (p : Polynomial ℝ) (u : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun v => p.eval v) u := by
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    Algebra.algebraMap_self] using (contDiff_aeval (𝕜 := ℝ) p n).contDiffAt (x := u)

lemma rec (x y u : ℝ) (h : |u| < 1) (s : ℕ) :
    iteratedDeriv s (kernel x y) u = kernel x y u * ratio x y u s := by
  have dn : den.natDegree ≤ 4 := by
    unfold den
    refine natDegree_pow_le.trans ?_
    have H : (1 - X^2 : Polynomial ℝ).natDegree ≤ 2 := by
      exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_pow])
    omega
  have nn : (num x y).natDegree ≤ 3 := by
    unfold num
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_pow])
      · refine (natDegree_C_mul_le _ _).trans ?_
        exact (natDegree_add_le _ _).trans (by simp [natDegree_X_pow])
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hd : den.eval u ≠ 0 := by simpa [den] using pow_ne_zero 2 (nz u h)
  have ev : (fun v => den.eval v * deriv (kernel x y) v) =ᶠ[𝓝 u]
      (fun v => (num x y).eval v * kernel x y v) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with v hv
    exact ode x y v hv
  induction s using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [ratio]
    | succ n =>
      have H := ev.iteratedDeriv_eq n
      rw [iteratedDeriv_fun_mul (cd den u n) ((smooth x y u h (n+1)).derivWithin (by norm_cast)),
          iteratedDeriv_fun_mul (cd (num x y) u n) (smooth x y u h n)] at H
      simp only [pd, ← iteratedDeriv_succ'] at H
      rw [sum_range_succ'] at H
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, polyDeriv,
        Function.iterate_zero_apply] at H
      have L : ∑ i ∈ range n, (n.choose (i+1) : ℝ) * polyDeriv den (i+1) u *
          iteratedDeriv (n-(i+1)+1) (kernel x y) u =
        ∑ i ∈ range 4, (n.choose (i+1) : ℝ) * polyDeriv den (i+1) u *
          iteratedDeriv (n-i) (kernel x y) u := by
        calc
          _ = ∑ i ∈ range n, (n.choose (i+1) : ℝ) * polyDeriv den (i+1) u *
              iteratedDeriv (n-i) (kernel x y) u := by
                apply sum_congr rfl
                intro i hi
                rw [show n-(i+1)+1 = n-i by have := mem_range.mp hi; omega]
          _ = _ := trunc _ _ _ (fun i hi => by simp [Nat.choose_eq_zero_of_lt (by omega : n < i+1)])
            (fun i hi => by simp [polyDeriv, iterate_derivative_eq_zero (show den.natDegree < i+1 by omega)])
      have R : ∑ i ∈ range (n+1), (n.choose i : ℝ) * polyDeriv (num x y) i u *
          iteratedDeriv (n-i) (kernel x y) u =
          ∑ i ∈ range 4, (n.choose i : ℝ) * polyDeriv (num x y) i u *
          iteratedDeriv (n-i) (kernel x y) u :=
        trunc _ _ _ (fun i hi => by simp [Nat.choose_eq_zero_of_lt (by omega : n < i)])
          (fun i hi => by simp [polyDeriv, iterate_derivative_eq_zero (show (num x y).natDegree < i by omega)])
      change (∑ i ∈ range n, (n.choose (i+1) : ℝ) * polyDeriv den (i+1) u *
          iteratedDeriv (n-(i+1)+1) (kernel x y) u) +
          den.eval u * iteratedDeriv (n+1) (kernel x y) u =
          ∑ i ∈ range (n+1), (n.choose i : ℝ) * polyDeriv (num x y) i u *
            iteratedDeriv (n-i) (kernel x y) u at H
      rw [L, R] at H
      have IH (i : ℕ) := ih (n-i) (by omega : n-i < n+1)
      simp_rw [IH] at H
      rw [ratio]
      rw [← mul_div_assoc, eq_div_iff hd]
      rw [mul_sub, mul_sum, mul_sum]
      have eqs (a b : ℝ) : kernel x y u * (a * b) = a * (kernel x y u * b) := by ring
      simp_rw [eqs]
      linarith

lemma advance {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (.ofScalars ℝ c) 0 r) :
    HasFPowerSeriesOnBall (deriv f) (.ofScalars ℝ (fun n => (n+1 : ℝ)*c (n+1))) 0 r := by
  let L := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have H := L.comp_hasFPowerSeriesOnBall h.fderiv
  have E : L.compFormalMultilinearSeries (FormalMultilinearSeries.ofScalars ℝ c).derivSeries =
      FormalMultilinearSeries.ofScalars ℝ (fun n => (n+1 : ℝ)*c (n+1)) := by
    ext n v
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    congr 1
    change (FormalMultilinearSeries.ofScalars ℝ c).derivSeries.coeff n 1 =
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (n+1 : ℝ)*c (n+1))).coeff n
    rw [FormalMultilinearSeries.derivSeries_coeff_one]
    simp [nsmul_eq_mul]
  rw [E] at H
  exact H

noncomputable def coef (x y : ℝ) (s n : ℕ) : ℝ :=
  hermiteValue (n+s) x * hermiteValue (n+s) y / (n.factorial : ℝ) / 2^(n+s)

lemma series (x y : ℝ) (hm : MehlerAt x y) (r : ℝ≥0) (hr : 0 < r) (hr' : (r : ℝ) < 1) (s : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv s (kernel x y)) (.ofScalars ℝ (coef x y s)) 0 r := by
  induction s with
  | zero =>
    have hh (v : ℝ) (hv : |v| < 1) : HasSum (fun n => coef x y 0 n * v^n) (kernel x y v) := by
      convert hm v hv using 1
      ext n
      simp [coef, div_pow]
      ring
    refine ⟨?_, by exact_mod_cast hr, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
      have T := (hh r (by simpa [abs_of_nonneg r.coe_nonneg] using hr')).summable.tendsto_atTop_zero.norm
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, Real.norm_eq_abs,
        abs_pow, abs_of_nonneg r.coe_nonneg] using T
    · intro v hv
      simp only [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
        ENNReal.ofReal_lt_coe_iff (abs_nonneg v)] at hv
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hh v (hv.trans hr')
  | succ s ih =>
    rw [iteratedDeriv_succ]
    convert advance ih using 2
    ext n
    simp only [coef, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show n + (s+1) = n+1+s by omega]
    field_simp

end OMA.P_mo_428304

open OMA.P_mo_428304

theorem OMA.solution : type_of% @OMA.S_mo_428304.main := by
  intro x y u s h
  dsimp
  refine ⟨rec x y u h s, ?_⟩
  intro hm
  let r : ℝ≥0 := ⟨(|u|+1)/2, by positivity⟩
  have hr : 0 < r := by exact_mod_cast (show 0 < (|u|+1)/2 by positivity)
  have hr' : (r : ℝ) < 1 := by change (|u|+1)/2 < 1; linarith
  have hu : u ∈ Metric.eball (0 : ℝ) (r : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_coe_iff (abs_nonneg u)]
    change |u| < (|u|+1)/2
    linarith
  have H := HasSum.mul_left (u^s) ((series x y hm r hr hr' s).hasSum hu)
  rw [zero_add, OMA.P_mo_428304.rec x y u h s] at H
  have E : (fun i : ℕ => u^s * FormalMultilinearSeries.ofScalars ℝ (coef x y s) i (fun _ => u)) =
      (fun n : ℕ => hermiteValue (n+s) x * hermiteValue (n+s) y / (n.factorial : ℝ) * (u/2)^(n+s)) := by
    funext n
    simp [coef, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_pow, pow_add]
    ring
  rw [E] at H
  simpa only [mul_assoc] using H
