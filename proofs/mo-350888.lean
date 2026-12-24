import OMAStatements.S_mo_350888

open OMA.S_mo_350888
open scoped BigOperators Topology NNReal
open Filter Finset Polynomial

namespace OMA.P_mo_350888

noncomputable def a (n : ℕ) : ℂ := 1 + Complex.I * ((1 / 2 : ℝ) : ℂ)^n

lemma geom (r : ℂ) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun n => r^n) = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext (_ | n)
  · simp
  · simp [pow_succ', sub_eq_zero]

lemma rat_a : IsRationalPowerSeries a := by
  let q : ℂ[X] := 1 - X
  let r : ℂ[X] := 1 - C (((1 / 2 : ℝ) : ℂ)) * X
  refine ⟨r + C Complex.I * q, q * r, mul_ne_zero ?_ ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℂ[X] => p.eval 0) h
    simp [q] at this
  · intro h
    have := congrArg (fun p : ℂ[X] => p.eval 0) h
    simp [r] at this
  have ha : PowerSeries.mk a = PowerSeries.mk (fun _ => (1 : ℂ)) +
      PowerSeries.C Complex.I * PowerSeries.mk (fun n => ((1 / 2 : ℝ) : ℂ)^n) := by
    ext n
    simp [a]
  have hq : (q : PowerSeries ℂ) * PowerSeries.mk (fun _ => (1 : ℂ)) = 1 := by
    simpa [q] using geom 1
  have hr : (r : PowerSeries ℂ) * PowerSeries.mk (fun n => ((1 / 2 : ℝ) : ℂ)^n) = 1 := by
    simpa [r] using geom (((1 / 2 : ℝ) : ℂ))
  rw [ha]
  push_cast
  rw [mul_add]
  have hqr : (q : PowerSeries ℂ) * (r : PowerSeries ℂ) * PowerSeries.mk (fun _ => (1 : ℂ)) =
    (r : PowerSeries ℂ) := by
    rw [mul_comm (q : PowerSeries ℂ), mul_assoc, hq, mul_one]
  rw [hqr]
  have hh : (q : PowerSeries ℂ) * (r : PowerSeries ℂ) *
      (PowerSeries.C Complex.I * PowerSeries.mk (fun n => ((1 / 2 : ℝ) : ℂ)^n)) =
      PowerSeries.C Complex.I * (q : PowerSeries ℂ) := by
    calc
      _ = PowerSeries.C Complex.I * (q : PowerSeries ℂ) *
          ((r : PowerSeries ℂ) * PowerSeries.mk (fun n => ((1 / 2 : ℝ) : ℂ)^n)) := by ring
      _ = _ := by rw [hr, mul_one]
  push_cast at hh
  rw [hh]

lemma radius_a : (FormalMultilinearSeries.ofScalars ℂ a).radius = 1 := by
  have hp : Tendsto (fun n : ℕ => (((1 / 2 : ℝ) : ℂ))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have ha : Tendsto a atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => 1 + Complex.I * (((1 / 2 : ℝ) : ℂ))^n) atTop (𝓝 1)
    simpa using (tendsto_const_nhds.add (hp.const_mul Complex.I) :
      Tendsto (fun n : ℕ => 1 + Complex.I * (((1 / 2 : ℝ) : ℂ))^n) atTop (𝓝 (1 + Complex.I * 0)))
  have hn : Tendsto (fun n => ‖a n‖) atTop (𝓝 1) := by simpa using ha.norm
  have hs : Tendsto (fun n => ‖a (n+1)‖) atTop (𝓝 1) :=
    hn.comp (tendsto_add_atTop_nat 1)
  have ht := hs.div hn one_ne_zero
  change Tendsto (fun n => ‖a (n+1)‖ / ‖a n‖) atTop (𝓝 ((1 : ℝ) / 1)) at ht
  simpa using FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ a
    (r := 1) (by simp) (by simpa using ht)

lemma norm_a (n : ℕ) : (‖a n‖ : ℂ) = (1 + (1/4 : ℂ)^n) ^ (1/2 : ℂ) := by
  have hh : ((1/2 : ℝ)^n)^2 = (1/4 : ℝ)^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hn : ‖a n‖ = Real.sqrt (1 + (1/4 : ℝ)^n) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold a
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero, zero_add, mul_zero, ← sq, one_pow]
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, hh]
  rw [hn, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  norm_num

lemma choose_nz (n : ℕ) : Ring.choose (1/2 : ℂ) n ≠ 0 := by
  rw [Ring.choose_eq_smul]
  apply smul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    apply mul_ne_zero ih
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast,
      pow_zero, nsmul_eq_mul, mul_one]
    intro h
    have he : (2 : ℂ) * n = 1 := by
      linear_combination -2 * h
    have hh := congrArg Complex.re he
    norm_num [Complex.mul_re] at hh
    have : 2 * n = 1 := by exact_mod_cast hh
    omega

lemma series_sum (s : Finset ℕ) (Q : ℂ[X]) :
  HasFPowerSeriesAt
    (fun x : ℂ => ∑ j ∈ s, Q.coeff j * (1 + (4 : ℂ)^j * x) ^ (1/2 : ℂ))
    (∑ j ∈ s, Q.coeff j • (binomialSeries ℂ (1/2 : ℂ)).compContinuousLinearMap
      ((4 : ℂ)^j • ContinuousLinearMap.id ℂ ℂ)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasFPowerSeriesAt_const (𝕜 := ℂ) (E := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ)))
  | @insert j s hj ih =>
    have h : HasFPowerSeriesAt (fun x : ℂ => (1 + (4 : ℂ)^j * x) ^ (1/2 : ℂ))
        ((binomialSeries ℂ (1/2 : ℂ)).compContinuousLinearMap
        ((4 : ℂ)^j • ContinuousLinearMap.id ℂ ℂ)) 0 := by
      have h := Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (1/2 : ℂ))
      have h' : HasFPowerSeriesAt (fun x : ℂ => (1+x)^(1/2 : ℂ)) (binomialSeries ℂ (1/2 : ℂ))
        (((4 : ℂ)^j • ContinuousLinearMap.id ℂ ℂ) 0) := by simpa using h
      exact h'.compContinuousLinearMap
    simp only [Finset.sum_insert hj]
    exact (h.const_smul (c := Q.coeff j)).add ih

lemma not_rat : ¬ IsRationalPowerSeries (fun n => (‖a n‖ : ℂ)) := by
  rintro ⟨P,Q,hQ,hPQ⟩
  classical
  let s := range (Q.natDegree+1)
  let f := fun x : ℂ => ∑ j ∈ s, Q.coeff j * (1 + (4 : ℂ)^j * x) ^ (1/2 : ℂ)
  let p := ∑ j ∈ s, Q.coeff j • (binomialSeries ℂ (1/2 : ℂ)).compContinuousLinearMap
      ((4 : ℂ)^j • ContinuousLinearMap.id ℂ ℂ)
  have hf : HasFPowerSeriesAt f p 0 := series_sum s Q
  have hz : ∀ᶠ n : ℕ in atTop, f ((1/4 : ℂ)^n) = 0 := by
    filter_upwards [eventually_ge_atTop (max P.natDegree Q.natDegree + 1)] with n hn
    have h := congrArg (PowerSeries.coeff n) hPQ
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h
    rw [← Finset.sum_subset (s₁ := s) (by dsimp [s]; exact range_mono (by omega))
      (fun j hj hj' => by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simp [s] at hj'; omega), zero_mul])] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [norm_a]
    have hjn : j ≤ n := by simp [s] at hj; omega
    have hh : (4 : ℂ)^j * (1/4 : ℂ)^j = 1 := by rw [← mul_pow]; norm_num
    have he : (4 : ℂ)^j * (1/4 : ℂ)^n = (1/4 : ℂ)^(n-j) := by
      nth_rw 1 [← Nat.sub_add_cancel hjn]
      rw [pow_add]
      calc
        _ = ((4 : ℂ)^j * (1/4 : ℂ)^j) * (1/4 : ℂ)^(n-j) := by ring
        _ = _ := by rw [hh, one_mul]
    rw [he]
  have ht : Tendsto (fun n : ℕ => (1/4 : ℂ)^n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num),
      Eventually.of_forall fun n => by simpa using pow_ne_zero n (by norm_num : (1/4 : ℂ) ≠ 0)⟩
  have hp : p = 0 := by
    by_contra hne
    have hn := ht.eventually (hf.locally_ne_zero hne)
    exact (hz.and hn).exists.elim fun n h => h.2 h.1
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => (4 : ℂ)^n) ?_).mono ?_
  · intro m n h
    have hh := congrArg norm h
    simp only [norm_pow] at hh
    norm_num at hh
    exact hh
  · rintro _ ⟨k,rfl⟩
    change Q.eval ((4 : ℂ)^k) = 0
    rw [Polynomial.eval_eq_sum_range]
    have hpval : p k (fun _ => 1) =
        ∑ j ∈ s, Q.coeff j * ((4 : ℂ)^k)^j * Ring.choose (1/2 : ℂ) k := by
      have aux (t : Finset ℕ) : ((∑ j ∈ t, Q.coeff j • (binomialSeries ℂ (1/2 : ℂ)).compContinuousLinearMap
          ((4 : ℂ)^j • ContinuousLinearMap.id ℂ ℂ)) : FormalMultilinearSeries ℂ ℂ ℂ) k (fun _ => 1) =
          ∑ j ∈ t, Q.coeff j * ((4 : ℂ)^k)^j * Ring.choose (1/2 : ℂ) k := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj ih =>
          simp only [Finset.sum_insert hj, FormalMultilinearSeries.add_apply, ContinuousMultilinearMap.add_apply, ih,
            FormalMultilinearSeries.smul_apply, ContinuousMultilinearMap.smul_apply,
            FormalMultilinearSeries.compContinuousLinearMap_apply, binomialSeries_apply, Function.comp_def]
          simp [List.ofFn_const, ← pow_mul, Nat.mul_comm j k, mul_assoc, mul_left_comm, mul_comm]
      exact aux s
    have he : ∑ j ∈ s, Q.coeff j * ((4 : ℂ)^k)^j * Ring.choose (1/2 : ℂ) k = 0 := by
      rw [← hpval, hp]
      rfl
    rw [← Finset.sum_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (choose_nz k)

end OMA.P_mo_350888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350888.main) := by
  intro h
  exact OMA.P_mo_350888.not_rat (h _ OMA.P_mo_350888.rat_a OMA.P_mo_350888.radius_a)
