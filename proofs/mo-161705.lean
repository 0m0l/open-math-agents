import OMAStatements.S_mo_161705

open OMA.S_mo_161705
open scoped Polynomial

private theorem X_pow_dvd_cyclotomicProduct (n : ℕ) :
    (Polynomial.X : ℤ[X]) ^ n ∣ cyclotomicProduct n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, cyclotomicProduct]
    apply mul_dvd_mul ih
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simp

private theorem reduce_residue (f : habiroRing) {n m : ℕ} (h : n ≤ m)
    (p : ℤ[X]) (hp : Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m) :
    Ideal.Quotient.mk (cyclotomicIdeal n) p = f.val n := by
  rw [← f.property m n h, ← hp, transition, Ideal.Quotient.factor_mk]

private theorem taylor_stable (f : habiroRing) (n m : ℕ) (p : ℤ[X]) (h : n < m)
    (hp : Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m) :
    PowerSeries.coeff n (taylorAtOne f) = p.coeff n := by
  let p₀ : ℤ[X] := Quotient.out (f.val (n + 1))
  have hm : p₀ - p ∈ cyclotomicIdeal (n + 1) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      ((Ideal.Quotient.mk_out _).trans (reduce_residue f (Nat.succ_le_of_lt h) p hp).symm)
  have hd : (Polynomial.X : ℤ[X]) ^ (n + 1) ∣ p₀ - p :=
    (X_pow_dvd_cyclotomicProduct (n + 1)).trans (Ideal.mem_span_singleton.mp hm)
  have hz := Polynomial.X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  simpa [taylorAtOne, p₀, Polynomial.coeff_sub, sub_eq_zero] using hz

private theorem root_stable (f : habiroRing) (A : Type) [CommRing A]
    (ζ : A) (n m : ℕ) (p : ℤ[X]) (hn : 0 < n) (hm : n ≤ m) (hζ : ζ ^ n = 1)
    (hp : Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m) :
    rootValue f ζ n = p.eval₂ (Int.castRingHom A) (ζ - 1) := by
  let p₀ : ℤ[X] := Quotient.out (f.val n)
  let ev : ℤ[X] →+* A := Polynomial.eval₂RingHom (Int.castRingHom A) (ζ - 1)
  have hmem : p₀ - p ∈ cyclotomicIdeal n :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      ((Ideal.Quotient.mk_out _).trans (reduce_residue f hm p hp).symm)
  have hq : ev (1 + Polynomial.X) = ζ := by
    change (1 + Polynomial.X : ℤ[X]).eval₂ (Int.castRingHom A) (ζ - 1) = ζ
    simp [add_comm (1 : A)]
  have hz : ev (cyclotomicProduct n) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [cyclotomicProduct, map_mul, map_sub, map_pow, map_one, hq, hζ, sub_self, mul_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  change ev p₀ = ev p
  apply sub_eq_zero.mp
  rw [← map_sub, hr, map_mul, hz, zero_mul]

private theorem no_integral_log (f : PowerSeries ℤ) : ¬ IsLog f := by
  intro hf
  have h₀ : PowerSeries.coeff 1 f = 1 := by
    simpa only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, mul_one,
      PowerSeries.coeff_zero_one] using
      congrArg (PowerSeries.coeff 0) hf.2
  have h₁ := congrArg (PowerSeries.coeff (0 + 1)) hf.2
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_one] at h₁
  norm_num at h₁
  omega

private theorem rationalLog_spec : IsLog rationalLog := by
  refine ⟨by simp [rationalLog], ?_⟩
  have hd (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.derivative ℚ rationalLog) = (-1 : ℚ) ^ n := by
    have hcoeff : PowerSeries.coeff (n + 1) rationalLog = (-1 : ℚ) ^ n / ((n : ℚ) + 1) := by
      simp [rationalLog]
    rw [PowerSeries.coeff_derivative, hcoeff]
    simpa using div_mul_cancel₀ ((-1 : ℚ) ^ n) (by positivity : (n : ℚ) + 1 ≠ 0)
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hzero : PowerSeries.constantCoeff (PowerSeries.derivative ℚ rationalLog) = 1 := by
      simpa using hd 0
    simp [add_mul, hzero]
  | succ n =>
    simp [add_mul, hd, pow_succ, PowerSeries.coeff_one]

private theorem rationalLog_unique (f : PowerSeries ℚ) (hf : IsLog f) :
    f = rationalLog := by
  have hne : (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hz := congrArg PowerSeries.constantCoeff h
    simp at hz
  have hd := mul_left_cancel₀ hne (hf.2.trans rationalLog_spec.2.symm)
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      hf.1.trans rationalLog_spec.1.symm
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    simp only [PowerSeries.coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) h

theorem OMA.solution : type_of% @OMA.S_mo_161705.main := by
  exact ⟨taylor_stable, root_stable, fun ⟨f, hf⟩ => no_integral_log (taylorAtOne f) hf,
    rationalLog_spec, rationalLog_unique⟩
