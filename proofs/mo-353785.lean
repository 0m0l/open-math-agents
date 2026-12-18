import OMAStatements.S_mo_353785

/-!
The square wave has coefficient `2 / (π i n)` at odd frequencies. Dilation restricts
the support to multiples of the dilation factor, so the partial-sum coefficient at
each odd frequency is a truncated Möbius divisor sum times the original coefficient.
-/

namespace OMA.Proof_mo_353785

open AddCircle Filter MeasureTheory Real Set
open scoped ENNReal Topology

noncomputable section

private abbrev C := AddCircle (1 : ℝ)
private abbrev haar : Measure C := AddCircle.haarAddCircle
private abbrev fc (f : C → ℂ) (n : ℤ) := fourierCoeff f n

open OMA.S_mo_353785

private def wave : C → ℂ :=
  AddCircle.liftIco 1 0 (fun x => (sqw x : ℂ))

private lemma wave_coe (x : ℝ) : wave (x : C) = (sqw x : ℂ) := by
  have hx : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← AddCircle.coe_fract x, wave, AddCircle.liftIco_zero_coe_apply hx]
  simp [sqw, Int.fract_fract]

private lemma measurable_wave : Measurable wave := by
  have h : Measurable sqw := by
    unfold sqw
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_fract).inter
        (measurableSet_lt measurable_fract measurable_const)
    · exact measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_fract)
        measurable_const measurable_const
  have hm : Measurable (fun x : C => ((AddCircle.equivIco 1 0 x) : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact Complex.continuous_ofReal.measurable.comp (h.comp hm)

private lemma norm_wave_le_one (x : C) : ‖wave x‖ ≤ 1 := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    rw [show wave (QuotientAddGroup.mk x) = wave (x : C) from rfl, wave_coe, Complex.norm_real]
    unfold sqw
    split_ifs <;> norm_num

private def kernel (n : ℤ) : ℂ := 2 / ((π : ℂ) * Complex.I * n)

private lemma fourier_half (n : ℤ) :
    fourier (-n) ((1 / 2 : ℝ) : C) = (-1 : ℂ) ^ (-n) := by
  rw [fourier_coe_apply]
  have h : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * ((π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma wave_coeff (n : ℤ) : fc wave n = if Odd n then kernel n else 0 := by
  rw [fc, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul]
  let e : ℝ → ℂ := fun x => fourier (-n) (x : C)
  let f : ℝ → ℂ := fun x => e x * wave (x : C)
  change (∫ x in (0 : ℝ)..1, f x) = _
  have he : Continuous e := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' 1)
  have hf : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      Real.isFiniteMeasure_restrict_Ioc _ _
    apply memLp_one_iff_integrable.mp (MemLp.of_bound (μ := volume.restrict (uIoc a b))
      (he.measurable.mul (measurable_wave.comp AddCircle.measurable_mk')).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_))
    change ‖e x * wave (x : C)‖ ≤ 1
    rw [norm_mul, show ‖e x‖ = 1 from Circle.norm_coe _, one_mul]
    exact norm_wave_le_one (x : C)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 (1 / 2)) (hf (1 / 2) 1)]
  have h₁ : (∫ x in (0 : ℝ)..(1 / 2), f x) = ∫ x in (0 : ℝ)..(1 / 2), e x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hfx := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans (by norm_num)⟩
    rw [show f x = e x * wave (x : C) from rfl, wave_coe, sqw, hfx, if_pos ⟨hx.1, hx.2⟩]
    simp
  have h₂ : (∫ x in (1 / 2 : ℝ)..1, f x) = -(∫ x in (1 / 2 : ℝ)..1, e x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hfx := Int.fract_eq_self.mpr ⟨(by linarith [hx.1]), hx.2⟩
    rw [show f x = e x * wave (x : C) from rfl, wave_coe, sqw, hfx,
      if_neg (fun h => hx.1.not_gt h.2), if_pos hx.1]
    simp
  rw [h₁, h₂, ← sub_eq_add_neg]
  by_cases hn : n = 0
  · subst n
    norm_num [e, intervalIntegral.integral_const, Complex.real_smul]
  have hprim (a b : ℝ) : (∫ x in a..b, e x) =
      (1 / (-2 * (π : ℂ) * Complex.I * n)) * e b -
        (1 / (-2 * (π : ℂ) * Complex.I * n)) * e a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      simpa only [Complex.ofReal_one] using has_antideriv_at_fourier_neg (T := 1) inferInstance hn x
    · exact he.intervalIntegrable _ _
  have e0 : e 0 = 1 := fourier_eval_zero _
  have e1 : e 1 = 1 := by
    change fourier (-n) ((1 : ℝ) : C) = 1
    rw [AddCircle.coe_period]
    exact fourier_eval_zero _
  rw [hprim, hprim, e0, e1, show e (1 / 2) = (-1 : ℂ) ^ (-n) from fourier_half n]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg.neg_one_zpow, if_neg (Int.not_odd_iff_even.mpr h)]
    ring
  · rw [h.neg.neg_one_zpow, if_pos h, kernel]
    ring

private def stretch (d : ℕ) (x : C) : ℂ := wave ((d : ℤ) • x)

private lemma measurable_stretch (d : ℕ) : Measurable (stretch d) :=
  measurable_wave.comp (continuous_zsmul (d : ℤ)).measurable

private lemma stretch_coe (d : ℕ) (x : ℝ) :
    stretch d (x : C) = (sqw ((d : ℝ) * x) : ℂ) := by
  rw [stretch, ← AddCircle.coe_zsmul, wave_coe, zsmul_eq_mul, Int.cast_natCast]

private lemma fourier_arg_add (n : ℤ) (x y : C) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fc_stretch_mul {d : ℕ} (hd : d ≠ 0) (k : ℤ) :
    fc (stretch d) ((d : ℤ) * k) = fc wave k := by
  have hmp := Measure.measurePreserving_zsmul haar (n := (d : ℤ)) (by exact_mod_cast hd)
  let f : C → ℂ := fun x => fourier (-k) x * wave x
  have hf : Measurable f := (map_continuous (fourier (-k))).measurable.mul measurable_wave
  have hi := integral_map (μ := haar) hmp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at hi
  change (∫ x, fourier (-((d : ℤ) * k)) x * stretch d x ∂haar) =
    ∫ x, f x ∂haar
  rw [hi]
  congr 1
  funext x
  simp only [f, stretch, fourier_apply, ← mul_zsmul]
  rw [mul_comm (-k), mul_neg]

/-- Translation by `1 / d` fixes the dilated wave and acts on each Fourier mode by a
root of unity. -/
private lemma fc_stretch_eq_zero_of_not_dvd {d : ℕ} (hd : d ≠ 0) {n : ℤ}
    (hn : ¬ (d : ℤ) ∣ n) : fc (stretch d) n = 0 := by
  let u : C := (((1 : ℝ) / d : ℝ) : C)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hu : (d : ℤ) • u = 0 := by
    change (d : ℤ) • (((1 : ℝ) / d : ℝ) : C) = 0
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_one_div_cancel hdR, AddCircle.coe_period]
  have hne : fourier (-n) u ≠ 1 := by
    intro he
    have htc : AddCircle.toCircle ((-n) • u) = AddCircle.toCircle (0 : C) := by
      apply Subtype.ext
      simpa only [← fourier_apply, fourier_zero'] using he
    have hz := AddCircle.injective_toCircle one_ne_zero htc
    dsimp [u] at hz
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, mul_one_div] at hk
    have hreal : (n : ℝ) = (d : ℝ) * ((-k : ℤ) : ℝ) := by
      have hk' := (eq_div_iff hdR).mp hk
      push_cast
      linarith
    apply hn
    refine ⟨-k, ?_⟩
    exact_mod_cast hreal
  let f : C → ℂ := fun x => fourier (-n) x * stretch d x
  have hp (x : C) : f (x + u) = fourier (-n) u * f x := by
    simp only [f, stretch, zsmul_add, hu, add_zero, fourier_arg_add]
    ring
  have ht := integral_add_right_eq_self (μ := haar) f u
  simp_rw [hp, integral_const_mul] at ht
  have hz : (fourier (-n) u - 1) * (∫ x, f x ∂haar) = 0 := by
    rwa [sub_mul, one_mul, sub_eq_zero]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private lemma fc_stretch {d : ℕ} (hd : Odd d) (n : ℤ) :
    fc (stretch d) n =
      if Odd n ∧ d ∣ n.natAbs then (d : ℂ) * kernel n else 0 := by
  have hd₀ : d ≠ 0 := by
    intro hc
    simp [hc] at hd
  have hd' : Odd (d : ℤ) := by exact_mod_cast hd
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd₀
  have hiff : d ∣ n.natAbs ↔ (d : ℤ) ∣ n := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (d : ℤ)) (b := n))
  by_cases hn : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [fc_stretch_mul hd₀, wave_coeff]
    have hdk : d ∣ ((d : ℤ) * k).natAbs := hiff.mpr ⟨k, rfl⟩
    simp only [hdk, and_true, Int.odd_mul, hd', true_and]
    split_ifs with hk
    · have hk₀ : k ≠ 0 := by
        intro h
        simp [h] at hk
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk₀
      simp only [kernel, Int.cast_mul, Int.cast_natCast]
      field_simp
    · rfl
  · rw [fc_stretch_eq_zero_of_not_dvd hd₀ hn, if_neg (fun h => hn (hiff.mp h.2))]

private def oddIndex (m : ℕ) : ℕ := 2 * m + 1

private lemma odd_oddIndex (m : ℕ) : Odd (oddIndex m) := ⟨m, rfl⟩

private abbrev mob (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℤ)

private def circleSum (M : ℕ) : C → ℂ :=
  ∑ m ∈ Finset.range M, (mob (oddIndex m) / (oddIndex m : ℂ)) • stretch (oddIndex m)

private def circleSine : C → ℂ :=
  kernel 1 • (fourier (T := 1) 1 : C → ℂ) +
    kernel (-1) • (fourier (T := 1) (-1) : C → ℂ)

private def circleError (M : ℕ) : C → ℂ := circleSum M - circleSine

private lemma circleSum_coe (M : ℕ) (x : ℝ) :
    circleSum M (x : C) = (partialSum M x : ℂ) := by
  simp only [circleSum, partialSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stretch_coe,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one,
    oddIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro m hm
  ring

private lemma circleSine_coe (x : ℝ) :
    circleSine (x : C) = ((4 / π * Real.sin (2 * π * x) : ℝ) : ℂ) := by
  let t : ℝ := 2 * π * x
  have hp : fourier 1 (x : C) = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast [t]
    ring_nf
  have hn : fourier (-1) (x : C) = Complex.exp ((-(t : ℂ)) * Complex.I) := by
    rw [fourier_coe_apply]
    push_cast [t]
    ring_nf
  simp only [circleSine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, hn, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sin]
  simp only [t, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  simp only [kernel, Int.cast_one, Int.cast_neg, mul_one]
  field_simp [hpC, Complex.I_ne_zero]
  ring

private lemma memLp_stretch (d : ℕ) : MemLp (stretch d) 2 haar :=
  MemLp.of_bound (measurable_stretch d).aestronglyMeasurable 1
    (ae_of_all _ fun x => norm_wave_le_one ((d : ℤ) • x))

private lemma memLp_fourier (n : ℤ) : MemLp (fourier (T := 1) n : C → ℂ) 2 haar := by
  apply MemLp.of_bound (map_continuous (fourier n)).aestronglyMeasurable 1
  apply ae_of_all
  intro x
  rw [fourier_apply, Circle.norm_coe]

private lemma memLp_circleSum (M : ℕ) : MemLp (circleSum M) 2 haar := by
  apply memLp_finsetSum'
  intro m hm
  exact (memLp_stretch _).const_smul _

private lemma memLp_circleSine : MemLp circleSine 2 haar :=
  ((memLp_fourier 1).const_smul _).add ((memLp_fourier (-1)).const_smul _)

private lemma fc_add {f g : C → ℂ} (hf : Integrable f haar) (hg : Integrable g haar) (n : ℤ) :
    fc (f + g) n = fc f n + fc g n :=
  congrFun (fourierCoeff.add hf hg) n

private lemma fc_smul (c : ℂ) (f : C → ℂ) (n : ℤ) :
    fc (c • f) n = c * fc f n :=
  fourierCoeff.const_smul f c n

private lemma fc_sub {f g : C → ℂ} (hf : Integrable f haar) (hg : Integrable g haar) (n : ℤ) :
    fc (f - g) n = fc f n - fc g n := by
  rw [sub_eq_add_neg, fc_add hf hg.neg, ← neg_one_smul ℂ g, fc_smul, neg_one_mul, sub_eq_add_neg]

private lemma fc_circleSine (n : ℤ) :
    fc circleSine n = if n.natAbs = 1 then kernel n else 0 := by
  have hi (k : ℤ) : Integrable (kernel k • (fourier (T := 1) k : C → ℂ)) haar :=
    MemLp.integrable (by norm_num) ((memLp_fourier k).const_smul _)
  have h (k : ℤ) : fc (fourier (T := 1) k) n = if n = k then 1 else 0 := by
    change fourierCoeff (fourier (T := 1) k) n = _
    rw [fourierCoeff_fourier, Pi.single_apply]
  rw [circleSine, fc_add (hi 1) (hi (-1)) n, fc_smul, fc_smul, h, h]
  by_cases hp : n = 1
  · subst n
    norm_num
  by_cases hn : n = -1
  · subst n
    norm_num
  have ha : n.natAbs ≠ 1 := by omega
  simp [hp, hn, ha]

private def truncatedDivisors (n M : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d < 2 * M)

private lemma sum_oddIndex (M n : ℕ) (hn : Odd n) :
    (∑ m ∈ Finset.range M, if oddIndex m ∣ n then mob (oddIndex m) else 0) =
      ∑ d ∈ truncatedDivisors n M, mob d := by
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hn
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => oddIndex m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm, hmn⟩ := Finset.mem_filter.mp hm
    have hm' := Finset.mem_range.mp hm
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨hmn, hn0⟩, by dsimp [oddIndex]; omega⟩
  · intro a ha b hb hab
    dsimp [oddIndex] at hab
    omega
  · intro d hd
    obtain ⟨hd, hdM⟩ := Finset.mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    obtain ⟨k, hk⟩ := hdvd
    have hodd : Odd d := (Nat.odd_mul.mp (hk ▸ hn)).1
    obtain ⟨m, hm⟩ := hodd
    have he : oddIndex m = d := hm.symm
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, he.symm ▸ Nat.dvd_of_mem_divisors hd⟩, he⟩
    unfold oddIndex at he
    omega

private lemma fc_circleSum (M : ℕ) (n : ℤ) :
    fc (circleSum M) n =
      if Odd n then kernel n * (∑ d ∈ truncatedDivisors n.natAbs M, mob d) else 0 := by
  have hi (m : ℕ) : Integrable
      ((mob (oddIndex m) / (oddIndex m : ℂ)) • stretch (oddIndex m)) haar :=
    MemLp.integrable (by norm_num) ((memLp_stretch _).const_smul _)
  have h := congrFun (fourierCoeff.sum (Finset.range M)
    (fun m => (mob (oddIndex m) / (oddIndex m : ℂ)) • stretch (oddIndex m))
    (fun m _ => hi m)) n
  simp only [Finset.sum_apply] at h
  change fc (circleSum M) n = ∑ m ∈ Finset.range M,
    fc ((mob (oddIndex m) / (oddIndex m : ℂ)) • stretch (oddIndex m)) n at h
  rw [h]
  simp only [fc_smul, fc_stretch (odd_oddIndex _)]
  by_cases hn : Odd n
  · simp only [hn, true_and, if_true]
    rw [← sum_oddIndex M n.natAbs (Int.natAbs_odd.mpr hn), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hd : oddIndex m ∣ n.natAbs
    · have hdC : (oddIndex m : ℂ) ≠ 0 := by
        exact_mod_cast (show oddIndex m ≠ 0 by unfold oddIndex; omega)
      rw [if_pos hd, if_pos hd]
      field_simp
    · simp [hd]
  · simp [hn]

private lemma fc_circleError (M : ℕ) (n : ℤ) :
    fc (circleError M) n = if Odd n then
      kernel n * ((∑ d ∈ truncatedDivisors n.natAbs M, mob d) -
        (if n.natAbs = 1 then 1 else 0)) else 0 := by
  rw [circleError, fc_sub (MemLp.integrable (by norm_num) (memLp_circleSum M))
    (MemLp.integrable (by norm_num) memLp_circleSine), fc_circleSum, fc_circleSine]
  by_cases hn : Odd n
  · by_cases h : n.natAbs = 1 <;> simp [hn, h, mul_sub]
  · have h : n.natAbs ≠ 1 := by
      intro hx
      apply hn
      simp [← Int.natAbs_odd, hx]
    simp [hn, h]

private lemma sum_mob_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, mob d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * ↑ArithmeticFunction.zeta) n =
    (1 : ArithmeticFunction ℂ) n at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa only [ArithmeticFunction.intCoe_apply] using h

private lemma fc_error_eventually_zero (n : ℤ) :
    ∀ᶠ M : ℕ in atTop, fc (circleError M) n = 0 := by
  filter_upwards [eventually_ge_atTop n.natAbs] with M hM
  rw [fc_circleError]
  by_cases hn : Odd n
  · have hn0 : n.natAbs ≠ 0 := by
      intro hz
      have hh := Int.natAbs_odd.mpr hn
      simp [hz] at hh
    have he : truncatedDivisors n.natAbs M = n.natAbs.divisors := by
      apply Finset.filter_eq_self.mpr
      intro d hd
      have h := Nat.divisor_le hd
      omega
    rw [if_pos hn, he, sum_mob_divisors, sub_self, mul_zero]
  · rw [if_neg hn]

private abbrev DivisorPair (n : ℕ) := (↥n.divisors) × (↥n.divisors)

/-- A pair of divisors `d, e` of `n` determines a factorization of `n` into four factors.
The gcd and the two quotients recover the pair. -/
private def factorPair : (Σ n : ℕ, DivisorPair n) → ℕ × ℕ × ℕ × ℕ
  | ⟨n, d, e⟩ =>
      (Nat.gcd d e, (d : ℕ) / Nat.gcd d e, (e : ℕ) / Nat.gcd d e, n / Nat.lcm d e)

private def factorProduct (a : ℕ × ℕ × ℕ × ℕ) : ℕ := a.1 * a.2.1 * a.2.2.1 * a.2.2.2

private lemma factorPair_prod (x : Σ n : ℕ, DivisorPair n) :
    factorProduct (factorPair x) = x.1 := by
  obtain ⟨n, d, e⟩ := x
  let g := Nat.gcd d.val e.val
  let l := Nat.lcm d.val e.val
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors d.property)
  have hl : l ∣ n := Nat.lcm_dvd (Nat.dvd_of_mem_divisors d.property)
    (Nat.dvd_of_mem_divisors e.property)
  have hd : g * (d.val / g) = d.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he : g * (e.val / g) = e.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h : g * (d.val / g) * (e.val / g) = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (g * (d.val / g) * (e.val / g)) =
        (g * (d.val / g)) * (g * (e.val / g)) := by ring
      _ = g * l := by rw [hd, he, Nat.gcd_mul_lcm]
  change g * (d.val / g) * (e.val / g) * (n / l) = n
  rw [h, Nat.mul_div_cancel' hl]

private lemma factorPair_injective : Function.Injective factorPair := by
  rintro ⟨n, d, e⟩ ⟨m, d', e'⟩ h
  have hnm : n = m := (factorPair_prod _).symm.trans ((congrArg factorProduct h).trans (factorPair_prod _))
  subst m
  have hd : d = d' := by
    apply Subtype.ext
    have hm := congrArg (fun a : ℕ × ℕ × ℕ × ℕ => a.1 * a.2.1) h
    simpa only [factorPair, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using hm
  have he : e = e' := by
    apply Subtype.ext
    have hm := congrArg (fun a : ℕ × ℕ × ℕ × ℕ => a.1 * a.2.2.1) h
    simpa only [factorPair, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using hm
  subst d'
  subst e'
  rfl

private lemma summable_divisor_density :
    Summable (fun n : ℕ => ((n.divisors.card : ℝ) / n) ^ 2) := by
  let w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2
  have hw : Summable w := Real.summable_one_div_nat_pow.mpr (by decide)
  have h0 : 0 ≤ w := fun n => by dsimp [w]; positivity
  have h2 := hw.mul_of_nonneg hw h0 h0
  have h20 : ∀ a : ℕ × ℕ, 0 ≤ w a.1 * w a.2 := fun a => mul_nonneg (h0 _) (h0 _)
  have h3 := hw.mul_of_nonneg h2 h0 h20
  have h30 : ∀ a : ℕ × ℕ × ℕ, 0 ≤ w a.1 * (w a.2.1 * w a.2.2) :=
    fun a => mul_nonneg (h0 _) (h20 _)
  have h4 := hw.mul_of_nonneg h3 h0 h30
  have h := h4.comp_injective factorPair_injective
  have he (a : ℕ × ℕ × ℕ × ℕ) :
      w a.1 * (w a.2.1 * (w a.2.2.1 * w a.2.2.2)) = w (factorProduct a) := by
    simp only [w, factorProduct, Nat.cast_mul, mul_pow, one_div, mul_inv]
    ac_rfl
  change Summable (fun x : Σ n : ℕ, DivisorPair n =>
    w (factorPair x).1 * (w (factorPair x).2.1 *
      (w (factorPair x).2.2.1 * w (factorPair x).2.2.2))) at h
  simp_rw [he, factorPair_prod] at h
  have hs := ((summable_sigma_of_nonneg (f := fun x : Σ n : ℕ, DivisorPair n => w x.1)
    (fun x => h0 x.1)).mp h).2
  convert hs using 1
  funext n
  rw [tsum_fintype]
  simp [DivisorPair, Fintype.card_prod, Fintype.card_coe, w]
  ring

private lemma norm_kernel (n : ℤ) :
    ‖kernel n‖ = (2 / π) / (n.natAbs : ℝ) := by
  simp only [kernel, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_intCast]
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Real.norm_eq_abs,
    abs_of_pos pi_pos, div_div]
  norm_num

private lemma norm_mob_le_one (d : ℕ) : ‖mob d‖ ≤ 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma norm_fc_error_le (M : ℕ) (n : ℤ) :
    ‖fc (circleError M) n‖ ≤ (4 / π) * ((n.natAbs.divisors.card : ℝ) / n.natAbs) := by
  rw [fc_circleError]
  by_cases hn : Odd n
  · have hn0 : n.natAbs ≠ 0 := by
      intro hz
      have hh := Int.natAbs_odd.mpr hn
      simp [hz] at hh
    have hc : 1 ≤ n.natAbs.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
    have hcR : (1 : ℝ) ≤ n.natAbs.divisors.card := by exact_mod_cast hc
    let D := truncatedDivisors n.natAbs M
    have hcard : D.card ≤ n.natAbs.divisors.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcardR : (D.card : ℝ) ≤ n.natAbs.divisors.card := by exact_mod_cast hcard
    have hsum : ‖∑ d ∈ D, mob d‖ ≤ (D.card : ℝ) := calc
      ‖∑ d ∈ D, mob d‖ ≤ ∑ d ∈ D, ‖mob d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ D, (1 : ℝ) := Finset.sum_le_sum (fun d _ => norm_mob_le_one d)
      _ = _ := by simp
    let a : ℂ := if n.natAbs = 1 then 1 else 0
    have ha : ‖a‖ ≤ 1 := by
      dsimp [a]
      split_ifs <;> simp
    have hb : ‖(∑ d ∈ D, mob d) - a‖ ≤ 2 * (n.natAbs.divisors.card : ℝ) := by
      have h := (norm_sub_le (∑ d ∈ D, mob d) a).trans (add_le_add hsum ha)
      linarith
    rw [if_pos hn, norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by rw [norm_kernel]; ring)
  · rw [if_neg hn, norm_zero]
    positivity

private def majorant (n : ℤ) : ℝ :=
  (4 / π) ^ 2 * ((n.natAbs.divisors.card : ℝ) / n.natAbs) ^ 2

private lemma summable_majorant : Summable majorant := by
  change Summable (fun n : ℤ => (4 / π) ^ 2 * ((n.natAbs.divisors.card : ℝ) / n.natAbs) ^ 2)
  apply Summable.mul_left
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
    And.intro summable_divisor_density summable_divisor_density

private lemma parseval_error (M : ℕ) :
    (∑' n : ℤ, ‖fc (circleError M) n‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2 := by
  have h : MemLp (circleError M) 2 haar := (memLp_circleSum M).sub memLp_circleSine
  have hP := tsum_sq_fourierCoeff (h.toLp (circleError M))
  rw [fourierCoeff_congr_ae h.coeFn_toLp] at hP
  calc
    _ = ∫ x : C, ‖h.toLp (circleError M) x‖ ^ 2 ∂haar := hP
    _ = ∫ x : C, ‖circleError M x‖ ^ 2 ∂haar := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage 1 0 (fun x : C => ‖circleError M x‖ ^ 2), zero_add]
      apply intervalIntegral.integral_congr
      intro x _
      change ‖circleError M (x : C)‖ ^ 2 =
        (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2
      rw [circleError, Pi.sub_apply, circleSum_coe, circleSine_coe,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma convergence :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (M : ℕ) (n : ℤ) => ‖fc (circleError M) n‖ ^ 2)
    (g := fun _ => (0 : ℝ)) summable_majorant ?_ ?_
  · simpa only [parseval_error, tsum_zero] using h
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [fc_error_eventually_zero n] with M hM
    simp [hM]
  · apply Eventually.of_forall
    intro M n
    rw [Real.norm_of_nonneg (sq_nonneg _), majorant, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fc_error_le M n) 2

end

end OMA.Proof_mo_353785

theorem OMA.solution : type_of% @OMA.S_mo_353785.main :=
  OMA.Proof_mo_353785.convergence
