import OMAStatements.S_mo_504287

namespace OMA.P_mo_504287

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def chi : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chi_nonprincipal : chi ≠ 1 := by
  intro h
  have hu : IsUnit (3 : ZMod 4) := by
    let u : (ZMod 4)ˣ := ⟨3, 3, by decide, by decide⟩
    exact u.isUnit
  have hv := congrArg (fun c : DirichletCharacter ℂ 4 => c (3 : ZMod 4)) h
  have hc := ZMod.χ₄_nat_three_mod_four (n := 3) (by decide)
  norm_num [chi, MulChar.ringHomComp_apply, MulChar.one_apply hu, hc] at hv

private noncomputable def oddWeight (k : ℕ) : ℝ :=
  if k % 2 = 0 then 0 else ArithmeticFunction.vonMangoldt k

private noncomputable def oddSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), oddWeight k

private theorem oddWeight_nonneg (k : ℕ) : 0 ≤ oddWeight k := by
  unfold oddWeight
  split
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

private theorem phase (k : ℕ) :
    Complex.exp ((2 * Real.pi * (k : ℝ) * (1 / 4) : ℝ) * Complex.I) =
      Complex.I ^ k := by
  calc
    _ = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) := by congr 1; push_cast; ring
    _ = Complex.I ^ k := by rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]


private theorem matched (k : ℕ) :
    (ArithmeticFunction.vonMangoldt k : ℂ) * chi (k : ZMod 4) * Complex.I ^ k =
      (oddWeight k : ℂ) * Complex.I := by
  by_cases h : k % 2 = 0
  · have hc : ZMod.χ₄ (k : ZMod 4) = 0 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [h]
    simp [chi, MulChar.ringHomComp_apply, hc, oddWeight, h]
  · have h₁ : k % 2 = 1 := by omega
    have hk : k = (k / 2) * 2 + 1 := by omega
    have hi : Complex.I ^ k = (-1 : ℂ) ^ (k / 2) * Complex.I := by
      conv_lhs => rw [hk]
      rw [pow_succ, pow_mul', Complex.I_sq]
    have hsign : (-1 : ℂ) ^ (k / 2) * (-1 : ℂ) ^ (k / 2) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hi]
    simp only [chi, MulChar.ringHomComp_apply, ZMod.χ₄_eq_neg_one_pow h₁, map_pow,
      map_neg, map_one, oddWeight, if_neg h]
    rw [mul_assoc, ← mul_assoc ((-1 : ℂ) ^ (k / 2)), hsign, one_mul]

private theorem peak (n : ℕ) :
    ‖OMA.S_mo_504287.twistedSum chi ((n + 1 : ℕ) : ℝ) (1 / 4)‖ = oddSum n := by
  have hv :
      OMA.S_mo_504287.twistedSum chi ((n + 1 : ℕ) : ℝ) (1 / 4) =
        (oddSum n : ℂ) * Complex.I := by
    simp only [OMA.S_mo_504287.twistedSum, Nat.ceil_natCast, phase, matched, oddSum]
    push_cast
    rw [Finset.sum_mul]
  have h : 0 ≤ oddSum n := Finset.sum_nonneg fun k _ => oddWeight_nonneg k
  rw [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

private theorem primeContribution (n : ℕ) :
    Chebyshev.theta n ≤ oddSum n + Real.log 2 := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
  have heq : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k
    simp [Finset.mem_range]
  rw [heq]
  have hs : ∀ k ∈ Finset.range (n + 1),
      (if k.Prime then Real.log (k : ℝ) else 0) ≤
        oddWeight k + if k = 2 then Real.log 2 else 0 := by
    intro k _
    by_cases hp : k.Prime
    · rcases hp.eq_two_or_odd with rfl | ho
      · simp [oddWeight, Nat.prime_two]
      · have hn : k % 2 ≠ 0 := by omega
        have h2 : k ≠ 2 := by omega
        simp [hp, oddWeight, hn, h2, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · rw [if_neg hp]
      apply add_nonneg (oddWeight_nonneg k)
      split <;> positivity
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (oddWeight k + if k = 2 then Real.log 2 else 0) :=
      Finset.sum_le_sum hs
    _ ≤ oddSum n + Real.log 2 := by
      rw [Finset.sum_add_distrib]
      unfold oddSum
      rw [add_le_add_iff_left, Finset.sum_ite_eq']
      split
      · exact le_rfl
      · positivity

private theorem natSucc_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

private theorem logSucc_div_atTop :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  simpa [Function.comp_def, add_assoc] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp natSucc_atTop

private theorem sqrtLog_div_atTop :
    Tendsto (fun n : ℕ => Real.sqrt n * Real.log n / n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hs).const_mul 2
  simpa only [mul_zero] using hl.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsp := Real.sqrt_pos.2 hp
    simp only [Function.comp_def, pow_one, one_mul, add_zero, Real.log_sqrt hp.le]
    field_simp
    rw [Real.sq_sqrt hp.le])

private theorem eventually_linear :
    ∀ᶠ n : ℕ in atTop, (Real.log 2 / 2) * n ≤ oddSum n := by
  have hconst : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have herr :
      Tendsto (fun n : ℕ =>
        Real.log ((n : ℝ) + 1) / n + 2 * (Real.sqrt n * Real.log n / n) +
          Real.log 2 / n) atTop (𝓝 0) := by
    simpa using (logSucc_div_atTop.add (sqrtLog_div_atTop.const_mul 2)).add hconst
  have hlog : 0 < Real.log 2 := by positivity
  filter_upwards [herr.eventually (gt_mem_nhds (show 0 < Real.log 2 / 2 by positivity)),
      eventually_ge_atTop (1 : ℕ)] with n he hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he' : (Real.log ((n : ℝ) + 1) + 2 * (Real.sqrt n * Real.log n) + Real.log 2) /
      n < Real.log 2 / 2 := by
    simpa [add_div, mul_div_assoc] using he
  have h := (div_lt_iff₀ hp).mp he'
  linarith [Chebyshev.theta_ge n, primeContribution n]

private theorem expDiff (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem diffBound (n : ℕ) (β : ℝ) :
    ‖OMA.S_mo_504287.twistedSum chi ((n + 1 : ℕ) : ℝ) β -
        OMA.S_mo_504287.twistedSum chi ((n + 1 : ℕ) : ℝ) (1 / 4)‖ ≤
      ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) * (2 * Real.pi * ((n : ℝ) + 1) * |β - 1 / 4|)) := by
  simp only [OMA.S_mo_504287.twistedSum, Nat.ceil_natCast]
  rw [← Finset.sum_sub_distrib]
  have hlogn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(ArithmeticFunction.vonMangoldt k : ℂ) * chi (k : ZMod 4) *
          Complex.exp ((2 * Real.pi * (k : ℝ) * β : ℝ) * Complex.I) -
        (ArithmeticFunction.vonMangoldt k : ℂ) * chi (k : ZMod 4) *
          Complex.exp ((2 * Real.pi * (k : ℝ) * (1 / 4) : ℝ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          Real.log ((n : ℝ) + 1) * (2 * Real.pi * ((n : ℝ) + 1) * |β - 1 / 4|) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by
          have := Finset.mem_range.mp hk
          exact_mod_cast (show k ≤ n + 1 by omega)
        rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hchi : ‖chi (k : ZMod 4)‖ ≤ 1 := DirichletCharacter.norm_le_one chi _
        have hΛ : ArithmeticFunction.vonMangoldt k ≤ Real.log ((n : ℝ) + 1) := by
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp; exact hlogn
          · exact Real.log_le_log (by exact_mod_cast hpos) hk'
        have he := expDiff (2 * Real.pi * (k : ℝ) * β) (2 * Real.pi * (k : ℝ) * (1 / 4))
        have he' : |2 * Real.pi * (k : ℝ) * β - 2 * Real.pi * (k : ℝ) * (1 / 4)| ≤
            2 * Real.pi * ((n : ℝ) + 1) * |β - 1 / 4| := by
          rw [show 2 * Real.pi * (k : ℝ) * β - 2 * Real.pi * (k : ℝ) * (1 / 4) =
            (2 * Real.pi * k) * (β - 1 / 4) by ring, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * k)]
          gcongr
        have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := k)
        calc ArithmeticFunction.vonMangoldt k * ‖chi (k : ZMod 4)‖ *
              ‖Complex.exp ((2 * Real.pi * (k : ℝ) * β : ℝ) * Complex.I) -
                Complex.exp ((2 * Real.pi * (k : ℝ) * (1 / 4) : ℝ) * Complex.I)‖
            ≤ ArithmeticFunction.vonMangoldt k * 1 *
                (2 * Real.pi * ((n : ℝ) + 1) * |β - 1 / 4|) := by
              gcongr
              exact he.trans he'
          _ ≤ _ := by rw [mul_one]; gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private theorem final_ratio (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.log (4 * ((n : ℝ) + 1)) ^ 5 / n) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) by
      linarith [Nat.cast_nonneg (α := ℝ) n]) natSucc_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (4 * ((n : ℝ) + 1)) ^ 5 / n)
      atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop (1 / 4) (-1) 5 (by norm_num)).comp h4).congr' ?_
    filter_upwards with n
    simp only [Function.comp_def]
    congr 1
    ring
  simpa [mul_div_assoc] using hl.const_mul C

end OMA.P_mo_504287

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_mo_504287 OMA.P_mo_504287

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504287.main) := by
  rintro ⟨C, _, h⟩
  have he := (final_ratio (2500 * C)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn, hlin, herr⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (eventually_linear.and he)).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) + 1 with hN
  have hNc : ((n + 1 : ℕ) : ℝ) = N := by push_cast; rfl
  have hx : 2 ≤ ((n + 1 : ℕ) : ℝ) := by rw [hNc]; linarith
  have hNpos : 0 < N := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hLg : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  set Lg := Real.log N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  set ε : ℝ := 1 / (100 * N * Lg) with hε
  have hεpos : 0 < ε := by positivity
  have hεδ : ε ≤ 1 / N := by
    rw [hε]; apply one_div_le_one_div_of_le hNpos; nlinarith
  have hpi := Real.pi_lt_d2
  -- pointwise lower bound near 1/4
  have hlow : ∀ β ∈ Icc (1 / 4 - ε) (1 / 4 + ε),
      ((n : ℝ) ^ 2 / 25) ≤ ‖twistedSum chi ((n + 1 : ℕ) : ℝ) β‖ ^ 2 := by
    intro β hβ
    have hd := diffBound n β
    have hβ' : |β - 1 / 4| ≤ ε := by rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2]
    have hpk := peak n
    have htri := norm_sub_norm_le (twistedSum chi ((n + 1 : ℕ) : ℝ) (1 / 4))
      (twistedSum chi ((n + 1 : ℕ) : ℝ) β)
    rw [norm_sub_rev] at htri
    have hbound : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) * (2 * Real.pi * ((n : ℝ) + 1) * |β - 1 / 4|))
        ≤ 2 * Real.pi * N / 100 := by
      rw [← hN, ← hLgdef]
      calc N * (Lg * (2 * Real.pi * N * |β - 1 / 4|)) ≤ N * (Lg * (2 * Real.pi * N * ε)) := by
            gcongr
        _ = 2 * Real.pi * N / 100 := by rw [hε]; field_simp
    have hS : (n : ℝ) / 5 ≤ ‖twistedSum chi ((n + 1 : ℕ) : ℝ) β‖ := by
      have : Real.log 2 / 2 * n - 2 * Real.pi * N / 100 ≤
          ‖twistedSum chi ((n + 1 : ℕ) : ℝ) β‖ := by linarith
      nlinarith
    have h0 : (0 : ℝ) ≤ n / 5 := by positivity
    have := pow_le_pow_left₀ h0 hS 2
    nlinarith
  have hcont :
      Continuous (fun β : ℝ => ‖twistedSum chi ((n + 1 : ℕ) : ℝ) β‖ ^ 2) := by
    unfold twistedSum
    fun_prop
  have hbig := h 4 (by decide) chi chi_nonprincipal _ hx (1 / 4) (1 / N)
    (by rw [hNc]) (by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith)
  have hsmall_sub : Icc (1 / 4 - ε) (1 / 4 + ε) ⊆ Icc (1 / 4 - 1 / N) (1 / 4 + 1 / N) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hmono := setIntegral_mono_set (μ := volume)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_of_all _ (fun _ => by positivity)) hsmall_sub.eventuallyLE
  have hcin : IntegrableOn (fun _ : ℝ => (n : ℝ) ^ 2 / 25) (Icc (1 / 4 - ε) (1 / 4 + ε)) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hm := setIntegral_mono_on hcin (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc hlow
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hm
  have hchain := hm.trans (hmono.trans hbig)
  rw [hNc] at hchain
  -- hchain : (1/4+ε - (1/4-ε)) * (n^2/25) ≤ C * (1/N) * N * log (4 * N)^4
  have hL4 : Lg ≤ Real.log (4 * N) := Real.log_le_log hNpos (by linarith)
  have hL4pos : 0 < Real.log (4 * N) := by linarith
  have hrhs : C * (1 / N) * N * Real.log ((4 : ℕ) * N) ^ 4 = C * Real.log (4 * N) ^ 4 := by
    push_cast; field_simp
  rw [hrhs] at hchain
  have herr' : 2500 * C * Real.log (4 * N) ^ 5 < n := by
    have hnpos : (0 : ℝ) < n := by linarith
    have := (div_lt_iff₀ hnpos).mp herr
    linarith
  -- 2ε n²/25 = 2 n² / (2500 N Lg) ≤ C log(4N)^4
  have hkey : (n : ℝ) ^ 2 * 2 ≤ 2500 * C * Real.log (4 * N) ^ 4 * (N * Lg) := by
    have h1 : (1 / 4 + ε - (1 / 4 - ε)) * ((n : ℝ) ^ 2 / 25) = (n : ℝ) ^ 2 * 2 / (2500 * (N * Lg)) := by
      rw [hε]; field_simp; ring
    rw [h1, div_le_iff₀ (by positivity)] at hchain
    linarith
  have hCpos : 0 < C := by assumption
  have hP : 0 ≤ C * Real.log (4 * N) ^ 4 := by positivity
  -- N ≤ 2n and Lg ≤ log(4N)
  have hNn : N ≤ 2 * n := by linarith
  have h3 : 2500 * C * Real.log (4 * N) ^ 4 * (N * Lg) ≤
      2500 * C * Real.log (4 * N) ^ 4 * (2 * n * Real.log (4 * N)) := by
    gcongr
  have h5 : 2500 * C * Real.log (4 * N) ^ 4 * (2 * n * Real.log (4 * N)) =
      2 * n * (2500 * C * Real.log (4 * N) ^ 5) := by ring
  have hnpos : (0 : ℝ) < n := by linarith
  nlinarith
