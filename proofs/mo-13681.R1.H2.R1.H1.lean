import OMAReductions.R_mo_13681_R1_H2_R1

open PeriodPair Filter Topology

private lemma isOpen_compl_lattice_sdiff_zero (L : PeriodPair) :
    IsOpen ((L.lattice \ {(0 : ℂ)})ᶜ) := by
  exact L.isOpen_compl_lattice_sdiff

private lemma hasDerivAt_inv_sq {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹) (-2 * (z ^ 3)⁻¹) z := by
  have hi := (hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)
  have heq : -((2 : ℕ) * z ^ (2 - 1)) / (z ^ 2) ^ 2 = -2 * (z ^ 3)⁻¹ := by
    field_simp [hz]
    norm_num
    ring
  rw [heq] at hi
  exact hi

private lemma hasDerivAt_inv_cube {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => -2 * (w ^ 3)⁻¹) (6 * (z ^ 4)⁻¹) z := by
  have hi := ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz)).const_mul (-2)
  have heq : -2 * (-((3 : ℕ) * z ^ (3 - 1)) / (z ^ 3) ^ 2) = 6 * (z ^ 4)⁻¹ := by
    field_simp [hz]
    norm_num
    ring
  rw [heq] at hi
  exact hi

private lemma P0_ode_eventuallyEq (L : PeriodPair) (hg2 : L.g₂ = 0) :
    (fun z : ℂ => z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z) =ᶠ[𝓝 (0 : ℂ)]
    (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2) := by
  have hP0_an : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
  have h0_mem : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem
  have h_notL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    have hmem : ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) :=
      L.isOpen_compl_lattice_sdiff.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz hz0 hzL
    exact hz ⟨hzL, hz0⟩
  have h_eq_P : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘[L] z = (z ^ 2)⁻¹ + (L.weierstrassPExcept 0) z := by
    filter_upwards [h_notL] with z _
    have := L.weierstrassPExcept_def ⟨0, h0_mem⟩ z
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, inv_zero] at this
    rw [this]
    ring
  have h_deriv1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z = -2 * (z ^ 3)⁻¹ + deriv (L.weierstrassPExcept 0) z := by
    filter_upwards [h_notL, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    have hsub : ℘[L] =ᶠ[𝓝 z] (fun w => (w ^ 2)⁻¹ + (L.weierstrassPExcept 0) w) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w _
      have := L.weierstrassPExcept_def ⟨0, h0_mem⟩ w
      simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, inv_zero] at this
      rw [this]
      ring
    have hd1 : HasDerivAt (fun w : ℂ => (w ^ 2)⁻¹) (-2 * (z ^ 3)⁻¹) z := hasDerivAt_inv_sq hz0'
    have hd2 : HasDerivAt (L.weierstrassPExcept 0) (deriv (L.weierstrassPExcept 0) z) z :=
      (L.analyticOnNhd_weierstrassPExcept 0 z (fun h => hz h.1)).differentiableAt.hasDerivAt
    rw [← L.deriv_weierstrassP, hsub.deriv_eq]
    exact (hd1.add hd2).deriv
  have hP'_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z ≠ 0 := by
    have hcont : ContinuousAt (fun z : ℂ => -2 + z ^ 3 * deriv (L.weierstrassPExcept 0) z) 0 :=
      continuousAt_const.add ((continuous_pow 3).continuousAt.mul hP0_an.deriv.continuousAt)
    have hne0 : ∀ᶠ z in 𝓝 (0 : ℂ), -2 + z ^ 3 * deriv (L.weierstrassPExcept 0) z ≠ 0 :=
      hcont.eventually_ne (by simp)
    filter_upwards [h_deriv1, nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with z hzP' hnz hz0 hzero
    have hz0' : z ≠ 0 := hz0
    apply hnz
    have : z ^ 3 * ℘'[L] z = -2 + z ^ 3 * deriv (L.weierstrassPExcept 0) z := by
      rw [hzP']
      field_simp [hz0']
    rw [hzero, mul_zero] at this
    exact this.symm
  have h_ode_P : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv ℘'[L] z = 6 * ℘[L] z ^ 2 := by
    filter_upwards [h_notL, hP'_ne] with z hz hzp
    have hrel : (fun w => ℘'[L] w ^ 2) =ᶠ[𝓝 z] (fun w => 4 * ℘[L] w ^ 3 - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      have := L.derivWeierstrassP_sq w hw
      rw [hg2, zero_mul, sub_zero] at this
      exact this
    have hdp : HasDerivAt ℘[L] (℘'[L] z) z := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
    have hdp' : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
      (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
    have hL_d : HasDerivAt (fun w => ℘'[L] w ^ 2) (2 * ℘'[L] z * deriv ℘'[L] z) z := by
      have hp : HasDerivAt (fun w => ℘'[L] w ^ 2) ((2 : ℕ) * ℘'[L] z ^ (2 - 1) * deriv ℘'[L] z) z :=
        hdp'.pow 2
      simpa [mul_assoc] using hp
    have hR_d : HasDerivAt (fun w => 4 * ℘[L] w ^ 3 - L.g₃) (12 * ℘[L] z ^ 2 * ℘'[L] z) z := by
      have hp : HasDerivAt (fun w => ℘[L] w ^ 3) ((3 : ℕ) * ℘[L] z ^ (3 - 1) * ℘'[L] z) z :=
        hdp.pow 3
      have hd := (hp.const_mul 4).sub_const L.g₃
      have heq : 4 * ((3 : ℕ) * ℘[L] z ^ (3 - 1) * ℘'[L] z) = 12 * ℘[L] z ^ 2 * ℘'[L] z := by
        norm_num; ring
      rw [heq] at hd
      exact hd
    have heq_d : 2 * ℘'[L] z * deriv ℘'[L] z = 12 * ℘[L] z ^ 2 * ℘'[L] z := by
      have := hrel.deriv_eq
      rw [hL_d.deriv, hR_d.deriv] at this
      exact this
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hzp)
    linear_combination heq_d
  have h_punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z = 12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2 := by
    filter_upwards [h_notL, h_eq_P, h_ode_P, self_mem_nhdsWithin] with z hz hzP hzode hz0
    have hz0' : z ≠ 0 := hz0
    have hsub : ℘'[L] =ᶠ[𝓝 z] (fun w => -2 * (w ^ 3)⁻¹ + deriv (L.weierstrassPExcept 0) w) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
        isOpen_ne.mem_nhds hz0'] with w hw hw0
      have hsub2 : ℘[L] =ᶠ[𝓝 w] (fun u => (u ^ 2)⁻¹ + (L.weierstrassPExcept 0) u) := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with u _
        have := L.weierstrassPExcept_def ⟨0, h0_mem⟩ u
        simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, inv_zero] at this
        rw [this]
        ring
      have hd1 : HasDerivAt (fun u : ℂ => (u ^ 2)⁻¹) (-2 * (w ^ 3)⁻¹) w := hasDerivAt_inv_sq hw0
      have hd2 : HasDerivAt (L.weierstrassPExcept 0) (deriv (L.weierstrassPExcept 0) w) w :=
        (L.analyticOnNhd_weierstrassPExcept 0 w (fun h => hw h.1)).differentiableAt.hasDerivAt
      rw [← L.deriv_weierstrassP, hsub2.deriv_eq]
      exact (hd1.add hd2).deriv
    have hd1 : HasDerivAt (fun w : ℂ => -2 * (w ^ 3)⁻¹) (6 * (z ^ 4)⁻¹) z := hasDerivAt_inv_cube hz0'
    have hd2 : HasDerivAt (deriv (L.weierstrassPExcept 0)) (deriv (deriv (L.weierstrassPExcept 0)) z) z :=
      ((L.analyticOnNhd_weierstrassPExcept 0 z (fun h => hz h.1)).deriv).differentiableAt.hasDerivAt
    have hdd : deriv ℘'[L] z = 6 * (z ^ 4)⁻¹ + iteratedDeriv 2 (L.weierstrassPExcept 0) z := by
      rw [hsub.deriv_eq, (hd1.fun_add hd2).deriv, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hdd, hzP] at hzode
    have h4 : z ^ 4 * (6 * (z ^ 4)⁻¹ + iteratedDeriv 2 (L.weierstrassPExcept 0) z) =
        z ^ 4 * (6 * ((z ^ 2)⁻¹ + (L.weierstrassPExcept 0) z) ^ 2) := congrArg (fun x => z ^ 4 * x) hzode
    field_simp [hz0'] at h4
    have h2 : z ^ 2 * (z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z -
        (12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2)) = 0 := by
      linear_combination h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hz0'))
  have h0_eq : (0 : ℂ) ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) 0 =
      12 * (L.weierstrassPExcept 0) 0 + 6 * (0 : ℂ) ^ 2 * (L.weierstrassPExcept 0) 0 ^ 2 := by
    have hP00 : (L.weierstrassPExcept 0) 0 = 0 := by
      simp [weierstrassPExcept]
    simp [hP00]
  rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp h_punct
  refine ⟨ε, hε, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; exact h0_eq
  · exact hball ⟨hz, hz0⟩

private lemma G_eq_zero_of_not_six_dvd (L : PeriodPair) (hg2 : L.g₂ = 0) :
    ∀ k : ℕ, 3 ≤ k → ¬ (6 ∣ k) → L.G k = 0 := by
  have hP0_an : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
  have hcd : ContDiffAt ℂ ⊤ (L.weierstrassPExcept 0) 0 := hP0_an.contDiffAt
  have hode := P0_ode_eventuallyEq L hg2
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk3 hnd6
    by_cases hodd : Odd k
    · exact L.G_eq_zero_of_odd k hodd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      exact hodd ⟨1, by omega⟩
    by_cases hkeq4 : k = 4
    · subst hkeq4
      unfold PeriodPair.g₂ at hg2
      exact (mul_eq_zero.mp hg2).resolve_left (by norm_num)
    have hk8 : 8 ≤ k := by
      have : k % 2 = 0 := by
        rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨m, hm⟩ := hodd
        omega
      omega
    set n : ℕ := k - 2 with hn_def
    have hn6 : 6 ≤ n := by omega
    have hkn : n + 2 = k := by omega
    have hderiv_eq : iteratedDeriv n (fun z : ℂ => z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z) 0 =
        iteratedDeriv n (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2) 0 :=
      hode.iteratedDeriv_eq n
    have hcd2 : ContDiffAt ℂ ⊤ (iteratedDeriv 2 (L.weierstrassPExcept 0)) 0 := by
      have : iteratedDeriv 2 (L.weierstrassPExcept 0) = deriv (deriv (L.weierstrassPExcept 0)) := by
        ext z; simp [iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]
      exact hP0_an.deriv.deriv.contDiffAt
    have hcd_pow2 : ContDiffAt ℂ ⊤ (fun z : ℂ => (L.weierstrassPExcept 0) z ^ 2) 0 := hcd.pow 2
    have hmul_z2 : ∀ (f : ℂ → ℂ), ContDiffAt ℂ ⊤ f 0 →
        iteratedDeriv n (fun z : ℂ => z ^ 2 * f z) 0 =
        (n * (n - 1) : ℂ) * iteratedDeriv (n - 2) f 0 := by
      intro f hf
      have hz2 : ContDiffAt ℂ ⊤ (fun z : ℂ => z ^ 2) 0 := contDiffAt_id.pow 2
      rw [iteratedDeriv_fun_mul (hz2.of_le (by simp)) (hf.of_le (by simp))]
      rw [Finset.sum_eq_single 2]
      · have hd2 : iteratedDeriv 2 (fun z : ℂ => z ^ 2) 0 = 2 := by
          simp [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hd2]
        have hch : (Nat.choose n 2 : ℂ) * 2 = (n * (n - 1) : ℂ) := by
          have := Nat.choose_two_right n
          have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
            rw [this]
            exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
          have hcast : ((Nat.choose n 2 * 2 : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) :=
            congrArg Nat.cast h2
          simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using hcast
        rw [hch]
      · intro i hi hne
        have : iteratedDeriv i (fun z : ℂ => z ^ 2) 0 = 0 := by
          match i with
          | 0 => simp
          | 1 => simp [iteratedDeriv_one]
          | 2 => exact absurd rfl hne
          | m + 3 =>
            simp [iteratedDeriv_fun_pow_zero]
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hLHS : iteratedDeriv n (fun z : ℂ => z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z) 0 =
        (n * (n - 1) : ℂ) * iteratedDeriv n (L.weierstrassPExcept 0) 0 := by
      rw [hmul_z2 _ hcd2]
      congr 1
      have : n - 2 + 2 = n := by omega
      simp only [iteratedDeriv_eq_iterate]
      rw [← Function.iterate_add_apply, this]
    have hRHS_add :
        iteratedDeriv n (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2) 0 =
        12 * iteratedDeriv n (L.weierstrassPExcept 0) 0 +
        6 * ((n * (n - 1) : ℂ) * iteratedDeriv (n - 2) (fun z : ℂ => (L.weierstrassPExcept 0) z ^ 2) 0) := by
      have ha : ContDiffAt ℂ ⊤ (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z) 0 := contDiffAt_const.mul hcd
      have hb : ContDiffAt ℂ ⊤ (fun z : ℂ => 6 * (z ^ 2 * (L.weierstrassPExcept 0) z ^ 2)) 0 :=
        contDiffAt_const.mul ((contDiffAt_id.pow 2).mul hcd_pow2)
      have heq_f : (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z + 6 * z ^ 2 * (L.weierstrassPExcept 0) z ^ 2) =
          (fun z : ℂ => 12 * (L.weierstrassPExcept 0) z + 6 * (z ^ 2 * (L.weierstrassPExcept 0) z ^ 2)) := by
        ext z; ring
      rw [heq_f, iteratedDeriv_fun_add (ha.of_le (by simp)) (hb.of_le (by simp)),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hmul_z2 _ hcd_pow2]
    have hsq_zero : iteratedDeriv (n - 2) (fun z : ℂ => (L.weierstrassPExcept 0) z ^ 2) 0 = 0 := by
      have heq_sq : (fun z : ℂ => (L.weierstrassPExcept 0) z ^ 2) = (fun z : ℂ => (L.weierstrassPExcept 0) z * (L.weierstrassPExcept 0) z) := by
        ext z; ring
      rw [heq_sq, iteratedDeriv_fun_mul (hcd.of_le (by simp)) (hcd.of_le (by simp))]
      apply Finset.sum_eq_zero
      intro j hj
      have hj_le : j ≤ n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hterm_zero : ∀ m : ℕ, m < k - 2 → ¬ (6 ∣ m + 2) → iteratedDeriv m (L.weierstrassPExcept 0) 0 = 0 := by
        intro m hm hnd
        rw [L.iteratedDeriv_weierstrassPExcept_self 0]
        by_cases hm0 : m = 0
        · simp [hm0, weierstrassPExcept]
        · rw [if_neg hm0, L.sumInvPow_zero]
          have : L.G (m + 2) = 0 := ih (m + 2) (by omega) (by omega) hnd
          simp [this]
      by_cases h1 : j = 0
      · subst h1
        have : iteratedDeriv 0 (L.weierstrassPExcept 0) 0 = 0 := by simp [weierstrassPExcept]
        simp [this]
      by_cases h2 : n - 2 - j = 0
      · have : iteratedDeriv (n - 2 - j) (L.weierstrassPExcept 0) 0 = 0 := by simp [h2, weierstrassPExcept]
        simp [this]
      by_cases hdiv : 6 ∣ j + 2
      · have hnd2 : ¬ (6 ∣ n - 2 - j + 2) := by
          intro hdiv2
          apply hnd6
          have : (j + 2) + (n - 2 - j + 2) = k := by omega
          rw [← this]
          exact dvd_add hdiv hdiv2
        simp [hterm_zero (n - 2 - j) (by omega) hnd2]
      · simp [hterm_zero j (by omega) hdiv]
    rw [hLHS, hRHS_add, hsq_zero] at hderiv_eq
    have hmul0 : ((n * (n - 1) : ℂ) - 12) * iteratedDeriv n (L.weierstrassPExcept 0) 0 = 0 := by
      linear_combination hderiv_eq
    have hcoeff_ne : ((n * (n - 1) : ℂ) - 12) ≠ 0 := by
      have : 12 < n * (n - 1) := by
        calc 12 < 6 * 5 := by decide
          _ ≤ n * (n - 1) := Nat.mul_le_mul hn6 (by omega)
      intro h
      have hcast : ((n * (n - 1) : ℕ) : ℂ) = (12 : ℂ) := by
        have := sub_eq_zero.mp h
        simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using this
      exact absurd (by exact_mod_cast hcast : n * (n - 1) = 12) (by omega)
    have hdn0 : iteratedDeriv n (L.weierstrassPExcept 0) 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne
    rw [L.iteratedDeriv_weierstrassPExcept_self 0, if_neg (by omega), L.sumInvPow_zero, hkn] at hdn0
    exact (mul_eq_zero.mp hdn0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem OMA.solution : OMA.R_mo_13681_R1_H2_R1.H1 := by
  intro K _ L _ hg2 _ _
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ3 : ζ ^ 3 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    have hmul : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_not_int : ζ ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨m, hm⟩
    have him : ζ.im = 0 := by rw [← hm]; simp
    have hζ_im : ζ.im = Real.sin (2 * Real.pi / 3) := by
      change (Complex.exp (2 * Real.pi * Complex.I / 3)).im = Real.sin (2 * Real.pi / 3)
      have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    rw [hζ_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hG_zero := G_eq_zero_of_not_six_dvd L hg2
  -- Show q(z) = ζ^2 * (L.weierstrassPExcept 0)(ζ * z) agrees with (L.weierstrassPExcept 0)(z) near 0
  let q : ℂ → ℂ := fun z => ζ ^ 2 * (L.weierstrassPExcept 0) (ζ * z)
  have hP0_an : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
  have hq_an : AnalyticAt ℂ q 0 := by
    have : AnalyticAt ℂ (fun z : ℂ => ζ * z) 0 := by fun_prop
    have hcomp : AnalyticAt ℂ (fun z : ℂ => (L.weierstrassPExcept 0) (ζ * z)) 0 :=
      (by simpa using hP0_an : AnalyticAt ℂ (L.weierstrassPExcept 0) (ζ * 0)).comp this
    exact analyticAt_const.mul hcomp
  have hq_deriv : ∀ n : ℕ, iteratedDeriv n q 0 = iteratedDeriv n (L.weierstrassPExcept 0) 0 := by
    intro n
    have hcomp : iteratedDeriv n (fun z : ℂ => (L.weierstrassPExcept 0) (ζ * z)) 0 =
        ζ ^ n * iteratedDeriv n (L.weierstrassPExcept 0) 0 := by
      have hgen : ∀ (m : ℕ) (w : ℂ),
          iteratedDeriv m (fun z : ℂ => (L.weierstrassPExcept 0) (ζ * z)) w =
          ζ ^ m * iteratedDeriv m (L.weierstrassPExcept 0) (ζ * w) := by
        intro m
        induction m with
        | zero => intro w; simp
        | succ m ih =>
          intro w
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfun : iteratedDeriv m (fun z : ℂ => (L.weierstrassPExcept 0) (ζ * z)) =
              fun z => ζ ^ m * iteratedDeriv m (L.weierstrassPExcept 0) (ζ * z) := funext ih
          rw [hfun, deriv_const_mul_field]
          have hch : deriv (fun z : ℂ => iteratedDeriv m (L.weierstrassPExcept 0) (ζ * z)) w =
              deriv (iteratedDeriv m (L.weierstrassPExcept 0)) (ζ * w) * ζ := by
            have := deriv_comp_mul_left (f := iteratedDeriv m (L.weierstrassPExcept 0)) ζ w
            simpa [mul_comm] using this
          rw [hch]; ring
      simpa [mul_zero] using hgen n 0
    calc iteratedDeriv n q 0
        = ζ ^ 2 * iteratedDeriv n (fun z : ℂ => (L.weierstrassPExcept 0) (ζ * z)) 0 :=
          iteratedDeriv_const_mul_field _ _
      _ = ζ ^ (n + 2) * iteratedDeriv n (L.weierstrassPExcept 0) 0 := by rw [hcomp]; ring
      _ = iteratedDeriv n (L.weierstrassPExcept 0) 0 := by
          rw [L.iteratedDeriv_weierstrassPExcept_self 0]
          by_cases hn0 : n = 0
          · simp [hn0, weierstrassPExcept]
          · rw [if_neg hn0, L.sumInvPow_zero]
            by_cases h6 : 6 ∣ n + 2
            · obtain ⟨m, hm⟩ := h6
              have hpow : ζ ^ (n + 2) = 1 := by
                rw [hm, show 6 * m = 3 * (2 * m) by ring, pow_mul, hζ3, one_pow]
              rw [hpow, one_mul]
            · rw [hG_zero (n + 2) (by omega) h6]
              simp
  have hq_eq : q =ᶠ[𝓝 (0 : ℂ)] (L.weierstrassPExcept 0) := by
    have hdiff_an : AnalyticAt ℂ (fun z => q z - (L.weierstrassPExcept 0) z) 0 := hq_an.sub hP0_an
    have hp := hdiff_an.hasFPowerSeriesAt
    have hd0 : ∀ n : ℕ, iteratedDeriv n (fun z => q z - (L.weierstrassPExcept 0) z) 0 = 0 := fun n => by
      rw [iteratedDeriv_fun_sub (hq_an.contDiffAt.of_le (le_top : ((n : ℕ∞) : WithTop ℕ∞) ≤ ⊤))
            (hP0_an.contDiffAt.of_le (le_top : ((n : ℕ∞) : WithTop ℕ∞) ≤ ⊤)),
        hq_deriv n, sub_self]
    have hord : analyticOrderAt (fun z => q z - (L.weierstrassPExcept 0) z) 0 = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => q z - (L.weierstrassPExcept 0) z) 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdiff_an).mpr (fun i _ => hd0 i)
      rw [← hm] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
    filter_upwards [analyticOrderAt_eq_top.mp hord] with z hz
    exact sub_eq_zero.mp hz
  -- Lift to global identity ζ^2 * ℘[L] (ζ * z) = ℘[L] z on ℂ \ (L.lattice ∪ ζ⁻¹ • L.lattice)
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun z => ζ * z) ⁻¹' (L.lattice : Set ℂ)
  have hS_closed : IsClosed S :=
    L.isClosed_lattice.union (L.isClosed_lattice.preimage (continuous_const.mul continuous_id))
  have hS_cnt : S.Countable := by
    have hL_cnt : (L.lattice : Set ℂ).Countable := by
      have hsub : (L.lattice : Set ℂ) ⊆
          Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) := by
        intro x hx
        obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hx
        exact ⟨(m, n), hmn⟩
      exact (Set.countable_range _).mono hsub
    refine hL_cnt.union ?_
    have hinj : Function.Injective (fun z : ℂ => ζ * z) := mul_right_injective₀ hζ_ne
    exact hL_cnt.preimage hinj
  have hU_conn : IsPreconnected Sᶜ :=
    (hS_cnt.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have hF_an : AnalyticOnNhd ℂ (fun z => ζ ^ 2 * ℘[L] (ζ * z)) Sᶜ := by
    intro z hz
    have h1 : ζ * z ∉ L.lattice := fun h => hz (Or.inr h)
    have hcomp : AnalyticAt ℂ (fun w : ℂ => ℘[L] (ζ * w)) z :=
      (L.analyticOnNhd_weierstrassP (ζ * z) h1).comp (by fun_prop)
    exact analyticAt_const.mul hcomp
  have hG_an : AnalyticOnNhd ℂ ℘[L] Sᶜ := by
    intro z hz
    exact L.analyticOnNhd_weierstrassP z (fun h => hz (Or.inl h))
  have h0_mem : (0 : ℂ) ∈ L.lattice := L.lattice.zero_mem
  have h_eq_near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ζ ^ 2 * ℘[L] (ζ * z) = ℘[L] z := by
    filter_upwards [nhdsWithin_le_nhds hq_eq, self_mem_nhdsWithin] with z hqz hz0
    have h1 := L.weierstrassPExcept_def ⟨0, h0_mem⟩ z
    have h2 := L.weierstrassPExcept_def ⟨0, h0_mem⟩ (ζ * z)
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, inv_zero] at h1 h2
    have hζz : (ζ ^ 2) * ((ζ * z) ^ 2)⁻¹ = (z ^ 2)⁻¹ := by
      have : ζ ^ 2 * ζ ^ 2 = ζ := by
        calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
          _ = 1 * ζ := by rw [hζ3]
          _ = ζ := one_mul ζ
      field_simp [hζ_ne, hz0]
    calc ζ ^ 2 * ℘[L] (ζ * z)
        = ζ ^ 2 * ((L.weierstrassPExcept 0) (ζ * z) + ((ζ * z) ^ 2)⁻¹) := by rw [h2]; ring
      _ = q z + (z ^ 2)⁻¹ := by
          dsimp only [q]; rw [mul_add, hζz]
      _ = (L.weierstrassPExcept 0) z + (z ^ 2)⁻¹ := by rw [hqz]
      _ = ℘[L] z := by rw [h1]; ring
  -- Pick a point z₀ ∈ Sᶜ near 0 where equality holds on a neighborhood
  have h_mem_Sc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Sᶜ := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
      have hmem : ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) :=
        L.isOpen_compl_lattice_sdiff.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz hz0 hzL
      exact hz ⟨hzL, hz0⟩
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ζ * z ∉ L.lattice := by
      have hopen : IsOpen ((fun w : ℂ => ζ * w) ⁻¹' (L.lattice \ {(0 : ℂ)})ᶜ) :=
        L.isOpen_compl_lattice_sdiff.preimage (continuous_const.mul continuous_id)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)),
        self_mem_nhdsWithin] with z hz hz0 hzL
      exact hz ⟨hzL, mul_ne_zero hζ_ne hz0⟩
    filter_upwards [h1, h2] with z hz1 hz2 hmem
    rcases hmem with h | h
    · exact hz1 h
    · exact hz2 h
  have h_ev : ∃ z₀ ∈ Sᶜ, (fun z => ζ ^ 2 * ℘[L] (ζ * z)) =ᶠ[𝓝 z₀] ℘[L] := by
    have hboth : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Sᶜ ∧ ζ ^ 2 * ℘[L] (ζ * z) = ℘[L] z :=
      h_mem_Sc.and h_eq_near
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hboth
    let z₀ : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hz0_ne : z₀ ≠ 0 := by
      intro h
      have : (ε / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp h
      linarith
    have hdist0 : dist z₀ 0 = ε / 2 := by
      rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hz0_dist : dist z₀ 0 < ε := by linarith
    refine ⟨z₀, (hball ⟨hz0_dist, hz0_ne⟩).1, ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hz0_ne, Metric.ball_mem_nhds z₀ (show 0 < ε / 2 by linarith)]
      with z hzne hzb
    have hzd : dist z 0 < ε := by
      calc dist z 0 ≤ dist z z₀ + dist z₀ 0 := dist_triangle z z₀ 0
        _ < ε / 2 + ε / 2 := by rw [hdist0]; linarith [Metric.mem_ball.mp hzb]
        _ = ε := add_halves ε
    exact (hball ⟨hzd, hzne⟩).2
  obtain ⟨z₀, hz0_Sc, hz0_ev⟩ := h_ev
  have hglobal : Set.EqOn (fun z => ζ ^ 2 * ℘[L] (ζ * z)) ℘[L] Sᶜ :=
    hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn hz0_Sc hz0_ev
  -- Deduce ζ * l ∈ L.lattice for all l ∈ L.lattice
  refine ⟨ζ, hζ_not_int, fun l hl => ?_⟩
  by_contra hnot
  have h_pole : Tendsto (fun z => ‖℘[L] z‖) (𝓝[≠] l) atTop := by
    have h_inv_top : Tendsto (fun z : ℂ => ‖((z - l) ^ 2)⁻¹‖) (𝓝[≠] l) atTop := by
      have h0 : Tendsto (fun z : ℂ => ‖(z - l) ^ 2‖) (𝓝[≠] l) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun z : ℂ => ‖(z - l) ^ 2‖) l := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hz))
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero h0
      exact hinv.congr (fun z => (norm_inv _).symm)
    have h_rest_cont : ContinuousAt (fun z : ℂ => L.weierstrassPExcept l z - (l ^ 2)⁻¹) l :=
      (L.analyticAt_weierstrassPExcept l).continuousAt.sub continuousAt_const
    have h_rest_bdd : ∀ᶠ z in 𝓝[≠] l,
        ‖L.weierstrassPExcept l z - (l ^ 2)⁻¹‖ ≤ ‖L.weierstrassPExcept l l - (l ^ 2)⁻¹‖ + 1 :=
      (h_rest_cont.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {l}ᶜ))).eventually
        (Iic_mem_nhds (show ‖L.weierstrassPExcept l l - (l ^ 2)⁻¹‖ <
          ‖L.weierstrassPExcept l l - (l ^ 2)⁻¹‖ + 1 by linarith))
    have h_eq : (fun z : ℂ => ℘[L] z) =ᶠ[𝓝[≠] l]
        (fun z : ℂ => ((z - l) ^ 2)⁻¹ + (L.weierstrassPExcept l z - (l ^ 2)⁻¹)) := by
      filter_upwards with z
      have := L.weierstrassPExcept_def ⟨l, hl⟩ z
      rw [this]; ring
    set M := ‖L.weierstrassPExcept l l - (l ^ 2)⁻¹‖ + 1
    refine tendsto_atTop_mono' _ ?_ (h_inv_top.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℂ => -M) _ _))
    filter_upwards [h_eq, h_rest_bdd] with z hze hzb
    rw [hze]
    have htri := norm_sub_le (((z - l) ^ 2)⁻¹ + (L.weierstrassPExcept l z - (l ^ 2)⁻¹))
      (L.weierstrassPExcept l z - (l ^ 2)⁻¹)
    simp only [add_sub_cancel_right] at htri
    linarith
  have h_bdd : ContinuousAt (fun z => ζ ^ 2 * ℘[L] (ζ * z)) l := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => ℘[L] (ζ * w)) l :=
      (L.analyticOnNhd_weierstrassP (ζ * l) hnot).comp (by fun_prop)
    exact (analyticAt_const.mul h1).continuousAt
  have h_ev_eq : (fun z => ‖ζ ^ 2 * ℘[L] (ζ * z)‖) =ᶠ[𝓝[≠] l] (fun z => ‖℘[L] z‖) := by
    have h1 : ∀ᶠ z in 𝓝[≠] l, z ∉ L.lattice := by
      have hopen : IsOpen ((fun w : ℂ => w - l) ⁻¹' ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ) :=
        L.isOpen_compl_lattice_sdiff.preimage (continuous_id.sub continuous_const)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)),
        self_mem_nhdsWithin] with z hz hzl hzL
      exact hz ⟨L.lattice.sub_mem hzL hl, sub_ne_zero.mpr hzl⟩
    have h2 : ∀ᶠ z in 𝓝[≠] l, ζ * z ∉ L.lattice := by
      have hopen : IsOpen ((fun w : ℂ => ζ * w) ⁻¹' (L.lattice : Set ℂ)ᶜ) :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)
      exact nhdsWithin_le_nhds (hopen.mem_nhds hnot)
    filter_upwards [h1, h2] with z hz1 hz2
    have hSc : z ∈ Sᶜ := fun h => h.elim hz1 hz2
    exact congrArg norm (hglobal hSc)
  have h_lim_top : Tendsto (fun z => ‖ζ ^ 2 * ℘[L] (ζ * z)‖) (𝓝[≠] l) atTop :=
    h_pole.congr' h_ev_eq.symm
  have h_lim_fin : Tendsto (fun z => ‖ζ ^ 2 * ℘[L] (ζ * z)‖) (𝓝[≠] l) (𝓝 ‖ζ ^ 2 * ℘[L] (ζ * l)‖) :=
    h_bdd.norm.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop h_lim_top _ h_lim_fin
