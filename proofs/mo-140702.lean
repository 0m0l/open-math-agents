import OMAStatements.S_mo_140702

open OMA.S_mo_140702 MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval Nat Function

private lemma beta_nat (a b : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1-x) ^ b) =
      (a ! : ℝ) * (b ! : ℝ) / ((a+b+1)! : ℝ) := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ)+1) ((b : ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  have he : (a : ℂ)+1+((b : ℂ)+1) = ((a+b+1 : ℕ) : ℂ)+1 := by push_cast; ring
  rw [he, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] at h
  rw [← intervalIntegral.integral_ofReal]
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast] using h

private lemma beta_mass (a b : ℕ) :
    (∫⁻ x : ℝ in Ioc (0 : ℝ) 1, ENNReal.ofReal (x^a*(1-x)^b)) =
      ((↑(a+b+1) : ℝ≥0∞) * ↑((a+b).choose a))⁻¹ := by
  have hi : IntervalIntegrable (fun x : ℝ => x^a*(1-x)^b) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => x^a*(1-x)^b)).intervalIntegrable 0 1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x => x^a*(1-x)^b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le zero_le_one, beta_nat]
  have hc : ((a+b).choose a : ℝ) * (a ! : ℝ) * (b ! : ℝ) = ((a+b)! : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (n := a+b) (k := a) (by omega)))
  have hp : 0 < ((a+b).choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : a ≤ a+b)
  have he : (a ! : ℝ)*(b ! : ℝ)/((a+b+1)! : ℝ) =
      (((a+b+1 : ℕ) : ℝ) * ((a+b).choose a : ℝ))⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    rw [← hc]
    field_simp
    <;> ring
  rw [he, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private def pieces (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

private lemma pieces_eq (w : ℕ → Bool) (n : ℕ) :
    pieces w n = if w n = true then
      Set.pi (↑(Finset.range (n+1)) : Set ℕ) (fun i => {if i = n then false else w i})
      else ∅ := by
  classical
  by_cases h : w n = true
  · rw [if_pos h]
    ext v
    simp only [pieces, mem_setOf_eq, h, true_and, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨hv,hj⟩ i hi
      split_ifs with he
      · simpa [he] using hv
      · exact hj i (by omega)
    · intro hv
      refine ⟨by simpa using hv n (by omega), ?_⟩
      intro j hj
      simpa [show j ≠ n by omega] using hv j (by omega)
  · simp [pieces, h]

private lemma pieces_meas (w : ℕ → Bool) (n : ℕ) : MeasurableSet (pieces w n) := by
  classical
  rw [pieces_eq]
  split_ifs
  · exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  · exact MeasurableSet.empty

private lemma pieces_mass (w : ℕ → Bool) (n : ℕ) (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) :
    biasedDigits p (pieces w n) =
      if w n = true then ENNReal.ofReal (p^(earlierOnes w n) *
        (1-p)^(n+1-earlierOnes w n)) else 0 := by
  classical
  have hproj : Set.projIcc 0 1 zero_le_one p = ⟨p, hp.1.le, hp.2⟩ :=
    Set.projIcc_of_mem _ ⟨hp.1.le, hp.2⟩
  rw [pieces_eq]
  split_ifs with hw
  · rw [biasedDigits, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      Finset.prod_range_succ]
    have hsingle (x : Bool) :
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) {x} =
          if x = true then ENNReal.ofReal p else ENNReal.ofReal (1-p) := by
      rw [hproj, bernoulliMeasure_apply _ (measurableSet_singleton _)]
      cases x <;> simp [unitInterval.toNNReal, ENNReal.ofReal, unitInterval.coe_symm_eq, Real.toNNReal_of_nonneg hp.1.le,
          Real.toNNReal_of_nonneg (sub_nonneg.mpr hp.2)] <;> rfl
    simp only [hsingle, if_pos rfl, Bool.false_eq_true, if_false, if_true]
    have hprod : (∏ i ∈ Finset.range n, (if (if i = n then false else w i) = true then
          ENNReal.ofReal p else ENNReal.ofReal (1-p))) =
        ∏ i ∈ Finset.range n, (if w i = true then ENNReal.ofReal p else ENNReal.ofReal (1-p)) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [show i ≠ n by have := Finset.mem_range.mp hi; omega]
    rw [hprod, Finset.prod_ite]
    simp only [Finset.prod_const]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => w i = true)
    simp only [Finset.card_range] at hc
    rw [ENNReal.ofReal_mul (pow_nonneg hp.1.le _),
      ENNReal.ofReal_pow hp.1.le, ENNReal.ofReal_pow (sub_nonneg.mpr hp.2)]
    unfold earlierOnes
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  classical
  intro w
  have hu : lexBelow w = ⋃ n, pieces w n := by ext v; simp [lexBelow, pieces]
  have hd : Pairwise (Disjoint on pieces w) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    change v i = false ∧ w i = true ∧ ∀ k < i, v k = w k at hi
    change v j = false ∧ w j = true ∧ ∀ k < j, v k = w k at hj
    rcases lt_or_gt_of_ne hij with h | h
    · have hh := (hj.2.2 i h).symm.trans hi.1
      rw [hi.2.1] at hh
      contradiction
    · have hh := (hi.2.2 j h).symm.trans hj.1
      rw [hj.2.1] at hh
      contradiction
  let f (n : ℕ) (p : ℝ) := if w n = true then
    ENNReal.ofReal (p^(earlierOnes w n)*(1-p)^(n+1-earlierOnes w n)) else 0
  have hm (n : ℕ) : Measurable (f n) := by
    unfold f
    split_ifs <;> fun_prop
  conv_rhs =>
    rw [show lexBelow w = ⋃ n, pieces w n from hu]
  calc
    _ = ∑' n, ∫⁻ p in Ioc (0 : ℝ) 1, f n p := by
      apply tsum_congr
      intro n
      unfold f
      split_ifs with hn
      · have hk : earlierOnes w n ≤ n := by
          unfold earlierOnes
          simpa using Finset.card_filter_le (s := Finset.range n) (fun i => w i = true)
        have he : earlierOnes w n + (n+1-earlierOnes w n) = n+1 := by omega
        rw [beta_mass, he]
      · simp
    _ = ∫⁻ p in Ioc (0 : ℝ) 1, ∑' n, f n p := (lintegral_tsum (fun n => (hm n).aemeasurable)).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro p hp
      change (∑' n, f n p) = biasedDigits p (⋃ n, pieces w n)
      rw [measure_iUnion hd (pieces_meas w)]
      apply tsum_congr
      intro n
      exact (pieces_mass w n p hp).symm
