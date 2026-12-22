import OMAStatements.S_mo_484259

open Complex Filter Topology

namespace OMA.P_mo_484259

private lemma q10 : Summable fun u : ℤ => (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2)) := by
  have hnat : Summable fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => one_div_le_one_div_of_le (by positivity) (by linarith))
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective)
  have hz : Summable fun u : ℤ => (1 : ℝ) / (1 + (u : ℝ) ^ 2) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
  rw [show (fun u : ℤ => (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2))) = fun u : ℤ => Real.pi⁻¹ * ((1 : ℝ) / (1 + (u : ℝ) ^ 2))
    from funext fun u => by field_simp [Real.pi_pos.ne']]
  exact hz.mul_left _

private lemma norm_term (u : ℤ) (θ : ℝ) :
    ‖exp (2 * Real.pi * I * (u : ℂ) * (θ : ℂ)) / (Real.pi * (1 + (u : ℂ) ^ 2))‖ =
    (1 : ℝ) / (Real.pi * (1 + (u : ℝ) ^ 2)) := by
  rw [norm_div, show 2 * (Real.pi : ℂ) * I * u * θ = ((2 * Real.pi * u * θ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I,
    show (Real.pi : ℂ) * (1 + (u : ℂ) ^ 2) = ((Real.pi * (1 + (u : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    norm_real, Real.norm_of_nonneg (by positivity)]

private lemma int_exp (a c : ℂ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, exp (a + c * t) = (exp (a + c) - exp a) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => exp (a + c * x) / c)
    (fun t _ => (((hasDerivAt_exp _).comp t (by simpa using ((ofRealCLM.hasDerivAt).const_mul c).const_add a)).div_const c).congr_deriv
      (mul_div_cancel_right₀ _ hc))
    ((by fun_prop : Continuous fun t : ℝ => exp (a + c * t)).intervalIntegrable 0 1)]
  simp [sub_div]

private lemma q12 (u : ℤ) [Fact (0 < (1 : ℝ))] :
    fourierCoeff (AddCircle.liftIco (1 : ℝ) 0
      fun t : ℝ => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ)) u =
    1 / (Real.pi * (1 + (u : ℂ) ^ 2)) := by
  let g₀ : ℝ → ℂ := fun t => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ)
  let c₁ : ℂ := -2 * Real.pi * (1 + I * u)
  let c₂ : ℂ := 2 * Real.pi * (1 - I * u)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc1 : c₁ ≠ 0 := fun h => by
    have := congrArg re ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hpi)); simp at this
  have hc2 : c₂ ≠ 0 := fun h => by
    have := congrArg re ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hpi)); simp at this
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul]; rw [sub_zero, zero_add, one_div_one, one_smul]
  have hint_eq : (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-u) (t : AddCircle (1 : ℝ)) * g₀ t) =
      (1 / ((2 : ℂ) * Real.sinh Real.pi)) *
        ((∫ t in (0 : ℝ)..1, exp (Real.pi + c₁ * t)) + (∫ t in (0 : ℝ)..1, exp (-Real.pi + c₂ * t))) := by
    rw [← intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ => exp (Real.pi + c₁ * t)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ => exp (-Real.pi + c₂ * t)).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [fourier_coe_apply]
    simp only [g₀, Real.cosh_eq, ofReal_div, ofReal_mul, ofReal_add, ofReal_exp, ofReal_ofNat,
      ofReal_sub, ofReal_one, ofReal_neg, Int.cast_neg, div_one]
    have hexp : exp (2 * Real.pi * I * (-u : ℂ) * t) * (exp (Real.pi * (1 - 2 * t)) + exp (-(Real.pi * (1 - 2 * t)))) =
        exp (Real.pi + c₁ * t) + exp (-Real.pi + c₂ * t) := by
      rw [mul_add, ← exp_add, ← exp_add]; congr 1 <;> congr 1 <;> simp only [c₁, c₂] <;> ring
    rw [show exp (2 * Real.pi * I * (-u : ℂ) * t) * ((exp (Real.pi * (1 - 2 * t)) + exp (-(Real.pi * (1 - 2 * t)))) / 2 / Real.sinh Real.pi)
      = (1 / ((2 : ℂ) * Real.sinh Real.pi)) * (exp (2 * Real.pi * I * (-u : ℂ) * t) *
        (exp (Real.pi * (1 - 2 * t)) + exp (-(Real.pi * (1 - 2 * t))))) by ring, hexp]
  change (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-u) (t : AddCircle (1 : ℝ)) * g₀ t) = _
  rw [hint_eq, int_exp _ _ hc1, int_exp _ _ hc2,
    show (Real.pi : ℂ) + c₁ = (-Real.pi : ℂ) + ((-u : ℤ) : ℂ) * (2 * Real.pi * I) by simp only [c₁, Int.cast_neg]; ring,
    show (-Real.pi : ℂ) + c₂ = (Real.pi : ℂ) + ((-u : ℤ) : ℂ) * (2 * Real.pi * I) by simp only [c₂, Int.cast_neg]; ring,
    exp_add, exp_add, exp_int_mul_two_pi_mul_I, mul_one, mul_one]
  have hsinh : (Real.sinh Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
  have hse : exp Real.pi - exp (-Real.pi) = 2 * (Real.sinh Real.pi : ℂ) := by rw [Real.sinh_eq]; push_cast; ring
  have hus : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + (u : ℝ) ^ 2).ne'
  rw [hse, show exp (-Real.pi) - exp Real.pi = -(2 * (Real.sinh Real.pi : ℂ)) by linear_combination -hse]
  field_simp [hc1, hc2, hsinh, hpi, hus]; simp only [c₁, c₂]; ring_nf; rw [I_sq]; ring

private lemma q14 (x : ℝ) :
    HasSum (fun u : ℤ => exp (2 * Real.pi * I * (u : ℂ) * (x : ℂ)) / (Real.pi * (1 + (u : ℂ) ^ 2)))
      (((Real.cosh (Real.pi * (1 - 2 * Int.fract x)) / Real.sinh Real.pi : ℝ) : ℂ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let g₀ : ℝ → ℂ := fun t => ((Real.cosh (Real.pi * (1 - 2 * t)) / Real.sinh Real.pi : ℝ) : ℂ)
  have hg0 : g₀ 0 = g₀ 1 := by
    simp only [g₀, mul_zero, sub_zero, mul_one]; congr 2
    rw [show Real.pi * (1 - 2 : ℝ) = -Real.pi by ring, Real.cosh_neg]
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g₀, AddCircle.liftIco_zero_continuous hg0 (by fun_prop : Continuous g₀).continuousOn⟩
  have hsumm : Summable (fourierCoeff g) := by
    rw [show fourierCoeff g = fun u : ℤ => 1 / (Real.pi * (1 + (u : ℂ) ^ 2)) by ext u; exact q12 u]
    refine Summable.of_norm ?_
    convert q10 using 1; ext u; simpa using norm_term u 0
  have hs := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (1 : ℝ))
  have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨⌊x⌋, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
  rw [show g (x : AddCircle (1 : ℝ)) = g₀ (Int.fract x) from by
    rw [hcoe]; change AddCircle.liftIco (1 : ℝ) 0 g₀ ↑(Int.fract x) = g₀ (Int.fract x)
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩] at hs
  refine hs.congr_fun fun u => ?_
  have hc := q12 u; change fourierCoeff g u = _ at hc
  rw [hc, smul_eq_mul, fourier_coe_apply, ofReal_one, div_one]; ring

private def q17 (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun u := (u 0, fun j => u j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> rfl

private lemma q15 (n : ℕ) :
    Summable fun u : Fin n → ℤ => ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u j : ℝ) ^ 2)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (q17 n).symm.summable_iff]
    convert Summable.mul_of_nonneg q10 ih (fun _ => by positivity)
      (fun _ => Finset.prod_nonneg fun _ _ => by positivity) using 1
    ext ⟨u₀, u'⟩; exact Fin.prod_univ_succ _

private lemma q13 (n : ℕ) (θ : Fin n → ℝ) :
    (∑' u : Fin n → ℤ, ∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ j : ℂ)) / (Real.pi * (1 + (u j : ℂ) ^ 2))) =
    ∏ j : Fin n, ((Real.cosh (Real.pi * (1 - 2 * Int.fract (θ j))) / Real.sinh Real.pi : ℝ) : ℂ) := by
  induction n with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp
  | succ n ih =>
    rw [← (q17 n).symm.tsum_eq]
    have heq : (fun p : ℤ × (Fin n → ℤ) => ∏ j : Fin (n + 1),
        exp (2 * Real.pi * I * ((q17 n).symm p j : ℂ) * (θ j : ℂ)) / (Real.pi * (1 + ((q17 n).symm p j : ℂ) ^ 2))) =
        fun p => (exp (2 * Real.pi * I * (p.1 : ℂ) * (θ 0 : ℂ)) / (Real.pi * (1 + (p.1 : ℂ) ^ 2))) *
          ∏ j : Fin n, exp (2 * Real.pi * I * (p.2 j : ℂ) * (θ j.succ : ℂ)) / (Real.pi * (1 + (p.2 j : ℂ) ^ 2)) := by
      ext ⟨u₀, u'⟩; exact Fin.prod_univ_succ _
    rw [heq]
    have hs1n : Summable fun u₀ : ℤ => ‖exp (2 * Real.pi * I * (u₀ : ℂ) * (θ 0 : ℂ)) / (Real.pi * (1 + (u₀ : ℂ) ^ 2))‖ := by
      simpa only [norm_term] using q10
    have hs2n : Summable fun u' : Fin n → ℤ =>
        ‖∏ j : Fin n, exp (2 * Real.pi * I * (u' j : ℂ) * (θ j.succ : ℂ)) / (Real.pi * (1 + (u' j : ℂ) ^ 2))‖ := by
      simpa only [norm_prod, norm_term] using q15 n
    have hs1 : Summable fun u₀ : ℤ => exp (2 * Real.pi * I * (u₀ : ℂ) * (θ 0 : ℂ)) / (Real.pi * (1 + (u₀ : ℂ) ^ 2)) :=
      (q14 (θ 0)).summable
    have hs2 : Summable fun u' : Fin n → ℤ =>
        ∏ j : Fin n, exp (2 * Real.pi * I * (u' j : ℂ) * (θ j.succ : ℂ)) / (Real.pi * (1 + (u' j : ℂ) ^ 2)) :=
      hs2n.of_norm
    have hprod := summable_mul_of_summable_norm hs1n hs2n
    rw [← hs1.tsum_mul_tsum hs2 hprod,
      Fin.prod_univ_succ, (q14 (θ 0)).tsum_eq, ih (fun j => θ j.succ)]

private lemma q16 {D : ℕ} (hD : 0 < D) (d v : ℤ) (hd : d.natAbs = D) :
    (∑ r : Fin D, exp (2 * Real.pi * I * ((r : ℕ) : ℂ) * (v : ℂ) / (d : ℂ))) =
    if d ∣ v then (D : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by intro h; subst h; simp at hd; omega)
  let ζ : ℂ := exp (2 * Real.pi * I * (v : ℂ) / (d : ℂ))
  rw [show (∑ r : Fin D, exp (2 * Real.pi * I * ((r : ℕ) : ℂ) * (v : ℂ) / (d : ℂ))) = ∑ r ∈ Finset.range D, ζ ^ r by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by simp only [ζ, ← exp_nat_mul]; congr 1; ring]
  by_cases hdiv : d ∣ v
  · rw [if_pos hdiv]; obtain ⟨m, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      rw [show 2 * (Real.pi : ℂ) * I * ((d * m : ℤ) : ℂ) / d = m * (2 * Real.pi * I) by push_cast; field_simp [hd_ne],
        exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [if_neg hdiv]
    have hζ1 : ζ ≠ 1 := fun h1 => by
      obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h1
      have hvd : (v : ℂ) / d = m := mul_right_cancel₀ (by simp [Real.pi_pos.ne', I_ne_zero] : 2 * (Real.pi : ℂ) * I ≠ 0)
        (by linear_combination hm)
      exact hdiv ⟨m, Int.cast_injective (show (v : ℂ) = ((d * m : ℤ) : ℂ) by push_cast; rw [← hvd]; field_simp [hd_ne])⟩
    rw [geom_sum_eq hζ1]
    have hζD : ζ ^ D = 1 := by
      simp only [ζ, ← exp_nat_mul]
      rcases Int.natAbs_eq d with h | h
      · rw [show (D : ℂ) = d by exact_mod_cast (by omega : (D : ℤ) = d),
          show (d : ℂ) * (2 * Real.pi * I * v / d) = v * (2 * Real.pi * I) by field_simp [hd_ne],
          exp_int_mul_two_pi_mul_I]
      · rw [show (D : ℂ) = -d by exact_mod_cast (by omega : (D : ℤ) = -d),
          show -(d : ℂ) * (2 * Real.pi * I * v / d) = ((-v : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; field_simp [hd_ne],
          exp_int_mul_two_pi_mul_I]
    rw [hζD, sub_self, zero_div]

lemma sol : type_of% @OMA.S_mo_484259.main := by
  intro n M hdet
  classical
  let D : ℕ := M.det.natAbs
  have hDp : 0 < D := Int.natAbs_pos.mpr hdet
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDp.ne'
  let T : (Fin n → ℤ) → (Fin n → ℤ) := M.mulVec
  have hT_inj : Function.Injective T := fun k₁ k₂ hk => by
    have hm := congrArg M.adjugate.mulVec hk
    simp only [T, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hm
    ext i; exact mul_left_cancel₀ hdet (congrFun hm i)
  have hmem : ∀ u : Fin n → ℤ, u ∈ Set.range T ↔ ∀ i : Fin n, M.det ∣ M.adjugate.mulVec u i := fun u => by
    constructor
    · rintro ⟨k, rfl⟩ i
      rw [show M.adjugate.mulVec (T k) = M.det • k by
        simp [T, Matrix.mulVec_mulVec, Matrix.adjugate_mul]]
      exact dvd_mul_right M.det (k i)
    · intro hdvd; choose k hk using hdvd; refine ⟨k, ?_⟩
      have hm := congrArg M.mulVec (funext hk : M.adjugate.mulVec u = M.det • k)
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
      ext j; exact mul_left_cancel₀ hdet (congrFun hm j).symm
  let w : (Fin n → ℤ) → ℝ := fun u => ∏ j : Fin n, (1 : ℝ) / (Real.pi * (1 + (u j : ℝ) ^ 2))
  let θ : (Fin n → Fin D) → Fin n → ℝ := fun q j => (∑ i : Fin n, (M.adjugate i j : ℝ) * ((q i : ℕ) : ℝ)) / (M.det : ℝ)
  have hLHS : (1 / Real.pi ^ n) * (∑' k : Fin n → ℤ, ∏ j : Fin n, 1 / (1 + (∑ i : Fin n, (M j i : ℝ) * (k i : ℝ)) ^ 2)) =
      ∑' u : Fin n → ℤ, if u ∈ Set.range T then w u else 0 := by
    rw [← tsum_mul_left]
    have hp : ∀ k : Fin n → ℤ,
        (1 / Real.pi ^ n) * (∏ j : Fin n, (1 : ℝ) / (1 + (∑ i : Fin n, (M j i : ℝ) * (k i : ℝ)) ^ 2)) = w (T k) := fun k => by
      rw [show (1 / Real.pi ^ n) = ∏ _j : Fin n, (1 : ℝ) / Real.pi by simp [one_div], ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [T, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]; field_simp [Real.pi_pos.ne']
    simp_rw [hp]
    rw [← tsum_range (f := w) (g := T) hT_inj, tsum_subtype (Set.range T) w]
    exact tsum_congr fun u => Set.indicator_apply (Set.range T) w u
  have hind : ∀ u : Fin n → ℤ, (if u ∈ Set.range T then (1 : ℂ) else 0) =
      (1 / (D : ℂ) ^ n) * ∑ q : Fin n → Fin D, ∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ q j : ℂ)) := fun u => by
    have hps : (∑ q : Fin n → Fin D, ∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ q j : ℂ))) =
        ∏ i : Fin n, ∑ r : Fin D, exp (2 * Real.pi * I * ((r : ℕ) : ℂ) * ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ)) := by
      have ht : ∀ q : Fin n → Fin D, (∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ q j : ℂ))) =
          ∏ i : Fin n, exp (2 * Real.pi * I * ((q i : ℕ) : ℂ) * ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ)) := fun q => by
        rw [← exp_sum, ← exp_sum]; congr 1
        simp only [θ, Matrix.mulVec, dotProduct, ofReal_div, ofReal_intCast]
        push_cast; simp_rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [ht]
      exact (Fintype.prod_sum fun i (r : Fin D) =>
        exp (2 * Real.pi * I * ((r : ℕ) : ℂ) * ((M.adjugate.mulVec u i : ℤ) : ℂ) / (M.det : ℂ))).symm
    rw [hps]; simp_rw [q16 hDp M.det _ rfl]
    by_cases hu : u ∈ Set.range T
    · rw [if_pos hu, show (∏ i : Fin n, if M.det ∣ M.adjugate.mulVec u i then (D : ℂ) else 0) = (D : ℂ) ^ n by
        simp [(hmem u).mp hu], one_div, inv_mul_cancel₀ (pow_ne_zero n hDc)]
    · rw [if_neg hu]
      have ⟨i₀, hi₀⟩ : ∃ i : Fin n, ¬ M.det ∣ M.adjugate.mulVec u i := by
        by_contra h; push Not at h; exact hu ((hmem u).mpr h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  rw [hLHS]
  apply ofReal_injective
  rw [ofReal_tsum]
  have hrew : (fun u : Fin n → ℤ => ((if u ∈ Set.range T then w u else 0 : ℝ) : ℂ)) =
      fun u => (1 / (D : ℂ) ^ n) * ∑ q : Fin n → Fin D,
        ∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ q j : ℂ)) / (Real.pi * (1 + (u j : ℂ) ^ 2)) := by
    ext u
    rw [show ((if u ∈ Set.range T then w u else 0 : ℝ) : ℂ) = (w u : ℂ) * (if u ∈ Set.range T then (1 : ℂ) else 0) by
      split_ifs <;> simp, hind u, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [show (w u : ℂ) = ∏ j : Fin n, ((1 : ℂ) / (Real.pi * (1 + (u j : ℂ) ^ 2))) by simp [w],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [hrew, tsum_mul_left, (hasSum_sum fun q _ => (Summable.of_norm_bounded (q15 n) fun u => by
    rw [norm_prod]; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_term]).hasSum).tsum_eq]
  have hq_eq : ∀ q : Fin n → Fin D,
      (∑' u : Fin n → ℤ, ∏ j : Fin n, exp (2 * Real.pi * I * (u j : ℂ) * (θ q j : ℂ)) / (Real.pi * (1 + (u j : ℂ) ^ 2))) =
      ∏ j : Fin n, ((Real.cosh (Real.pi * (1 - 2 * Int.fract (θ q j))) / Real.sinh Real.pi : ℝ) : ℂ) := fun q => q13 n (θ q)
  simp_rw [hq_eq]; dsimp only [θ, D]; push_cast; rfl

end OMA.P_mo_484259

theorem OMA.solution : type_of% @OMA.S_mo_484259.main := OMA.P_mo_484259.sol
