import OMAReductions.R_mo_241672_R1

-- Step mo-241672.R1.H3: hypothesis H3 of reduction mo-241672.R1
-- Credit: @Whiteoak789
-- H3 := ∃ (f : SlashInvariantForm (level 3) 0) (a : ℤ → ℂ),
--     WeaklyHolomorphic 3 f ∧ HasExpansion 3 f a ∧ IntegerCoeffs a ∧ a (-1) = 1

namespace OMA.Mo241672R1H3Proof

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672
  Filter ModularForm Complex
open scoped Manifold MatrixGroups ModularForm Real Topology

private noncomputable def E4 : ModularForm 𝒮ℒ 4 :=
  ModularForm.E (by decide : 3 ≤ 4)

private noncomputable def Δ : CuspForm 𝒮ℒ 12 :=
  CuspForm.discriminant

private noncomputable def jFun (z : ℍ) : ℂ :=
  (E4 z) ^ 3 / Δ z

private noncomputable def div3 (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / 3, by
    rw [Complex.div_ofNat_im]
    exact div_pos τ.im_pos (by norm_num)⟩

private noncomputable def mul3 (τ : ℍ) : ℍ :=
  ⟨3 * (τ : ℂ), by
    rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    exact mul_pos (by norm_num) τ.im_pos⟩

private noncomputable def shiftDiv3 (v : ℤ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + (v : ℂ)) / 3, by
    rw [Complex.div_ofNat_im, Complex.add_im, Complex.intCast_im, add_zero]
    exact div_pos τ.im_pos (by norm_num)⟩

private noncomputable def fFun (τ : ℍ) : ℂ :=
  jFun (div3 τ)

private lemma E4_slash (γ : SL(2, ℤ)) (z : ℍ) :
    E4 (γ • z) = (denom γ z) ^ (4 : ℤ) * E4 z := by
  have h := congrFun (E4.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  change ((E4 : ℍ → ℂ) ∣[(4 : ℤ)] γ) z = E4 z at h
  rw [SL_slash_apply] at h
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (4 : ℤ) ≠ 0 := zpow_ne_zero 4 hden
  rw [zpow_neg] at h
  calc E4 (γ • z)
      = E4 (γ • z) * ((denom γ z) ^ (4 : ℤ))⁻¹ * (denom γ z) ^ (4 : ℤ) := by
          rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = E4 z * (denom γ z) ^ (4 : ℤ) := by rw [h]
    _ = (denom γ z) ^ (4 : ℤ) * E4 z := mul_comm _ _

private lemma Δ_slash (γ : SL(2, ℤ)) (z : ℍ) :
    Δ (γ • z) = (denom γ z) ^ (12 : ℤ) * Δ z := by
  have h := congrFun (Δ.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  change ((Δ : ℍ → ℂ) ∣[(12 : ℤ)] γ) z = Δ z at h
  rw [SL_slash_apply] at h
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero 12 hden
  rw [zpow_neg] at h
  calc Δ (γ • z)
      = Δ (γ • z) * ((denom γ z) ^ (12 : ℤ))⁻¹ * (denom γ z) ^ (12 : ℤ) := by
          rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = Δ z * (denom γ z) ^ (12 : ℤ) := by rw [h]
    _ = (denom γ z) ^ (12 : ℤ) * Δ z := mul_comm _ _

private lemma jFun_invariant (γ : SL(2, ℤ)) (z : ℍ) : jFun (γ • z) = jFun z := by
  simp only [jFun, E4_slash, Δ_slash, mul_pow]
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero 12 hden
  have h12 : ((denom γ z) ^ (4 : ℤ)) ^ 3 = (denom γ z) ^ (12 : ℤ) := by
    rw [← zpow_natCast ((denom γ z) ^ (4 : ℤ)) 3, ← zpow_mul]
    norm_num
  rw [h12, mul_div_mul_left _ _ hpow]

private lemma sl_smul_coe (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using
    (UpperHalfPlane.coe_smul_of_det_pos (g := (γ : GL (Fin 2) ℝ)) (by simp) z)

private lemma div3_smul_gamma3 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma 3) (τ : ℍ) :
    ∃ γ' : SL(2, ℤ), div3 (γ • τ) = γ' • div3 τ := by
  have hb0 : (γ 0 1 : ZMod 3) = 0 := by
    have hmap : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ = 1 :=
      (CongruenceSubgroup.Gamma_mem' (N := 3) (γ := γ)).mp hγ
    have h01 := congrArg (fun M : SL(2, ZMod 3) => M 0 1) hmap
    simpa using h01
  have hb3 : (3 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 3).mp hb0
  rcases hb3 with ⟨b', hb'⟩
  have hdet : γ 0 0 * γ 1 1 - b' * (3 * γ 1 0) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.property
    rw [hb'] at hd
    linear_combination hd
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, b'; 3 * γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two]; simpa using hdet⟩
  refine ⟨γ', ?_⟩
  apply UpperHalfPlane.ext
  change ((γ • τ : ℍ) : ℂ) / 3 = ((γ' • div3 τ : ℍ) : ℂ)
  rw [sl_smul_coe, sl_smul_coe]
  have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
  have hden2 : (γ' 1 0 : ℂ) * ((div3 τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ' (div3 τ)
  simp only [γ', div3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_mul, Int.cast_ofNat] at hden2 ⊢
  have hb'c : (γ 0 1 : ℂ) = 3 * (b' : ℂ) := by exact_mod_cast hb'
  rw [hb'c]
  field_simp [hden1, hden2]

private noncomputable def fSIF : SlashInvariantForm (level 3) 0 where
  toFun := fFun
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, hγ, rfl⟩
    ext τ
    change (fFun ∣[(0 : ℤ)] γ) τ = fFun τ
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, fFun]
    obtain ⟨γ', hγ'⟩ := div3_smul_gamma3 γ hγ τ
    rw [hγ', jFun_invariant]

private lemma fSIF_mdiff : MDiff (fSIF : ℍ → ℂ) := by
  have hE4 : DifferentiableOn ℂ ((E4 : ℍ → ℂ) ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp E4.holo'
  have hΔ : DifferentiableOn ℂ ((Δ : ℍ → ℂ) ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp Δ.holo'
  have hj : DifferentiableOn ℂ (jFun ∘ ofComplex) upperHalfPlaneSet := by
    refine (hE4.pow 3).div hΔ ?_
    intro z hz
    simp only [ofComplex_apply_of_im_pos hz]
    exact ModularForm.discriminant_ne_zero ⟨z, hz⟩
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiv : DifferentiableOn ℂ (fun z : ℂ => z / 3) upperHalfPlaneSet := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ => z / 3) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    change 0 < (z / 3).im
    simpa [Complex.div_ofNat_im] using div_pos hz (by norm_num : (0 : ℝ) < 3)
  refine (hj.comp hdiv hmaps).congr ?_
  intro z hz
  have hz3 : 0 < (z / 3).im := hmaps hz
  simp only [Function.comp_apply, fSIF, SlashInvariantForm.coe_mk, fFun, div3,
    ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz3]

-- Integer Taylor coefficients of G₁(q) = ∏' n, (1 - q^(n+1))
private noncomputable def G1 (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

private noncomputable def P_poly_set (s : Finset ℕ) : Polynomial ℤ :=
  ∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))

private lemma P_poly_set_coeff_stable (n : ℕ) (s : Finset ℕ) (hs : Finset.range n ⊆ s) :
    (P_poly_set s).coeff n = (P_poly_set (Finset.range n)).coeff n := by
  have hsplit : s = Finset.range n ∪ (s \ Finset.range n) := (Finset.union_sdiff_of_subset hs).symm
  have hdisj : Disjoint (Finset.range n) (s \ Finset.range n) := Finset.disjoint_sdiff
  rw [hsplit, P_poly_set, Finset.prod_union hdisj, ← P_poly_set]
  set t := s \ Finset.range n
  have ht : ∀ i ∈ t, n ≤ i := by
    intro i hi
    have hnot : i ∉ Finset.range n := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at hnot
    omega
  clear hsplit hdisj hs
  revert ht
  induction t using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t' ha ih =>
    intro ht
    rw [Finset.prod_insert ha, mul_left_comm, mul_comm (1 - Polynomial.X ^ (a + 1)),
      mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
    have han : n ≤ a := ht a (Finset.mem_insert_self a t')
    have hlt : ¬ (a + 1 ≤ n) := by omega
    simp only [hlt, ↓reduceIte, sub_zero]
    exact ih fun i hi => ht i (Finset.mem_insert_of_mem hi)

private lemma poly_eval_iteratedDeriv (p : Polynomial ℤ) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q : ℂ => (p.map (Int.castRingHom ℂ)).eval q) 0 =
      (p.coeff n : ℂ) := by
  let pc : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have heq : ∀ k : ℕ, iteratedDeriv k (fun q : ℂ => pc.eval q) =
      fun q : ℂ => (Polynomial.derivative^[k] pc).eval q := by
    intro k
    induction k with
    | zero => rfl
    | succ j ihj =>
      ext x
      rw [iteratedDeriv_succ, ihj, Function.iterate_succ_apply', Polynomial.deriv]
  have hval : (Polynomial.derivative^[n] pc).eval 0 = (n.factorial : ℂ) * pc.coeff n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [heq n]
  dsimp only
  rw [hval, Polynomial.coeff_map, eq_intCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (htend : TendstoLocallyUniformlyOn F f φ U)
    (hdiff : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U)
    (hU : IsOpen U) :
    ∀ n : ℕ, TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n f) φ U ∧
      ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv n (F i)) U := by
  intro n
  induction n with
  | zero => exact ⟨by simpa [iteratedDeriv_zero] using htend, by simpa [iteratedDeriv_zero] using hdiff⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · have h := ih.1.deriv ih.2 hU
      simpa only [iteratedDeriv_succ, Function.comp_def] using h
    · refine ih.2.mono fun i hi => ?_
      simpa only [iteratedDeriv_succ] using hi.deriv hU

private lemma G1_taylor_int (n : ℕ) :
    ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n G1 0 = (m : ℂ) := by
  have hprod : TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) => ∏ i ∈ s, (1 - q ^ (i + 1))) G1 atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hdiff : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ => by fun_prop)
  have hderiv := (tendstoLocallyUniformlyOn_iteratedDeriv hprod hdiff Metric.isOpen_ball n).1
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hpt : Tendsto
      (fun s : Finset ℕ => ((n.factorial : ℂ)⁻¹) *
        iteratedDeriv n (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) 0)
      atTop (𝓝 (((n.factorial : ℂ)⁻¹) * iteratedDeriv n G1 0)) :=
    (hderiv.tendsto_at h0mem).const_mul ((n.factorial : ℂ)⁻¹)
  refine ⟨(P_poly_set (Finset.range n)).coeff n, ?_⟩
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      ((n.factorial : ℂ)⁻¹) *
        iteratedDeriv n (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) 0 =
      ((P_poly_set (Finset.range n)).coeff n : ℂ) := by
    filter_upwards [eventually_ge_atTop (Finset.range n)] with s hs
    have hfun : (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) =
        (fun q : ℂ => ((P_poly_set s).map (Int.castRingHom ℂ)).eval q) := by
      ext q
      simp [P_poly_set, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfun, poly_eval_iteratedDeriv, P_poly_set_coeff_stable n s hs]
  exact tendsto_nhds_unique hpt (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma G1_zero : G1 0 = 1 := by
  simp [G1]

private noncomputable def G (q : ℂ) : ℂ := (G1 q) ^ 24
private noncomputable def F (q : ℂ) : ℂ := (UpperHalfPlane.cuspFunction 1 E4 q) ^ 3
private noncomputable def H (q : ℂ) : ℂ := F q / G q

private lemma G_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : G q ≠ 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, G, G1_zero]
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0
    let z : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqz : Function.Periodic.qParam (1 : ℝ) (z : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
    have hΔeq : Δ z = q * G q := by
      have := ModularForm.discriminant_eq_q_prod z
      change ModularForm.discriminant z = q * G q
      rw [this, hqz, G, G1]
      congr 1
      rw [← Multipliable.tprod_pow (ModularForm.multipliable_one_sub_pow
        (by simpa [Metric.mem_ball, dist_zero_right] using hq))]
      simp [ModularForm.eta_q, hqz]
    intro hG0
    rw [hG0, mul_zero] at hΔeq
    exact hΔ hΔeq

private lemma E4_qExpansion_int (m : ℕ) :
    ∃ k : ℤ, (UpperHalfPlane.qExpansion 1 E4).coeff m = (k : ℂ) := by
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide : 3 ≤ 4) (by decide : Even 4) m
  have hE4eq : (E4 : ℍ → ℂ) = (ModularForm.E (by decide : 3 ≤ 4) : ℍ → ℂ) := rfl
  rw [hE4eq, hc]
  split_ifs with hm
  · exact ⟨1, by simp⟩
  · have hb4 : bernoulli 4 = (-1 / 30 : ℚ) := by
      norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli']
    refine ⟨240 * (ArithmeticFunction.sigma 3 m : ℤ), ?_⟩
    rw [hb4]
    push_cast
    ring

private lemma mul_taylor_coeff {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q => u q * v q) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℂ)⁻¹) * iteratedDeriv k u 0) *
        ((((n - k).factorial : ℂ)⁻¹) * iteratedDeriv (n - k) v 0) := by
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hcu : ContDiffAt ℂ n u 0 :=
    (hu.analyticAt (Metric.isOpen_ball.mem_nhds h0mem)).contDiffAt.of_le le_top
  have hcv : ContDiffAt ℂ n v 0 :=
    (hv.analyticAt (Metric.isOpen_ball.mem_nhds h0mem)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul hcu hcv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hfn, hfk, hfnk]
  linear_combination (iteratedDeriv k u 0 * iteratedDeriv (n - k) v 0) * hch

private lemma pow_taylor_int {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1))
    (hint : ∀ n, ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n u 0 = (m : ℂ)) :
    ∀ d n : ℕ, ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q => u q ^ d) 0 = (m : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro n
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ k =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, Int.cast_zero, iteratedDeriv_succ', deriv_const']
      simp
  | succ d ih =>
    intro n
    have hpow : (fun q => u q ^ (d + 1)) = fun q => u q ^ d * u q := by ext q; ring
    have hud : DifferentiableOn ℂ (fun q => u q ^ d) (Metric.ball (0 : ℂ) 1) := hu.fun_pow d
    rw [hpow, mul_taylor_coeff hud hu n]
    choose m1 hm1 using ih
    choose m2 hm2 using hint
    refine ⟨∑ k ∈ Finset.range (n + 1), m1 k * m2 (n - k), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1 k, hm2 (n - k)]

private lemma F_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := by
  have hE4_diff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E4) (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction (f := E4) one_pos
      one_mem_strictPeriods_SL (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableWithinAt
  exact hE4_diff.fun_pow 3

private lemma G_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 24

private lemma H_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
  F_diff.div G_diff fun _ hq => G_ne_zero hq

private noncomputable def cSeq (n : ℕ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) * iteratedDeriv n H 0

private lemma cSeq_zero : cSeq 0 = 1 := by
  have hE4_0 : UpperHalfPlane.cuspFunction 1 E4 0 = 1 := by
    have h0 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by decide : 3 ≤ 4) (by decide : Even 4)
    have hE4eq : (E4 : ℍ → ℂ) = (ModularForm.E (by decide : 3 ≤ 4) : ℍ → ℂ) := rfl
    rw [← hE4eq] at h0
    simpa [UpperHalfPlane.qExpansion_coeff] using h0
  simp [cSeq, H, F, G, G1_zero, hE4_0]

private lemma cSeq_int (n : ℕ) : ∃ m : ℤ, cSeq n = (m : ℂ) := by
  have hF_int : ∀ k, ∃ m : ℤ, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k F 0 = (m : ℂ) := by
    have hE4_diff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E4) (Metric.ball (0 : ℂ) 1) := by
      intro q hq
      exact (ModularFormClass.differentiableAt_cuspFunction (f := E4) one_pos
        one_mem_strictPeriods_SL (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableWithinAt
    exact pow_taylor_int hE4_diff (fun k => by
      simpa [UpperHalfPlane.qExpansion_coeff] using E4_qExpansion_int k) 3
  have hG_int : ∀ k, ∃ m : ℤ, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0 = (m : ℂ) :=
    pow_taylor_int ModularForm.differentiableOn_tprod_one_sub_pow G1_taylor_int 24
  have hF_eq : F =ᶠ[𝓝 (0 : ℂ)] fun q => G q * H q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    simp [H, mul_div_cancel₀ _ (G_ne_zero hq)]
  have hmul : ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k F 0 =
      ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : ℂ)⁻¹) * iteratedDeriv i G 0) * cSeq (k - i) := by
    intro k
    rw [hF_eq.iteratedDeriv_eq k]
    exact mul_taylor_coeff G_diff H_diff k
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨1, by simpa using cSeq_zero⟩
    · have hk := hmul k
      rw [Finset.sum_range_succ'] at hk
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
        one_mul, G, G1_zero, one_pow] at hk
      obtain ⟨mF, hmF⟩ := hF_int k
      have hsum_int : ∃ mS : ℤ,
          ∑ i ∈ Finset.range k,
            ((((i + 1).factorial : ℂ)⁻¹) * iteratedDeriv (i + 1) G 0) * cSeq (k - (i + 1)) =
          (mS : ℂ) := by
        have hterm : ∀ i ∈ Finset.range k,
            ∃ mt : ℤ, ((((i + 1).factorial : ℂ)⁻¹) * iteratedDeriv (i + 1) G 0) * cSeq (k - (i + 1)) =
              (mt : ℂ) := by
          intro i hi
          have hik : k - (i + 1) < k := by
            have := Finset.mem_range.mp hi
            omega
          obtain ⟨m1, hm1⟩ := hG_int (i + 1)
          obtain ⟨m2, hm2⟩ := ih (k - (i + 1)) hik
          exact ⟨m1 * m2, by rw [hm1, hm2]; push_cast; ring⟩
        choose mt hmt using hterm
        refine ⟨∑ i ∈ Finset.range k, if h : i ∈ Finset.range k then mt i h else 0, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hi, hmt i hi]
      obtain ⟨mS, hmS⟩ := hsum_int
      refine ⟨mF - mS, ?_⟩
      push_cast
      rw [← hmF, ← hmS]
      linear_combination -hk

private lemma jFun_hasSum (z : ℍ) :
    HasSum (fun n : ℕ => cSeq n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * (z : ℂ)))
      (jFun z) := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    simpa [q, Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hqmem : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hq1
  have hH' : HasSum (fun n : ℕ => cSeq n * q ^ n) (H q) := by
    refine (Complex.hasSum_taylorSeries_on_ball H_diff hqmem).congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul, cSeq]
    ring
  have hj_eq : jFun z = q⁻¹ * H q := by
    have hE4_eq : UpperHalfPlane.cuspFunction 1 E4 q = E4 z :=
      SlashInvariantFormClass.eq_cuspFunction E4 z one_mem_strictPeriods_SL one_ne_zero
    have hΔ_eq : Δ z = q * G q := by
      have := ModularForm.discriminant_eq_q_prod z
      change ModularForm.discriminant z = q * G q
      rw [this, G, G1]
      congr 1
      rw [← Multipliable.tprod_pow (ModularForm.multipliable_one_sub_pow hq1)]
    simp only [jFun, H, F, hE4_eq, hΔ_eq]
    field_simp [hq0, G_ne_zero hqmem]
  rw [hj_eq]
  refine (hH'.mul_left q⁻¹).congr_fun fun n => ?_
  have hq_exp : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) := by
    simp [q, Function.Periodic.qParam]
  rw [hq_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

private noncomputable def aSeq (k : ℤ) : ℂ :=
  if -1 ≤ k then cSeq (k + 1).toNat else 0

private lemma fSIF_hasExpansion : HasExpansion 3 (fSIF : ℍ → ℂ) aSeq := by
  refine ⟨1, 0, ?_, ?_⟩
  · intro j hj
    have : ¬ (-1 ≤ j) := by omega
    simp [aSeq, this]
  · intro τ _
    have h := jFun_hasSum (div3 τ)
    refine h.congr_fun fun n => ?_
    dsimp only
    have hn : -1 ≤ (n : ℤ) - (1 : ℕ) := by omega
    have hto : ((n : ℤ) - (1 : ℕ) + 1).toNat = n := by omega
    congr 1
    · rw [aSeq, if_pos hn, hto]
    · congr 1
      change 2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * ((τ : ℂ) / 3)
      push_cast
      ring

private lemma fSIF_weaklyHolomorphic : WeaklyHolomorphic 3 fSIF := by
  refine ⟨fSIF_mdiff, ?_⟩
  intro γ
  by_cases h3a : (3 : ℤ) ∣ γ 0 0
  · rcases h3a with ⟨a', ha'⟩
    have hdet : a' * (3 * γ 1 1) - γ 0 1 * γ 1 0 = 1 := by
      have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.property
      rw [ha'] at hd
      linear_combination hd
    let δ : SL(2, ℤ) := ⟨!![a', γ 0 1; γ 1 0, 3 * γ 1 1], by
      rw [Matrix.det_fin_two]; simpa using hdet⟩
    have hdiv : ∀ τ : ℍ, div3 (γ • τ) = δ • mul3 τ := by
      intro τ
      apply UpperHalfPlane.ext
      change ((γ • τ : ℍ) : ℂ) / 3 = ((δ • mul3 τ : ℍ) : ℂ)
      rw [sl_smul_coe, sl_smul_coe]
      have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
      have hden2 : (δ 1 0 : ℂ) * ((mul3 τ : ℍ) : ℂ) + (δ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero δ (mul3 τ)
      simp only [δ, mul3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_ofNat] at hden2 ⊢
      have ha'c : (γ 0 0 : ℂ) = 3 * (a' : ℂ) := by exact_mod_cast ha'
      rw [ha'c]
      field_simp [hden1, hden2]
    let b : ℤ → ℂ := fun k =>
      if (9 : ℤ) ∣ k ∧ -9 ≤ k then cSeq (k / 9 + 1).toNat else 0
    refine ⟨b, 9, 0, ?_, ?_⟩
    · intro j hj
      have : ¬ (-9 ≤ j) := by omega
      simp [b, this]
    · intro τ _
      have hval : ((fSIF : ℍ → ℂ) ∣[(0 : ℤ)] γ) τ = jFun (mul3 τ) := by
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one, fSIF, SlashInvariantForm.coe_mk, fFun, hdiv τ,
          jFun_invariant]
      rw [hval]
      have hj := jFun_hasSum (mul3 τ)
      have hinj : Function.Injective (fun m : ℕ => 9 * m) := fun x y h => by dsimp at h; omega
      have hsub : HasSum (fun n : ℕ =>
          let j := (n : ℤ) - (9 : ℕ)
          b j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (3 : ℂ)))
          (jFun (mul3 τ)) := by
        rw [← Function.Injective.hasSum_iff hinj]
        · refine hj.congr_fun fun m => ?_
          dsimp only [Function.comp_apply, b]
          have hdvd : (9 : ℤ) ∣ ((9 * m : ℕ) : ℤ) - (9 : ℕ) := ⟨(m : ℤ) - 1, by push_cast; ring⟩
          have hge : (-9 : ℤ) ≤ ((9 * m : ℕ) : ℤ) - (9 : ℕ) := by omega
          have hdiv9 : (((9 * m : ℕ) : ℤ) - (9 : ℕ)) / 9 + 1 = (m : ℤ) := by
            have h9 : ((9 * m : ℕ) : ℤ) - (9 : ℕ) = 9 * ((m : ℤ) - 1) := by push_cast; ring
            rw [h9, Int.mul_ediv_cancel_left _ (by norm_num)]
            ring
          congr 1
          · rw [if_pos ⟨hdvd, hge⟩, hdiv9, Int.toNat_natCast]
          · congr 1
            change 2 * (Real.pi : ℂ) * Complex.I * ((((9 * m : ℕ) : ℤ) - (9 : ℕ) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - 1) : ℂ) * (3 * (τ : ℂ))
            push_cast
            ring
        · intro n hn
          dsimp only [b]
          have hndvd : ¬ ((9 : ℤ) ∣ (n : ℤ) - (9 : ℕ)) := by
            rintro ⟨r, hr⟩
            have hr0 : 0 ≤ r + 1 := by omega
            apply hn
            refine ⟨(r + 1).toNat, ?_⟩
            dsimp only
            have hto : (((r + 1).toNat : ℕ) : ℤ) = r + 1 := Int.toNat_of_nonneg hr0
            omega
          rw [if_neg (fun h => hndvd h.1), zero_mul]
      exact hsub
  · let v : ℤ := γ 0 0 * γ 0 1
    have h3b : (3 : ℤ) ∣ γ 0 1 - γ 0 0 * v := by
      have ha1 : γ 0 0 % 3 = 1 ∨ γ 0 0 % 3 = 2 := by
        have h0 : γ 0 0 % 3 ≠ 0 := fun h => h3a (Int.dvd_of_emod_eq_zero h)
        omega
      let q0 : ℤ := γ 0 0 / 3
      have hdiv_eq : γ 0 0 = 3 * q0 + γ 0 0 % 3 := (Int.mul_ediv_add_emod (γ 0 0) 3).symm
      rcases ha1 with h1 | h2
      · refine ⟨γ 0 1 * (-(3 * q0 * q0 + 2 * q0)), ?_⟩
        dsimp [v]
        rw [hdiv_eq, h1]
        ring
      · refine ⟨γ 0 1 * (-(3 * q0 * q0 + 4 * q0 + 1)), ?_⟩
        dsimp [v]
        rw [hdiv_eq, h2]
        ring
    rcases h3b with ⟨b', hb'⟩
    have hdet : γ 0 0 * (γ 1 1 - γ 1 0 * v) - b' * (3 * γ 1 0) = 1 := by
      have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.property
      linear_combination hd + γ 1 0 * hb'
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, b'; 3 * γ 1 0, γ 1 1 - γ 1 0 * v], by
      rw [Matrix.det_fin_two]; simpa using hdet⟩
    have hdiv : ∀ τ : ℍ, div3 (γ • τ) = δ • shiftDiv3 v τ := by
      intro τ
      apply UpperHalfPlane.ext
      change ((γ • τ : ℍ) : ℂ) / 3 = ((δ • shiftDiv3 v τ : ℍ) : ℂ)
      rw [sl_smul_coe, sl_smul_coe]
      have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
      simp only [δ, shiftDiv3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      have hden_eq : 3 * (γ 1 0 : ℂ) * (((τ : ℂ) + (v : ℂ)) / 3) +
          ((γ 1 1 : ℂ) - (γ 1 0 : ℂ) * (v : ℂ)) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by ring
      rw [hden_eq, div_div, div_eq_div_iff (mul_ne_zero hden1 (by norm_num)) hden1]
      have hb'c : 3 * (b' : ℂ) = (γ 0 1 : ℂ) - (γ 0 0 : ℂ) * (v : ℂ) := by
        exact_mod_cast hb'.symm
      linear_combination -((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * hb'c
    let b : ℤ → ℂ := fun k =>
      if -1 ≤ k then
        cSeq (k + 1).toNat *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ) / (3 : ℂ))
      else 0
    refine ⟨b, 1, 0, ?_, ?_⟩
    · intro j hj
      have : ¬ (-1 ≤ j) := by omega
      simp [b, this]
    · intro τ _
      have hval : ((fSIF : ℍ → ℂ) ∣[(0 : ℤ)] γ) τ = jFun (shiftDiv3 v τ) := by
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one, fSIF, SlashInvariantForm.coe_mk, fFun, hdiv τ,
          jFun_invariant]
      rw [hval]
      refine (jFun_hasSum (shiftDiv3 v τ)).congr_fun fun n => ?_
      dsimp only [b]
      have hn : -1 ≤ (n : ℤ) - (1 : ℕ) := by omega
      have hto : ((n : ℤ) - (1 : ℕ) + 1).toNat = n := by omega
      rw [if_pos hn, hto, mul_assoc, ← Complex.exp_add]
      congr 1
      congr 1
      change 2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (v : ℂ) / (3 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * (((τ : ℂ) + (v : ℂ)) / 3)
      push_cast
      ring

end OMA.Mo241672R1H3Proof

theorem OMA.solution : OMA.R_mo_241672_R1.H3 := by
  refine ⟨OMA.Mo241672R1H3Proof.fSIF, OMA.Mo241672R1H3Proof.aSeq,
    OMA.Mo241672R1H3Proof.fSIF_weaklyHolomorphic,
    OMA.Mo241672R1H3Proof.fSIF_hasExpansion, ?_, ?_⟩
  · intro j
    by_cases hj : -1 ≤ j
    · simpa [OMA.Mo241672R1H3Proof.aSeq, hj] using
        OMA.Mo241672R1H3Proof.cSeq_int (j + 1).toNat
    · exact ⟨0, by simp [OMA.Mo241672R1H3Proof.aSeq, hj]⟩
  · simp [OMA.Mo241672R1H3Proof.aSeq, OMA.Mo241672R1H3Proof.cSeq_zero]
