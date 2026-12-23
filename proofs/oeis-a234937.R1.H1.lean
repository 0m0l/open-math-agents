import OMAReductions.R_oeis_a234937_R1

-- Step oeis-a234937.R1.H1: hypothesis H1 of reduction oeis-a234937.R1 (Mordell 1917 theorem for Ramanujan tau)
-- Credit: @chenyangsu

namespace OMA.P_oeis_a234937_R1_H1

open Complex ModularForm SlashInvariantForm MatrixGroups Filter Polynomial Function
open UpperHalfPlane hiding I
open OMA.S_oeis_a234937
open scoped Real Topology ModularForm Manifold

/-! ### Part 1: Identifying the q-expansion of Δ with Ramanujan's tau function -/

private noncomputable def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0)

private lemma taylorSeries_coeff (f : ℂ → ℂ) (k : ℕ) :
    (taylorSeries f).coeff k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
  simp [taylorSeries]

private lemma taylorSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeries f = taylorSeries g := by
  ext k
  rw [taylorSeries_coeff, taylorSeries_coeff, (h.iteratedDeriv k).eq_of_nhds]

private lemma taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext m
  simp only [taylorSeries_coeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

private lemma taylorSeries_one : taylorSeries (1 : ℂ → ℂ) = 1 := by
  ext m
  cases m with
  | zero => simp [taylorSeries_coeff]
  | succ m =>
    have h1 : iteratedDeriv (m + 1) (1 : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ']
      have h0 : deriv (1 : ℂ → ℂ) = 0 := by
        ext z
        exact deriv_const z (1 : ℂ)
      rw [h0, iteratedDeriv_const_zero]
    simp [taylorSeries_coeff, h1]

private lemma taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeries (fun q ↦ f q ^ n) = taylorSeries f ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact taylorSeries_one
  | succ n ih =>
    have hpow : AnalyticAt ℂ (fun q ↦ f q ^ n) 0 := hf.pow n
    have hmul : (fun q ↦ f q ^ (n + 1)) = (fun q ↦ f q ^ n) * f := by
      ext q; simp [pow_succ]
    rw [hmul, taylorSeries_mul hpow hf, ih, pow_succ]

private lemma taylorSeries_id : taylorSeries (fun q : ℂ ↦ q) = PowerSeries.X := by
  ext m
  match m with
  | 0 => simp [taylorSeries_coeff]
  | 1 =>
    simp [taylorSeries_coeff, iteratedDeriv_succ, deriv_id'']
  | n + 2 =>
    have h1 : deriv (fun q : ℂ ↦ q) = fun _ ↦ (1 : ℂ) := by
      ext z; exact deriv_id z
    have h2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by
      ext z; exact deriv_const z (1 : ℂ)
    have h3 : iteratedDeriv (n + 2) (fun q : ℂ ↦ q) 0 = 0 := by
      rw [iteratedDeriv_succ', h1, iteratedDeriv_succ', h2, iteratedDeriv_const_zero]
    simp [taylorSeries_coeff, h3, PowerSeries.coeff_X]

private lemma iteratedDeriv_pow_zero (k n : ℕ) :
    iteratedDeriv k (fun q : ℂ ↦ q ^ n) 0 = if k = n then (n.factorial : ℂ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases n with
    | zero =>
      have h0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by
        ext z; exact deriv_const z (1 : ℂ)
      simp [h0, iteratedDeriv_const_zero]
    | succ n =>
      have hd : deriv (fun q : ℂ ↦ q ^ (n + 1)) = fun q ↦ ((n + 1 : ℕ) : ℂ) * q ^ n := by
        ext z
        simp [(hasDerivAt_pow (n + 1) z).deriv]
      rw [hd, iteratedDeriv_const_mul_field, ih n]
      split_ifs with h1 h2 h2
      · rw [Nat.factorial_succ, Nat.cast_mul]
      · omega
      · omega
      · simp

private lemma taylorSeries_poly_eval (P : ℂ[X]) (k : ℕ) :
    (taylorSeries (fun q : ℂ ↦ P.eval q)).coeff k = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun z : ℂ ↦ (p + q).eval z) = (fun z ↦ p.eval z) + (fun z ↦ q.eval z) := by
      ext z; simp
    rw [taylorSeries_coeff, hfun,
      iteratedDeriv_add (p.differentiable.contDiff.contDiffAt) (q.differentiable.contDiff.contDiffAt),
      mul_add, Polynomial.coeff_add]
    rw [← taylorSeries_coeff, ← taylorSeries_coeff, hp, hq]
  | monomial n a =>
    have hfun : (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z ↦ a * z ^ n := by
      ext z; simp [Polynomial.eval_monomial]
    rw [taylorSeries_coeff, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero,
      Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1
      have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne]
    · omega
    · omega
    · simp

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f φ U)
    (hF_diff : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv k (F i)) (iteratedDeriv k f) φ U := by
  intro k
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using hF
  | succ k ih =>
    have hdiff_k : ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv k (F i)) U := by
      filter_upwards [hF_diff] with i hi
      clear ih hF hF_diff
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hi
      | succ j ihj =>
        rw [iteratedDeriv_succ]
        exact ihj.deriv hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using ih.deriv hdiff_k hU

private lemma coeff_mul_one_sub_X_pow_of_lt (P : ℂ[X]) {d k : ℕ} (hk : k < d) :
    (P * (1 - Polynomial.X ^ d)).coeff k = P.coeff k := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hk]

private lemma coeff_mul_prod_one_sub_X_pow (P : ℂ[X]) (t : Finset ℕ) (k : ℕ)
    (ht : ∀ i ∈ t, k < i + 1) :
    (P * ∏ i ∈ t, (1 - Polynomial.X ^ (i + 1))).coeff k = P.coeff k := by
  induction t using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))]
    exact coeff_mul_one_sub_X_pow_of_lt P (ht a (Finset.mem_insert_self a s))

private lemma powerSeries_mul_coeff_congr {A B C D : PowerSeries ℂ} {n : ℕ}
    (hAB : ∀ k ≤ n, A.coeff k = B.coeff k) (hCD : ∀ k ≤ n, C.coeff k = D.coeff k) :
    ∀ k ≤ n, (A * C).coeff k = (B * D).coeff k := by
  intro k hk
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hAB i (by omega), hCD (k - i) (by omega)]

private lemma powerSeries_pow_coeff_congr {A B : PowerSeries ℂ} {n : ℕ}
    (hAB : ∀ k ≤ n, A.coeff k = B.coeff k) (r : ℕ) :
    ∀ k ≤ n, (A ^ r).coeff k = (B ^ r).coeff k := by
  induction r with
  | zero =>
    intro k _; simp
  | succ r ih =>
    simpa only [pow_succ] using powerSeries_mul_coeff_congr ih hAB

private lemma taylorSeries_euler_coeff (m k : ℕ) (hk : k ≤ m) :
    (taylorSeries (fun q : ℂ ↦ ∏' i, (1 - q ^ (i + 1)))).coeff k =
      (∏ i ∈ Finset.range m, (1 - Polynomial.X ^ (i + 1) : ℂ[X])).coeff k := by
  have hprod := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hprod
  have hdiff : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (fun q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) (Metric.ball 0 1) :=
    Eventually.of_forall fun s ↦ by
      simpa [Finset.prod_fn] using
        DifferentiableOn.finsetProd (fun i _ ↦ by fun_prop)
  have hlim_k := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hprod hdiff k).tendsto_at
    (Metric.mem_ball_self zero_lt_one)
  have hlim_coeff : Tendsto
      (fun s : Finset ℕ ↦ (k.factorial : ℂ)⁻¹ *
        iteratedDeriv k (fun q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) 0)
      atTop
      (𝓝 ((taylorSeries (fun q : ℂ ↦ ∏' i, (1 - q ^ (i + 1)))).coeff k)) := by
    rw [taylorSeries_coeff]
    exact hlim_k.const_mul _
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) 0 =
        (∏ i ∈ Finset.range m, (1 - Polynomial.X ^ (i + 1) : ℂ[X])).coeff k := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.range m)] with s hs
    have heval : (fun q : ℂ ↦ ∏ i ∈ s, (1 - q ^ (i + 1))) =
        fun q : ℂ ↦ (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℂ[X])).eval q := by
      ext q
      simp [Polynomial.eval_prod]
    rw [heval, ← taylorSeries_coeff, taylorSeries_poly_eval]
    have hsplit : ∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℂ[X]) =
        (∏ i ∈ Finset.range m, (1 - Polynomial.X ^ (i + 1) : ℂ[X])) *
          ∏ i ∈ s \ Finset.range m, (1 - Polynomial.X ^ (i + 1) : ℂ[X]) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs]
    rw [hsplit]
    refine coeff_mul_prod_one_sub_X_pow _ _ k fun i hi ↦ ?_
    have hnot : i ∉ Finset.range m := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at hnot
    omega
  exact tendsto_nhds_unique hlim_coeff (tendsto_const_nhds.congr' (hev.mono fun s hs ↦ hs.symm))

private lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) (hm : 1 ≤ m) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (tau m : ℂ) := by
  let g : ℂ → ℂ := fun q ↦ ∏' i, (1 - q ^ (i + 1))
  have hg_an : AnalyticAt ℂ g 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have heq : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 0] (fun q ↦ q * g q ^ 24) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with q hq
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    dsimp only [g]
    congr 1
    exact (ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow 24
  have hqexp : qExpansion 1 ModularForm.discriminant = PowerSeries.X * (taylorSeries g) ^ 24 := by
    have h1 : qExpansion 1 ModularForm.discriminant =
        taylorSeries (cuspFunction 1 ModularForm.discriminant) := by
      ext k; simp [qExpansion_coeff, taylorSeries_coeff]
    rw [h1, taylorSeries_congr heq]
    have hmul : (fun q ↦ q * g q ^ 24) = (fun q : ℂ ↦ q) * (fun q ↦ g q ^ 24) := rfl
    have hid : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
    have hg24 : AnalyticAt ℂ (fun q ↦ g q ^ 24) 0 := hg_an.pow 24
    rw [hmul, taylorSeries_mul hid hg24, taylorSeries_id, taylorSeries_pow hg_an]
  rw [hqexp]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul]
  let Pm : ℂ[X] := ∏ i ∈ Finset.range (n + 1), (1 - Polynomial.X ^ (i + 1) : ℂ[X])
  have hmatch : ∀ k ≤ n, (taylorSeries g).coeff k = ((Pm : PowerSeries ℂ)).coeff k := by
    intro k hk
    rw [Polynomial.coeff_coe]
    exact taylorSeries_euler_coeff (n + 1) k (by omega)
  have hpow := powerSeries_pow_coeff_congr hmatch 24 n le_rfl
  rw [hpow, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hPm_pow : Pm ^ 24 =
      Polynomial.map (Int.castRingHom ℂ) (∏ k ∈ Finset.Icc 1 (n + 1), (1 - Polynomial.X ^ k : ℤ[X]) ^ 24) := by
    simp only [Pm, Finset.prod_pow, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hPm_pow, Polynomial.coeff_map, Int.coe_castRingHom]
  simp [tau]

private lemma tau_one : tau 1 = 1 := by
  have h := discriminant_qExpansion_coeff_eq_tau 1 le_rfl
  rw [ModularForm.discriminant_qExpansion_coeff_one] at h
  exact_mod_cast h.symm

/-! ### Part 2: The prime Hecke operator T_p on weight-12 cusp forms -/

private noncomputable def M_inf (p : ℕ) (hp : p.Prime) : GL (Fin 2) ℝ :=
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  { val := !![(p : ℝ), 0; 0, 1]
    inv := !![(p : ℝ)⁻¹, 0; 0, 1]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp0]
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp0] }

private noncomputable def M_b (p : ℕ) (hp : p.Prime) (b : ℕ) : GL (Fin 2) ℝ :=
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  { val := !![1, (b : ℝ); 0, (p : ℝ)]
    inv := !![1, -(b : ℝ) / (p : ℝ); 0, (p : ℝ)⁻¹]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp0]
      field_simp [hp0]
      ring
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp0] }

private lemma M_inf_det (p : ℕ) (hp : p.Prime) : (M_inf p hp).det.val = (p : ℝ) := by
  simp [M_inf, Matrix.det_fin_two]

private lemma M_b_det (p : ℕ) (hp : p.Prime) (b : ℕ) : (M_b p hp b).det.val = (p : ℝ) := by
  simp [M_b, Matrix.det_fin_two]

private lemma M_inf_denom (p : ℕ) (hp : p.Prime) (τ : ℍ) : denom (M_inf p hp) τ = 1 := by
  simp [denom, M_inf]

private lemma M_b_denom (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    denom (M_b p hp b) τ = (p : ℂ) := by
  simp [denom, M_b]

private lemma M_inf_coe_smul (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    ((M_inf p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  have hpos : 0 < (M_inf p hp).det.val := by
    rw [M_inf_det]; exact Nat.cast_pos.mpr hp.pos
  rw [coe_smul_of_det_pos hpos, M_inf_denom]
  simp [num, M_inf]

private lemma M_b_coe_smul (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    ((M_b p hp b • τ : ℍ) : ℂ) = ((τ : ℂ) + (b : ℂ)) / (p : ℂ) := by
  have hpos : 0 < (M_b p hp b).det.val := by
    rw [M_b_det]; exact Nat.cast_pos.mpr hp.pos
  rw [coe_smul_of_det_pos hpos, M_b_denom]
  simp [num, M_b]

private lemma M_inf_im_smul (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    (M_inf p hp • τ).im = (p : ℝ) * τ.im := by
  rw [im_smul_eq_div_normSq, M_inf_det, M_inf_denom, abs_of_pos (Nat.cast_pos.mpr hp.pos)]
  simp

private lemma M_b_im_smul (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    (M_b p hp b • τ).im = τ.im / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [im_smul_eq_div_normSq, M_b_det, M_b_denom, abs_of_pos (Nat.cast_pos.mpr hp.pos)]
  have hns : Complex.normSq (p : ℂ) = (p : ℝ) * (p : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.normSq_ofReal]
  rw [hns]
  field_simp [hp0]

private lemma discriminant_slash_M_inf (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (M_inf p hp • τ) := by
  have hpos : 0 < (M_inf p hp).det.val := by
    rw [M_inf_det]; exact Nat.cast_pos.mpr hp.pos
  rw [slash_apply, M_inf_det, M_inf_denom]
  have hσ : σ (M_inf p hp) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    exact if_pos hpos
  rw [hσ, ContinuousAlgEquiv.refl_apply, abs_of_pos (Nat.cast_pos.mpr hp.pos)]
  norm_num
  ring

private lemma discriminant_slash_M_b (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (M_b p hp b • τ) := by
  have hpos : 0 < (M_b p hp b).det.val := by
    rw [M_b_det]; exact Nat.cast_pos.mpr hp.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [slash_apply, M_b_det, M_b_denom]
  have hσ : σ (M_b p hp b) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    exact if_pos hpos
  rw [hσ, ContinuousAlgEquiv.refl_apply, abs_of_pos (Nat.cast_pos.mpr hp.pos)]
  have hpow : ((p : ℂ) ^ ((12 : ℤ) - 1)) * ((p : ℂ) ^ (-(12 : ℤ))) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hp0]
    norm_num
  calc ModularForm.discriminant (M_b p hp b • τ) * ↑(p : ℝ) ^ ((12 : ℤ) - 1) * (p : ℂ) ^ (-(12 : ℤ))
      = ModularForm.discriminant (M_b p hp b • τ) * ((p : ℂ) ^ ((12 : ℤ) - 1) * (p : ℂ) ^ (-(12 : ℤ))) := by
        simp [mul_assoc]
    _ = (p : ℂ)⁻¹ * ModularForm.discriminant (M_b p hp b • τ) := by
        rw [hpow, mul_comm]

private noncomputable def heckeFun (p : ℕ) (hp : p.Prime) : ℍ → ℂ :=
  (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) +
    ∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b)

private lemma discriminant_slash_conj {M M' : GL (Fin 2) ℝ} {γ α : SL(2, ℤ)}
    (h : ∀ i j : Fin 2,
      (M.val * γ.1.map (Int.castRingHom ℝ)) i j = (α.1.map (Int.castRingHom ℝ) * M'.val) i j) :
    (ModularForm.discriminant ∣[(12 : ℤ)] M) ∣[(12 : ℤ)] γ =
      ModularForm.discriminant ∣[(12 : ℤ)] M' := by
  have hGL : M * (γ : GL (Fin 2) ℝ) = (α : GL (Fin 2) ℝ) * M' := by
    ext i j
    exact h i j
  rw [SL_slash, ← SlashAction.slash_mul, hGL, SlashAction.slash_mul]
  have hα : ModularForm.discriminant ∣[(12 : ℤ)] (α : GL (Fin 2) ℝ) = ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ ⟨α, rfl⟩
  rw [hα]

private lemma heckeFun_T_invariant (p : ℕ) (hp : p.Prime) :
    heckeFun p hp ∣[(12 : ℤ)] ModularGroup.T = heckeFun p hp := by
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  have h_inf : (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) ∣[(12 : ℤ)] ModularGroup.T =
      ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp := by
    let α : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    refine discriminant_slash_conj (α := α) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M_inf, α, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h_inf]
  congr 1
  refine Finset.sum_bij (fun b _ ↦ (b + 1) % p) ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  · intro b₁ hb₁ b₂ hb₂ h
    rw [Finset.mem_range] at hb₁ hb₂
    by_cases h1 : b₁ + 1 < p <;> by_cases h2 : b₂ + 1 < p
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have : b₂ + 1 = p := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
    · have : b₁ + 1 = p := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  · intro c hc
    rw [Finset.mem_range] at hc
    by_cases hc0 : c = 0
    · refine ⟨p - 1, Finset.mem_range.mpr (by have := hp.pos; omega), ?_⟩
      have : p - 1 + 1 = p := by have := hp.pos; omega
      rw [this, Nat.mod_self, hc0]
    · refine ⟨c - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : c - 1 + 1 = c := by omega
      rw [this, Nat.mod_eq_of_lt hc]
  · intro b hb
    rw [Finset.mem_range] at hb
    by_cases hlt : b + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]
      refine discriminant_slash_conj (α := 1) fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M_b, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · have hbp : b + 1 = p := by omega
      rw [hbp, Nat.mod_self]
      refine discriminant_slash_conj (α := ModularGroup.T) fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M_b, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
      have hbp' : (b : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hbp
      linarith

private def invMod (p : ℕ) (b : ℕ) : ℕ := (-(b : ZMod p))⁻¹.val

private lemma invMod_mem {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : b ∈ Finset.Ico 1 p) :
    invMod p b ∈ Finset.Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hb ⊢
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h
    exact Nat.not_dvd_of_pos_of_lt hb.1 hb.2 hdvd
  have hinv0 : (-(b : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hb0)
  have hval0 : (-(b : ZMod p))⁻¹.val ≠ 0 := by
    intro h
    exact hinv0 ((ZMod.val_eq_zero _).mp h)
  exact ⟨Nat.pos_of_ne_zero hval0, ZMod.val_lt _⟩

private lemma invMod_invol {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : b ∈ Finset.Ico 1 p) :
    invMod p (invMod p b) = b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hb
  unfold invMod
  rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hb.2]

private lemma invMod_dvd {p : ℕ} (hp : p.Prime) {b : ℕ} (hb : b ∈ Finset.Ico 1 p) :
    (p : ℤ) ∣ (b : ℤ) * (invMod p b : ℤ) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hb
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hb.1 hb.2 ((ZMod.natCast_eq_zero_iff b p).mp h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  unfold invMod
  rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hb0, neg_add_cancel]

private lemma heckeFun_S_invariant (p : ℕ) (hp : p.Prime) :
    heckeFun p hp ∣[(12 : ℤ)] ModularGroup.S = heckeFun p hp := by
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  have hnot : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  unfold heckeFun
  rw [hrange, Finset.sum_insert hnot, SlashAction.add_slash, SlashAction.add_slash,
    SlashAction.sum_slash]
  have h_inf_0 : (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) ∣[(12 : ℤ)] ModularGroup.S =
      ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp 0 := by
    refine discriminant_slash_conj (α := ModularGroup.S) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M_inf, M_b, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have h_0_inf : (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp 0) ∣[(12 : ℤ)] ModularGroup.S =
      ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp := by
    refine discriminant_slash_conj (α := ModularGroup.S) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M_inf, M_b, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have h_mid : ∑ b ∈ Finset.Ico 1 p,
      (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) ∣[(12 : ℤ)] ModularGroup.S =
      ∑ b ∈ Finset.Ico 1 p, ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b := by
    refine Finset.sum_bij (fun b _ ↦ invMod p b)
      (fun b hb ↦ invMod_mem hp hb)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by
        have h1 := invMod_invol hp hb₁
        have h2 := invMod_invol hp hb₂
        rw [← h1, h, h2])
      (fun c hc ↦ ⟨invMod p c, invMod_mem hp hc, invMod_invol hp hc⟩) ?_
    intro b hb
    obtain ⟨d, hd⟩ := invMod_dvd hp hb
    let c := invMod p b
    let α : SL(2, ℤ) := ⟨!![(b : ℤ), -d; (p : ℤ), -(c : ℤ)], by
      simp [Matrix.det_fin_two]
      linarith⟩
    refine discriminant_slash_conj (α := α) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M_b, α, c, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    · have hdR : (b : ℝ) * (invMod p b : ℝ) + 1 = (p : ℝ) * (d : ℝ) := by exact_mod_cast hd
      linarith
    · ring
  rw [h_inf_0, h_0_inf, h_mid]
  abel

private lemma heckeFun_holo (p : ℕ) (hp : p.Prime) : MDiff (heckeFun p hp) := by
  unfold heckeFun
  have h_inf : MDiff (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) :=
    CuspForm.discriminant.holo'.slash 12 (M_inf p hp)
  have h_sum : ∀ s : Finset ℕ, MDiff (∑ b ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun _ ↦ mdifferentiableAt_const
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (CuspForm.discriminant.holo'.slash 12 (M_b p hp a)).add ih
  exact h_inf.add (h_sum (Finset.range p))

private lemma heckeFun_isZeroAtImInfty (p : ℕ) (hp : p.Prime) :
    IsZeroAtImInfty (heckeFun p hp) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h_inf : Tendsto (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) atImInfty (𝓝 0) := by
    have hfun : (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) =
        fun τ ↦ (p : ℂ) ^ 11 * ModularForm.discriminant (M_inf p hp • τ) :=
      funext (discriminant_slash_M_inf p hp)
    rw [hfun]
    have htend_im : Tendsto (fun τ : ℍ ↦ M_inf p hp • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff]
      have hcomp : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ M_inf p hp • τ) = fun τ : ℍ ↦ (p : ℝ) * τ.im := by
        ext τ; exact M_inf_im_smul p hp τ
      rw [hcomp]
      exact (tendsto_id.const_mul_atTop hp_pos).comp Filter.tendsto_comap
    have h0 := ModularForm.discriminant_isZeroAtImInfty.comp htend_im
    simpa [mul_zero] using h0.const_mul ((p : ℂ) ^ 11)
  have h_b : ∀ b : ℕ, Tendsto (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) atImInfty (𝓝 0) := by
    intro b
    have hfun : (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) =
        fun τ ↦ (p : ℂ)⁻¹ * ModularForm.discriminant (M_b p hp b • τ) :=
      funext (discriminant_slash_M_b p hp b)
    rw [hfun]
    have htend_im : Tendsto (fun τ : ℍ ↦ M_b p hp b • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff]
      have hcomp : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ M_b p hp b • τ) = fun τ : ℍ ↦ τ.im / (p : ℝ) := by
        ext τ; exact M_b_im_smul p hp b τ
      rw [hcomp]
      exact (tendsto_id.atTop_div_const hp_pos).comp Filter.tendsto_comap
    have h0 := ModularForm.discriminant_isZeroAtImInfty.comp htend_im
    simpa [mul_zero] using h0.const_mul ((p : ℂ)⁻¹)
  unfold heckeFun
  rw [IsZeroAtImInfty, ZeroAtFilter]
  have hsum : Tendsto (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b))
      atImInfty (𝓝 0) := by
    have hpt : (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b)) =
        fun τ ↦ ∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ := by
      ext τ; simp [Finset.sum_apply]
    rw [hpt]
    simpa using tendsto_finsetSum (Finset.range p) (fun b _ ↦ h_b b)
  have hadd : (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp +
      ∑ b ∈ Finset.range p, ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) =
      fun τ ↦ (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ +
        (∑ b ∈ Finset.range p, ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ := rfl
  rw [hadd]
  simpa [add_zero] using h_inf.add hsum

private noncomputable def heckeCuspForm (p : ℕ) (hp : p.Prime) : CuspForm 𝒮ℒ 12 where
  toFun := heckeFun p hp
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp) A
  holo' := heckeFun_holo p hp
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (heckeFun_S_invariant p hp) (heckeFun_T_invariant p hp)]
    exact heckeFun_isZeroAtImInfty p hp

/-! ### Part 3: q-expansion of T_p Δ and the eigenform identity -/

private lemma root_of_unity_sum (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, (Complex.exp (2 * π * I / (p : ℂ)) ^ m) ^ b =
      if p ∣ m then 1 else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hζ_pow : ∀ k : ℕ, ζ ^ k = Complex.exp (2 * π * I * (k : ℂ) / (p : ℂ)) := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  by_cases hdvd : p ∣ m
  · rw [if_pos hdvd]
    obtain ⟨r, rfl⟩ := hdvd
    have h1 : ζ ^ (p * r) = 1 := by
      rw [hζ_pow]
      have harg : 2 * π * I * ((p * r : ℕ) : ℂ) / (p : ℂ) = (r : ℂ) * (2 * π * I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [h1, hp0]
  · rw [if_neg hdvd]
    have hne1 : ζ ^ m ≠ 1 := by
      intro h1
      rw [hζ_pow, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (m : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * π * I * ((m : ℂ) / (p : ℂ))
            = 2 * π * I * (m : ℂ) / (p : ℂ) := by ring
          _ = (k : ℂ) * (2 * π * I) := hk
          _ = 2 * π * I * (k : ℂ) := by ring
      have hmul : (m : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp0).mp hdiv
      have hmulZ : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hmul
      have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdvdZ)
    rw [geom_sum_eq hne1]
    have hζp : (ζ ^ m) ^ p = 1 := by
      rw [← pow_mul, mul_comm, hζ_pow]
      have harg : 2 * π * I * ((p * m : ℕ) : ℂ) / (p : ℂ) = (m : ℂ) * (2 * π * I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hζp, sub_self, zero_div, mul_zero]

private lemma heckeCuspForm_hasSum (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    HasSum
      (fun r : ℕ ↦
        ((qExpansion 1 ModularForm.discriminant).coeff (p * r) +
          if p ∣ r then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (r / p)
          else 0) • Periodic.qParam 1 τ ^ r)
      (heckeCuspForm p hp τ) := by
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 ModularForm.discriminant).coeff m
  set q : ℂ := Periodic.qParam 1 τ
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hinj : Function.Injective (fun r : ℕ ↦ p * r) := fun r₁ r₂ h ↦
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have h1_base : HasSum (fun m ↦ a m * Periodic.qParam 1 ((M_inf p hp • τ : ℍ) : ℂ) ^ m)
      (ModularForm.discriminant (M_inf p hp • τ)) := by
    simpa [a] using ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (M_inf p hp • τ)
  have hq_inf : Periodic.qParam 1 ((M_inf p hp • τ : ℍ) : ℂ) = q ^ p := by
    simp only [q, Periodic.qParam, ofReal_one, div_one, M_inf_coe_smul, ← Complex.exp_nat_mul]
    congr 1; ring
  have h1_mul : HasSum (fun m ↦ (p : ℂ) ^ 11 * a m * q ^ (p * m))
      ((ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ) := by
    rw [discriminant_slash_M_inf]
    have := h1_base.mul_left ((p : ℂ) ^ 11)
    refine this.congr_fun fun m ↦ ?_
    rw [hq_inf, ← pow_mul, mul_assoc]
  have h1 : HasSum
      (fun r ↦ (if p ∣ r then (p : ℂ) ^ 11 * a (r / p) else 0) * q ^ r)
      ((ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ) := by
    rw [← hinj.hasSum_iff (f := fun r ↦ (if p ∣ r then (p : ℂ) ^ 11 * a (r / p) else 0) * q ^ r)]
    · refine h1_mul.congr_fun fun m ↦ ?_
      simp [Nat.mul_div_cancel_left m hp.pos]
    · intro r hr
      have hndvd : ¬ p ∣ r := by
        rintro ⟨k, rfl⟩
        exact hr ⟨k, rfl⟩
      simp [hndvd]
  set w : ℂ := Complex.exp (2 * π * I * (τ : ℂ) / (p : ℂ))
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hq_b : ∀ b : ℕ, Periodic.qParam 1 ((M_b p hp b • τ : ℍ) : ℂ) = w * ζ ^ b := by
    intro b
    simp only [w, ζ, Periodic.qParam, ofReal_one, div_one, M_b_coe_smul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    ring
  have h2_each : ∀ b ∈ Finset.range p,
      HasSum (fun m ↦ (p : ℂ)⁻¹ * (a m * (w ^ m * (ζ ^ m) ^ b)))
        ((ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ) := by
    intro b _
    rw [discriminant_slash_M_b]
    have hb := (ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (M_b p hp b • τ)).mul_left ((p : ℂ)⁻¹)
    refine hb.congr_fun fun m ↦ ?_
    rw [hq_b b, mul_pow, ← pow_mul, ← pow_mul, mul_comm b m]
    rfl
  have h2_sum := hasSum_sum h2_each
  have h2_simp : HasSum (fun m ↦ if p ∣ m then a m * w ^ m else 0)
      (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ) := by
    refine h2_sum.congr_fun fun m ↦ ?_
    have hfact : ∑ b ∈ Finset.range p, (p : ℂ)⁻¹ * (a m * (w ^ m * (ζ ^ m) ^ b)) =
        a m * w ^ m * ((p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, (ζ ^ m) ^ b) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hfact, root_of_unity_sum p hp m]
    split_ifs <;> ring
  have h2 : HasSum (fun r ↦ a (p * r) * q ^ r)
      (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ) := by
    have hcomp := (hinj.hasSum_iff (f := fun m ↦ if p ∣ m then a m * w ^ m else 0)
      (by
        intro m hm
        have hndvd : ¬ p ∣ m := by
          rintro ⟨k, rfl⟩
          exact hm ⟨k, rfl⟩
        simp [hndvd])).mpr h2_simp
    refine hcomp.congr_fun fun r ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
    congr 1
    simp only [w, q, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hp0]
  have hadd := h2.add h1
  have hlim : (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ) +
      (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ = heckeCuspForm p hp τ := by
    change (∑ b ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] M_b p hp b) τ) +
      (ModularForm.discriminant ∣[(12 : ℤ)] M_inf p hp) τ = heckeFun p hp τ
    simp [heckeFun, Finset.sum_apply, add_comm]
  rw [← hlim]
  refine hadd.congr_fun fun r ↦ ?_
  simp [a, q, smul_eq_mul, add_mul]

private lemma heckeCuspForm_qExpansion_coeff (p : ℕ) (hp : p.Prime) (r : ℕ) :
    (qExpansion 1 (heckeCuspForm p hp)).coeff r =
      (qExpansion 1 ModularForm.discriminant).coeff (p * r) +
        if p ∣ r then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (r / p)
        else 0 := by
  exact (ModularFormClass.qExpansion_coeff_unique (f := heckeCuspForm p hp) one_pos
    one_mem_strictPeriods_SL (heckeCuspForm_hasSum p hp) r).symm

private lemma tau_hecke_prime (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : 1 ≤ r) :
    tau p * tau r =
      tau (p * r) + if p ∣ r then (p : ℤ) ^ 11 * tau (r / p) else 0 := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeCuspForm p hp)
  have hq : ∀ m : ℕ, c * (qExpansion 1 ModularForm.discriminant).coeff m =
      (qExpansion 1 (heckeCuspForm p hp)).coeff m := by
    intro m
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
    have hcoe : (c • CuspForm.discriminant : ℍ → ℂ) = (heckeCuspForm p hp : ℍ → ℂ) :=
      congrArg DFunLike.coe hc
    rw [hcoe] at hsmul
    have := congrArg (PowerSeries.coeff m) hsmul.symm
    simpa [PowerSeries.coeff_smul, smul_eq_mul] using this
  have hc_val : c = (tau p : ℂ) := by
    have h1 := hq 1
    rw [ModularForm.discriminant_qExpansion_coeff_one, mul_one,
      heckeCuspForm_qExpansion_coeff p hp 1, mul_one, if_neg hp.not_dvd_one, add_zero,
      discriminant_qExpansion_coeff_eq_tau p hp.one_lt.le] at h1
    exact h1
  have hr_eq := hq r
  rw [hc_val, heckeCuspForm_qExpansion_coeff p hp r,
    discriminant_qExpansion_coeff_eq_tau r hr,
    discriminant_qExpansion_coeff_eq_tau (p * r) (Nat.mul_pos hp.pos hr)] at hr_eq
  by_cases hdvd : p ∣ r
  · rw [if_pos hdvd] at hr_eq ⊢
    have hrp : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd hr hdvd) hp.pos
    rw [discriminant_qExpansion_coeff_eq_tau (r / p) hrp] at hr_eq
    exact_mod_cast hr_eq
  · rw [if_neg hdvd] at hr_eq ⊢
    exact_mod_cast hr_eq

/-! ### Part 4: Deducing Mordell's theorem (recurrence + multiplicativity) -/

private lemma tau_prime_pow_rec (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    tau (p ^ (k + 1)) = tau p * tau (p ^ k) - (p : ℤ) ^ 11 * tau (p ^ (k - 1)) := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have h := tau_hecke_prime p hp (p ^ k) hpk
  rw [if_pos hdvd] at h
  have hmul : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    simp
  rw [hmul, hdiv] at h
  linarith

private lemma tau_prime_pow_mul (p : ℕ) (hp : p.Prime) (k n : ℕ) (hn : 0 < n) (hndvd : ¬ p ∣ n) :
    tau (p ^ k * n) = tau (p ^ k) * tau n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [tau_one]
    | 1 =>
      have h := tau_hecke_prime p hp n hn
      rw [if_neg hndvd, add_zero] at h
      simpa using h.symm
    | j + 2 =>
      have h1 : 1 ≤ p ^ (j + 1) * n := Nat.mul_pos (Nat.pow_pos hp.pos) hn
      have hdvd : p ∣ p ^ (j + 1) * n := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) n
      have h := tau_hecke_prime p hp (p ^ (j + 1) * n) h1
      rw [if_pos hdvd] at h
      have hmul : p * (p ^ (j + 1) * n) = p ^ (j + 2) * n := by
        rw [← mul_assoc, ← pow_succ']
      have hdiv : p ^ (j + 1) * n / p = p ^ j * n := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      rw [hmul, hdiv] at h
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      have hrec := tau_prime_pow_rec p (j + 1) hp (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      rw [ih1, ih0] at h
      calc tau (p ^ (j + 2) * n)
          = (tau p * tau (p ^ (j + 1)) - (p : ℤ) ^ 11 * tau (p ^ j)) * tau n := by linarith
        _ = tau (p ^ (j + 2)) * tau n := by rw [← hrec]

private lemma tau_mul_of_coprime :
    ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → tau (m * n) = tau m * tau n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hm hn hcop
    by_cases hm1 : m = 1
    · subst hm1; simp [tau_one]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, m', hndvd_m', hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', pow_zero, one_mul] at hm_eq
        exact hndvd_m' (hm_eq ▸ hpm)
      have hm'_pos : 0 < m' := by
        by_contra hm'0
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm_eq
        omega
      have hm'_lt : m' < m := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right hpk_gt hm'_pos
          _ = m := hm_eq.symm
      have hndvd_n : ¬ p ∣ n := by
        intro hpn
        have : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have hndvd_mn : ¬ p ∣ m' * n := by
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact hndvd_m' h1
        · exact hndvd_n h2
      have hcop' : Nat.Coprime m' n := by
        have hm'm : m' ∣ m := ⟨p ^ k, by rw [hm_eq, mul_comm]⟩
        exact hcop.coprime_dvd_left hm'm
      rw [hm_eq, mul_assoc, tau_prime_pow_mul p hp k (m' * n) (Nat.mul_pos hm'_pos hn) hndvd_mn,
        ih m' hm'_lt n hm'_pos hn hcop',
        tau_prime_pow_mul p hp k m' hm'_pos hndvd_m', mul_assoc]

end OMA.P_oeis_a234937_R1_H1

theorem OMA.solution : OMA.R_oeis_a234937_R1.H1 :=
  ⟨OMA.P_oeis_a234937_R1_H1.tau_mul_of_coprime, OMA.P_oeis_a234937_R1_H1.tau_prime_pow_rec⟩
