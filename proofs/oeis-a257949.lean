import OMAStatements.S_oeis_a257949

open Complex UpperHalfPlane Filter
open scoped MatrixGroups BigOperators Topology

/-!
# Disproof of OEIS A257949 modularity conjecture

We refute `OMA.S_oeis_a257949.main`:
1. Any finite linear combination of modular forms on a congruence subgroup `Γ` is bounded at the
   cusp `0` after the `S`-slash transformation, hence grows at most polynomially in `t⁻¹` along
   `τ = I * t` as `t → 0⁺`.
2. On the unit disk, expanding `(1 - z^(2k+2))⁻³` and commuting sums rewrites `exponentSeries z` as
   `∑' m, 4 * triBin m * log (1 + z^(2m+3))`, whose termwise derivative on `ball 0 r` gives
   `fermionicQSeries q = exp (∑' m, 4 * triBin m * log (1 + q^(2m+3))) * (...)` for real `q ∈ (0, 1)`.
3. At `q = exp (-2π / K)` this grows at least as `exp (c₀ * K)`, contradicting any polynomial bound
   `M * K ^ W` for large `K`.
-/

private lemma isCusp_zero_of_isCongruenceSubgroup (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) :
    IsCusp ((0 : ℝ) : OnePoint ℝ) (Γ : Subgroup (GL (Fin 2) ℝ)) := by
  rcases hΓ with ⟨N, hN, hsub⟩
  let γ : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ_mem : γ ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [γ]
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hg_mem : g ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) :=
    Subgroup.mem_map_of_mem _ (hsub hγ_mem)
  have hg_entry (i j : Fin 2) :
      (g : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := rfl
  refine ⟨g, hg_mem, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      have h10 := congr_fun (congr_fun hr 1) 0
      rw [hg_entry] at h10
      simp [γ] at h10
      exact hN (Nat.cast_eq_zero.mp h10.symm)
    · rw [Matrix.discr_fin_two]
      have htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
        rw [Matrix.trace_fin_two, hg_entry 0 0, hg_entry 1 1]
        simp [γ]; norm_num
      have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
        rw [Matrix.det_fin_two, hg_entry 0 0, hg_entry 1 1, hg_entry 0 1, hg_entry 1 0]
        simp [γ]
      rw [htr, hdet]
      norm_num
  · change (OnePoint.equivProjectivization ℝ).symm
        (g • OnePoint.equivProjectivization ℝ ((0 : ℝ) : OnePoint ℝ)) = ((0 : ℝ) : OnePoint ℝ)
    have hmul : (g • ![(0 : ℝ), 1]) = ![0, 1] := by
      change Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) ℝ) ![(0 : ℝ), 1] = ![0, 1]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg_entry, γ]
    have heq : g • OnePoint.equivProjectivization ℝ ((0 : ℝ) : OnePoint ℝ) =
        OnePoint.equivProjectivization ℝ ((0 : ℝ) : OnePoint ℝ) := by
      simp only [OnePoint.equivProjectivization, Equiv.coe_fn_mk]
      erw [Projectivization.smul_mk]
      congr 1
    rw [heq, Equiv.symm_apply_apply]

private lemma mapGL_S_smul_infty :
    Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • (OnePoint.infty : OnePoint ℝ) =
      ((0 : ℝ) : OnePoint ℝ) := by
  let SGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
  have hS_entry (i j : Fin 2) :
      (SGL : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := rfl
  change (OnePoint.equivProjectivization ℝ).symm
      (SGL • OnePoint.equivProjectivization ℝ OnePoint.infty) = ((0 : ℝ) : OnePoint ℝ)
  have hmul : (SGL • ![(1 : ℝ), 0]) = ![0, 1] := by
    change Matrix.mulVec (SGL : Matrix (Fin 2) (Fin 2) ℝ) ![(1 : ℝ), 0] = ![0, 1]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hS_entry, ModularGroup.coe_S]
  have heq : SGL • OnePoint.equivProjectivization ℝ OnePoint.infty =
      OnePoint.equivProjectivization ℝ ((0 : ℝ) : OnePoint ℝ) := by
    simp only [OnePoint.equivProjectivization, Equiv.coe_fn_mk]
    erw [Projectivization.smul_mk]
    congr 1
  rw [heq, Equiv.symm_apply_apply]

private lemma modularForm_combo_bound
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    (n : ℕ) (weights : Fin n → ℤ)
    (f : ∀ i : Fin n, ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (weights i))
    (c : Fin n → ℂ) :
    ∃ (M A : ℝ) (W : ℕ), 0 ≤ M ∧ 1 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 / A →
        ‖∑ i : Fin n, c i * f i ⟨Complex.I * t, by simp [ht]⟩‖ ≤ M * (t ^ W)⁻¹ := by
  have hcusp := isCusp_zero_of_isCongruenceSubgroup Γ hΓ
  let SGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
  have hS_entry (i j : Fin 2) :
      (SGL : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := rfl
  have hbdd : ∀ i : Fin n, ∃ M A : ℝ, 0 ≤ M ∧ 1 ≤ A ∧
      ∀ z : ℍ, A ≤ z.im → ‖SlashAction.map (weights i) SGL (f i : ℍ → ℂ) z‖ ≤ M := by
    intro i
    have hb := (f i).bdd_at_cusps' hcusp SGL mapGL_S_smul_infty
    rw [isBoundedAtImInfty_iff] at hb
    rcases hb with ⟨M, A, hMA⟩
    refine ⟨max M 0, max A 1, le_max_right _ _, le_max_right _ _, fun z hz => ?_⟩
    exact (hMA z ((le_max_left A 1).trans hz)).trans (le_max_left M 0)
  choose Mi Ai hMi0 hAi1 hMAi using hbdd
  refine ⟨∑ i : Fin n, ‖c i‖ * Mi i, 1 + ∑ i : Fin n, Ai i,
    Finset.univ.sup (fun i : Fin n => (weights i).natAbs), ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hMi0 i)
  · have : 0 ≤ ∑ i : Fin n, Ai i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hAi1 i)
    linarith
  · intro t ht htA
    have hApos : 0 < 1 + ∑ i : Fin n, Ai i := by
      have : 0 ≤ ∑ i : Fin n, Ai i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hAi1 i)
      linarith
    have ht1 : t ≤ 1 := by
      have h1 : 1 ≤ 1 + ∑ i : Fin n, Ai i := by
        have : 0 ≤ ∑ i : Fin n, Ai i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hAi1 i)
        linarith
      rw [one_div] at htA
      exact htA.trans (inv_le_one_of_one_le₀ h1)
    let τt : ℍ := ⟨Complex.I * t, by simp [ht]⟩
    let τinv : ℍ := ⟨Complex.I / t, by simp [ht]⟩
    have hτinv_im : τinv.im = t⁻¹ := by
      simp only [τinv, UpperHalfPlane.im]
      rw [Complex.div_im]
      simp
    have hSdet : (Matrix.GeneralLinearGroup.det SGL : ℝ) = 1 := by
      change (SGL : Matrix (Fin 2) (Fin 2) ℝ).det = 1
      rw [Matrix.det_fin_two, hS_entry 0 0, hS_entry 1 1, hS_entry 0 1, hS_entry 1 0]
      simp [ModularGroup.coe_S]
    have hσS : UpperHalfPlane.σ SGL = ContinuousAlgEquiv.refl ℝ ℂ := by
      simp [UpperHalfPlane.σ, hSdet]
    have hS_smul : SGL • τinv = τt := by
      ext
      rw [UpperHalfPlane.coe_smul, hσS]
      have hnum : UpperHalfPlane.num SGL (τinv : ℂ) = -1 := by
        simp [UpperHalfPlane.num, hS_entry, ModularGroup.coe_S]
      have hden : UpperHalfPlane.denom SGL (τinv : ℂ) = Complex.I / t := by
        simp [UpperHalfPlane.denom, hS_entry, ModularGroup.coe_S, τinv]
      change UpperHalfPlane.num SGL (τinv : ℂ) / UpperHalfPlane.denom SGL (τinv : ℂ) = (τt : ℂ)
      rw [hnum, hden]
      simp only [τt]
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp
      rw [Complex.I_sq]
    have hterm : ∀ i : Fin n, ‖c i * f i τt‖ ≤
        (‖c i‖ * Mi i) * (t ^ Finset.univ.sup (fun i : Fin n => (weights i).natAbs))⁻¹ := by
      intro i
      rw [norm_mul]
      have hAi : Ai i ≤ τinv.im := by
        rw [hτinv_im]
        have hAi_le : Ai i ≤ 1 + ∑ j : Fin n, Ai j := by
          have := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hAi1 j)) (Finset.mem_univ i)
          linarith
        exact hAi_le.trans ((le_inv_comm₀ ht hApos).mp (by simpa [one_div] using htA))
      have hslash := hMAi i τinv hAi
      rw [ModularForm.slash_def] at hslash
      dsimp only at hslash
      rw [hσS, hS_smul, hSdet] at hslash
      have hden : UpperHalfPlane.denom SGL (τinv : ℂ) = Complex.I / t := by
        simp [UpperHalfPlane.denom, hS_entry, ModularGroup.coe_S, τinv]
      rw [hden] at hslash
      have hnorm_den : ‖(Complex.I / (t : ℂ)) ^ (-weights i)‖ = t ^ weights i := by
        rw [norm_zpow, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg ht.le,
          one_div, inv_zpow', neg_neg]
      rw [ContinuousAlgEquiv.refl_apply, abs_one, Complex.ofReal_one, one_zpow, mul_one,
        norm_mul, hnorm_den] at hslash
      have hf_le : ‖f i τt‖ ≤ Mi i * t ^ (-weights i) := by
        have htz : 0 < t ^ (weights i) := zpow_pos ht _
        rw [zpow_neg]
        calc ‖f i τt‖ = (‖f i τt‖ * t ^ weights i) * (t ^ weights i)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ htz.ne', mul_one]
          _ ≤ Mi i * (t ^ weights i)⁻¹ := mul_le_mul_of_nonneg_right hslash (inv_nonneg.mpr htz.le)
      have hpow_le : t ^ (-weights i) ≤
          (t ^ Finset.univ.sup (fun j : Fin n => (weights j).natAbs))⁻¹ := by
        let W := Finset.univ.sup (fun j : Fin n => (weights j).natAbs)
        have hW : -(W : ℤ) ≤ -weights i := by
          have hw : weights i ≤ (weights i).natAbs := Int.le_natAbs
          have hle : (weights i).natAbs ≤ W :=
            Finset.le_sup (f := fun j : Fin n => (weights j).natAbs) (Finset.mem_univ i)
          omega
        calc t ^ (-weights i) ≤ t ^ (-(W : ℤ)) :=
              zpow_le_zpow_right_of_le_one₀ ht ht1 hW
          _ = (t ^ W)⁻¹ := by rw [zpow_neg, zpow_natCast]
      calc ‖c i‖ * ‖f i τt‖ ≤ ‖c i‖ * (Mi i * (t ^ Finset.univ.sup (fun j => (weights j).natAbs))⁻¹) :=
            mul_le_mul_of_nonneg_left (hf_le.trans (mul_le_mul_of_nonneg_left hpow_le (hMi0 i))) (norm_nonneg _)
        _ = (‖c i‖ * Mi i) * (t ^ Finset.univ.sup (fun j => (weights j).natAbs))⁻¹ := by ring
    calc ‖∑ i : Fin n, c i * f i τt‖
        ≤ ∑ i : Fin n, ‖c i * f i τt‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, (‖c i‖ * Mi i) *
            (t ^ Finset.univ.sup (fun j : Fin n => (weights j).natAbs))⁻¹ :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ‖c i‖ * Mi i) *
            (t ^ Finset.univ.sup (fun j : Fin n => (weights j).natAbs))⁻¹ := by
          rw [Finset.sum_mul]

private def triBin (m : ℕ) : ℕ := (m + 2) * (m + 1) / 2

private lemma two_mul_triBin (m : ℕ) : 2 * triBin m = (m + 2) * (m + 1) := by
  unfold triBin
  have h : 2 ∣ (m + 2) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨(r + 1) * (2 * r + 1), ?_⟩; ring
    · refine ⟨(2 * r + 3) * (r + 1), ?_⟩; ring
  exact Nat.mul_div_cancel' h

private lemma triBin_succ (m : ℕ) : triBin (m + 1) = triBin m + (m + 2) := by
  have h1 := two_mul_triBin (m + 1)
  have h0 := two_mul_triBin m
  have hmul : (m + 1 + 2) * (m + 1 + 1) = (m + 2) * (m + 1) + 2 * (m + 2) := by ring
  omega

private lemma triBin_le_sq (m : ℕ) : (triBin m : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
  have hnat : triBin m ≤ (m + 2) ^ 2 := by have := two_mul_triBin m; nlinarith
  exact_mod_cast hnat

private lemma summable_nat_pow_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * r ^ m) := by
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  exact summable_pow_mul_geometric_of_norm_lt_one k hnr

private lemma summable_quad_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 2) ^ 2 * r ^ m) := by
  have h1 : ∀ m : ℕ, ((m : ℝ) + 2) ^ 2 * r ^ m =
      (m : ℝ) ^ 2 * r ^ m + 4 * ((m : ℝ) ^ 1 * r ^ m) + 4 * r ^ m := by
    intro m; ring
  simp_rw [h1]
  exact ((summable_nat_pow_mul_geom 2 hr0 hr1).add
    ((summable_nat_pow_mul_geom 1 hr0 hr1).mul_left 4)).add
    ((summable_geometric_of_lt_one hr0 hr1).mul_left 4)

private lemma summable_cubic_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 2) ^ 2 * (2 * (m : ℝ) + 3) * r ^ m) := by
  have h1 : ∀ m : ℕ, ((m : ℝ) + 2) ^ 2 * (2 * (m : ℝ) + 3) * r ^ m =
      2 * ((m : ℝ) ^ 3 * r ^ m) + 11 * ((m : ℝ) ^ 2 * r ^ m) +
        20 * ((m : ℝ) ^ 1 * r ^ m) + 12 * r ^ m := by
    intro m; ring
  simp_rw [h1]
  exact (((summable_nat_pow_mul_geom 3 hr0 hr1).mul_left 2 |>.add
    ((summable_nat_pow_mul_geom 2 hr0 hr1).mul_left 11)).add
    ((summable_nat_pow_mul_geom 1 hr0 hr1).mul_left 20)).add
    ((summable_geometric_of_lt_one hr0 hr1).mul_left 12)

private lemma partialSum_triBin_eq (x : ℂ) (M : ℕ) :
    (1 - x) ^ 3 * ∑ m ∈ Finset.range (M + 1), (triBin m : ℂ) * x ^ m =
      1 - x ^ (M + 1) * (1 + (1 - x) * (M + 1 : ℂ) + (1 - x) ^ 2 * (triBin M : ℂ)) := by
  induction M with
  | zero =>
      simp [triBin]
      ring
  | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hs : (triBin (M + 1) : ℂ) = (triBin M : ℂ) + ((M : ℂ) + 2) := by
        exact_mod_cast triBin_succ M
      rw [hs]
      push_cast
      ring

private lemma summable_triBin_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun m : ℕ => (triBin m : ℂ) * x ^ m) := by
  refine .of_norm_bounded (g := fun m : ℕ => ((m : ℝ) + 2) ^ 2 * ‖x‖ ^ m)
    (summable_quad_mul_geom (norm_nonneg x) hx) ?_
  intro m
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (triBin_le_sq m) (pow_nonneg (norm_nonneg x) m)

private lemma hasSum_triBin_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ => (triBin m : ℂ) * x ^ m) (((1 - x) ^ 3)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_triBin_mul_pow hx).norm]
  have h1x : (1 - x) ^ 3 ≠ 0 := by
    apply pow_ne_zero 3
    intro h
    have hx1 : x = 1 := (sub_eq_zero.mp h).symm
    rw [hx1, norm_one] at hx
    linarith
  have ht_err : Tendsto (fun M : ℕ =>
      x ^ (M + 1) * (1 + (1 - x) * (M + 1 : ℂ) + (1 - x) ^ 2 * (triBin M : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun M : ℕ => ‖x‖ ^ (M + 1) * (7 * ((M : ℝ) + 2) ^ 2))
      (fun _ => norm_nonneg _) (fun M => ?_) ?_
    · rw [norm_mul, norm_pow]
      have htri := triBin_le_sq M
      have h1mx : ‖1 - x‖ ≤ 2 := by
        calc ‖1 - x‖ ≤ ‖(1 : ℂ)‖ + ‖x‖ := norm_sub_le 1 x
          _ ≤ 1 + 1 := by simp [hx.le]
          _ = 2 := by norm_num
      have hpoly : ‖1 + (1 - x) * (M + 1 : ℂ) + (1 - x) ^ 2 * (triBin M : ℂ)‖ ≤
          7 * ((M : ℝ) + 2) ^ 2 := by
        have hm1 : ‖(M + 1 : ℂ)‖ = (M : ℝ) + 1 := by
          have : (M + 1 : ℂ) = ((M + 1 : ℕ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_natCast]
          push_cast; rfl
        calc ‖1 + (1 - x) * (M + 1 : ℂ) + (1 - x) ^ 2 * (triBin M : ℂ)‖
            ≤ ‖(1 : ℂ) + (1 - x) * (M + 1 : ℂ)‖ + ‖(1 - x) ^ 2 * (triBin M : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖1 - x‖ * ‖(M + 1 : ℂ)‖) + ‖(1 - x) ^ 2‖ * ‖(triBin M : ℂ)‖ := by
              rw [← norm_mul (1 - x) _, ← norm_mul ((1 - x)^2) _]
              gcongr
              exact norm_add_le _ _
          _ ≤ (1 + 2 * ((M : ℝ) + 1)) + 2 ^ 2 * ((M : ℝ) + 2) ^ 2 := by
              have h2sq : ‖(1 - x) ^ 2‖ ≤ 2 ^ 2 := by
                rw [norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) h1mx 2
              rw [Complex.norm_natCast (triBin M), hm1]
              simp only [norm_one]
              gcongr
          _ ≤ 7 * ((M : ℝ) + 2) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hpoly (pow_nonneg (norm_nonneg x) (M + 1))
    · have ht0 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (norm_nonneg x) hx
      have ht1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (norm_nonneg x) hx
      have ht2 := tendsto_pow_const_mul_const_pow_of_lt_one 0 (norm_nonneg x) hx
      have hrew : (fun M : ℕ => ‖x‖ ^ (M + 1) * (7 * ((M : ℝ) + 2) ^ 2)) =
          fun M : ℕ => 7 * ‖x‖ * ((M : ℝ) ^ 2 * ‖x‖ ^ M) +
            28 * ‖x‖ * ((M : ℝ) ^ 1 * ‖x‖ ^ M) + 28 * ‖x‖ * ((M : ℝ) ^ 0 * ‖x‖ ^ M) := by
        ext M; ring
      rw [hrew]
      simpa using (((ht0.const_mul (7 * ‖x‖)).add (ht1.const_mul (28 * ‖x‖))).add
        (ht2.const_mul (28 * ‖x‖)))
  have hprod : Tendsto (fun M : ℕ =>
      (1 - x) ^ 3 * ∑ m ∈ Finset.range (M + 1), (triBin m : ℂ) * x ^ m) atTop (𝓝 1) := by
    simp_rw [partialSum_triBin_eq]
    simpa using tendsto_const_nhds.sub ht_err
  have hdiv : Tendsto (fun M : ℕ =>
      ∑ m ∈ Finset.range (M + 1), (triBin m : ℂ) * x ^ m) atTop (𝓝 (((1 - x) ^ 3)⁻¹)) := by
    have hmul := (tendsto_const_nhds (x := ((1 - x) ^ 3)⁻¹)).mul hprod
    simp_rw [← mul_assoc, inv_mul_cancel₀ h1x, one_mul] at hmul
    simpa using hmul
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hdiv

private noncomputable def logTerm (m : ℕ) (z : ℂ) : ℂ :=
  4 * (triBin m : ℂ) * Complex.log (1 + z ^ (2 * m + 3))

private noncomputable def logTermDeriv (m : ℕ) (z : ℂ) : ℂ :=
  4 * (triBin m : ℂ) * ((2 * m + 3 : ℂ) * z ^ (2 * m + 2) / (1 + z ^ (2 * m + 3)))

private lemma summable_double_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ =>
      4 * (triBin p.2 : ℂ) * ((-1 : ℂ) ^ p.1 / (p.1 + 1 : ℂ)) *
        z ^ ((2 * p.2 + 3) * (p.1 + 1))) := by
  have h_sum1 : Summable (fun k : ℕ => ‖z‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg z) hz
  have h_sum2 : Summable (fun m : ℕ => 4 * (((m : ℝ) + 2) ^ 2 * ‖z‖ ^ m)) :=
    (summable_quad_mul_geom (norm_nonneg z) hz).mul_left 4
  have h_prod : Summable (fun p : ℕ × ℕ => ‖z‖ ^ p.1 * (4 * (((p.2 : ℝ) + 2) ^ 2 * ‖z‖ ^ p.2))) :=
    h_sum1.mul_of_nonneg h_sum2 (fun _ => pow_nonneg (norm_nonneg z) _) (fun _ => by positivity)
  have h_le : ∀ p : ℕ × ℕ,
      ‖4 * (triBin p.2 : ℂ) * ((-1 : ℂ) ^ p.1 / (p.1 + 1 : ℂ)) *
        z ^ ((2 * p.2 + 3) * (p.1 + 1))‖ ≤
        ‖z‖ ^ p.1 * (4 * (((p.2 : ℝ) + 2) ^ 2 * ‖z‖ ^ p.2)) := by
    rintro ⟨k, m⟩
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, Complex.norm_ofNat]
    have htri := triBin_le_sq m
    have hdiv1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [one_div, inv_le_one_iff₀]
      right
      exact_mod_cast Nat.succ_pos k
    have hpow : ‖z‖ ^ ((2 * m + 3) * (k + 1)) ≤ ‖z‖ ^ (k + m) := by
      refine pow_le_pow_of_le_one (norm_nonneg z) hz.le ?_
      nlinarith
    calc (4 : ℝ) * (triBin m : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) * ‖z‖ ^ ((2 * m + 3) * (k + 1))
        ≤ 4 * ((m : ℝ) + 2) ^ 2 * 1 * ‖z‖ ^ (k + m) := by gcongr
      _ = ‖z‖ ^ k * (4 * (((m : ℝ) + 2) ^ 2 * ‖z‖ ^ m)) := by rw [pow_add]; ring
  exact Summable.of_norm_bounded h_prod h_le

private lemma exponentSeries_eq_tsum_logTerm {z : ℂ} (hz : ‖z‖ < 1) :
    OMA.S_oeis_a257949.exponentSeries z = ∑' m : ℕ, logTerm m z := by
  let T : ℕ → ℕ → ℂ := fun k m =>
    4 * (triBin m : ℂ) * ((-1 : ℂ) ^ k / (k + 1 : ℂ)) * z ^ ((2 * m + 3) * (k + 1))
  have hsum : Summable (Function.uncurry T) := summable_double_term hz
  have h_exp : OMA.S_oeis_a257949.exponentSeries z = ∑' k : ℕ, ∑' m : ℕ, T k m := by
    unfold OMA.S_oeis_a257949.exponentSeries
    refine tsum_congr fun k => ?_
    have hz2k : ‖z ^ (2 * (k + 1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
    have hinner := (hasSum_triBin_mul_pow hz2k).mul_left
      (((-1 : ℂ) ^ k / (k + 1 : ℂ)) * (4 * z ^ (3 * (k + 1))))
    have hinner_eq : (fun m : ℕ => ((-1 : ℂ) ^ k / (k + 1 : ℂ)) * (4 * z ^ (3 * (k + 1))) *
        ((triBin m : ℂ) * (z ^ (2 * (k + 1))) ^ m)) = T k := by
      ext m
      dsimp [T]
      have hzp : z ^ (3 * (k + 1)) * (z ^ (2 * (k + 1))) ^ m = z ^ ((2 * m + 3) * (k + 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      calc ((-1 : ℂ) ^ k / (k + 1 : ℂ)) * (4 * z ^ (3 * (k + 1))) *
            ((triBin m : ℂ) * (z ^ (2 * (k + 1))) ^ m)
          = 4 * (triBin m : ℂ) * ((-1 : ℂ) ^ k / (k + 1 : ℂ)) *
              (z ^ (3 * (k + 1)) * (z ^ (2 * (k + 1))) ^ m) := by ring
        _ = _ := by rw [hzp]
    rw [hinner_eq] at hinner
    rw [hinner.tsum_eq]
    ring
  have h_log : (∑' m : ℕ, ∑' k : ℕ, T k m) = ∑' m : ℕ, logTerm m z := by
    refine tsum_congr fun m => ?_
    have hzm : ‖z ^ (2 * m + 3)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
    have htay := Complex.hasSum_taylorSeries_log hzm
    rw [← hasSum_nat_add_iff' (f := fun n => (-1 : ℂ) ^ (n + 1) * (z ^ (2 * m + 3)) ^ n / n) 1] at htay
    simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at htay
    have hmul := htay.mul_left (4 * (triBin m : ℂ))
    have hrew : (fun k : ℕ => 4 * (triBin m : ℂ) *
        ((-1 : ℂ) ^ (k + 1 + 1) * (z ^ (2 * m + 3)) ^ (k + 1) / (k + 1 : ℕ))) =
        fun k : ℕ => T k m := by
      ext k
      dsimp [T]
      have hpow1 : (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k := by rw [pow_add]; ring
      rw [hpow1, ← pow_mul, mul_comm (2 * m + 3) (k + 1)]
      push_cast
      ring
    rw [hrew] at hmul
    exact hmul.tsum_eq
  rw [h_exp, ← h_log]
  exact hsum.tsum_comm.symm

private lemma hasDerivAt_logTerm {m : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (logTerm m) (logTermDeriv m z) z := by
  have hzm : ‖z ^ (2 * m + 3)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
  have hslit : 1 + z ^ (2 * m + 3) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre' : -(z ^ (2 * m + 3)).re ≤ ‖z ^ (2 * m + 3)‖ := by
      simpa using Complex.re_le_norm (-(z ^ (2 * m + 3)))
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hpow : HasDerivAt (fun w : ℂ => 1 + w ^ (2 * m + 3))
      ((2 * m + 3 : ℂ) * z ^ (2 * m + 2)) z := by
    have hp := (hasDerivAt_pow (2 * m + 3) z).const_add (1 : ℂ)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hp
  have hlog := (Complex.hasDerivAt_log hslit).comp z hpow
  have hmul := hlog.const_mul (4 * (triBin m : ℂ))
  refine hmul.congr_deriv ?_
  dsimp [logTermDeriv]
  rw [div_eq_mul_inv]
  ring

private lemma norm_log_one_add_le_geom {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 + w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  have htay := Complex.hasSum_taylorSeries_log hw
  rw [← hasSum_nat_add_iff' (f := fun n => (-1 : ℂ) ^ (n + 1) * w ^ n / n) 1] at htay
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at htay
  have hsum_norm : Summable (fun k : ℕ => ‖w‖ ^ (k + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective Nat.succ_injective
  have hbound : ∀ k : ℕ, ‖(-1 : ℂ) ^ (k + 1 + 1) * w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ ≤ ‖w‖ ^ (k + 1) := by
    intro k
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg w) _) (by exact_mod_cast Nat.succ_pos k)
  have hsum_f : Summable (fun k : ℕ => ‖(-1 : ℂ) ^ (k + 1 + 1) * w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_norm
  have htsum_eq : ∑' k : ℕ, ‖w‖ ^ (k + 1) = ‖w‖ / (1 - ‖w‖) := by
    have : (fun k : ℕ => ‖w‖ ^ (k + 1)) = fun k : ℕ => ‖w‖ * ‖w‖ ^ k := by
      ext k; rw [pow_succ']
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw, div_eq_mul_inv]
  rw [← htay.tsum_eq, ← htsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_f).trans (hsum_f.tsum_le_tsum hbound hsum_norm)

private lemma tendsto_finset_range_atTop : Tendsto Finset.range atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  by_cases hs : s.Nonempty
  · refine ⟨s.sup id + 1, fun n hn x hx => Finset.mem_range.mpr ?_⟩
    have hle : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  · refine ⟨0, fun n _ x hx => (hs ⟨x, hx⟩).elim⟩

private lemma fermionicQSeries_real_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    OMA.S_oeis_a257949.fermionicQSeries (q : ℂ) =
      ((Real.exp (∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))) *
        (∑' m : ℕ, 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
          (1 + q ^ (2 * m + 3))) : ℝ) : ℂ) := by
  let r : ℝ := (1 + q) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := hq0.trans hqr
  let U : Set ℂ := Metric.ball 0 r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hqU : (q : ℂ) ∈ U := by
    simp [U, Metric.mem_ball, Complex.norm_real, abs_of_pos hq0, hqr]
  have hbound : ∀ m : ℕ, ∀ z ∈ U,
      ‖logTerm m z‖ ≤ (4 * ((m : ℝ) + 2) ^ 2 / (1 - r)) * r ^ (2 * m + 3) := by
    intro m z hz
    have hzr : ‖z‖ < r := by simpa [U, Metric.mem_ball] using hz
    have hz1 : ‖z‖ < 1 := hzr.trans hr1
    have hzm1 : ‖z ^ (2 * m + 3)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz1 (by positivity)
    have hlog_le : ‖Complex.log (1 + z ^ (2 * m + 3))‖ ≤ r ^ (2 * m + 3) / (1 - r) := by
      refine (norm_log_one_add_le_geom hzm1).trans ?_
      rw [norm_pow]
      have hpow_le : ‖z‖ ^ (2 * m + 3) ≤ r ^ (2 * m + 3) :=
        pow_le_pow_left₀ (norm_nonneg z) hzr.le _
      have hzpow_le_r : ‖z‖ ^ (2 * m + 3) ≤ r :=
        (pow_le_of_le_one (norm_nonneg z) hz1.le (by omega)).trans hzr.le
      gcongr
    dsimp [logTerm]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have htri := triBin_le_sq m
    calc 4 * (triBin m : ℝ) * ‖Complex.log (1 + z ^ (2 * m + 3))‖
        ≤ 4 * ((m : ℝ) + 2) ^ 2 * (r ^ (2 * m + 3) / (1 - r)) := by gcongr
      _ = (4 * ((m : ℝ) + 2) ^ 2 / (1 - r)) * r ^ (2 * m + 3) := by ring
  have hsum_u : Summable (fun m : ℕ => (4 * ((m : ℝ) + 2) ^ 2 / (1 - r)) * r ^ (2 * m + 3)) := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((summable_quad_mul_geom hr0.le hr1).mul_left (4 * r ^ 3 / (1 - r)))
    have hrpow : r ^ (2 * m + 3) ≤ r ^ 3 * r ^ m := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    calc (4 * ((m : ℝ) + 2) ^ 2 / (1 - r)) * r ^ (2 * m + 3)
        ≤ (4 * ((m : ℝ) + 2) ^ 2 / (1 - r)) * (r ^ 3 * r ^ m) := by gcongr
      _ = 4 * r ^ 3 / (1 - r) * (((m : ℝ) + 2) ^ 2 * r ^ m) := by ring
  have h_unif : TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) => ∑ m ∈ s, logTerm m z)
      (fun z => ∑' m : ℕ, logTerm m z) atTop U :=
    tendstoUniformlyOn_tsum hsum_u hbound
  have h_unif_nat : TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => ∑ m ∈ Finset.range N, logTerm m z)
      (fun z => ∑' m : ℕ, logTerm m z) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
    intro ε hε
    exact tendsto_finset_range_atTop.eventually (h_unif ε hε)
  have h_loc_eq : TendstoLocallyUniformlyOn (fun (N : ℕ) (z : ℂ) => ∑ m ∈ Finset.range N, logTerm m z)
      OMA.S_oeis_a257949.exponentSeries atTop U := by
    refine h_unif_nat.tendstoLocallyUniformlyOn.congr_right ?_
    intro z hz
    have hz1 : ‖z‖ < 1 := (by simpa [U, Metric.mem_ball] using hz : ‖z‖ < r).trans hr1
    exact (exponentSeries_eq_tsum_logTerm hz1).symm
  have h_diff_part : ∀ N : ℕ, DifferentiableOn ℂ (fun z : ℂ => ∑ m ∈ Finset.range N, logTerm m z) U := by
    intro N z hz
    have hz1 : ‖z‖ < 1 := (by simpa [U, Metric.mem_ball] using hz : ‖z‖ < r).trans hr1
    exact (DifferentiableAt.fun_sum fun m _ =>
      (hasDerivAt_logTerm hz1).differentiableAt).differentiableWithinAt
  have h_diff_exp : DifferentiableAt ℂ OMA.S_oeis_a257949.exponentSeries (q : ℂ) :=
    ((h_loc_eq.differentiableOn (Eventually.of_forall h_diff_part) hU_open) (q : ℂ) hqU).differentiableAt
      (hU_open.mem_nhds hqU)
  have h_deriv_lim := (h_loc_eq.deriv (Eventually.of_forall h_diff_part) hU_open).tendsto_at hqU
  have h_deriv_part : ∀ N : ℕ,
      deriv (fun z : ℂ => ∑ m ∈ Finset.range N, logTerm m z) (q : ℂ) =
        ∑ m ∈ Finset.range N, logTermDeriv m (q : ℂ) := by
    intro N
    have hq1' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hq0] using hq1
    exact (HasDerivAt.fun_sum fun m _ => hasDerivAt_logTerm hq1').deriv
  simp_rw [Function.comp_apply, h_deriv_part] at h_deriv_lim
  have h_sum_deriv : ∑' m : ℕ, logTermDeriv m (q : ℂ) = deriv OMA.S_oeis_a257949.exponentSeries (q : ℂ) := by
    have h_summ : Summable (fun m : ℕ => logTermDeriv m (q : ℂ)) := by
      refine .of_norm_bounded (g := fun m : ℕ =>
          (4 / (1 - q)) * (((m : ℝ) + 2) ^ 2 * (2 * (m : ℝ) + 3) * q ^ m))
        ((summable_cubic_mul_geom hq0.le hq1).mul_left (4 / (1 - q))) ?_
      intro m
      dsimp [logTermDeriv]
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow,
        Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hm23 : ‖(2 * (m : ℂ) + 3)‖ = 2 * (m : ℝ) + 3 := by
        have : (2 * (m : ℂ) + 3) = (((2 * m + 3 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        push_cast; rfl
      have hden : 1 - q ≤ ‖1 + (q : ℂ) ^ (2 * m + 3)‖ := by
        have : (1 + (q : ℂ) ^ (2 * m + 3)) = ((1 + q ^ (2 * m + 3) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [pow_pos hq0 (2 * m + 3)]
      have htri := triBin_le_sq m
      have hqpow : q ^ (2 * m + 2) ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      rw [hm23]
      calc 4 * (triBin m : ℝ) * ((2 * (m : ℝ) + 3) * q ^ (2 * m + 2) / ‖1 + (q : ℂ) ^ (2 * m + 3)‖)
          ≤ 4 * ((m : ℝ) + 2) ^ 2 * ((2 * (m : ℝ) + 3) * q ^ m / (1 - q)) := by gcongr
        _ = (4 / (1 - q)) * (((m : ℝ) + 2) ^ 2 * (2 * (m : ℝ) + 3) * q ^ m) := by ring
    exact tendsto_nhds_unique h_summ.hasSum.tendsto_sum_nat h_deriv_lim
  have h_seriesQ_deriv : deriv OMA.S_oeis_a257949.seriesQ (q : ℂ) =
      OMA.S_oeis_a257949.seriesQ (q : ℂ) * deriv OMA.S_oeis_a257949.exponentSeries (q : ℂ) := by
    have hcexp := h_diff_exp.hasDerivAt.cexp
    rw [show OMA.S_oeis_a257949.seriesQ = fun z => Complex.exp (OMA.S_oeis_a257949.exponentSeries z) from rfl]
    simpa [mul_comm] using hcexp.deriv
  have hq1' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hq0] using hq1
  have h_exp_real : OMA.S_oeis_a257949.exponentSeries (q : ℂ) =
      ((∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) : ℝ) : ℂ) := by
    rw [exponentSeries_eq_tsum_logTerm hq1']
    have hcongr : (∑' m : ℕ, logTerm m (q : ℂ)) =
        ∑' m : ℕ, ((4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) : ℝ) : ℂ) := by
      refine tsum_congr fun m => ?_
      dsimp [logTerm]
      rw [show (1 + (q : ℂ) ^ (2 * m + 3)) = ((1 + q ^ (2 * m + 3) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity)]
      push_cast; rfl
    rw [hcongr, ← Complex.ofReal_tsum]
  have h_der_real : (q : ℂ) * deriv OMA.S_oeis_a257949.exponentSeries (q : ℂ) =
      ((∑' m : ℕ, 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
        (1 + q ^ (2 * m + 3)) : ℝ) : ℂ) := by
    rw [← h_sum_deriv, ← tsum_mul_left]
    have hcongr : (∑' m : ℕ, (q : ℂ) * logTermDeriv m (q : ℂ)) =
        ∑' m : ℕ, ((4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
          (1 + q ^ (2 * m + 3)) : ℝ) : ℂ) := by
      refine tsum_congr fun m => ?_
      dsimp [logTermDeriv]
      push_cast
      rw [pow_succ']
      ring
    rw [hcongr, ← Complex.ofReal_tsum]
  unfold OMA.S_oeis_a257949.fermionicQSeries
  rw [h_seriesQ_deriv]
  calc (q : ℂ) * (OMA.S_oeis_a257949.seriesQ (q : ℂ) * deriv OMA.S_oeis_a257949.exponentSeries (q : ℂ))
      = OMA.S_oeis_a257949.seriesQ (q : ℂ) * ((q : ℂ) * deriv OMA.S_oeis_a257949.exponentSeries (q : ℂ)) := by ring
    _ = ((Real.exp (∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))) : ℝ) : ℂ) *
          ((∑' m : ℕ, 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
            (1 + q ^ (2 * m + 3)) : ℝ) : ℂ) := by
        rw [OMA.S_oeis_a257949.seriesQ, h_exp_real, ← Complex.ofReal_exp, h_der_real]
    _ = _ := by push_cast; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257949.main) := by
  rintro ⟨Γ, hΓ, n, weights, f, c, heq⟩
  rcases modularForm_combo_bound Γ hΓ n weights f c with ⟨M, A, W, hM0, hA1, hmod⟩
  let c0 : ℝ := (4 * Real.log (1 + Real.exp (-2))) / 20
  have hc0 : 0 < c0 := by
    have : 0 < Real.log (1 + Real.exp (-2)) := Real.log_pos (by linarith [Real.exp_pos (-2)])
    positivity
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ W * Real.exp (-(c0 * (k : ℝ)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero W).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
    have hrew : (fun k : ℕ => (c0 * (k : ℝ)) ^ W * Real.exp (-(c0 * (k : ℝ)))) =
        fun k : ℕ => c0 ^ W * ((k : ℝ) ^ W * Real.exp (-(c0 * (k : ℝ)))) := by
      ext k; rw [mul_pow, mul_assoc]
    change Tendsto (fun k : ℕ => (c0 * (k : ℝ)) ^ W * Real.exp (-(c0 * (k : ℝ)))) atTop (𝓝 0) at h1
    rw [hrew] at h1
    have hdiv := h1.const_mul ((c0 ^ W)⁻¹)
    simp_rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero W hc0.ne'), one_mul, mul_zero] at hdiv
    exact hdiv
  have h_eventually_lt := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (M + 1)))
  rw [eventually_atTop] at h_eventually_lt
  rcases h_eventually_lt with ⟨K0, hK0⟩
  let K : ℕ := max K0 (max 200 (Nat.ceil A + 1))
  have hKA : A ≤ (K : ℝ) := by
    have : Nat.ceil A ≤ K := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (Nat.le_ceil A).trans (by exact_mod_cast this)
  have hK200 : 200 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let t : ℝ := (K : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr hKpos
  have htA : t ≤ 1 / A := by
    rw [one_div]
    exact inv_anti₀ (by linarith) hKA
  have ht200 : t ≤ 1 / 200 := by
    have h200 : (200 : ℝ) ≤ K := by exact_mod_cast hK200
    rw [one_div]
    exact inv_anti₀ (by norm_num) h200
  let τt : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have h_upper : ‖OMA.S_oeis_a257949.fermionicQSeries (Complex.exp (2 * Real.pi * Complex.I * τt))‖ ≤
      M * (K : ℝ) ^ W := by
    rw [heq τt]
    dsimp [τt]
    have hmodK := hmod t ht htA
    simpa [t, inv_pow, inv_inv] using hmodK
  let q : ℝ := Real.exp (-2 * Real.pi * t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hq_eq : Complex.exp (2 * Real.pi * Complex.I * (τt : ℂ)) = (q : ℂ) := by
    have harg : (2 * Real.pi * Complex.I * (τt : ℂ)) = ((-2 * Real.pi * t : ℝ) : ℂ) := by
      simp only [τt]
      push_cast
      calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ))
          = 2 * (Real.pi : ℂ) * (Complex.I ^ 2) * (t : ℂ) := by ring
        _ = 2 * (Real.pi : ℂ) * (-1) * (t : ℂ) := by rw [Complex.I_sq]
        _ = -2 * (Real.pi : ℂ) * (t : ℂ) := by ring
    rw [harg, ← Complex.ofReal_exp]
  rw [hq_eq, fermionicQSeries_real_eq hq0 hq1, Complex.norm_real] at h_upper
  have h_summ_S : Summable (fun m : ℕ => 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))) := by
    refine .of_nonneg_of_le
      (fun m => mul_nonneg (by positivity) (Real.log_nonneg (by linarith [pow_pos hq0 (2 * m + 3)])))
      (fun m => ?_) ((summable_quad_mul_geom hq0.le hq1).mul_left 4)
    have hlog : Real.log (1 + q ^ (2 * m + 3)) ≤ q ^ (2 * m + 3) := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + q ^ (2 * m + 3))
    have hlog0 : 0 ≤ Real.log (1 + q ^ (2 * m + 3)) :=
      Real.log_nonneg (le_add_of_nonneg_right (pow_pos hq0 _).le)
    have htri := triBin_le_sq m
    have hqp : q ^ (2 * m + 3) ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hlog_qp : Real.log (1 + q ^ (2 * m + 3)) ≤ q ^ m := hlog.trans hqp
    calc 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))
        ≤ 4 * ((m : ℝ) + 2) ^ 2 * q ^ m := by gcongr
      _ = 4 * (((m : ℝ) + 2) ^ 2 * q ^ m) := by ring
  have h_summ_D : Summable (fun m : ℕ => 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
      (1 + q ^ (2 * m + 3))) := by
    refine .of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((summable_cubic_mul_geom hq0.le hq1).mul_left 4)
    have hden : 1 ≤ 1 + q ^ (2 * m + 3) := by linarith [pow_pos hq0 (2 * m + 3)]
    have htri := triBin_le_sq m
    have hqp : q ^ (2 * m + 3) ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    calc 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) / (1 + q ^ (2 * m + 3))
        ≤ 4 * ((m : ℝ) + 2) ^ 2 * (2 * m + 3) * q ^ m / 1 := by gcongr
      _ = 4 * (((m : ℝ) + 2) ^ 2 * (2 * (m : ℝ) + 3) * q ^ m) := by ring
  let Ncut : ℕ := K / 10
  have hS_lower : c0 * (K : ℝ) ≤ ∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) := by
    have h_part : ∑ m ∈ Finset.range Ncut, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) ≤
        ∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) :=
      h_summ_S.sum_le_tsum (Finset.range Ncut) fun m _ =>
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [pow_pos hq0 (2 * m + 3)]))
    have h_term_ge : ∀ m ∈ Finset.range Ncut,
        4 * Real.log (1 + Real.exp (-2)) ≤ 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hm_le : (m : ℝ) ≤ (K : ℝ) / 10 := by
        have hnat : m * 10 ≤ K :=
          (Nat.mul_le_mul_right 10 (Nat.le_of_lt hm)).trans (Nat.div_mul_le_self K 10)
        have : (m : ℝ) * 10 ≤ (K : ℝ) := by exact_mod_cast hnat
        linarith
      have htri1 : (1 : ℝ) ≤ triBin m := by
        have : 1 ≤ triBin m := by have := two_mul_triBin m; nlinarith
        exact_mod_cast this
      have h2m3 : (2 * (m : ℝ) + 3) * t ≤ 1 / 4 := by
        have hKt : (K : ℝ) * t = 1 := mul_inv_cancel₀ hKpos.ne'
        have h1 : (2 * (m : ℝ) + 3) * t ≤ ((K : ℝ) / 5 + 3) * t := by
          gcongr; linarith
        nlinarith
      have harg : -2 ≤ -2 * Real.pi * t * (2 * (m : ℝ) + 3) := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hnn : 0 ≤ (2 * (m : ℝ) + 3) * t := by positivity
        nlinarith [Real.pi_pos]
      have hqpow_ge : Real.exp (-2) ≤ q ^ (2 * m + 3) := by
        dsimp [q]
        rw [← Real.exp_nat_mul]
        push_cast
        rw [Real.exp_le_exp]
        linarith
      have hlog_ge : Real.log (1 + Real.exp (-2)) ≤ Real.log (1 + q ^ (2 * m + 3)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_pos : 0 ≤ Real.log (1 + Real.exp (-2)) :=
        Real.log_nonneg (by linarith [Real.exp_pos (-2)])
      calc 4 * Real.log (1 + Real.exp (-2)) = 4 * 1 * Real.log (1 + Real.exp (-2)) := by ring
        _ ≤ 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) := by gcongr
    have hsum_ge : (Ncut : ℝ) * (4 * Real.log (1 + Real.exp (-2))) ≤
        ∑ m ∈ Finset.range Ncut, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3)) := by
      have := Finset.sum_le_sum h_term_ge
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hNcut_ge : (K : ℝ) / 20 ≤ (Ncut : ℝ) := by
      have h20 : 20 ≤ Ncut := by dsimp [Ncut]; exact Nat.div_le_div_right hK200 (c := 10)
      have hdiv : K ≤ 10 * Ncut + 9 := by
        have h1 := Nat.div_add_mod K 10
        have h2 := Nat.mod_lt K (by norm_num : 0 < 10)
        dsimp [Ncut]
        omega
      have hnat : K ≤ 20 * Ncut := by omega
      have hreal : (K : ℝ) ≤ 20 * (Ncut : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog_pos : 0 ≤ 4 * Real.log (1 + Real.exp (-2)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
    calc c0 * (K : ℝ) = ((K : ℝ) / 20) * (4 * Real.log (1 + Real.exp (-2))) := by
          dsimp [c0]; ring
      _ ≤ (Ncut : ℝ) * (4 * Real.log (1 + Real.exp (-2))) := by gcongr
      _ ≤ _ := hsum_ge.trans h_part
  have hD_lower : 1 ≤ ∑' m : ℕ, 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) /
      (1 + q ^ (2 * m + 3)) := by
    have h_m0 := h_summ_D.le_tsum 0 (fun m _ => by positivity)
    have hq_half : (1 / 2 : ℝ) ≤ q := by
      have h1 : (-2 * Real.pi * t) + 1 ≤ Real.exp (-2 * Real.pi * t) := Real.add_one_le_exp (-2 * Real.pi * t)
      have hpi : Real.pi < 4 := Real.pi_lt_four
      dsimp [q]
      nlinarith
    have h_m0_ge : (1 : ℝ) ≤ 4 * (triBin 0 : ℝ) * (2 * (0 : ℕ) + 3) * q ^ (2 * 0 + 3) /
        (1 + q ^ (2 * 0 + 3)) := by
      have htri0 : (triBin 0 : ℝ) = 1 := by simp [triBin]
      rw [htri0]
      have hden : 0 < 1 + q ^ 3 := by positivity
      rw [one_le_div hden]
      have hq3 : (1 / 8 : ℝ) ≤ q ^ 3 := by
        calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq_half 3
      have hq3_le : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
      norm_num
      linarith
    exact h_m0_ge.trans h_m0
  have hprod_pos : 0 ≤ Real.exp (∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))) *
      (∑' m : ℕ, 4 * (triBin m : ℝ) * (2 * m + 3) * q ^ (2 * m + 3) / (1 + q ^ (2 * m + 3))) := by
    exact mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one hD_lower)
  rw [Real.norm_of_nonneg hprod_pos] at h_upper
  have h_exp_ge : Real.exp (c0 * (K : ℝ)) ≤ M * (K : ℝ) ^ W := by
    have h1 : Real.exp (c0 * (K : ℝ)) ≤
        Real.exp (∑' m : ℕ, 4 * (triBin m : ℝ) * Real.log (1 + q ^ (2 * m + 3))) * 1 := by
      rw [mul_one, Real.exp_le_exp]
      exact hS_lower
    exact h1.trans ((mul_le_mul_of_nonneg_left hD_lower (Real.exp_pos _).le).trans h_upper)
  have hK_lt : (K : ℝ) ^ W * Real.exp (-(c0 * (K : ℝ))) < 1 / (M + 1) :=
    hK0 K (le_max_left _ _)
  have h_contr : (K : ℝ) ^ W ≤ (M + 1)⁻¹ * Real.exp (c0 * (K : ℝ)) := by
    have he := Real.exp_pos (c0 * (K : ℝ))
    calc (K : ℝ) ^ W = ((K : ℝ) ^ W * Real.exp (-(c0 * (K : ℝ)))) * Real.exp (c0 * (K : ℝ)) := by
          rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ he.ne', mul_one]
      _ ≤ (1 / (M + 1)) * Real.exp (c0 * (K : ℝ)) := by gcongr
      _ = (M + 1)⁻¹ * Real.exp (c0 * (K : ℝ)) := by rw [one_div]
  have h_contr2 : Real.exp (c0 * (K : ℝ)) ≤ M * (M + 1)⁻¹ * Real.exp (c0 * (K : ℝ)) := by
    calc Real.exp (c0 * (K : ℝ)) ≤ M * (K : ℝ) ^ W := h_exp_ge
      _ ≤ M * ((M + 1)⁻¹ * Real.exp (c0 * (K : ℝ))) := mul_le_mul_of_nonneg_left h_contr hM0
      _ = M * (M + 1)⁻¹ * Real.exp (c0 * (K : ℝ)) := by ring
  have hMlt : M * (M + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  nlinarith [Real.exp_pos (c0 * (K : ℝ))]
