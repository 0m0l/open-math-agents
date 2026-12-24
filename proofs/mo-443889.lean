import OMAStatements.S_mo_443889

open OMA.S_mo_443889

namespace OMA.P_mo_443889

abbrev Poly := MvPolynomial (Fin 2) Ground
abbrev FF := OMA.S_mo_443889.FunctionField

noncomputable abbrev X0 : Poly := MvPolynomial.X 0
noncomputable abbrev X1 : Poly := MvPolynomial.X 1
noncomputable abbrev vx : FF := algebraMap Poly FF X0
noncomputable abbrev vy : FF := algebraMap Poly FF X1

lemma two_eq_zero_FF : (2 : FF) = 0 := by
  have h : algebraMap Ground FF (2 : Ground) = 0 := by
    have h2 : (2 : Ground) = 0 := by decide
    rw [h2, map_zero]
  rw [map_ofNat] at h
  exact h

lemma add_self_FF (a : FF) : a + a = 0 := by
  have h : a + a = (2 : FF) * a := by ring
  rw [h, two_eq_zero_FF, zero_mul]

lemma neg_eq_self_FF (a : FF) : -a = a := by
  have h := add_self_FF a
  linear_combination -h

lemma eval_poly_ne_zero_of_const_ne_zero {p : Poly} (h : MvPolynomial.eval 0 p ≠ 0) : p ≠ 0 := by
  intro hp
  rw [hp, map_zero] at h
  exact h rfl

lemma X0_ne_zero : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
lemma X1_ne_zero : X1 ≠ 0 := MvPolynomial.X_ne_zero 1

lemma vx_ne_zero : vx ≠ 0 := by
  intro h
  exact X0_ne_zero ((IsFractionRing.injective Poly FF) (by simpa [vx] using h))

lemma vy_ne_zero : vy ≠ 0 := by
  intro h
  exact X1_ne_zero ((IsFractionRing.injective Poly FF) (by simpa [vy] using h))

lemma vx_add_one_ne_zero : vx + 1 ≠ 0 := by
  intro h
  have h' : algebraMap Poly FF (X0 + 1) = 0 := by simpa [vx] using h
  have hp : X0 + 1 = 0 := (IsFractionRing.injective Poly FF) (by simpa using h')
  have hev := congrArg (MvPolynomial.eval 0) hp
  simp [X0] at hev

lemma vy_add_one_ne_zero : vy + 1 ≠ 0 := by
  intro h
  have h' : algebraMap Poly FF (X1 + 1) = 0 := by simpa [vy] using h
  have hp : X1 + 1 = 0 := (IsFractionRing.injective Poly FF) (by simpa using h')
  have hev := congrArg (MvPolynomial.eval 0) hp
  simp [X1] at hev

lemma vx_add_vy_ne_zero : vx + vy ≠ 0 := by
  intro h
  have h' : algebraMap Poly FF (X0 + X1) = 0 := by simpa [vx, vy] using h
  have hp : X0 + X1 = 0 := (IsFractionRing.injective Poly FF) (by simpa using h')
  have hev := congrArg (MvPolynomial.eval ![1, 0]) hp
  simp [X0, X1] at hev

lemma vx_add_vy_add_one_ne_zero : vx + vy + 1 ≠ 0 := by
  intro h
  have h' : algebraMap Poly FF (X0 + X1 + 1) = 0 := by simpa [vx, vy] using h
  have hp : X0 + X1 + 1 = 0 := (IsFractionRing.injective Poly FF) (by simpa using h')
  have hev := congrArg (MvPolynomial.eval 0) hp
  simp [X0, X1] at hev

lemma vx_mul_vy_ne_one : vx * vy ≠ 1 := by
  intro h
  have h' : algebraMap Poly FF (X0 * X1 - 1) = 0 := by
    simp [vx, vy, sub_eq_zero, h]
  have hp : X0 * X1 - 1 = 0 := (IsFractionRing.injective Poly FF) (by simpa using h')
  have hev := congrArg (MvPolynomial.eval 0) hp
  simp [X0, X1] at hev

/-! ### Part 1: Construct the order-7 automorphism `sigma` -/

lemma aeval_inv_y_x_div_y_inj (p : Poly)
    (hp : MvPolynomial.aeval ![vy⁻¹, vx / vy] p = 0) : p = 0 := by
  let N := p.totalDegree
  have hmul : vy ^ N * MvPolynomial.aeval ![vy⁻¹, vx / vy] p = 0 := by
    rw [hp, mul_zero]
  let q : Poly := ∑ d ∈ p.support,
    MvPolynomial.monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (N - d 0 - d 1)) (p.coeff d)
  have hq_map : algebraMap Poly FF q = vy ^ N * MvPolynomial.aeval ![vy⁻¹, vx / vy] p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : d 0 + d 1 ≤ N := by
      have hle := MvPolynomial.le_totalDegree hd
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ground Poly FF]
    change algebraMap Ground FF (p.coeff d) * (vx ^ d 1 * vy ^ (N - d 0 - d 1)) =
      vy ^ N * (algebraMap Ground FF (p.coeff d) * ((vy⁻¹) ^ d 0 * (vx / vy) ^ d 1))
    have hvy : vy ≠ 0 := vy_ne_zero
    have h1 : vy ^ N * ((vy⁻¹) ^ d 0 * (vx / vy) ^ d 1) = vx ^ d 1 * vy ^ (N - d 0 - d 1) := by
      have hpow : vy ^ N = vy ^ (N - d 0 - d 1) * vy ^ d 0 * vy ^ d 1 := by
        rw [← pow_add, ← pow_add, show N - d 0 - d 1 + d 0 + d 1 = N by omega]
      rw [hpow, inv_pow, div_pow]
      have h0 : vy ^ d 0 ≠ 0 := pow_ne_zero _ hvy
      have h1' : vy ^ d 1 ≠ 0 := pow_ne_zero _ hvy
      field_simp [h0, h1']
    rw [mul_left_comm (vy ^ N), h1]
  have hq0 : q = 0 := (IsFractionRing.injective Poly FF) (by rw [hq_map, hmul, map_zero])
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have hdeg : d 0 + d 1 ≤ N := by
      have hle := MvPolynomial.le_totalDegree hd
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 1) + Finsupp.single 1 (N - d 0 - d 1)
    have hc : q.coeff e = 0 := by rw [hq0, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_sum] at hc
    have hsingle : ∀ d' ∈ p.support,
        (MvPolynomial.monomial (Finsupp.single 0 (d' 1) + Finsupp.single 1 (N - d' 0 - d' 1))
          (p.coeff d')).coeff e = if d' = d then p.coeff d else 0 := by
      intro d' hd'
      rw [MvPolynomial.coeff_monomial]
      by_cases h2 : d' = d
      · subst h2; simp [e]
      · rw [if_neg h2, if_neg]
        intro h1
        have hdeg' : d' 0 + d' 1 ≤ N := by
          have hle := MvPolynomial.le_totalDegree hd'
          simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
        simp [e] at h0 h1'
        apply h2
        ext i
        fin_cases i
        · change d' 0 = d 0; omega
        · change d' 1 = d 1; exact h0
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' p.support d, if_pos hd] at hc
    exact hc
  · exact MvPolynomial.notMem_support_iff.mp hd

lemma aeval_sigma_inj (p : Poly)
    (hp : MvPolynomial.aeval ![vy⁻¹, (vx + 1) / vy] p = 0) : p = 0 := by
  let shift : Poly →ₐ[Ground] Poly := MvPolynomial.aeval ![X0, X1 + X0]
  have hcomp : MvPolynomial.aeval ![vy⁻¹, vx / vy] (shift p) =
      MvPolynomial.aeval ![vy⁻¹, (vx + 1) / vy] p := by
    have h : (MvPolynomial.aeval ![vy⁻¹, vx / vy]).comp shift =
        MvPolynomial.aeval ![vy⁻¹, (vx + 1) / vy] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shift, X0, X1, add_div]
    exact AlgHom.congr_fun h p
  have hsp : shift p = 0 := aeval_inv_y_x_div_y_inj (shift p) (by rw [hcomp, hp])
  have hinv : shift (shift p) = p := by
    have h : shift.comp shift = AlgHom.id Ground Poly := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [shift, X0]
      · simp [shift, X0, X1]
        have h2 : X0 + X0 = 0 := by
          have : X0 + X0 = (2 : Ground) • X0 := by
            rw [two_smul]
          rw [this]
          have h2g : (2 : Ground) = 0 := by decide
          rw [h2g, zero_smul]
        calc X1 + X0 + X0 = X1 + (X0 + X0) := by ring
          _ = X1 := by rw [h2, add_zero]
    exact AlgHom.congr_fun h p
  rw [← hinv, hsp, map_zero]

lemma aeval_inv_x_y_div_x_inj (p : Poly)
    (hp : MvPolynomial.aeval ![vy / vx, vx⁻¹] p = 0) : p = 0 := by
  let swap : Poly →ₐ[Ground] Poly := MvPolynomial.aeval ![X1, X0]
  let swapFF : FF →ₐ[Ground] FF := IsLocalization.liftAlgHom
    (M := nonZeroDivisors Poly) (S := FF)
    (f := (IsScalarTower.toAlgHom Ground Poly FF).comp swap) (by
      rintro ⟨r, hr⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      have hr0 : swap r = 0 := (IsFractionRing.injective Poly FF) (by simpa using h0)
      have hinv : swap (swap r) = r := by
        have h : swap.comp swap = AlgHom.id Ground Poly := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp [swap, X0, X1]
        exact AlgHom.congr_fun h r
      have : r = 0 := by rw [← hinv, hr0, map_zero]
      exact nonZeroDivisors.ne_zero hr this)
  have hcomp : swapFF (MvPolynomial.aeval ![vy⁻¹, vx / vy] (swap p)) =
      MvPolynomial.aeval ![vy / vx, vx⁻¹] p := by
    have h1 : swapFF vx = vy := by
      simp [swapFF, vx, vy, swap, X0, X1, IsLocalization.lift_eq]
    have h2 : swapFF vy = vx := by
      simp [swapFF, vx, vy, swap, X0, X1, IsLocalization.lift_eq]
    have h : (swapFF.comp (MvPolynomial.aeval ![vy⁻¹, vx / vy])).comp swap =
        MvPolynomial.aeval ![vy / vx, vx⁻¹] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [swap, X0, X1, h1, h2]
    exact AlgHom.congr_fun h p
  have hsp : swap p = 0 := by
    apply aeval_inv_y_x_div_y_inj
    have hzero : swapFF (MvPolynomial.aeval ![vy⁻¹, vx / vy] (swap p)) = 0 := by
      rw [hcomp, hp]
    exact (RingHom.injective swapFF.toRingHom) (by rw [map_zero]; exact hzero)
  have hinv : swap (swap p) = p := by
    have h : swap.comp swap = AlgHom.id Ground Poly := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [swap, X0, X1]
    exact AlgHom.congr_fun h p
  rw [← hinv, hsp, map_zero]

lemma aeval_sigmaInv_inj (p : Poly)
    (hp : MvPolynomial.aeval ![vy / vx + 1, vx⁻¹] p = 0) : p = 0 := by
  let shift : Poly →ₐ[Ground] Poly := MvPolynomial.aeval ![X0 + 1, X1]
  have hcomp : MvPolynomial.aeval ![vy / vx, vx⁻¹] (shift p) =
      MvPolynomial.aeval ![vy / vx + 1, vx⁻¹] p := by
    have h : (MvPolynomial.aeval ![vy / vx, vx⁻¹]).comp shift =
        MvPolynomial.aeval ![vy / vx + 1, vx⁻¹] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shift, X0, X1]
    exact AlgHom.congr_fun h p
  have hsp : shift p = 0 := aeval_inv_x_y_div_x_inj (shift p) (by rw [hcomp, hp])
  have hinv : shift (shift p) = p := by
    have h : shift.comp shift = AlgHom.id Ground Poly := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [shift, X0]
        have h2 : (1 : Poly) + 1 = 0 := by
          have h2g : (1 : Ground) + 1 = 0 := by decide
          simpa using congrArg (algebraMap Ground Poly) h2g
        calc X0 + 1 + 1 = X0 + (1 + 1) := by ring
          _ = X0 := by rw [h2, add_zero]
      · simp [shift, X1]
    exact AlgHom.congr_fun h p
  rw [← hinv, hsp, map_zero]

noncomputable def sigmaHom : FF →ₐ[Ground] FF :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors Poly) (S := FF)
    (f := MvPolynomial.aeval ![vy⁻¹, (vx + 1) / vy]) (by
      rintro ⟨r, hr⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      exact nonZeroDivisors.ne_zero hr (aeval_sigma_inj r h0))

noncomputable def sigmaInvHom : FF →ₐ[Ground] FF :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors Poly) (S := FF)
    (f := MvPolynomial.aeval ![vy / vx + 1, vx⁻¹]) (by
      rintro ⟨r, hr⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      exact nonZeroDivisors.ne_zero hr (aeval_sigmaInv_inj r h0))

@[simp] lemma sigmaHom_vx : sigmaHom vx = vy⁻¹ := by
  simp [sigmaHom, vx, X0, IsLocalization.lift_eq]

@[simp] lemma sigmaHom_vy : sigmaHom vy = (vx + 1) / vy := by
  simp [sigmaHom, vy, X1, IsLocalization.lift_eq]

@[simp] lemma sigmaInvHom_vx : sigmaInvHom vx = vy / vx + 1 := by
  simp [sigmaInvHom, vx, X0, IsLocalization.lift_eq]

@[simp] lemma sigmaInvHom_vy : sigmaInvHom vy = vx⁻¹ := by
  simp [sigmaInvHom, vy, X1, IsLocalization.lift_eq]

lemma FF_algHom_ext {f g : FF →ₐ[Ground] FF} (hx : f vx = g vx) (hy : f vy = g vy) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors Poly)
  have h : f.comp (IsScalarTower.toAlgHom Ground Poly FF) =
      g.comp (IsScalarTower.toAlgHom Ground Poly FF) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa [vx, X0] using hx
    · simpa [vy, X1] using hy
  exact congrArg AlgHom.toRingHom h

noncomputable def sigma : FF ≃ₐ[Ground] FF :=
  AlgEquiv.ofAlgHom sigmaHom sigmaInvHom
    (by
      apply FF_algHom_ext
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaInvHom_vx, map_add, map_div₀,
          map_one, sigmaHom_vx, sigmaHom_vy]
        have hvy := vy_ne_zero
        have h2 := two_eq_zero_FF
        field_simp [hvy]
        grind
      · simp [sigmaInvHom_vy, sigmaHom_vx])
    (by
      apply FF_algHom_ext
      · simp [sigmaHom_vx, sigmaInvHom_vy]
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaHom_vy, map_div₀, map_add, map_one,
          sigmaInvHom_vx, sigmaInvHom_vy]
        have hvx := vx_ne_zero
        have h2 := two_eq_zero_FF
        field_simp [hvx]
        grind)

@[simp] lemma sigma_vx : sigma vx = vy⁻¹ := sigmaHom_vx
@[simp] lemma sigma_vy : sigma vy = (vx + 1) / vy := sigmaHom_vy

lemma sigma_pow_seven : sigma ^ 7 = 1 := by
  have hvx := vx_ne_zero
  have hvy := vy_ne_zero
  have h2 := two_eq_zero_FF
  have hs0 : sigma vx = 1 / vy := by rw [sigma_vx, one_div]
  have hs1 : sigma (vx + 1) = (vy + 1) / vy := by
    rw [map_add, map_one, sigma_vx]; field_simp [hvy]; grind
  have hs2 : sigma (vy + 1) = (vx + vy + 1) / vy := by
    rw [map_add, map_one, sigma_vy]; field_simp [hvy]; grind
  have hs3 : sigma (vx + vy + 1) = (vx + vy) / vy := by
    rw [map_add, map_add, map_one, sigma_vx, sigma_vy]; field_simp [hvy]; grind
  have hs4 : sigma (vx + vy) = vx / vy := by
    rw [map_add, sigma_vx, sigma_vy]; field_simp [hvy]; grind
  apply AlgEquiv.coe_algHom_injective
  apply FF_algHom_ext
  · have h1 : (sigma ^ 1) vx = 1 / vy := by rw [pow_one, hs0]
    have h2' : (sigma ^ 2) vx = vy / (vx + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h1, map_div₀, map_one, sigma_vy, one_div, inv_div]
    have h3 : (sigma ^ 3) vx = (vx + 1) / (vy + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h2', map_div₀, sigma_vy, hs1,
        div_div_div_cancel_right₀ hvy]
    have h4 : (sigma ^ 4) vx = (vy + 1) / (vx + vy + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h3, map_div₀, hs1, hs2,
        div_div_div_cancel_right₀ hvy]
    have h5 : (sigma ^ 5) vx = (vx + vy + 1) / (vx + vy) := by
      rw [pow_succ', AlgEquiv.mul_apply, h4, map_div₀, hs2, hs3,
        div_div_div_cancel_right₀ hvy]
    have h6 : (sigma ^ 6) vx = (vx + vy) / vx := by
      rw [pow_succ', AlgEquiv.mul_apply, h5, map_div₀, hs3, hs4,
        div_div_div_cancel_right₀ hvy]
    have h7 : (sigma ^ 7) vx = vx := by
      rw [pow_succ', AlgEquiv.mul_apply, h6, map_div₀, hs4, hs0,
        div_div_div_cancel_right₀ hvy, div_one]
    exact h7
  · have h1 : (sigma ^ 1) vy = (vx + 1) / vy := by rw [pow_one, sigma_vy]
    have h2' : (sigma ^ 2) vy = (vy + 1) / (vx + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h1, map_div₀, hs1, sigma_vy,
        div_div_div_cancel_right₀ hvy]
    have h3 : (sigma ^ 3) vy = (vx + vy + 1) / (vy + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h2', map_div₀, hs2, hs1,
        div_div_div_cancel_right₀ hvy]
    have h4 : (sigma ^ 4) vy = (vx + vy) / (vx + vy + 1) := by
      rw [pow_succ', AlgEquiv.mul_apply, h3, map_div₀, hs3, hs2,
        div_div_div_cancel_right₀ hvy]
    have h5 : (sigma ^ 5) vy = vx / (vx + vy) := by
      rw [pow_succ', AlgEquiv.mul_apply, h4, map_div₀, hs4, hs3,
        div_div_div_cancel_right₀ hvy]
    have h6 : (sigma ^ 6) vy = 1 / vx := by
      rw [pow_succ', AlgEquiv.mul_apply, h5, map_div₀, hs0, hs4,
        div_div_div_cancel_right₀ hvy]
    have h7 : (sigma ^ 7) vy = vy := by
      rw [pow_succ', AlgEquiv.mul_apply, h6, map_div₀, map_one, sigma_vx, one_div, inv_inv]
    exact h7

lemma sigma_ne_one : sigma ≠ 1 := by
  intro h
  have hv := congrArg (fun e : FF ≃ₐ[Ground] FF => e vx) h
  simp only [sigma_vx, AlgEquiv.one_apply] at hv
  have hmul : vx * vy = 1 := by
    rw [← hv, inv_mul_cancel₀ vy_ne_zero]
  exact vx_mul_vy_ne_one hmul

lemma orderOf_sigma : orderOf sigma = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact orderOf_eq_prime sigma_pow_seven sigma_ne_one

/-! ### Part 2 & 3: No faithful 2x2 representation over `ZMod 2` or `ℤ` -/

lemma mat2_zmod2_pow_seven (M : Matrix (Fin 2) (Fin 2) Ground) (h : M ^ 7 = 1) : M = 1 := by
  revert M h
  decide

lemma not_realizes_ground : ¬ RealizesAsMatrices (Subgroup.zpowers sigma) Ground := by
  rintro ⟨h, hinj⟩
  let g : Subgroup.zpowers sigma := ⟨sigma, Subgroup.mem_zpowers sigma⟩
  have hg7 : g ^ 7 = 1 := by
    ext
    simp [g, sigma_pow_seven]
  have hM7 : ((h g : (Matrix (Fin 2) (Fin 2) Ground)ˣ) : Matrix (Fin 2) (Fin 2) Ground) ^ 7 = 1 := by
    have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) Ground)ˣ => (u : Matrix (Fin 2) (Fin 2) Ground))
      (by rw [← map_pow, hg7, map_one] : h g ^ 7 = 1)
    simpa using this
  have hM1 : ((h g : (Matrix (Fin 2) (Fin 2) Ground)ˣ) : Matrix (Fin 2) (Fin 2) Ground) = 1 :=
    mat2_zmod2_pow_seven _ hM7
  have hhg1 : h g = 1 := Units.ext hM1
  have hg1 : g = 1 := hinj (by rw [hhg1, map_one])
  exact sigma_ne_one (congrArg Subtype.val hg1)

lemma mat2_int_pow_seven_eq_one (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M ^ 7 = 1) : M = 1 := by
  set D : Matrix (Fin 2) (Fin 2) ℤ := M - 1
  have hM : M = 1 + D := by simp [D]
  have hmod2 : ∀ i j, (2 : ℤ) ∣ D i j := by
    have hmap7 : (M.map (Int.castRingHom Ground)) ^ 7 = 1 := by
      change (RingHom.mapMatrix (Int.castRingHom Ground) M) ^ 7 = 1
      rw [← map_pow, h, map_one]
    have hmap1 : M.map (Int.castRingHom Ground) = 1 := mat2_zmod2_pow_seven _ hmap7
    intro i j
    have hij := congrFun (congrFun hmap1 i) j
    have hsub : ((D i j : ℤ) : Ground) = 0 := by
      simp only [D, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
      simpa [Matrix.map_apply, Matrix.one_apply] using hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (D i j) 2).mp hsub
  have hdiv : ∀ k : ℕ, 1 ≤ k → ∀ i j, (2 : ℤ) ^ k ∣ D i j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hmod2
    | succ k hk ih =>
      let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => D i j / (2 : ℤ) ^ k
      have hD : D = ((2 : ℤ) ^ k) • A := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]
        exact (Int.mul_ediv_cancel' (ih i j)).symm
      have hpow : (1 + ((2 : ℤ) ^ k) • A) ^ 7 =
          1 + ((7 : ℤ) * (2 : ℤ) ^ k) • A +
          ((2 : ℤ) ^ (2 * k)) • (
            (21 : ℤ) • A ^ 2 +
            ((35 : ℤ) * (2 : ℤ) ^ k) • A ^ 3 +
            ((35 : ℤ) * (2 : ℤ) ^ (2 * k)) • A ^ 4 +
            ((21 : ℤ) * (2 : ℤ) ^ (3 * k)) • A ^ 5 +
            ((7 : ℤ) * (2 : ℤ) ^ (4 * k)) • A ^ 6 +
            ((2 : ℤ) ^ (5 * k)) • A ^ 7) := by
        have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) ℤ) (((2 : ℤ) ^ k) • A) :=
          Commute.one_left _
        rw [hcomm.add_pow]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose, pow_zero, one_pow, mul_one, one_mul, smul_pow, smul_smul,
          ← nsmul_eq_mul']
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        rw [pow_zero A, Matrix.one_apply]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        split_ifs <;> ring
      have hzero : ((7 : ℤ) * (2 : ℤ) ^ k) • A +
          ((2 : ℤ) ^ (2 * k)) • (
            (21 : ℤ) • A ^ 2 +
            ((35 : ℤ) * (2 : ℤ) ^ k) • A ^ 3 +
            ((35 : ℤ) * (2 : ℤ) ^ (2 * k)) • A ^ 4 +
            ((21 : ℤ) * (2 : ℤ) ^ (3 * k)) • A ^ 5 +
            ((7 : ℤ) * (2 : ℤ) ^ (4 * k)) • A ^ 6 +
            ((2 : ℤ) ^ (5 * k)) • A ^ 7) = 0 := by
        have h1 : (1 + ((2 : ℤ) ^ k) • A) ^ 7 = 1 := by rw [← hD, ← hM, h]
        rw [hpow] at h1
        have h2 := congrArg (fun X => X - 1) h1
        simpa [add_assoc] using h2
      intro i j
      have hij := congrFun (congrFun hzero i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      set B : ℤ := ((21 : ℤ) • A ^ 2 +
          ((35 : ℤ) * (2 : ℤ) ^ k) • A ^ 3 +
          ((35 : ℤ) * (2 : ℤ) ^ (2 * k)) • A ^ 4 +
          ((21 : ℤ) * (2 : ℤ) ^ (3 * k)) • A ^ 5 +
          ((7 : ℤ) * (2 : ℤ) ^ (4 * k)) • A ^ 6 +
          ((2 : ℤ) ^ (5 * k)) • A ^ 7) i j
      have h2k_ne : (2 : ℤ) ^ k ≠ 0 := by positivity
      have hB : B = 21 * (A ^ 2) i j + 35 * (2 : ℤ) ^ k * (A ^ 3) i j +
          35 * (2 : ℤ) ^ (2 * k) * (A ^ 4) i j + 21 * (2 : ℤ) ^ (3 * k) * (A ^ 5) i j +
          7 * (2 : ℤ) ^ (4 * k) * (A ^ 6) i j + (2 : ℤ) ^ (5 * k) * (A ^ 7) i j := by
        simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h7A : 7 * A i j + (2 : ℤ) ^ k * B = 0 := by
        apply mul_left_cancel₀ h2k_ne
        have h2mul : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
          rw [two_mul, pow_add]
        linear_combination hij - h2mul * B + (2 : ℤ) ^ (2 * k) * hB
      have h2dvd2k : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
      have h2dvd7A : (2 : ℤ) ∣ 7 * A i j := by
        obtain ⟨c, hc⟩ := h2dvd2k
        refine ⟨-(c * B), ?_⟩
        linear_combination h7A - hc * B
      have h2dvdA : (2 : ℤ) ∣ A i j := by omega
      obtain ⟨c, hc⟩ := h2dvdA
      have hDij : D i j = (2 : ℤ) ^ k * A i j := by
        have := congrFun (congrFun hD i) j
        simpa using this
      refine ⟨c, ?_⟩
      rw [hDij, hc, pow_succ]
      ring
  have hD0 : D = 0 := by
    ext i j
    by_contra hne
    have hpos : 0 < (D i j).natAbs := Int.natAbs_pos.mpr hne
    have hk : 1 ≤ (D i j).natAbs + 1 := by omega
    have hd := hdiv ((D i j).natAbs + 1) hk i j
    have hdnat : 2 ^ ((D i j).natAbs + 1) ∣ (D i j).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa using this
    have hle : 2 ^ ((D i j).natAbs + 1) ≤ (D i j).natAbs := Nat.le_of_dvd hpos hdnat
    have hlt : (D i j).natAbs < 2 ^ ((D i j).natAbs + 1) := by
      calc (D i j).natAbs < (D i j).natAbs + 1 := Nat.lt_succ_self _
        _ < 2 ^ ((D i j).natAbs + 1) := Nat.lt_two_pow_self
    omega
  rw [hM, hD0, add_zero]

lemma not_realizes_int : ¬ RealizesAsMatrices (Subgroup.zpowers sigma) ℤ := by
  rintro ⟨h, hinj⟩
  let g : Subgroup.zpowers sigma := ⟨sigma, Subgroup.mem_zpowers sigma⟩
  have hg7 : g ^ 7 = 1 := by
    ext
    simp [g, sigma_pow_seven]
  have hM7 : ((h g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) ^ 7 = 1 := by
    have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ => (u : Matrix (Fin 2) (Fin 2) ℤ))
      (by rw [← map_pow, hg7, map_one] : h g ^ 7 = 1)
    simpa using this
  have hM1 : ((h g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    mat2_int_pow_seven_eq_one _ hM7
  have hhg1 : h g = 1 := Units.ext hM1
  have hg1 : g = 1 := hinj (by rw [hhg1, map_one])
  exact sigma_ne_one (congrArg Subtype.val hg1)

/-! ### Part 4: Explicit generators of the fixed field -/

noncomputable def P_poly : Poly :=
  X0 ^ 4 + X0 ^ 2 * X1 ^ 2 + X0 ^ 2 * X1 + X0 ^ 2 + X0 * X1 ^ 2 + X0 * X1 + X1 ^ 4 + X1 ^ 2 + 1

noncomputable def Q_poly : Poly :=
  X0 ^ 3 * X1 + X0 ^ 3 + X0 ^ 2 + X0 * X1 ^ 3 + X0 * X1 ^ 2 + X0 * X1 + X1 ^ 3 + X1

noncomputable def R_poly : Poly :=
  X0 ^ 3 * X1 + X0 ^ 2 * X1 ^ 2 + X0 ^ 2 + X0 * X1 ^ 2 + X0 * X1 + X0 + X1 ^ 3 + X1 ^ 2

noncomputable def Pf : FF := algebraMap Poly FF P_poly
noncomputable def Qf : FF := algebraMap Poly FF Q_poly
noncomputable def Rf : FF := algebraMap Poly FF R_poly

lemma Pf_eq : Pf = vx ^ 4 + vx ^ 2 * vy ^ 2 + vx ^ 2 * vy + vx ^ 2 + vx * vy ^ 2 + vx * vy +
    vy ^ 4 + vy ^ 2 + 1 := by
  simp [Pf, P_poly, vx, vy]

lemma Qf_eq : Qf = vx ^ 3 * vy + vx ^ 3 + vx ^ 2 + vx * vy ^ 3 + vx * vy ^ 2 + vx * vy +
    vy ^ 3 + vy := by
  simp [Qf, Q_poly, vx, vy]

lemma Rf_eq : Rf = vx ^ 3 * vy + vx ^ 2 * vy ^ 2 + vx ^ 2 + vx * vy ^ 2 + vx * vy + vx +
    vy ^ 3 + vy ^ 2 := by
  simp [Rf, R_poly, vx, vy]

lemma Pf_ne_zero : Pf ≠ 0 := by
  intro h
  have hp : P_poly = 0 := (IsFractionRing.injective Poly FF) (by simpa [Pf] using h)
  have hev := congrArg (MvPolynomial.eval 0) hp
  simp [P_poly, X0, X1] at hev

noncomputable def genU : FF := Qf / Pf
noncomputable def genV : FF := Rf / Pf
noncomputable def gens : Fin 2 → FF := ![genU, genV]

lemma sigma_Pf : sigma Pf = Pf / vy ^ 4 := by
  have hvy := vy_ne_zero
  have h2 := two_eq_zero_FF
  rw [Pf_eq]
  simp only [map_add, map_mul, map_pow, map_one, sigma_vx, sigma_vy]
  field_simp [hvy]
  grind

lemma sigma_Qf : sigma Qf = Qf / vy ^ 4 := by
  have hvy := vy_ne_zero
  have h2 := two_eq_zero_FF
  rw [Qf_eq]
  simp only [map_add, map_mul, map_pow, map_one, sigma_vx, sigma_vy]
  field_simp [hvy]
  grind

lemma sigma_Rf : sigma Rf = Rf / vy ^ 4 := by
  have hvy := vy_ne_zero
  have h2 := two_eq_zero_FF
  rw [Rf_eq]
  simp only [map_add, map_mul, map_pow, map_one, sigma_vx, sigma_vy]
  field_simp [hvy]
  grind

lemma sigma_genU : sigma genU = genU := by
  rw [genU, map_div₀, sigma_Qf, sigma_Pf, div_div_div_cancel_right₀ (pow_ne_zero 4 vy_ne_zero)]

lemma sigma_genV : sigma genV = genV := by
  rw [genV, map_div₀, sigma_Rf, sigma_Pf, div_div_div_cancel_right₀ (pow_ne_zero 4 vy_ne_zero)]

noncomputable def EField : IntermediateField Ground FF :=
  IntermediateField.adjoin Ground (Set.range gens)

noncomputable def FixField : IntermediateField Ground FF :=
  IntermediateField.fixedField (Subgroup.zpowers sigma)

lemma EField_le_FixField : EField ≤ FixField := by
  rw [EField, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  change gens i ∈ IntermediateField.fixedField (Subgroup.zpowers sigma)
  rw [IntermediateField.mem_fixedField_iff]
  intro f hf
  rw [Subgroup.mem_zpowers_iff] at hf
  obtain ⟨k, rfl⟩ := hf
  have hfix : ∀ x : FF, sigma x = x → (sigma ^ k) x = x := by
    intro x hx
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
    | pred n ih =>
      have hinv : sigma⁻¹ x = x := by
        apply sigma.injective
        simp [hx]
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]
  fin_cases i
  · exact hfix genU sigma_genU
  · exact hfix genV sigma_genV

/-! ### Part 5: Degree-3 extension `K8 = AdjoinRoot (X^3 + X + 1)` over `FF` -/

noncomputable def qPoly : Polynomial FF := Polynomial.X ^ 3 + Polynomial.X + 1

lemma qPoly_monic : qPoly.Monic := by
  unfold qPoly
  rw [add_assoc]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  calc (Polynomial.X + 1 : Polynomial FF).degree
      ≤ max (Polynomial.X : Polynomial FF).degree (1 : Polynomial FF).degree :=
        Polynomial.degree_add_le _ _
    _ ≤ 1 := by simp [Polynomial.degree_X, Polynomial.degree_one]
    _ < (3 : WithBot ℕ) := by decide

lemma qPoly_natDegree : qPoly.natDegree = 3 := by
  unfold qPoly
  rw [add_assoc]
  have h1 : (Polynomial.X ^ 3 : Polynomial FF).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (Polynomial.X + 1 : Polynomial FF).natDegree < (Polynomial.X ^ 3 : Polynomial FF).natDegree := by
    rw [h1]
    calc (Polynomial.X + 1 : Polynomial FF).natDegree
        ≤ max (Polynomial.X : Polynomial FF).natDegree (1 : Polynomial FF).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by simp
      _ < 3 := by omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma qPoly_ne_zero : qPoly ≠ 0 := qPoly_monic.ne_zero

lemma qPoly_irreducible : Irreducible qPoly := by
  have hdeg : qPoly.natDegree = 3 := qPoly_natDegree
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [Polynomial.mem_roots qPoly_ne_zero, Polynomial.IsRoot.def] at hr
  have hr_eq : r ^ 3 + r + 1 = 0 := by simpa [qPoly] using hr
  have hint : IsIntegral Poly r := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.X + 1, ?_, ?_⟩
    · rw [add_assoc]
      refine (Polynomial.monic_X_pow 3).add_of_left ?_
      rw [Polynomial.degree_X_pow]
      calc (Polynomial.X + 1 : Polynomial Poly).degree
          ≤ max (Polynomial.X : Polynomial Poly).degree (1 : Polynomial Poly).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := by simp [Polynomial.degree_X, Polynomial.degree_one]
        _ < (3 : WithBot ℕ) := by decide
    · simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] using hr_eq
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have ha_eq : a ^ 3 + a + 1 = 0 := by
    apply IsFractionRing.injective Poly FF
    rw [map_add, map_add, map_pow, map_one, map_zero, ha]
    exact hr_eq
  have hev := congrArg (MvPolynomial.eval 0) ha_eq
  simp only [map_add, map_pow, map_one, map_zero] at hev
  generalize MvPolynomial.eval 0 a = c at hev
  revert c hev
  decide

instance instFactIrreducibleQPoly : Fact (Irreducible qPoly) := ⟨qPoly_irreducible⟩

abbrev K8 := AdjoinRoot qPoly

noncomputable abbrev alpha : K8 := AdjoinRoot.root qPoly
noncomputable abbrev toK8 : FF →+* K8 := AdjoinRoot.of qPoly

lemma two_eq_zero_K8 : (2 : K8) = 0 := by
  have h := congrArg toK8 two_eq_zero_FF
  rw [map_ofNat, map_zero] at h
  exact h

lemma alpha_cube : alpha ^ 3 = alpha + 1 := by
  have h0 : Polynomial.eval₂ toK8 alpha qPoly = 0 := AdjoinRoot.eval₂_root qPoly
  change Polynomial.eval₂ toK8 alpha (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 at h0
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at h0
  have h2 := two_eq_zero_K8
  grind

lemma K8_finrank : Module.finrank FF K8 = 3 := by
  have h := PowerBasis.finrank (AdjoinRoot.powerBasis qPoly_ne_zero)
  simpa [AdjoinRoot.powerBasis_dim, qPoly_natDegree] using h

lemma K8_linear_indep (c0 c1 c2 : FF)
    (h : toK8 c0 + toK8 c1 * alpha + toK8 c2 * alpha ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  let pb := AdjoinRoot.powerBasis qPoly_ne_zero
  have hdim : pb.dim = 3 := by simp [pb, AdjoinRoot.powerBasis_dim, qPoly_natDegree]
  let f : Fin pb.dim → FF := fun i =>
    match i.val with
    | 0 => c0
    | 1 => c1
    | _ => c2
  have hsum : ∑ i : Fin pb.dim, f i • pb.basis i = 0 := by
    have heq : (∑ i : Fin pb.dim, f i • pb.basis i) =
        toK8 c0 + toK8 c1 * alpha + toK8 c2 * alpha ^ 2 := by
      have h0 : (⟨0, by omega⟩ : Fin pb.dim) ≠ ⟨1, by omega⟩ := by simp
      rw [show (Finset.univ : Finset (Fin pb.dim)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} by
        ext ⟨i, hi⟩; simp; omega]
      simp [Finset.sum_insert, pb.basis_eq_pow, Algebra.smul_def, f, alpha, toK8, pb,
        AdjoinRoot.powerBasis_gen]
      ring
    rw [heq, h]
  have hlin := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent f hsum
  refine ⟨?_, ?_, ?_⟩
  · simpa [f] using hlin ⟨0, by omega⟩
  · simpa [f] using hlin ⟨1, by omega⟩
  · simpa [f] using hlin ⟨2, by omega⟩

noncomputable abbrev x8 : K8 := toK8 vx
noncomputable abbrev y8 : K8 := toK8 vy
noncomputable abbrev u8 : K8 := toK8 genU
noncomputable abbrev v8 : K8 := toK8 genV
noncomputable abbrev P8 : K8 := toK8 Pf
noncomputable abbrev Q8 : K8 := toK8 Qf
noncomputable abbrev R8 : K8 := toK8 Rf

noncomputable def Z0 : K8 := x8 + alpha * y8 + alpha ^ 2
noncomputable def Z1 : K8 := x8 + alpha ^ 2 * y8 + (alpha ^ 2 + alpha)
noncomputable def Z2 : K8 := x8 + (alpha ^ 2 + alpha) * y8 + alpha

noncomputable def s0 : K8 := 1 + alpha * u8 + alpha ^ 2 * v8
noncomputable def s1 : K8 := 1 + alpha ^ 2 * u8 + (alpha ^ 2 + alpha) * v8
noncomputable def s2 : K8 := 1 + (alpha ^ 2 + alpha) * u8 + alpha * v8

lemma Z0_ne_zero : Z0 ≠ 0 := by
  intro h
  have h' : toK8 vx + toK8 vy * alpha + toK8 1 * alpha ^ 2 = 0 := by
    simpa [Z0, x8, y8, mul_comm] using h
  have ⟨_, _, h1⟩ := K8_linear_indep vx vy 1 h'
  exact one_ne_zero h1

lemma Z1_ne_zero : Z1 ≠ 0 := by
  intro h
  have h' : toK8 vx + toK8 1 * alpha + toK8 (vy + 1) * alpha ^ 2 = 0 := by
    rw [map_add, map_one]
    unfold Z1 at h
    linear_combination h
  have ⟨_, h1, _⟩ := K8_linear_indep vx 1 (vy + 1) h'
  exact one_ne_zero h1

lemma Z2_ne_zero : Z2 ≠ 0 := by
  intro h
  have h' : toK8 vx + toK8 (vy + 1) * alpha + toK8 vy * alpha ^ 2 = 0 := by
    rw [map_add, map_one]
    unfold Z2 at h
    linear_combination h
  have ⟨_, _, hy⟩ := K8_linear_indep vx (vy + 1) vy h'
  exact vy_ne_zero hy

lemma P8_ne_zero : P8 ≠ 0 := by
  intro h
  exact Pf_ne_zero (toK8.injective (by simpa [P8] using h))

lemma P8_eq : P8 = x8 ^ 4 + x8 ^ 2 * y8 ^ 2 + x8 ^ 2 * y8 + x8 ^ 2 + x8 * y8 ^ 2 + x8 * y8 +
    y8 ^ 4 + y8 ^ 2 + 1 := by
  simp [P8, Pf_eq, x8, y8]

lemma Q8_eq : Q8 = x8 ^ 3 * y8 + x8 ^ 3 + x8 ^ 2 + x8 * y8 ^ 3 + x8 * y8 ^ 2 + x8 * y8 +
    y8 ^ 3 + y8 := by
  simp [Q8, Qf_eq, x8, y8]

lemma R8_eq : R8 = x8 ^ 3 * y8 + x8 ^ 2 * y8 ^ 2 + x8 ^ 2 + x8 * y8 ^ 2 + x8 * y8 + x8 +
    y8 ^ 3 + y8 ^ 2 := by
  simp [R8, Rf_eq, x8, y8]

lemma S0_eq : P8 + alpha * Q8 + alpha ^ 2 * R8 = Z0 * Z1 ^ 3 := by
  have h2 := two_eq_zero_K8
  have ha := alpha_cube
  rw [P8_eq, Q8_eq, R8_eq, Z0, Z1]
  grind

lemma S1_eq : P8 + alpha ^ 2 * Q8 + (alpha ^ 2 + alpha) * R8 = Z1 * Z2 ^ 3 := by
  have h2 := two_eq_zero_K8
  have ha := alpha_cube
  rw [P8_eq, Q8_eq, R8_eq, Z1, Z2]
  grind

lemma S2_eq : P8 + (alpha ^ 2 + alpha) * Q8 + alpha * R8 = Z2 * Z0 ^ 3 := by
  have h2 := two_eq_zero_K8
  have ha := alpha_cube
  rw [P8_eq, Q8_eq, R8_eq, Z2, Z0]
  grind

lemma s0_eq : s0 = Z0 * Z1 ^ 3 / P8 := by
  have hP : toK8 Pf ≠ 0 := P8_ne_zero
  rw [s0, u8, v8, genU, genV, map_div₀, map_div₀, ← S0_eq]
  field_simp [hP]

lemma s1_eq : s1 = Z1 * Z2 ^ 3 / P8 := by
  have hP : toK8 Pf ≠ 0 := P8_ne_zero
  rw [s1, u8, v8, genU, genV, map_div₀, map_div₀, ← S1_eq]
  field_simp [hP]

lemma s2_eq : s2 = Z2 * Z0 ^ 3 / P8 := by
  have hP : toK8 Pf ≠ 0 := P8_ne_zero
  rw [s2, u8, v8, genU, genV, map_div₀, map_div₀, ← S2_eq]
  field_simp [hP]

lemma s0_ne_zero : s0 ≠ 0 := by
  rw [s0_eq]
  exact div_ne_zero (mul_ne_zero Z0_ne_zero (pow_ne_zero 3 Z1_ne_zero)) P8_ne_zero

lemma s1_ne_zero : s1 ≠ 0 := by
  rw [s1_eq]
  exact div_ne_zero (mul_ne_zero Z1_ne_zero (pow_ne_zero 3 Z2_ne_zero)) P8_ne_zero

lemma s2_ne_zero : s2 ≠ 0 := by
  rw [s2_eq]
  exact div_ne_zero (mul_ne_zero Z2_ne_zero (pow_ne_zero 3 Z0_ne_zero)) P8_ne_zero

noncomputable def w0 : K8 := Z1 / Z0
noncomputable def w1 : K8 := Z2 / Z1

lemma w0_pow_seven : w0 ^ 7 = s0 ^ 2 * s1 / s2 ^ 3 := by
  rw [w0, s0_eq, s1_eq, s2_eq]
  have h0 := Z0_ne_zero
  have h1 := Z1_ne_zero
  have h2 := Z2_ne_zero
  have hP := P8_ne_zero
  field_simp [h0, h1, h2, hP]

lemma w1_eq : w1 = w0 ^ 2 * (s2 / s0) := by
  rw [w0, w1, s0_eq, s2_eq]
  have h0 := Z0_ne_zero
  have h1 := Z1_ne_zero
  have h2 := Z2_ne_zero
  have hP := P8_ne_zero
  field_simp [h0, h1, h2, hP]

lemma Z_lin_x : Z0 + Z1 + Z2 = x8 := by
  have h2 := two_eq_zero_K8
  rw [Z0, Z1, Z2]
  grind

lemma Z_lin_one : alpha * Z0 + alpha ^ 2 * Z1 + (alpha ^ 2 + alpha) * Z2 = 1 := by
  have h2 := two_eq_zero_K8
  have ha := alpha_cube
  rw [Z0, Z1, Z2]
  grind

lemma Z_lin_y : alpha ^ 2 * Z0 + (alpha ^ 2 + alpha) * Z1 + alpha * Z2 = y8 := by
  have h2 := two_eq_zero_K8
  have ha := alpha_cube
  rw [Z0, Z1, Z2]
  grind

/-! ### Part 6: Degree comparison in the tower `EField ≤ FixField ≤ FF ≤ K8` -/

lemma finite_zpowers_sigma : Finite (Subgroup.zpowers sigma) := by
  refine Finite.of_surjective
    (fun i : Fin 7 => (⟨sigma ^ i.val, Subgroup.mem_zpowers_iff.mpr ⟨i.val, by simp⟩⟩ :
      Subgroup.zpowers sigma)) ?_
  rintro ⟨_, ⟨k, rfl⟩⟩
  refine ⟨⟨(k % 7).toNat, by omega⟩, ?_⟩
  apply Subtype.ext
  change sigma ^ (k % 7).toNat = sigma ^ k
  have hmod : sigma ^ k = sigma ^ (k % 7) := by
    have hk : k = 7 * (k / 7) + k % 7 := by omega
    conv_lhs => rw [hk, zpow_add, zpow_mul]
    have h7 : sigma ^ (7 : ℤ) = 1 := by exact_mod_cast sigma_pow_seven
    rw [h7, one_zpow, one_mul]
  have hnn : 0 ≤ k % 7 := Int.emod_nonneg k (by omega)
  rw [hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]

lemma finrank_FixField_FF : Module.finrank FixField FF = 7 := by
  have : Finite (Subgroup.zpowers sigma) := finite_zpowers_sigma
  have : Fintype (Subgroup.zpowers sigma) := Fintype.ofFinite (Subgroup.zpowers sigma)
  have : FaithfulSMul (Subgroup.zpowers sigma) FF :=
    ⟨fun h => Subtype.ext (AlgEquiv.ext h)⟩
  have h1 : Module.finrank (FixedPoints.subfield (Subgroup.zpowers sigma) FF) FF = 7 := by
    rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_sigma]
  exact h1

lemma finrank_mul_tower (A B C : Type*) [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [FiniteDimensional A B] [FiniteDimensional B C] :
    Module.finrank A B * Module.finrank B C = Module.finrank A C :=
  Module.finrank_mul_finrank A B C

lemma finite_left_tower (A B C : Type*) [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [FiniteDimensional A C] :
    FiniteDimensional A B :=
  Module.Finite.left A B C

lemma surj_of_finrank_eq_one (A B : Type*) [Field A] [Field B] [Algebra A B]
    [FiniteDimensional A B] (h : Module.finrank A B = 1) :
    Function.Surjective (algebraMap A B) := by
  have hrange : LinearMap.range (Algebra.linearMap A B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (algebraMap A B).injective, Module.finrank_self, h]
  exact LinearMap.range_eq_top.mp hrange

lemma finrank_EField_K8_le : FiniteDimensional EField K8 ∧ Module.finrank EField K8 ≤ 21 := by
  let L : IntermediateField EField K8 := IntermediateField.adjoin EField {alpha}
  have halpha_int : IsIntegral EField alpha := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.X + 1, ?_, ?_⟩
    · rw [add_assoc]
      refine (Polynomial.monic_X_pow 3).add_of_left ?_
      rw [Polynomial.degree_X_pow]
      calc (Polynomial.X + 1 : Polynomial EField).degree
          ≤ max (Polynomial.X : Polynomial EField).degree (1 : Polynomial EField).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := by simp [Polynomial.degree_X, Polynomial.degree_one]
        _ < (3 : WithBot ℕ) := by decide
    · have h0 : alpha ^ 3 + alpha + 1 = 0 := by
        have h2 := two_eq_zero_K8
        linear_combination alpha_cube + h2 * alpha + h2
      simpa using h0
  have hL_fin : FiniteDimensional EField L := IntermediateField.adjoin.finiteDimensional halpha_int
  have hL_deg : Module.finrank EField L ≤ 3 := by
    rw [IntermediateField.adjoin.finrank halpha_int]
    let p : Polynomial EField := Polynomial.X ^ 3 + Polynomial.X + 1
    have hp_ne : p ≠ 0 := by
      intro hp0
      have := congrArg (fun f : Polynomial EField => f.coeff 0) hp0
      simp [p] at this
    have hp_eval : Polynomial.aeval alpha p = 0 := by
      have h0 : alpha ^ 3 + alpha + 1 = 0 := by
        have h2 := two_eq_zero_K8
        linear_combination alpha_cube + h2 * alpha + h2
      simpa [p] using h0
    have hdvd := minpoly.dvd EField alpha hp_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp_ne
    have hp_deg : p.natDegree ≤ 3 := by
      unfold p
      calc (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial EField).natDegree
          ≤ max (Polynomial.X ^ 3 + Polynomial.X : Polynomial EField).natDegree
              (1 : Polynomial EField).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max (max (Polynomial.X ^ 3 : Polynomial EField).natDegree
              (Polynomial.X : Polynomial EField).natDegree) 0 := by
            gcongr
            · exact Polynomial.natDegree_add_le _ _
            · simp
        _ ≤ 3 := by simp
    exact hle.trans hp_deg
  have halpha_mem : alpha ∈ L := IntermediateField.mem_adjoin_simple_self EField alpha
  have hu_mem : u8 ∈ L := by
    have huE : genU ∈ EField := IntermediateField.subset_adjoin Ground (Set.range gens) ⟨0, rfl⟩
    change (algebraMap EField K8 ⟨genU, huE⟩) ∈ L
    exact L.algebraMap_mem ⟨genU, huE⟩
  have hv_mem : v8 ∈ L := by
    have hvE : genV ∈ EField := IntermediateField.subset_adjoin Ground (Set.range gens) ⟨1, rfl⟩
    change (algebraMap EField K8 ⟨genV, hvE⟩) ∈ L
    exact L.algebraMap_mem ⟨genV, hvE⟩
  have hs0_mem : s0 ∈ L := by
    rw [s0]
    exact L.add_mem (L.add_mem L.one_mem (L.mul_mem halpha_mem hu_mem))
      (L.mul_mem (L.pow_mem halpha_mem 2) hv_mem)
  have hs1_mem : s1 ∈ L := by
    rw [s1]
    exact L.add_mem (L.add_mem L.one_mem (L.mul_mem (L.pow_mem halpha_mem 2) hu_mem))
      (L.mul_mem (L.add_mem (L.pow_mem halpha_mem 2) halpha_mem) hv_mem)
  have hs2_mem : s2 ∈ L := by
    rw [s2]
    exact L.add_mem (L.add_mem L.one_mem
      (L.mul_mem (L.add_mem (L.pow_mem halpha_mem 2) halpha_mem) hu_mem))
      (L.mul_mem halpha_mem hv_mem)
  let c_mem : s0 ^ 2 * s1 / s2 ^ 3 ∈ L :=
    L.div_mem (L.mul_mem (L.pow_mem hs0_mem 2) hs1_mem) (L.pow_mem hs2_mem 3)
  let cL : L := ⟨s0 ^ 2 * s1 / s2 ^ 3, c_mem⟩
  let M : IntermediateField L K8 := IntermediateField.adjoin L {w0}
  have hw0_int : IsIntegral L w0 := by
    refine ⟨Polynomial.X ^ 7 - Polynomial.C cL, ?_, ?_⟩
    · refine (Polynomial.monic_X_pow 7).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      exact w0_pow_seven
  have hM_fin : FiniteDimensional L M := IntermediateField.adjoin.finiteDimensional hw0_int
  have hM_deg : Module.finrank L M ≤ 7 := by
    rw [IntermediateField.adjoin.finrank hw0_int]
    let p : Polynomial L := Polynomial.X ^ 7 - Polynomial.C cL
    have hp_monic : p.Monic := by
      refine (Polynomial.monic_X_pow 7).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    have hp_eval : Polynomial.aeval w0 p = 0 := by
      simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      exact w0_pow_seven
    have hdvd := minpoly.dvd L w0 hp_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
    have hp_deg : p.natDegree ≤ 7 := by
      unfold p
      calc (Polynomial.X ^ 7 - Polynomial.C cL).natDegree
          ≤ max (Polynomial.X ^ 7 : Polynomial L).natDegree (Polynomial.C cL).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 7 := by simp
    exact hle.trans hp_deg
  have hM_top : M = ⊤ := by
    have halphaM : alpha ∈ M := M.algebraMap_mem ⟨alpha, halpha_mem⟩
    have hw0M : w0 ∈ M := IntermediateField.mem_adjoin_simple_self L w0
    have hs2s0M : s2 / s0 ∈ M := M.algebraMap_mem ⟨s2 / s0, L.div_mem hs2_mem hs0_mem⟩
    have hw1M : w1 ∈ M := by
      rw [w1_eq]
      exact M.mul_mem (pow_mem hw0M 2) hs2s0M
    have hden : Z0 * (alpha + alpha ^ 2 * w0 + (alpha ^ 2 + alpha) * (w0 * w1)) = 1 := by
      have hZ1 : w0 * Z0 = Z1 := div_mul_cancel₀ Z1 Z0_ne_zero
      have hZ2 : w0 * w1 * Z0 = Z2 := by
        rw [w0, w1]
        field_simp [Z0_ne_zero, Z1_ne_zero]
      calc Z0 * (alpha + alpha ^ 2 * w0 + (alpha ^ 2 + alpha) * (w0 * w1))
          = alpha * Z0 + alpha ^ 2 * (w0 * Z0) + (alpha ^ 2 + alpha) * (w0 * w1 * Z0) := by ring
        _ = alpha * Z0 + alpha ^ 2 * Z1 + (alpha ^ 2 + alpha) * Z2 := by rw [hZ1, hZ2]
        _ = 1 := Z_lin_one
    have hZ0M : Z0 ∈ M := by
      have hinv : Z0 = (alpha + alpha ^ 2 * w0 + (alpha ^ 2 + alpha) * (w0 * w1))⁻¹ :=
        eq_inv_of_mul_eq_one_left hden
      rw [hinv]
      exact M.inv_mem (M.add_mem
        (M.add_mem halphaM (M.mul_mem (pow_mem halphaM 2) hw0M))
        (M.mul_mem (M.add_mem (pow_mem halphaM 2) halphaM) (M.mul_mem hw0M hw1M)))
    have hZ1M : Z1 ∈ M := by
      have : Z1 = w0 * Z0 := (div_mul_cancel₀ Z1 Z0_ne_zero).symm
      rw [this]
      exact M.mul_mem hw0M hZ0M
    have hZ2M : Z2 ∈ M := by
      have : Z2 = w1 * Z1 := (div_mul_cancel₀ Z2 Z1_ne_zero).symm
      rw [this]
      exact M.mul_mem hw1M hZ1M
    have hxM : x8 ∈ M := by
      rw [← Z_lin_x]
      exact M.add_mem (M.add_mem hZ0M hZ1M) hZ2M
    have hyM : y8 ∈ M := by
      rw [← Z_lin_y]
      exact M.add_mem
        (M.add_mem (M.mul_mem (pow_mem halphaM 2) hZ0M)
          (M.mul_mem (M.add_mem (pow_mem halphaM 2) halphaM) hZ1M))
        (M.mul_mem halphaM hZ2M)
    have hFF_mem : ∀ z : FF, toK8 z ∈ M := by
      intro z
      obtain ⟨⟨p, ⟨q, hq⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Poly) z
      have hq0 : algebraMap Poly FF q ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero hq ((IsFractionRing.injective Poly FF) (by simpa using h0))
      have hz_eq : z = algebraMap Poly FF p / algebraMap Poly FF q :=
        eq_div_of_mul_eq hq0 hz
      rw [hz_eq, map_div₀]
      have hpoly_mem : ∀ r : Poly, toK8 (algebraMap Poly FF r) ∈ M := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c =>
          have : toK8 (algebraMap Poly FF (MvPolynomial.C c)) = algebraMap Ground K8 c := rfl
          rw [this]
          exact M.algebraMap_mem (algebraMap Ground L c)
        | add r1 r2 h1 h2 =>
          rw [map_add, map_add]
          exact M.add_mem h1 h2
        | mul_X r i hr =>
          rw [map_mul, map_mul]
          refine M.mul_mem hr ?_
          fin_cases i
          · exact hxM
          · exact hyM
      exact M.div_mem (hpoly_mem p) (hpoly_mem q)
    have hmem_all : ∀ z : K8, z ∈ M := by
      intro z
      induction z using AdjoinRoot.induction_on with
      | ih p =>
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 =>
          rw [map_add]
          exact M.add_mem h1 h2
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X]
          exact M.mul_mem (hFF_mem a) (pow_mem halphaM n)
    rw [eq_top_iff]
    exact fun z _ => hmem_all z
  let e : M ≃ₗ[L] K8 :=
    ((IntermediateField.equivOfEq hM_top).trans IntermediateField.topEquiv).toLinearEquiv
  have hLK8_fin : FiniteDimensional L K8 := Module.Finite.equiv e
  have hLK8_deg : Module.finrank L K8 ≤ 7 := by
    rw [← e.finrank_eq]
    exact hM_deg
  have hEK8_fin : FiniteDimensional EField K8 := Module.Finite.trans L K8
  refine ⟨hEK8_fin, ?_⟩
  rw [← finrank_mul_tower EField L K8]
  calc Module.finrank EField L * Module.finrank L K8 ≤ 3 * 7 := Nat.mul_le_mul hL_deg hLK8_deg
    _ = 21 := by norm_num

set_option synthInstance.maxHeartbeats 80000 in
lemma EField_eq_FixField : EField = FixField := by
  have ⟨hEK8_fin, hEK8_deg⟩ := finrank_EField_K8_le
  have hFix_FF : Module.finrank FixField FF = 7 := finrank_FixField_FF
  have hFix_FF_fin : FiniteDimensional FixField FF :=
    Module.finite_of_finrank_pos (by rw [hFix_FF]; omega)
  have hFF_K8_fin : FiniteDimensional FF K8 :=
    Module.finite_of_finrank_pos (by rw [K8_finrank]; omega)
  have hFix_K8 : Module.finrank FixField K8 = 21 := by
    rw [← finrank_mul_tower FixField FF K8, hFix_FF, K8_finrank]
  let inc : EField →ₐ[Ground] FixField := IntermediateField.inclusion EField_le_FixField
  let _ : Algebra EField FixField := inc.toAlgebra
  let _ : Module EField FixField := Algebra.toModule
  have : IsScalarTower EField FixField FF := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower EField FixField K8 := IsScalarTower.of_algebraMap_eq' rfl
  have hE_Fix_fin : FiniteDimensional EField FixField :=
    finite_left_tower EField FixField K8
  have hFix_K8_fin : FiniteDimensional FixField K8 :=
    Module.finite_of_finrank_pos (by rw [hFix_K8]; omega)
  have hmul : Module.finrank EField FixField * Module.finrank FixField K8 =
      Module.finrank EField K8 := finrank_mul_tower EField FixField K8
  rw [hFix_K8] at hmul
  have hpos : 0 < Module.finrank EField FixField := Module.finrank_pos
  have hE_Fix_one : Module.finrank EField FixField = 1 := by omega
  apply le_antisymm EField_le_FixField
  intro z hz
  have hsurj : Function.Surjective (algebraMap EField FixField) :=
    surj_of_finrank_eq_one EField FixField hE_Fix_one
  obtain ⟨⟨w, hw⟩, hweq⟩ := hsurj ⟨z, hz⟩
  have : w = z := congrArg Subtype.val hweq
  rwa [← this]

/-! ### Part 7: Algebraic independence of `gens = ![genU, genV]` -/

lemma gens_algebraicIndependent : AlgebraicIndependent Ground gens := by
  have hFix_FF : Module.finrank FixField FF = 7 := finrank_FixField_FF
  have hE_FF_fin : FiniteDimensional EField FF := by
    rw [EField_eq_FixField]
    exact Module.finite_of_finrank_pos (by rw [hFix_FF]; omega)
  have : Algebra.IsAlgebraic EField FF := Algebra.IsAlgebraic.of_finite EField FF
  let A : Subalgebra Ground FF := Algebra.adjoin Ground (Set.range gens)
  have hA_le_E : A ≤ EField.toSubalgebra :=
    Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin Ground (Set.range gens))
  let _ : Algebra A EField := (Subalgebra.inclusion hA_le_E).toAlgebra
  have : IsScalarTower A EField FF := IsScalarTower.of_algebraMap_eq' rfl
  have hA_E_alg : Algebra.IsAlgebraic A EField := by
    let Ffrac : IntermediateField Ground FF :=
      { carrier := {z : FF | ∃ a b : A, (b : FF) ≠ 0 ∧ z = (a : FF) / (b : FF)}
        mul_mem' := by
          rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
          exact ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, by push_cast; ring⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
          refine ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
          push_cast
          field_simp [hb1, hb2]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : (a : FF) = 0
          · refine ⟨0, 1, one_ne_zero, ?_⟩
            simp [ha]
          · exact ⟨b, a, ha, by simp⟩
        algebraMap_mem' := fun c => ⟨algebraMap Ground A c, 1, one_ne_zero, by simp⟩ }
    have hE_le : EField ≤ Ffrac := by
      rw [EField, IntermediateField.adjoin_le_iff]
      intro z hz
      exact ⟨⟨z, Algebra.subset_adjoin hz⟩, 1, one_ne_zero, by simp⟩
    constructor
    intro ⟨z, hz⟩
    obtain ⟨a, b, hb, hzeq⟩ := hE_le hz
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : Polynomial A => f.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_one,
        Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at this
      exact hb (congrArg Subtype.val this)
    · apply Subtype.ext
      rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      change (b : FF) * z - (a : FF) = 0
      rw [hzeq, mul_div_cancel₀ _ hb, sub_self]
  have : Algebra.IsAlgebraic A FF := Algebra.IsAlgebraic.trans A EField FF
  have htrdeg_FF : Algebra.trdeg Ground FF = 2 := by
    have h1 : Algebra.trdeg Ground Poly = 2 := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    have h2 : Algebra.IsAlgebraic Poly FF := by
      constructor
      intro z
      obtain ⟨⟨p, ⟨q, hq⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors Poly) z
      refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, ?_⟩
      · intro h0
        have := congrArg (fun f : Polynomial Poly => f.coeff 1) h0
        simp [nonZeroDivisors.ne_zero hq] at this
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, sub_eq_zero]
        rw [mul_comm]
        exact hz
    have h3 := trdeg_add_eq (A := FF) Ground Poly
    rw [trdeg_eq_zero_iff.mpr h2, add_zero, h1] at h3
    exact h3.symm
  have htb : IsTranscendenceBasis Ground gens :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ground gens (by
      rw [htrdeg_FF]
      simp)
  exact htb.1

end OMA.P_mo_443889

theorem OMA.solution : type_of% @OMA.S_mo_443889.main := by
  refine ⟨OMA.P_mo_443889.sigma, OMA.P_mo_443889.orderOf_sigma, ?_,
    OMA.P_mo_443889.not_realizes_ground, OMA.P_mo_443889.not_realizes_int⟩
  exact ⟨OMA.P_mo_443889.gens, OMA.P_mo_443889.gens_algebraicIndependent,
    OMA.P_mo_443889.EField_eq_FixField.symm⟩
