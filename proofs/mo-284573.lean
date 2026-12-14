import OMAStatements.S_mo_284573

namespace OMA.X_mo_284573

open OMA.S_mo_284573
open scoped Polynomial

noncomputable section

def rootTwo : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

theorem rootTwo_pos : 0 < rootTwo := Real.rpow_pos_of_pos (by norm_num) _

theorem rootTwo_cube : rootTwo ^ (3 : ℕ) = 2 := by
  unfold rootTwo
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem rootTwo_irrational : Irrational rootTwo := by
  unfold rootTwo
  norm_num

def cubic : ℂ := ⟨-rootTwo / 2, Real.sqrt 3 * rootTwo / 2⟩

theorem cubic_im_pos : 0 < cubic.im := by
  change 0 < Real.sqrt 3 * rootTwo / 2
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) rootTwo_pos) (by norm_num)

theorem cubic_cube : cubic ^ (3 : ℕ) = 2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr := rootTwo_cube
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, cubic]
    change _ = 2
    linear_combination (3 / 8 * rootTwo ^ 3) * hs + hr
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, cubic]
    change _ = 0
    linear_combination (-1 / 8 * Real.sqrt 3 * rootTwo ^ 3) * hs

theorem cubic_normSq : Complex.normSq cubic = rootTwo ^ 2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_apply]
  change (-rootTwo / 2) * (-rootTwo / 2) +
    (Real.sqrt 3 * rootTwo / 2) * (Real.sqrt 3 * rootTwo / 2) = rootTwo ^ 2
  linear_combination (rootTwo ^ 2 / 4) * hs

theorem cubic_normSq_irrational : Irrational (Complex.normSq cubic) := by
  intro h
  obtain ⟨q, he⟩ := h
  apply rootTwo_irrational
  refine ⟨q ^ 2 / 2, ?_⟩
  rw [cubic_normSq] at he
  push_cast
  change (q : ℝ) ^ 2 / 2 = rootTwo
  rw [he]
  have hr := rootTwo_cube
  linear_combination (rootTwo / 2) * hr

open IntermediateField in
theorem cubic_degree : Module.finrank ℚ ℚ⟮cubic⟯ = 3 := by
  let p : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 2
  have hp : Irreducible p := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro q hq
    apply rootTwo_irrational
    refine ⟨q, ?_⟩
    have hq' : (q : ℝ) ^ (3 : ℕ) = 2 := by exact_mod_cast hq
    have he := hq'.trans rootTwo_cube.symm
    exact Odd.pow_injective (by decide : Odd 3) he
  have hroot : Polynomial.aeval cubic p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [cubic_cube]
    norm_num
  have hpmonic : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hm := (minpoly.eq_of_irreducible_of_monic hp hroot hpmonic).symm
  have hint : IsIntegral ℚ cubic := ⟨p, hpmonic, hroot⟩
  rw [IntermediateField.adjoin.finrank hint, hm]
  exact Polynomial.natDegree_X_pow_sub_C

open IntermediateField in
theorem real_member_cubic_is_rational (x : ℝ) (hx : (x : ℂ) ∈ ℚ⟮cubic⟯) :
    ∃ q : ℚ, (q : ℝ) = x := by
  let A := ℚ⟮(x : ℂ)⟯
  let B := ℚ⟮cubic⟯
  let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
  have hAB : A ≤ B := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have hAR : A ≤ R := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
  have _ : FiniteDimensional ℚ B := Module.finite_of_finrank_pos (by
    change 0 < Module.finrank ℚ ℚ⟮cubic⟯
    rw [cubic_degree]
    decide)
  have hdiv := finrank_dvd_of_le_right hAB
  change Module.finrank ℚ A ∣ Module.finrank ℚ ℚ⟮cubic⟯ at hdiv
  rw [cubic_degree] at hdiv
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
  · have hbot : A = ⊥ := finrank_eq_one_iff.mp h
    have hmem : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
      hbot ▸ mem_adjoin_simple_self ℚ (x : ℂ)
    obtain ⟨q, hq⟩ := mem_bot.mp hmem
    change (q : ℂ) = (x : ℂ) at hq
    exact ⟨q, by simpa using congrArg Complex.re hq⟩
  · have hBA : A = B := eq_of_le_of_finrank_le hAB (by
      change Module.finrank ℚ ℚ⟮cubic⟯ ≤ Module.finrank ℚ A
      rw [cubic_degree, h])
    have hm : cubic ∈ R := hAR (hBA.symm ▸ mem_adjoin_simple_self ℚ cubic)
    obtain ⟨z, hz⟩ := hm
    have hi : cubic.im = 0 := by
      rw [← hz]
      rfl
    exact (cubic_im_pos.ne' hi).elim

end

end OMA.X_mo_284573

namespace OMA.X_mo_284573

open OMA.S_mo_284573
open UpperHalfPlane MatrixGroups Matrix Matrix.SpecialLinearGroup
open CongruenceSubgroup
open scoped MatrixGroups Pointwise ModularGroup ModularForm

noncomputable section

private def affine (a b : ℚ) (ha : a ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by simpa [Matrix.det_fin_two])

private def stretch : GL (Fin 2) ℚ := affine 2 0 (by norm_num)
private def quarter : GL (Fin 2) ℚ := affine 1 (1 / 4) one_ne_zero
private def threeQuarter : GL (Fin 2) ℚ := affine 1 (3 / 4) one_ne_zero

private abbrev realMatrix (g : GL (Fin 2) ℚ) := g.map (Rat.castHom ℝ)

private def levelOf (g : GL (Fin 2) ℚ) : Subgroup SLZ :=
  conjGL ⊤ (realMatrix g)

private def level : Subgroup SLZ :=
  levelOf stretch ⊓ (levelOf quarter ⊓ levelOf threeQuarter)

private theorem Gamma_le_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma N ≤ Gamma M := by
  intro A hA
  rw [Gamma_mem'] at hA ⊢
  ext i j
  have hi := congrArg (fun B : SL(2, ZMod N) ↦ B i j) hA
  have hh := congrArg (ZMod.castHom h (ZMod M)) hi
  simpa only [SL_reduction_mod_hom_val, map_intCast,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, apply_ite, map_zero, map_one] using hh

private theorem congruence_inf {Γ Φ : Subgroup SLZ} (hΓ : Congruence Γ) (hΦ : Congruence Φ) :
    Congruence (Γ ⊓ Φ) := by
  obtain ⟨M, hM, hMΓ⟩ := hΓ
  obtain ⟨N, hN, hNΦ⟩ := hΦ
  exact ⟨M * N, mul_ne_zero hM hN,
    le_inf ((Gamma_le_of_dvd (dvd_mul_right M N)).trans hMΓ)
      ((Gamma_le_of_dvd (dvd_mul_left N M)).trans hNΦ)⟩

private theorem level_congruence : Congruence level :=
  congruence_inf (conj stretch) (congruence_inf (conj quarter) (conj threeQuarter))
where
  conj (g : GL (Fin 2) ℚ) : Congruence (levelOf g) :=
    IsCongruenceSubgroup.conjGL ⟨1, one_ne_zero, le_top⟩ g

local instance : level.FiniteIndex := IsCongruenceSubgroup.finiteIndex level_congruence

private theorem affine_coe (a b : ℚ) (ha : a ≠ 0) :
    ((realMatrix (affine a b ha) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(a : ℝ), (b : ℝ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realMatrix, affine, Matrix.GeneralLinearGroup.map]

private theorem T_mem_affine (d : ℕ) (hd : d ≠ 0) (b : ℚ) :
    ModularGroup.T ∈ levelOf (affine d b (by exact_mod_cast hd)) := by
  rw [levelOf, mem_conjGL]
  refine ⟨ModularGroup.T ^ (d : ℤ), Subgroup.mem_top _, ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  change (↑(mapGL ℝ (ModularGroup.T ^ (d : ℤ))) : Matrix (Fin 2) (Fin 2) ℝ) *
    (↑(realMatrix (affine d b (by exact_mod_cast hd))) : Matrix (Fin 2) (Fin 2) ℝ) =
    (↑(realMatrix (affine d b (by exact_mod_cast hd))) : Matrix (Fin 2) (Fin 2) ℝ) *
      (↑(mapGL ℝ ModularGroup.T) : Matrix (Fin 2) (Fin 2) ℝ)
  have ht (e : ℤ) :
      (↑(mapGL ℝ (ModularGroup.T ^ e)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (e : ℝ); 0, 1] := by
    rw [mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have ht1 := ht 1
  simp only [zpow_one, Int.cast_one] at ht1
  rw [ht, ht1, affine_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem level_period : (1 : ℝ) ∈ (realLevel level).strictPeriods := by
  have hT : ModularGroup.T ∈ level :=
    ⟨T_mem_affine 2 (by decide) 0,
      T_mem_affine 1 (by decide) (1 / 4), T_mem_affine 1 (by decide) (3 / 4)⟩
  exact (Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT).symm ▸
    AddSubgroup.mem_zmultiples (1 : ℝ)

private def restrictForm {Γ Φ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ ≤ Φ) (f : CuspForm Φ k) : CuspForm Γ k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (h hg)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

private def delta : CuspForm (realLevel level) 12 :=
  restrictForm (by
    rw [show 𝒮ℒ = (⊤ : Subgroup SLZ).map (mapGL ℝ) from MonoidHom.range_eq_map _]
    exact Subgroup.map_mono le_top) CuspForm.discriminant

private def moved (g : GL (Fin 2) ℚ) (hg : level ≤ levelOf g) :
    CuspForm (realLevel level) 12 :=
  restrictForm (by
    rw [show 𝒮ℒ = (⊤ : Subgroup SLZ).map (mapGL ℝ) from MonoidHom.range_eq_map _]
    exact Subgroup.map_le_iff_le_comap.mpr hg)
    (CuspForm.translate CuspForm.discriminant (realMatrix g))

private def old : CuspForm (realLevel level) 12 := moved stretch inf_le_left
private def movedOne : CuspForm (realLevel level) 12 := moved quarter (inf_le_right.trans inf_le_left)
private def movedThree : CuspForm (realLevel level) 12 :=
  moved threeQuarter (inf_le_right.trans inf_le_right)
private def twist : CuspForm (realLevel level) 12 :=
  (-Complex.I / 2 : ℂ) • (movedOne - movedThree)

private theorem affine_apply (a b : ℚ) (ha : 0 < a) (z : ℍ) :
    ((realMatrix (affine a b ha.ne') • z : ℍ) : ℂ) = (a : ℂ) * z + (b : ℂ) := by
  let g := realMatrix (affine a b ha.ne')
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℝ) = _ := affine_coe a b ha.ne'
  have hdet : (g.det : ℝ) = a := by
    change (g : Matrix (Fin 2) (Fin 2) ℝ).det = _
    rw [hmat]
    simp [Matrix.det_fin_two]
  have hpos : 0 < (g.det : ℝ) := by rw [hdet]; exact_mod_cast ha
  change (↑(g • z) : ℂ) = _
  rw [UpperHalfPlane.coe_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmat, UpperHalfPlane.σ, if_pos hpos]
  simp

private theorem moved_apply (a b : ℚ) (ha : 0 < a) (hg : level ≤ levelOf (affine a b ha.ne'))
    (z : ℍ) :
    moved (affine a b ha.ne') hg z =
      (a : ℂ) ^ (11 : ℕ) * CuspForm.discriminant (realMatrix (affine a b ha.ne') • z) := by
  let g := realMatrix (affine a b ha.ne')
  have hmat : (g : Matrix (Fin 2) (Fin 2) ℝ) = _ := affine_coe a b ha.ne'
  have hdet : (g.det : ℝ) = a := by
    change (g : Matrix (Fin 2) (Fin 2) ℝ).det = _
    rw [hmat]
    simp [Matrix.det_fin_two]
  have hpos : 0 < (g.det : ℝ) := by rw [hdet]; exact_mod_cast ha
  change ((⇑CuspForm.discriminant ∣[(12 : ℤ)] g) z) = _
  rw [ModularForm.slash_apply]
  have hd : UpperHalfPlane.denom g z = 1 := by
    simp [UpperHalfPlane.denom, hmat]
  rw [hd, _root_.one_zpow, mul_one, abs_of_pos hpos]
  simp [UpperHalfPlane.σ, hdet, ha, mul_comm, g]

end

end OMA.X_mo_284573

namespace OMA.X_mo_284573

open OMA.S_mo_284573
open UpperHalfPlane MatrixGroups Complex EisensteinSeries ModularForm
open scoped ArithmeticFunction ComplexConjugate

noncomputable section

private abbrev q (z : ℍ) := Function.Periodic.qParam (1 : ℝ) (z : ℂ)

private theorem q_affine_two (z : ℍ) : q (realMatrix stretch • z) = (q z) ^ (2 : ℕ) := by
  unfold q Function.Periodic.qParam
  rw [show stretch = affine 2 0 (by norm_num) from rfl,
    affine_apply 2 0 (by norm_num), ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem q_affine_quarter (z : ℍ) : q (realMatrix quarter • z) = Complex.I * q z := by
  unfold q Function.Periodic.qParam
  rw [show quarter = affine 1 (1 / 4) one_ne_zero from rfl, affine_apply 1 (1 / 4) zero_lt_one]
  push_cast
  rw [show (2 * ↑Real.pi * Complex.I * (1 * ↑z + 1 / 4) / 1 : ℂ) =
    ↑Real.pi / 2 * Complex.I + 2 * ↑Real.pi * Complex.I * ↑z / 1 by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]

private theorem q_affine_threeQuarter (z : ℍ) : q (realMatrix threeQuarter • z) = -Complex.I * q z := by
  unfold q Function.Periodic.qParam
  rw [show threeQuarter = affine 1 (3 / 4) one_ne_zero from rfl,
    affine_apply 1 (3 / 4) zero_lt_one]
  push_cast
  rw [show (2 * ↑Real.pi * Complex.I * (1 * ↑z + 3 / 4) / 1 : ℂ) =
    -↑Real.pi / 2 * Complex.I + 2 * ↑Real.pi * Complex.I + 2 * ↑Real.pi * Complex.I * ↑z / 1 by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
    Complex.exp_two_pi_mul_I, mul_one]

local instance : (realLevel level).IsArithmetic :=
  Subgroup.isArithmetic_iff_finiteIndex.mpr (CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex level_congruence)

private def coeffDelta (n : ℕ) : ℂ := (qExpansion 1 CuspForm.discriminant).coeff n

private theorem sum_delta (z : ℍ) :
    HasSum (fun n : ℕ ↦ coeffDelta n * q z ^ n) (CuspForm.discriminant z) :=
  ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

private def evenIndex (n : ℕ) : ℕ := 2 * n
private theorem evenIndex_injective : Function.Injective evenIndex := by
  intro x y h
  unfold evenIndex at h
  omega

private def coeffOld : ℕ → ℂ :=
  Function.extend evenIndex (fun n ↦ (2 : ℂ)^11 * coeffDelta n) 0

private theorem coeffOld_eq (n : ℕ) : (qExpansion 1 old).coeff n = coeffOld n := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos level_period
  intro z
  apply (evenIndex_injective.hasSum_iff ?_).mp
  · have hz := (sum_delta (realMatrix stretch • z)).mul_left ((2 : ℂ)^11)
    rw [q_affine_two] at hz
    refine (show old z = _ from moved_apply 2 0 (by norm_num) inf_le_left z) ▸ ?_
    refine hz.congr_fun fun m ↦ ?_
    have hm : coeffOld (evenIndex m) = (2 : ℂ)^11 * coeffDelta m :=
      evenIndex_injective.extend_apply _ _ _
    change (coeffOld (evenIndex m) * q z ^ evenIndex m) = _
    rw [hm]
    simp [evenIndex, pow_mul, mul_assoc]
  · intro j hj
    rw [coeffOld, Function.extend_apply' _ _ _ hj]
    simp

private def character : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem character_quadratic : character.IsQuadratic :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)

private theorem character_nontrivial : character ≠ 1 := by
  intro h
  let u : (ZMod 4)ˣ := ⟨3, 3, by decide, by decide⟩
  have he := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ u) h
  rw [MulChar.one_apply_coe] at he
  norm_num [character, show ZMod.χ₄ (u : ZMod 4) = -1 by decide] at he

private theorem character_zero_even (n : ℕ) : character (evenIndex n : ZMod 4) = 0 := by
  rw [character, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
  simp [evenIndex]

private theorem character_eq_powers (n : ℕ) :
    character (n : ZMod 4) = (-Complex.I / 2) * (Complex.I ^ n - (-Complex.I) ^ n) := by
  have hI : Complex.I ^ (4 : ℕ) = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, I_sq]; norm_num
  have hnI : (-Complex.I) ^ (4 : ℕ) = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    simpa only [neg_sq, I_sq] using (by norm_num : (-1 : ℂ)^2 = 1)
  have hreduce (a : ℂ) (ha : a ^ (4 : ℕ) = 1) : a ^ n = a ^ (n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, ha, one_pow, mul_one]
  rw [hreduce Complex.I hI, hreduce (-Complex.I) hnI]
  simp only [character, MulChar.ringHomComp_apply, ZMod.χ₄_nat_mod_four n]
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 4 <;>
    norm_num [show ZMod.χ₄ (0 : ZMod 4) = 0 by decide,
      show ZMod.χ₄ (1 : ZMod 4) = 1 by decide,
      show ZMod.χ₄ (2 : ZMod 4) = 0 by decide,
      show ZMod.χ₄ (3 : ZMod 4) = -1 by decide,
      pow_succ, I_sq, mul_assoc] <;>
    ring_nf <;> norm_num [I_sq]

private theorem coeffTwist_eq (n : ℕ) :
    (qExpansion 1 twist).coeff n = character (n : ZMod 4) * coeffDelta n := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun m ↦ character (m : ZMod 4) * coeffDelta m)
    one_pos level_period _ n
  intro z
  have h₁ := sum_delta (realMatrix quarter • z)
  have h₃ := sum_delta (realMatrix threeQuarter • z)
  rw [q_affine_quarter] at h₁
  rw [q_affine_threeQuarter] at h₃
  have ht : twist z = (-Complex.I / 2) * (CuspForm.discriminant (realMatrix quarter • z) -
      CuspForm.discriminant (realMatrix threeQuarter • z)) := by
    have hm₁ := moved_apply 1 (1 / 4) zero_lt_one (inf_le_right.trans inf_le_left) z
    have hm₃ := moved_apply 1 (3 / 4) zero_lt_one (inf_le_right.trans inf_le_right) z
    simp only [Rat.cast_one, one_pow, one_mul] at hm₁ hm₃
    change (-Complex.I / 2) * (movedOne z - movedThree z) = _
    rw [show movedOne z = _ from hm₁, show movedThree z = _ from hm₃]
    rfl
  rw [ht]
  refine ((h₁.sub h₃).mul_left (-Complex.I / 2)).congr_fun fun m ↦ ?_
  simp only [smul_eq_mul, character_eq_powers, mul_pow]
  ring

private theorem coeffDelta_rationalSeries :
    ∃ S : PowerSeries ℚ, PowerSeries.map (algebraMap ℚ ℂ) S = qExpansion 1 CuspForm.discriminant := by
  let SE (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n ↦
    if n = 0 then 1 else -(2 * k / bernoulli k : ℚ) * (ArithmeticFunction.sigma (k - 1) n)
  have hE {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
      PowerSeries.map (algebraMap ℚ ℂ) (SE k) = qExpansion 1 (E hk) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, E_qExpansion_coeff hk hk2]
    split_ifs
    · exact map_one _
    · change ((-(2 * k / bernoulli k : ℚ) * ArithmeticFunction.sigma (k - 1) n : ℚ) : ℂ) = _
      push_cast
      rfl
  let A : ModularForm 𝒮ℒ 12 := E₄.pow 3
  let B : ModularForm 𝒮ℒ 12 := E₆.pow 2
  have hA : (A : ℍ → ℂ) = (⇑E₄) ^ (3 : ℕ) := ModularForm.coe_pow E₄ 3
  have hB : (B : ℍ → ℂ) = (⇑E₆) ^ (2 : ℕ) := ModularForm.coe_pow E₆ 2
  have hfun : (⇑CuspForm.discriminant : ℍ → ℂ) = ((1728 : ℂ)⁻¹ • (⇑A - ⇑B)) := by
    funext z
    rw [hA, hB]
    change discriminant z = (1728 : ℂ)⁻¹ * (E₄ z ^ 3 - E₆ z ^ 2)
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_inv_mul]
  refine ⟨PowerSeries.C (1728 : ℚ)⁻¹ * (SE 4 ^ 3 - SE 6 ^ 2), ?_⟩
  rw [map_mul, map_sub, map_pow, map_pow, PowerSeries.map_C,
    hE (show 3 ≤ 4 by decide) (by decide), hE (show 3 ≤ 6 by decide) (by decide)]
  rw [hfun]
  have hab : AnalyticAt ℂ (cuspFunction 1 (⇑A - ⇑B)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (A - B) one_pos one_mem_strictPeriods_SL
  rw [UpperHalfPlane.qExpansion_smul hab]
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A B]
  rw [show qExpansion 1 A = _ from ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3,
    show qExpansion 1 B = _ from ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₆ 2]
  simp [PowerSeries.smul_eq_C_mul]

end

end OMA.X_mo_284573

namespace OMA.X_mo_284573

open OMA.S_mo_284573
open UpperHalfPlane MeasureTheory Set Filter Matrix.SpecialLinearGroup
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

private theorem fd_finite : volume ModularGroup.fd < ∞ := by
  let s : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let t : Set ℝ := Ioi (1 / 2)
  let w : ℝ → ℝ≥0∞ := fun y ↦ ↑((1 / ‖y‖₊) ^ 2 : NNReal)
  let e := Complex.measurableEquivRealProd
  have hsub : (UpperHalfPlane.coe '' ModularGroup.fd) ⊆ e ⁻¹' (s ×ˢ t) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have hre := hz.2
    change |z.re| ≤ 1 / 2 at hre
    change z.re ∈ s ∧ z.im ∈ t
    exact ⟨abs_le.mp hre, by
      change 1 / 2 < z.im
      by_contra! hz'
      nlinarith [z.im_pos, mul_nonneg z.im_pos.le (show 0 ≤ 1 / 2 - z.im by linarith)]⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (lintegral_mono_set hsub).trans_lt ?_
  change (∫⁻ z in e ⁻¹' (s ×ˢ t), (fun p : ℝ × ℝ ↦ w p.2) (e z)) < ∞
  have heq := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    e.measurableEmbedding (fun p ↦ w p.2) (s ×ˢ t)
  change (∫⁻ z in e ⁻¹' (s ×ˢ t), (fun p : ℝ × ℝ ↦ w p.2) (e z)) =
    _ at heq
  rw [heq]
  change (∫⁻ z in s ×ˢ t, w z.2 ∂(volume.prod volume)) < ∞
  rw [MeasureTheory.setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hf : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) t :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hw : (∫⁻ y in t, w y) < ∞ := by
    rw [show (∫⁻ y in t, w y) = ∫⁻ y in t, ‖y ^ (-2 : ℝ)‖ₑ from ?_]
    exact hf.hasFiniteIntegral
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hp : 0 < y := lt_trans (by norm_num) hy
    change w y = ‖y ^ (-2 : ℝ)‖ₑ
    rw [Real.rpow_neg hp.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [← ofReal_norm]
    dsimp only [w]
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp [Real.nnnorm_of_nonneg hp.le, Real.norm_eq_abs, inv_pow]
  exact ENNReal.mul_lt_top hw (isCompact_Icc.measure_lt_top (μ := volume))

private theorem volume_open_pos {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty) : 0 < volume U := by
  rw [UpperHalfPlane.volume_eq_lintegral, MeasureTheory.setLIntegral_pos_iff (by fun_prop)]
  refine ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU).measure_pos volume
    (hne.image _)).trans_le (measure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h : ‖x.im‖₊ ≠ 0 := by simp [x.im_ne_zero]
  exact ⟨by simpa [Function.mem_support] using pow_ne_zero 2 (one_div_ne_zero h),
    mem_image_of_mem UpperHalfPlane.coe hx⟩

private theorem density_nonneg (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : 0 ≤ density k f z :=
  mul_nonneg (zpow_nonneg z.im_pos.le _) (Complex.normSq_nonneg _)

private theorem density_eq_petersson (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (density k f z : ℂ) = UpperHalfPlane.petersson k f f z := by
  rw [density, UpperHalfPlane.petersson, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.normSq_eq_conj_mul_self, mul_comm]

private theorem continuous_density (k : ℤ) {f : ℍ → ℂ} (hf : Continuous f) :
    Continuous (density k f) := by
  exact (continuous_im.zpow₀ k (fun z ↦ Or.inl z.im_ne_zero)).mul
    (Complex.continuous_normSq.comp hf)

private theorem continuous_sl_smul (g : SLZ) : Continuous fun z : ℍ ↦ g • z :=
  continuous_const_smul (mapGL ℝ g)

private theorem density_integrable {Γ : Subgroup SLZ} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (realLevel Γ) k) (g : SLZ) :
    IntegrableOn (fun z ↦ density k f (g • z)) ModularGroup.fd volume := by
  have : (realLevel Γ).IsArithmetic := Subgroup.isArithmetic_iff_finiteIndex.mpr inferInstance
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k (realLevel Γ) f f
  apply Measure.integrableOn_of_bounded fd_finite.ne
  · exact ((continuous_density k (ModularFormClass.continuous f)).comp
      (continuous_sl_smul g)).aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ ?_
    simpa only [← density_eq_petersson, Complex.norm_real] using hC (g • z)

private theorem vanishes_of_vanishes_on_open {Γ : Subgroup SLZ} {k : ℤ}
    (f : CuspForm (realLevel Γ) k) {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, f z = 0) : f = 0 := by
  have han : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hconv : Convex ℝ upperHalfPlaneSet := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
    have hmin : 0 < min x.im y.im := lt_min hx hy
    calc
      0 < (a + b) * min x.im y.im := mul_pos (hab.symm ▸ zero_lt_one) hmin
      _ ≤ a * x.im + b * y.im := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  obtain ⟨p, hp⟩ := hne
  have hev : f ∘ UpperHalfPlane.ofComplex =ᶠ[𝓝 (p : ℂ)] (0 : ℂ → ℂ) := by
    have hu := (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU).mem_nhds
      (mem_image_of_mem UpperHalfPlane.coe hp)
    filter_upwards [hu] with z hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa using h x hx
  have he := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hconv.isPreconnected p.im_pos hev
  apply DFunLike.ext
  intro z
  specialize he z.im_pos
  change f (UpperHalfPlane.ofComplex (z : ℂ)) = 0 at he
  simpa using he

private theorem nonvanishing_in_fdo {Γ : Subgroup SLZ} {k : ℤ}
    (f : CuspForm (realLevel Γ) k) (hf : f ≠ 0) (g : SLZ) :
    ∃ z ∈ ModularGroup.fdo, f (g • z) ≠ 0 := by
  by_contra! h
  apply hf
  apply vanishes_of_vanishes_on_open f (U := (g • ·) '' ModularGroup.fdo)
  · exact (isOpenMap_smul (mapGL ℝ g)) _ ModularGroup.isOpen_fdo
  · have H : ModularGroup.fdo.Nonempty := by
      rw [← closure_nonempty_iff, ← ModularGroup.fd_eq_closure_fdo]
      exact ⟨UpperHalfPlane.I, ModularGroup.I_mem_fd⟩
    exact H.image _
  · rintro _ ⟨z, hz, rfl⟩
    exact h z hz

private theorem integral_pos {Γ : Subgroup SLZ} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (realLevel Γ) k) (hf : f ≠ 0) (g : SLZ) :
    0 < ∫ z in ModularGroup.fd, density k f (g • z) := by
  let u : ℍ → ℝ := fun z ↦ density k f (g • z)
  have hu : Continuous u :=
    (continuous_density k (ModularFormClass.continuous f)).comp (continuous_sl_smul g)
  have H : (ModularGroup.fdo ∩ {z | 0 < u z}).Nonempty := by
    obtain ⟨z, hz, hne⟩ := nonvanishing_in_fdo f hf g
    exact ⟨z, hz, mul_pos (zpow_pos (g • z).im_pos _) (Complex.normSq_pos.mpr hne)⟩
  have hOpen : IsOpen (ModularGroup.fdo ∩ {z | 0 < u z}) :=
    ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const hu)
  apply (integral_pos_iff_support_of_nonneg (fun z ↦ density_nonneg k f (g • z))
    (density_integrable f g)).mpr
  change 0 < (volume.restrict ModularGroup.fd) (Function.support u)
  rw [Measure.restrict_apply (measurableSet_support hu.measurable)]
  refine (volume_open_pos hOpen H).trans_le (measure_mono ?_)
  intro z hz
  exact ⟨ne_of_gt hz.2, ModularGroup.fdo_subset_fd hz.1⟩

private theorem square_pos {Γ : Subgroup SLZ} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (realLevel Γ) k) (hf : f ≠ 0) : 0 < peterssonSquare Γ k f := by
  classical
  let := Fintype.ofFinite (SLZ ⧸ Γ)
  unfold peterssonSquare
  apply div_pos _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)))
  exact Finset.sum_pos (fun c _ ↦ integral_pos f hf c.out⁻¹) Finset.univ_nonempty

end

end OMA.X_mo_284573

namespace OMA.X_mo_284573

open OMA.S_mo_284573
open UpperHalfPlane MeasureTheory IntermediateField
open scoped BigOperators

noncomputable section

local instance : level.FiniteIndex :=
  CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex level_congruence

private def family (a : ℂ) : CuspForm (realLevel level) 12 := delta + a • old

private theorem coeffDelta_one : coeffDelta 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

private theorem coeffDelta_rational (n : ℕ) : ∃ r : ℚ, (r : ℂ) = coeffDelta n := by
  obtain ⟨S, hS⟩ := coeffDelta_rationalSeries
  refine ⟨S.coeff n, ?_⟩
  exact (PowerSeries.coeff_map _ _ S).symm.trans (congrArg (PowerSeries.coeff n) hS)

private theorem coeffOld_rational (n : ℕ) : ∃ r : ℚ, (r : ℂ) = coeffOld n := by
  by_cases hn : n ∈ Set.range evenIndex
  · obtain ⟨m, rfl⟩ := hn
    obtain ⟨r, hr⟩ := coeffDelta_rational m
    refine ⟨2 ^ 11 * r, ?_⟩
    rw [coeffOld, evenIndex_injective.extend_apply]
    push_cast
    rw [hr]
  · refine ⟨0, ?_⟩
    rw [coeffOld, Function.extend_apply' _ _ _ hn]
    simp

private theorem old_ne : old ≠ 0 := by
  intro h
  have he := coeffOld_eq (evenIndex 1)
  rw [h, show (⇑(0 : CuspForm (realLevel level) 12) : ℍ → ℂ) = 0 from rfl,
    UpperHalfPlane.qExpansion_zero, map_zero, coeffOld,
    evenIndex_injective.extend_apply, coeffDelta_one, mul_one] at he
  norm_num at he

private theorem twist_ne : twist ≠ 0 := by
  intro h
  have he := coeffTwist_eq 1
  rw [h, show (⇑(0 : CuspForm (realLevel level) 12) : ℍ → ℂ) = 0 from rfl,
    UpperHalfPlane.qExpansion_zero, map_zero, coeffDelta_one, Nat.cast_one, map_one, mul_one] at he
  exact one_ne_zero he.symm

private theorem coeffFamily_eq (a : ℂ) (n : ℕ) :
    (qExpansion 1 (family a)).coeff n = coeffDelta n + a * coeffOld n := by
  change (qExpansion 1 ((⇑delta : ℍ → ℂ) + ⇑(a • old))).coeff n = _
  rw [ModularForm.qExpansion_add one_pos level_period delta (a • old),
    show (⇑(a • old) : ℍ → ℂ) = a • ⇑old from rfl,
    ModularForm.qExpansion_smul one_pos level_period a old, map_add,
    PowerSeries.coeff_smul, smul_eq_mul, coeffOld_eq]
  rfl

private theorem family_ne (a : ℂ) : family a ≠ 0 := by
  intro h
  have he := coeffFamily_eq a 1
  have h1 : 1 ∉ Set.range evenIndex := by
    rintro ⟨n, hn⟩
    unfold evenIndex at hn
    omega
  rw [h, show (⇑(0 : CuspForm (realLevel level) 12) : ℍ → ℂ) = 0 from rfl,
    UpperHalfPlane.qExpansion_zero, map_zero, coeffDelta_one, coeffOld,
    Function.extend_apply' _ _ _ h1] at he
  simp at he

private theorem family_twist (a : ℂ) (n : ℕ) :
    (qExpansion 1 twist).coeff n = character (n : ZMod 4) * (qExpansion 1 (family a)).coeff n := by
  rw [coeffTwist_eq, coeffFamily_eq, mul_add]
  by_cases hn : n ∈ Set.range evenIndex
  · obtain ⟨m, rfl⟩ := hn
    simp [character_zero_even]
  · rw [coeffOld, Function.extend_apply' _ _ _ hn]
    simp

private theorem family_field_le (a : ℂ) (E : IntermediateField ℚ ℂ) (ha : a ∈ E) :
    coefficientField 1 (family a) ≤ E := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨n, rfl⟩
  change (qExpansion 1 (family a)).coeff n ∈ E
  rw [coeffFamily_eq]
  obtain ⟨q, hq⟩ := coeffDelta_rational n
  obtain ⟨r, hr⟩ := coeffOld_rational n
  rw [← hq, ← hr]
  exact E.add_mem (E.algebraMap_mem q) (E.mul_mem ha (E.algebraMap_mem r))

private theorem pointwise_parallelogram (a : ℂ) (z : ℍ) :
    density 12 (family a) z + density 12 (family (-a)) z =
      2 * density 12 delta z + (2 * Complex.normSq a) * density 12 old z := by
  have H (x y : ℂ) :
      Complex.normSq (x + y) + Complex.normSq (x + -y) =
        2 * Complex.normSq x + 2 * Complex.normSq y := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  change z.im ^ (12 : ℤ) * Complex.normSq (delta z + a * old z) +
    z.im ^ (12 : ℤ) * Complex.normSq (delta z + (-a) * old z) = _
  rw [neg_mul, ← mul_add, H, Complex.normSq_mul]
  simp only [density]
  ring

private abbrev square (f : CuspForm (realLevel level) 12) := peterssonSquare level 12 f

private theorem family_square (a : ℂ) :
    square (family a) + square (family (-a)) =
      2 * square delta + (2 * Complex.normSq a) * square old := by
  classical
  let := Fintype.ofFinite (SLZ ⧸ level)
  let F (f : CuspForm (realLevel level) 12) (c : SLZ ⧸ level) : ℝ :=
    ∫ z in ModularGroup.fd, density 12 f (c.out⁻¹ • z)
  change (∑ c, F (family a) c) / ↑level.index + (∑ c, F (family (-a)) c) / ↑level.index =
    2 * ((∑ c, F delta c) / ↑level.index) +
      (2 * Complex.normSq a) * ((∑ c, F old c) / ↑level.index)
  rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold F
  let g := c.out⁻¹
  change (∫ z in ModularGroup.fd, density 12 (family a) (g • z)) +
    (∫ z in ModularGroup.fd, density 12 (family (-a)) (g • z)) =
    2 * (∫ z in ModularGroup.fd, density 12 delta (g • z)) +
      (2 * Complex.normSq a) * (∫ z in ModularGroup.fd, density 12 old (g • z))
  rw [← integral_add (density_integrable (family a) g) (density_integrable (family (-a)) g),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((density_integrable delta g).const_mul 2)
      ((density_integrable old g).const_mul (2 * Complex.normSq a))]
  exact congrArg (fun f : ℍ → ℝ ↦ ∫ z in ModularGroup.fd, f z)
    (funext fun z ↦ pointwise_parallelogram a (g • z))

private theorem real_mem_bot (x : ℝ) (hx : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ)) :
    ∃ r : ℚ, (r : ℝ) = x := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx
  change (r : ℂ) = (x : ℂ) at hr
  exact ⟨r, by simpa using congrArg Complex.re hr⟩

theorem counterexample : ¬ (type_of% @OMA.S_mo_284573.main) := by
  intro h
  let A (a : ℂ) := square (family a)
  let B := square old
  let C := square twist
  have hB : 0 < B := square_pos old old_ne
  have hC : 0 < C := square_pos twist twist_ne
  have hfield (a : ℂ) (E : IntermediateField ℚ ℂ) (ha : a ∈ E) :
      (↑(A a / C) : ℂ) ∈ E := by
    have hmem := family_field_le a E ha (h level level level_congruence level_congruence
      12 1 one_pos level_period level_period 4 character character_quadratic character_nontrivial
      (family a) twist (family_ne a) (family_twist a))
    have hi := E.inv_mem hmem
    rwa [← Complex.ofReal_inv, inv_div] at hi
  obtain ⟨r₀, hr₀⟩ := real_mem_bot _ (hfield 0 ⊥ (zero_mem _))
  obtain ⟨r₁, hr₁⟩ := real_mem_bot _ (hfield 1 ⊥ (one_mem _))
  obtain ⟨r₂, hr₂⟩ := real_mem_bot _ (hfield (-1) ⊥ (neg_mem (one_mem _)))
  have hc : cubic ∈ ℚ⟮cubic⟯ := mem_adjoin_simple_self ℚ cubic
  obtain ⟨s₁, hs₁⟩ := real_member_cubic_is_rational _ (hfield cubic _ hc)
  obtain ⟨s₂, hs₂⟩ := real_member_cubic_is_rational _ (hfield (-cubic) _ (neg_mem hc))
  have par (a : ℂ) :
      (A a / C + A (-a) / C) / 2 - A 0 / C = Complex.normSq a * (B / C) := by
    have hp := family_square a
    change A a + A (-a) = 2 * square delta + 2 * Complex.normSq a * B at hp
    have hzero : square delta = A 0 := by simp [A, family]
    rw [hzero] at hp
    rw [← add_div, hp]
    ring
  let r : ℚ := (r₁ + r₂) / 2 - r₀
  have hr : (r : ℝ) = B / C := by
    have he := par 1
    rw [← hr₀, ← hr₁, ← hr₂, Complex.normSq_one, one_mul] at he
    exact_mod_cast he
  have hrne : (r : ℝ) ≠ 0 := hr.trans_ne (div_pos hB hC).ne'
  apply cubic_normSq_irrational
  refine ⟨((s₁ + s₂) / 2 - r₀) / r, ?_⟩
  push_cast
  rw [hs₁, hs₂, hr₀, par cubic, ← hr, mul_div_cancel_right₀ _ hrne]

end

end OMA.X_mo_284573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284573.main) := by
  exact OMA.X_mo_284573.counterexample
