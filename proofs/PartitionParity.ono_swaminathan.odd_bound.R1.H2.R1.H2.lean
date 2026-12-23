import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable

/-! The mod-two Sturm bound on Γ₀(6).
The coset norm gives the complex vanishing bound. Three integral weight-two Eisenstein
combinations, with initial terms of degrees zero, one and two, give integral interpolation
in each even weight.
The cofactor of the norm uses the coset product from Mathlib.NumberTheory.ModularForms.NormTrace,
released under Apache-2.0. -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private def rep : Fin 12 → SL(2, ℤ) := ![
  ⟨!![0, -1; 1, 0], by decide⟩,
  ⟨!![1, 0; 0, 1], by decide⟩,
  ⟨!![1, -1; 1, 0], by decide⟩,
  ⟨!![1, 0; 2, 1], by decide⟩,
  ⟨!![1, 0; 3, 1], by decide⟩,
  ⟨!![1, 0; 4, 1], by decide⟩,
  ⟨!![1, 0; 5, 1], by decide⟩,
  ⟨!![2, -1; 1, 0], by decide⟩,
  ⟨!![2, -1; 3, -1], by decide⟩,
  ⟨!![2, -1; 5, -2], by decide⟩,
  ⟨!![3, -1; 1, 0], by decide⟩,
  ⟨!![3, 1; 2, 1], by decide⟩]

private theorem detCriterion (A B : SL(2, ℤ)) :
    ((A : SL(2, ℤ) ⧸ Gamma0 6) = B) ↔
      (A 0 0 : ZMod 6) * (B 1 0 : ZMod 6) - (A 1 0 : ZMod 6) * (B 0 0 : ZMod 6) = 0 := by
  rw [QuotientGroup.eq, Gamma0_mem]
  change (((((A⁻¹).val * B.val) 1 0 : ℤ) : ZMod 6) = 0) ↔ _
  rw [(Matrix.two_mul_expl (A⁻¹).val B.val).2.2.1, SL2_inv_expl]
  simp [sub_eq_neg_add]

private theorem idxSix : (Gamma0 6).index = 12 := by
  let f (i : Fin 12) : SL(2, ℤ) ⧸ Gamma0 6 := rep i
  have hcov : ∀ a c : ZMod 6, ∃ i : Fin 12,
      (rep i 0 0 : ZMod 6) * c - (rep i 1 0 : ZMod 6) * a = 0 := by decide
  have hsep : ∀ i j : Fin 12,
      (rep i 0 0 : ZMod 6) * (rep j 1 0 : ZMod 6) -
        (rep i 1 0 : ZMod 6) * (rep j 0 0 : ZMod 6) = 0 → i = j := by decide
  have hinj : Function.Injective f := fun i j e => hsep i j ((detCriterion _ _).mp e)
  have hsurj : Function.Surjective f := by
    refine QuotientGroup.forall_mk.mpr fun A => ?_
    rcases hcov (A 0 0) (A 1 0) with ⟨i, hi⟩
    exact ⟨i, (detCriterion _ _).mpr hi⟩
  simpa [Subgroup.index_eq_card] using (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

private theorem idxReal :
    (Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ = 12 := by
  change ((Gamma0 6).map (mapGL ℝ)).relIndex (mapGL ℝ).range = 12
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective,
    Subgroup.relIndex_top_right, idxSix]
  exact mapGL_injective

open UpperHalfPlane SlashInvariantForm Finset
open scoped ModularForm Manifold Topology

private abbrev levelSix := (Gamma0 6 : Subgroup (GL (Fin 2) ℝ))

private theorem perSix : (1 : ℝ) ∈ levelSix.strictPeriods := by
  rw [show levelSix.strictPeriods = _ from CongruenceSubgroup.strictPeriods_Gamma0 6]
  exact AddSubgroup.mem_zmultiples 1

private abbrev cosets := 𝒮ℒ ⧸ levelSix.subgroupOf 𝒮ℒ
private theorem six_le : levelSix ≤ 𝒮ℒ := by
  exact Subgroup.map_le_range _ _

/-- Removing the identity coset from the norm leaves a factor holomorphic at infinity. -/
private theorem norm_factor {k : ℤ} (g : ModularForm levelSix k) :
    ∃ W : PowerSeries ℂ, qExpansion 1 (ModularForm.norm 𝒮ℒ g) = qExpansion 1 g * W := by
  classical
  let : Fintype cosets := Fintype.ofFinite _
  let o : cosets := QuotientGroup.mk (1 : 𝒮ℒ)
  let s := (univ : Finset cosets).erase o
  let u (q : cosets) := quotientFunc g q
  let C : SlashInvariantForm levelSix (k * s.card) := {
    toFun := ∏ q ∈ s, u q
    slash_action_eq' := by
      intro γ hγ
      have h := six_le hγ
      let a : 𝒮ℒ := ⟨γ, h⟩
      have ho : a⁻¹ • o = o := by
        change (QuotientGroup.mk (a⁻¹ * 1) : cosets) = QuotientGroup.mk 1
        apply QuotientGroup.eq.mpr
        simpa [a, Subgroup.mem_subgroupOf] using hγ
      rw [ModularForm.prod_slash, Subgroup.HasDetPlusMinusOne.abs_det h, _root_.one_zpow, one_smul]
      simp only [u, quotientFunc_smul g h]
      apply prod_equiv (MulAction.toPerm a⁻¹)
      · intro x
        simpa only [s, mem_erase, mem_univ, and_true, MulAction.toPerm_apply, ho] using (show x ≠ o ↔ a⁻¹ • x ≠ a⁻¹ • o by simp)
      · intros
        rfl }
  have hholo : MDiff (C : ℍ → ℂ) := by
    exact .prod (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ (ModularForm.translate g r⁻¹).holo')
  have hbdd : IsBoundedAtImInfty (C : ℍ → ℂ) := by
    change (∏ q ∈ s, u q) =O[atImInfty] (1 : ℍ → ℝ)
    rw [show (1 : ℍ → ℝ) = (fun z => ∏ _q ∈ s, (1 : ℝ)) by ext; simp, Finset.prod_fn]
    apply Asymptotics.IsBigO.finsetProd
    refine Quotient.forall.mpr fun ⟨r, hr⟩ _ => ?_
    change IsBoundedAtImInfty (ModularForm.translate g r⁻¹ : ℍ → ℂ)
    apply (OnePoint.isBoundedAt_infty_iff (k := k)).mp
    exact (ModularForm.translate g r⁻¹).bdd_at_cusps' ((levelSix.isCusp_of_mem_strictPeriods
      (by norm_num : (0 : ℝ) < 1) perSix).mono six_le |>.of_isFiniteRelIndex_conj hr)
  have han := analyticAt_cuspFunction_zero (by norm_num : (0:ℝ) < 1)
    (SlashInvariantFormClass.periodic_comp_ofComplex C perSix) hholo hbdd
  have he : (ModularForm.norm 𝒮ℒ g : ℍ → ℂ) = (g : ℍ → ℂ) * C := by
    rw [ModularForm.coe_norm]
    change (∏ q, u q) = _
    rw [← Finset.mul_prod_erase univ u (mem_univ o)]
    have h0 : u o = (g : ℍ → ℂ) := by simp [u, o]
    rw [h0]
    rfl
  rw [he]
  exact ⟨_, qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero g (by norm_num) perSix) han⟩

private theorem complexBound {k : ℕ} (g : ModularForm levelSix (k : ℤ))
    (hz : ∀ i ≤ k, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hc : Nat.card cosets = 12 := idxReal
  have hg := PowerSeries.nat_le_order (qExpansion 1 g) (k+1) fun i hi => hz i (by omega)
  obtain ⟨W,hw⟩ := norm_factor g
  have hN : ModularForm.norm 𝒮ℒ g = 0 := by
    apply ModularForm.sturm_bound_levelOne
    rw [hw, PowerSeries.order_mul, hc]
    have hweight : ((k : ℤ) * (12 : ℕ)).toNat / 12 = k := by omega
    rw [hweight]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hg)
      (le_self_add)
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ g).mp hN)

private theorem stripPrefix {k : ℕ} (g : ModularForm levelSix (k : ℤ)) (b : ℕ → ℤ)
    (hq : ∀ i, (qExpansion 1 g).coeff i = (b i : ℂ))
    (hz : ∀ i ≤ k, (b i : ZMod 2) = 0)
    (basis : ∀ j ≤ k, ∃ (e : ModularForm levelSix (k : ℤ)) (c : ℕ → ℤ),
      (∀ i, (qExpansion 1 e).coeff i = (c i : ℂ)) ∧ c j = 1 ∧ ∀ i < j, c i = 0) :
    ∀ i, (b i : ZMod 2) = 0 := by
  have kill (j : ℕ) (hj : j ≤ k+1) :
      ∃ (f : ModularForm levelSix (k : ℤ)) (a : ℕ → ℤ),
        (∀ i, (qExpansion 1 f).coeff i = (a i : ℂ)) ∧
        (∀ i, (a i : ZMod 2) = (b i : ZMod 2)) ∧ ∀ i < j, a i = 0 := by
    induction j with
    | zero => exact ⟨g,b,hq,fun _ => rfl,by simp⟩
    | succ j ih =>
      obtain ⟨f,a,hf,ha,hsmall⟩ := ih (by omega)
      obtain ⟨e,c,he,hcj,hprior⟩ := basis j (by omega)
      refine ⟨f - (a j : ℂ) • e, fun i => a i - a j * c i, ?_, ?_, ?_⟩
      · intro i
        rw [show qExpansion 1 (f - (a j : ℂ) • e : ModularForm levelSix (k : ℤ)) = _ from
          ModularForm.qExpansion_sub (by norm_num) perSix f ((a j : ℂ) • e)]
        rw [show qExpansion 1 ((a j : ℂ) • e : ModularForm levelSix (k : ℤ)) = _ from
          ModularForm.qExpansion_smul (by norm_num) perSix (a j : ℂ) e]
        simp [hf,he,smul_eq_mul]
      · intro i
        simp [ha, hz j (by omega)]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · simp [hsmall i h, hprior i h]
        · simp [hcj]
  obtain ⟨f,a,hf,ha,hsmall⟩ := kill (k+1) le_rfl
  have zero := complexBound f (fun i hi => by rw [hf, hsmall i (by omega), Int.cast_zero])
  subst f
  intro i
  have he := hf i
  change (qExpansion 1 (0 : ℍ → ℂ)).coeff i = _ at he
  rw [qExpansion_zero, map_zero] at he
  have hi : (0 : ℤ) = a i := by exact_mod_cast he
  rw [← ha, ← hi, Int.cast_zero]

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup EisensteinSeries Complex
open scoped MatrixGroups ModularForm Real Manifold Topology

private noncomputable def correction (z : ℍ) : ℂ := (Real.pi : ℂ) / z.im

private theorem correction_slash (γ : SL(2, ℤ)) :
    correction ∣[(2 : ℤ)] γ = correction - D2 γ := by
  ext z
  rw [ModularForm.SL_slash_apply]
  simp only [Pi.sub_apply, correction, ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div,
    _root_.zpow_neg, zpow_ofNat, D2, ← Complex.mul_conj]
  have hd := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_ne_zero
  have hid : denom γ z - starRingEnd ℂ (denom γ z) =
      2 * (γ 1 0 : ℂ) * z.im * Complex.I := by
    rw [Complex.sub_conj]
    simp [ModularGroup.denom_apply, mul_comm, mul_left_comm]
  field_simp [hd, hy]
  linear_combination -hid

/-- The nonholomorphic completion of the weight-two Eisenstein series. -/
private noncomputable def completed : ℍ → ℂ :=
  E2 - (1 / (2 * riemannZeta 2) : ℂ) • correction

private theorem completed_slash (γ : SL(2, ℤ)) : completed ∣[(2 : ℤ)] γ = completed := by
  simp only [completed, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    ModularForm.SL_smul_slash, correction_slash, E2_slash_action, smul_add, smul_neg]
  abel

private theorem completed_bdd : IsBoundedAtImInfty completed := by
  have hc : IsBoundedAtImInfty correction := by
    apply isBoundedAtImInfty_iff.mpr
    refine ⟨Real.pi,1,fun z hz => ?_⟩
    simp only [correction, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos,
      abs_of_pos Real.pi_pos]
    exact div_le_self Real.pi_pos.le hz
  exact (boundedAtImInftySubalgebra ℂ).sub_mem isBoundedAtImInfty_E2
    ((boundedAtImInftySubalgebra ℂ).toSubmodule.smul_mem _ hc)

private theorem completed_cusp {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c completed 2 := by
  obtain ⟨γ,he⟩ := isCusp_SL2Z_iff'.mp hc
  exact (OnePoint.isBoundedAt_iff_exists_SL2Z hc).mpr ⟨γ,he.symm,by rw [completed_slash]; exact completed_bdd⟩

private noncomputable def scaleQ (t : ℕ) (ht : 0 < t) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by simpa [det_fin_two] using (Nat.cast_ne_zero.mpr ht.ne' : (t : ℚ) ≠ 0))

private noncomputable def scaleR (t : ℕ) (ht : 0 < t) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (scaleQ t ht)

private theorem scaleR_val (t : ℕ) (ht : 0 < t) :
    (scaleR t ht).val = !![(t : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleR,scaleQ, GeneralLinearGroup.map]

private theorem scaleR_det (t : ℕ) (ht : 0 < t) :
    (scaleR t ht).det.val = t := by
  change (scaleR t ht).val.det = _
  simp [scaleR_val, det_fin_two]

private theorem scaleR_z (t : ℕ) (ht : 0 < t) (z : ℍ) :
    ((scaleR t ht • z : ℍ) : ℂ) = (t : ℂ) * z := by
  have hpos : 0 < (scaleR t ht).det.val := by rw [scaleR_det]; positivity
  simp [coe_smul_of_det_pos hpos, num, denom, scaleR_val]

private theorem scaled_slash (t : ℕ) (ht : 0 < t) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] scaleR t ht) z = (t : ℂ) * f (scaleR t ht • z) := by
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, denom, scaleR_val, ht, mul_comm]

private theorem scale_conj (t : ℕ) (ht : 0 < t) (h6 : t ∣ 6) (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ B : SL(2, ℤ), scaleR t ht * mapGL ℝ A = mapGL ℝ B * scaleR t ht := by
  obtain ⟨u,hu⟩ : (t : ℤ) ∣ A 1 0 := by
    exact dvd_trans (by exact_mod_cast h6 : (t : ℤ) ∣ 6)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hA))
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![A 0 0, (t : ℤ)*A 0 1; u, A 1 1]
  have hd : M.det = 1 := by
    have h := A.property
    rw [det_fin_two] at h
    simp [M, det_fin_two, hu, mul_assoc, mul_comm] at h ⊢
    exact h
  refine ⟨⟨M,hd⟩, ?_⟩
  apply Units.ext
  change (scaleR t ht).val * (mapGL ℝ A).val = (mapGL ℝ ⟨M,hd⟩).val * (scaleR t ht).val
  rw [scaleR_val]
  change _ * (A.val.map (Int.cast : ℤ → ℝ)) = M.map (Int.cast : ℤ → ℝ) * _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, M, hu, mul_comm]

private theorem scaled_corr (t : ℕ) (ht : 0 < t) :
    (correction ∣[(2 : ℤ)] scaleR t ht) = correction := by
  funext z
  rw [scaled_slash]
  have hi := congrArg Complex.im (scaleR_z t ht z)
  simp only [coe_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
    add_zero] at hi
  simp [correction, hi, ht.ne', div_eq_mul_inv, mul_left_comm, mul_comm]

private noncomputable def oldFun (t : ℕ) (ht : 0 < t) : ℍ → ℂ :=
  fun z => (t : ℂ) * E2 (scaleR t ht • z) - E2 z

private theorem oldFun_eq (t : ℕ) (ht : 0 < t) :
    oldFun t ht = (completed ∣[(2 : ℤ)] scaleR t ht) - completed := by
  funext z
  have hh := congrFun (scaled_corr t ht) z
  rw [scaled_slash] at hh
  rw [Pi.sub_apply, scaled_slash]
  simp only [oldFun, completed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (1 / (2 * riemannZeta 2)) * hh

private theorem slash_sub_fun (k : ℤ) (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ) :
    (f - g) ∣[k] A = (f ∣[k] A) - (g ∣[k] A) := by
  simp [sub_eq_add_neg]

private noncomputable def oldForm (t : ℕ) (ht : 0 < t) (h6 : t ∣ 6) :
    ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := oldFun t ht
  holo' := (mdifferentiable_const.mul (E2_mdifferentiable.comp
    (UpperHalfPlane.mdifferentiable_smul (by rw [scaleR_det]; positivity)))).sub E2_mdifferentiable
  slash_action_eq' := by
    rintro γ ⟨A,hA,rfl⟩
    rw [oldFun_eq, slash_sub_fun, ← SlashAction.slash_mul]
    obtain ⟨B,hB⟩ := scale_conj t ht h6 A hA
    rw [hB, SlashAction.slash_mul]
    change ((completed ∣[(2 : ℤ)] B) ∣[(2 : ℤ)] scaleR t ht) - (completed ∣[(2 : ℤ)] A) = _
    rw [completed_slash B, completed_slash A]
  bdd_at_cusps' := by
    intro c hc
    have hc' := hc.mono (Subgroup.map_le_range _ _)
    rw [oldFun_eq]
    have hscaled : IsCusp (scaleR t ht • c) 𝒮ℒ := by
      obtain ⟨p,rfl⟩ := isCusp_SL2Z_iff.mp hc'
      exact isCusp_SL2Z_iff.mpr ⟨scaleQ t ht • p, OnePoint.map_smul (Rat.castHom ℝ) _ _⟩
    have h1 := (OnePoint.IsBoundedAt.smul_iff.mp (completed_cusp hscaled))
    intro γ hγ
    rw [slash_sub_fun]
    exact (h1 γ hγ).sub ((completed_cusp hc') γ hγ)

open scoped ArithmeticFunction.sigma
open Function

private def sig (d n : ℕ) : ℤ := if d ∣ n then (ArithmeticFunction.sigma 1 (n/d) : ℕ) else 0

private def eCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℕ)

private def oldCoeff (t n : ℕ) : ℤ :=
  (t : ℤ) * (if t ∣ n then eCoeff (n/t) else 0) - eCoeff n

private lemma eSum (z : ℍ) : HasSum (fun n : ℕ => (eCoeff n : ℂ) *
    Function.Periodic.qParam 1 z ^ n) (E2 z) := by
  convert! hasSum_qExpansion_E2 z using 1
  funext n
  simp [eCoeff, Function.Periodic.qParam, apply_ite Int.cast, smul_eq_mul]

private theorem oldFourier (t : ℕ) (ht : 0 < t) (h6 : t ∣ 6) (n : ℕ) :
    (qExpansion 1 (oldForm t ht h6)).coeff n = (oldCoeff t n : ℂ) := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique (by norm_num) perSix _ n
  intro z
  have htq : Periodic.qParam 1 ((scaleR t ht • z : ℍ) : ℂ) = (Periodic.qParam 1 z)^t := by
    simp only [Periodic.qParam, scaleR_z, ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  let d (m : ℕ) : ℂ := if t ∣ m then eCoeff (m/t) else 0
  have hre : HasSum (fun m => d m * Periodic.qParam 1 z ^ m) (E2 (scaleR t ht • z)) := by
    have hinj : Function.Injective (fun m : ℕ => t*m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left ht h
    apply (hinj.hasSum_iff ?_).mp
    · simpa [Function.comp_def, d, ht, htq, pow_mul] using eSum (scaleR t ht • z)
    · intro m hm
      simp only [Set.mem_range, eq_comm] at hm
      have h : ¬t ∣ m := fun ⟨x,hx⟩ => hm ⟨x,hx⟩
      simp [d,h]
  convert! (hre.mul_left (t : ℂ)).sub (eSum z) using 1
  funext m
  simp [d,oldCoeff, apply_ite Int.cast, smul_eq_mul, sub_mul, mul_assoc]

private noncomputable def combine (u v w : ℂ) : ModularForm levelSix 2 :=
  u • oldForm 2 (by decide) (by decide) + v • oldForm 3 (by decide) (by decide) +
    w • oldForm 6 (by decide) (by decide)

private theorem combine_coeff (u v w : ℂ) (n : ℕ) :
    (qExpansion 1 (combine u v w)).coeff n =
    u * oldCoeff 2 n + v * oldCoeff 3 n + w * oldCoeff 6 n := by
  have ha (f g : ModularForm levelSix 2) : qExpansion 1 (f+g : ModularForm levelSix 2) =
      qExpansion 1 f + qExpansion 1 g := ModularForm.qExpansion_add one_pos perSix f g
  have hs (c : ℂ) (f : ModularForm levelSix 2) : qExpansion 1 (c • f : ModularForm levelSix 2) =
      c • qExpansion 1 f := ModularForm.qExpansion_smul one_pos perSix c f
  simp only [combine, ha, hs]
  simp [oldFourier, smul_eq_mul]

private theorem oldCoeff_pos {n t : ℕ} (ht : 0 < t) (hn : 0 < n) :
    oldCoeff t n = 24 * (sig 1 n - (t : ℤ) * sig t n) := by
  by_cases hd : t ∣ n
  · obtain ⟨j,rfl⟩ := hd
    have h : j ≠ 0 := fun e => by simp [e] at hn
    simp [oldCoeff,eCoeff,sig, h, ht.ne']
    ring
  · simp [oldCoeff,eCoeff,sig,hd,hn.ne']

private def dataA (n : ℕ) : ℤ := if n = 0 then 1 else 24*sig 3 n-48*sig 6 n
private def dataB (n : ℕ) : ℤ := sig 1 n-3*sig 2 n+sig 3 n+sig 6 n
private def dataC (n : ℕ) : ℤ := sig 2 n-2*sig 3 n+sig 6 n

/-- Integral expansions whose first nonzero terms have coefficient one in degrees 0, 1 and 2. -/
private theorem abc (n : ℕ) :
    (qExpansion 1 (combine 0 (-1/3) (1/3))).coeff n = (dataA n : ℂ) ∧
    (qExpansion 1 (combine (9/144) (-2/144) (-1/144))).coeff n = (dataB n : ℂ) ∧
    (qExpansion 1 (combine (-3/144) (4/144) (-1/144))).coeff n = (dataC n : ℂ) := by
  simp only [combine_coeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [oldCoeff,eCoeff,dataA,dataB,dataC,sig]
  · simp only [oldCoeff_pos (by decide : 0 < 2) hn,oldCoeff_pos (by decide : 0 < 3) hn,
      oldCoeff_pos (by decide : 0 < 6) hn, dataA,dataB,dataC, if_neg hn.ne']
    push_cast
    constructor
    · ring
    constructor <;> ring

private theorem genTwo (j : ℕ) (hj : j ≤ 2) :
    ∃ (f : ModularForm levelSix 2) (a : ℕ → ℤ),
      (∀ i, (qExpansion 1 f).coeff i = (a i : ℂ)) ∧ a j = 1 ∧ ∀ i < j, a i = 0 := by
  interval_cases j
  · exact ⟨_,dataA,fun i => (abc i).1, rfl, by simp⟩
  · refine ⟨_,dataB,fun i => (abc i).2.1, ?_, ?_⟩
    · norm_num [dataB,sig]
    · intro i hi
      obtain rfl : i = 0 := by omega
      norm_num [dataB,sig]
  · refine ⟨_,dataC,fun i => (abc i).2.2, ?_, ?_⟩
    · norm_num [dataC,sig]
    · intro i hi
      interval_cases i <;> norm_num [dataC,sig]

open PowerSeries

private def integralLeading (w : ℤ) (j : ℕ) : Prop :=
  ∃ (f : ModularForm levelSix w) (U : PowerSeries ℤ), constantCoeff U = 1 ∧
    qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) (X^j * U)

private theorem integralLeading_iff {w : ℤ} {j : ℕ} :
    integralLeading w j ↔
    ∃ (f : ModularForm levelSix w) (a : ℕ → ℤ), (∀ i, (qExpansion 1 f).coeff i = (a i : ℂ)) ∧
      a j = 1 ∧ ∀ i < j, a i = 0 := by
  constructor
  · rintro ⟨f,U,hU,hf⟩
    refine ⟨f,fun i => coeff i (X^j * U),fun i => ?_,?_,fun i hi => ?_⟩
    · rw [hf,coeff_map]; rfl
    · simpa [coeff_X_pow_mul', coeff_zero_eq_constantCoeff] using hU
    · simp [coeff_X_pow_mul', Nat.not_le_of_lt hi]
  · rintro ⟨f,a,hf,haj,ha⟩
    have hd : X^j ∣ (mk a : PowerSeries ℤ) := X_pow_dvd_iff.mpr (by simpa using ha)
    obtain ⟨U,hU⟩ := hd
    refine ⟨f,U,?_,?_⟩
    · have e := congrArg (coeff j) hU
      simpa [coeff_X_pow_mul',coeff_zero_eq_constantCoeff,haj] using e.symm
    · rw [← hU]
      ext i
      simpa using hf i

private theorem integralLeading_mul {v w : ℤ} {i j : ℕ}
    (hi : integralLeading v i) (hj : integralLeading w j) :
    integralLeading (v+w) (i+j) := by
  obtain ⟨f,U,hu,hf⟩ := hi
  obtain ⟨g,V,hv,hg⟩ := hj
  refine ⟨f.mul g,U*V,by simp [hu,hv],?_⟩
  rw [ModularForm.qExpansion_mul one_pos perSix, hf,hg,← map_mul,pow_add]
  congr 1
  ring

private theorem weights (s : ℕ) : ∀ j ≤ 2*(s+1), integralLeading (2*(s+1) : ℕ) j := by
  induction s with
  | zero =>
    intro j hj
    exact integralLeading_iff.mpr (genTwo j (by omega))
  | succ s ih =>
    intro j hj
    let i := min j 2
    have hi : integralLeading (2 : ℤ) i := integralLeading_iff.mpr (genTwo i (min_le_right _ _))
    have hr := ih (j-i) (by dsimp [i]; omega)
    have h := integralLeading_mul hr hi
    convert h using 1 <;> dsimp [i] <;> omega

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1.H2 := by
  intro h g b hq hz
  apply stripPrefix g b hq hz
  intro j hj
  have he : 12*h+2 = 2*(6*h+1) := by omega
  rw [he] at hj ⊢
  exact integralLeading_iff.mp (weights (6*h) j hj)
