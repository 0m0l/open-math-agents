import OMAStatements.S_mo_315460

open CategoryTheory
open scoped ModuleCat
open OMA.S_mo_315460

namespace OMA.P_mo_315460

-- The explicit complex sl₂ setup and the modules M(-2) and L(0) below are
-- adapted from Andyi955's MO 315483 proof, distributed under Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061d0150002c4690883aaf84a881bac79c6e931f/proofs/mo-315483.lean (via LTS Wiki)

private structure Sl2 where
  h : ℂ
  e : ℂ
  f : ℂ

private lemma Sl2.ext {x y : Sl2} (hh : x.h = y.h) (he : x.e = y.e) (hf : x.f = y.f) :
    x = y := by
  cases x; cases y; congr

private instance : Zero Sl2 := ⟨⟨0, 0, 0⟩⟩
private instance : Add Sl2 := ⟨fun x y => ⟨x.h + y.h, x.e + y.e, x.f + y.f⟩⟩
private instance : Neg Sl2 := ⟨fun x => ⟨-x.h, -x.e, -x.f⟩⟩
private instance : Sub Sl2 := ⟨fun x y => ⟨x.h - y.h, x.e - y.e, x.f - y.f⟩⟩
private instance : SMul ℕ Sl2 := ⟨fun n x => ⟨n • x.h, n • x.e, n • x.f⟩⟩
private instance : SMul ℤ Sl2 := ⟨fun n x => ⟨n • x.h, n • x.e, n • x.f⟩⟩
private instance : SMul ℂ Sl2 := ⟨fun c x => ⟨c * x.h, c * x.e, c * x.f⟩⟩
private instance : Bracket Sl2 Sl2 :=
  ⟨fun x y => ⟨x.e * y.f - x.f * y.e,
               2 * (x.h * y.e - x.e * y.h),
               -2 * (x.h * y.f - x.f * y.h)⟩⟩

@[simp] private lemma Sl2.zero_h : (0 : Sl2).h = 0 := rfl
@[simp] private lemma Sl2.zero_e : (0 : Sl2).e = 0 := rfl
@[simp] private lemma Sl2.zero_f : (0 : Sl2).f = 0 := rfl
@[simp] private lemma Sl2.add_h (x y : Sl2) : (x + y).h = x.h + y.h := rfl
@[simp] private lemma Sl2.add_e (x y : Sl2) : (x + y).e = x.e + y.e := rfl
@[simp] private lemma Sl2.add_f (x y : Sl2) : (x + y).f = x.f + y.f := rfl
@[simp] private lemma Sl2.neg_h (x : Sl2) : (-x).h = -x.h := rfl
@[simp] private lemma Sl2.neg_e (x : Sl2) : (-x).e = -x.e := rfl
@[simp] private lemma Sl2.neg_f (x : Sl2) : (-x).f = -x.f := rfl
@[simp] private lemma Sl2.sub_h (x y : Sl2) : (x - y).h = x.h - y.h := rfl
@[simp] private lemma Sl2.sub_e (x y : Sl2) : (x - y).e = x.e - y.e := rfl
@[simp] private lemma Sl2.sub_f (x y : Sl2) : (x - y).f = x.f - y.f := rfl
@[simp] private lemma Sl2.nsmul_h (n : ℕ) (x : Sl2) : (n • x).h = n • x.h := rfl
@[simp] private lemma Sl2.nsmul_e (n : ℕ) (x : Sl2) : (n • x).e = n • x.e := rfl
@[simp] private lemma Sl2.nsmul_f (n : ℕ) (x : Sl2) : (n • x).f = n • x.f := rfl
@[simp] private lemma Sl2.smul_h (c : ℂ) (x : Sl2) : (c • x).h = c * x.h := rfl
@[simp] private lemma Sl2.smul_e (c : ℂ) (x : Sl2) : (c • x).e = c * x.e := rfl
@[simp] private lemma Sl2.smul_f (c : ℂ) (x : Sl2) : (c • x).f = c * x.f := rfl
@[simp] private lemma Sl2.lie_h (x y : Sl2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] private lemma Sl2.lie_e (x y : Sl2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] private lemma Sl2.lie_f (x y : Sl2) : ⁅x, y⁆.f = -2 * (x.h * y.f - x.f * y.h) := rfl

private instance : AddCommGroup Sl2 where
  add_assoc := fun _ _ _ => Sl2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun _ => Sl2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero := fun _ => Sl2.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero := fun _ => Sl2.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ := fun _ _ => Sl2.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' := fun _ => Sl2.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' := fun n a => Sl2.ext
    (by change ((n + 1 : ℕ) : ℤ) • a.h = (n : ℤ) • a.h + a.h; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) • a.e = (n : ℤ) • a.e + a.e; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) • a.f = (n : ℤ) • a.f + a.f; push_cast; ring)
  zsmul_neg' := fun n a => Sl2.ext
    (by change (Int.negSucc n) • a.h = -(((n + 1 : ℕ) : ℤ) • a.h); simp [Int.negSucc_eq]; ring)
    (by change (Int.negSucc n) • a.e = -(((n + 1 : ℕ) : ℤ) • a.e); simp [Int.negSucc_eq]; ring)
    (by change (Int.negSucc n) • a.f = -(((n + 1 : ℕ) : ℤ) • a.f); simp [Int.negSucc_eq]; ring)
  neg_add_cancel := fun _ => Sl2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun _ _ => Sl2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg := fun _ _ => Sl2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance : Module ℂ Sl2 where
  one_smul := fun _ => Sl2.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul := fun _ _ _ => Sl2.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero := fun _ => Sl2.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add := fun _ _ _ => Sl2.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul := fun _ _ _ => Sl2.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul := fun _ => Sl2.ext (zero_mul _) (zero_mul _) (zero_mul _)

private instance : LieRing Sl2 where
  add_lie := fun _ _ _ => Sl2.ext (by simp; ring) (by simp; ring) (by simp; ring)
  lie_add := fun _ _ _ => Sl2.ext (by simp; ring) (by simp; ring) (by simp; ring)
  lie_self := fun _ => Sl2.ext (by simp; ring) (by simp; ring) (by simp; ring)
  leibniz_lie := fun _ _ _ => Sl2.ext (by simp; ring) (by simp; ring) (by simp; ring)

private instance : LieAlgebra ℂ Sl2 where
  lie_smul := fun _ _ _ => Sl2.ext (by simp; ring) (by simp; ring) (by simp; ring)

private def slH : Sl2 := ⟨1, 0, 0⟩
private def slE : Sl2 := ⟨0, 1, 0⟩
private def slF : Sl2 := ⟨0, 0, 1⟩

@[simp] private lemma slH_h : slH.h = 1 := rfl
@[simp] private lemma slH_e : slH.e = 0 := rfl
@[simp] private lemma slH_f : slH.f = 0 := rfl
@[simp] private lemma slE_h : slE.h = 0 := rfl
@[simp] private lemma slE_e : slE.e = 1 := rfl
@[simp] private lemma slE_f : slE.f = 0 := rfl
@[simp] private lemma slF_h : slF.h = 0 := rfl
@[simp] private lemma slF_e : slF.e = 0 := rfl
@[simp] private lemma slF_f : slF.f = 1 := rfl

private def sl2Equiv : Sl2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.h, x.e, x.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private instance : FiniteDimensional ℂ Sl2 :=
  Module.Finite.equiv sl2Equiv.symm

private noncomputable def sl2Basis : Module.Basis (Fin 3) ℂ Sl2 :=
  (Pi.basisFun ℂ (Fin 3)).map sl2Equiv.symm

private lemma sl2Basis_0 : sl2Basis 0 = slH := by
  apply sl2Equiv.injective
  simp only [sl2Basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  ext i; fin_cases i <;> rfl

private lemma sl2Basis_1 : sl2Basis 1 = slE := by
  apply sl2Equiv.injective
  simp only [sl2Basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  ext i; fin_cases i <;> rfl

private lemma sl2Basis_2 : sl2Basis 2 = slF := by
  apply sl2Equiv.injective
  simp only [sl2Basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  ext i; fin_cases i <;> rfl

private lemma sl2_decomp (x : Sl2) : x = x.h • slH + x.e • slE + x.f • slF := by
  apply Sl2.ext <;> simp

private lemma sl2_killingForm_eq (x y : Sl2) :
    killingForm ℂ Sl2 x y = 8 * x.h * y.h + 4 * x.e * y.f + 4 * x.f * y.e := by
  change LinearMap.trace ℂ Sl2 ((LieAlgebra.ad ℂ Sl2 x).comp (LieAlgebra.ad ℂ Sl2 y)) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ sl2Basis]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieAlgebra.ad_apply, sl2Basis_0, sl2Basis_1, sl2Basis_2]
  have hrep : ∀ z : Sl2,
      sl2Basis.repr z 0 = z.h ∧ sl2Basis.repr z 1 = z.e ∧ sl2Basis.repr z 2 = z.f := fun _ =>
    ⟨rfl, rfl, rfl⟩
  rw [(hrep _).1, (hrep _).2.1, (hrep _).2.2]
  simp
  ring

private instance : LieAlgebra.IsKilling ℂ Sl2 where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieIdeal.mem_killingCompl] at hx
    have h1 := hx slH trivial
    have h2 := hx slF trivial
    have h3 := hx slE trivial
    rw [sl2_killingForm_eq] at h1 h2 h3
    simp only [slH_h, slH_e, slH_f, slE_h, slE_e, slE_f, slF_h, slF_e, slF_f] at h1 h2 h3
    exact Sl2.ext (by change x.h = 0; linear_combination h1 / 8)
      (by change x.e = 0; linear_combination h2 / 4)
      (by change x.f = 0; linear_combination h3 / 4)

private def cartanH : LieSubalgebra ℂ Sl2 where
  carrier := {x : Sl2 | x.e = 0 ∧ x.f = 0}
  add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ hx => ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩

private def slHC : cartanH := ⟨slH, rfl, rfl⟩

private instance : IsLieAbelian cartanH where
  trivial := fun x y => by
    apply Subtype.ext
    apply Sl2.ext <;> simp [x.2.1, x.2.2, y.2.1, y.2.2]

private instance : cartanH.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm
    · intro x hx
      rw [LieSubalgebra.mem_normalizer_iff] at hx
      have hmem := hx slH ⟨rfl, rfl⟩
      have h1 : (⁅x, slH⁆).e = 0 := hmem.1
      have h2 : (⁅x, slH⁆).f = 0 := hmem.2
      simp only [Sl2.lie_e, Sl2.lie_f, slH_h, slH_e, slH_f] at h1 h2
      exact ⟨by linear_combination -h1 / 2, by linear_combination h2 / 2⟩
    · exact LieSubalgebra.le_normalizer cartanH

private instance : LieModule.IsTriangularizable ℂ cartanH Sl2 where
  maxGenEigenspace_eq_top := fun x => by
    rw [eq_top_iff]
    intro y _
    rw [sl2_decomp y]
    have hH : slH ∈ (LieModule.toEnd ℂ cartanH Sl2 x).maxGenEigenspace 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simp only [pow_one, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
      apply Sl2.ext <;> simp [x.2.1, x.2.2]
    have hE : slE ∈ (LieModule.toEnd ℂ cartanH Sl2 x).maxGenEigenspace (2 * x.1.h) := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
      apply Sl2.ext <;> simp [x.2.1, x.2.2]
    have hF : slF ∈ (LieModule.toEnd ℂ cartanH Sl2 x).maxGenEigenspace (-(2 * x.1.h)) := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
      apply Sl2.ext <;> simp [x.2.1, x.2.2]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 hH)
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (2 * x.1.h) hE)
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-(2 * x.1.h)) hF)

private def alphaWt : Module.Dual ℂ cartanH where
  toFun x := 2 * x.1.h
  map_add' x y := by change 2 * (x.1.h + y.1.h) = 2 * x.1.h + 2 * y.1.h; ring
  map_smul' c x := by change 2 * (c * x.1.h) = c * (2 * x.1.h); ring

private lemma slE_mem_rootSpace : slE ∈ LieAlgebra.rootSpace cartanH (alphaWt : cartanH → ℂ) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
  apply Sl2.ext <;> simp [alphaWt, x.2.1, x.2.2]

private lemma slF_mem_rootSpace : slF ∈ LieAlgebra.rootSpace cartanH (-alphaWt : cartanH → ℂ) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
  apply Sl2.ext <;> simp [alphaWt, x.2.1, x.2.2]

private def alphaWeight : LieModule.Weight ℂ cartanH Sl2 where
  toFun := alphaWt
  genWeightSpace_ne_bot' := by
    intro hbot
    have hmem : slE ∈ LieModule.genWeightSpace Sl2 (alphaWt : cartanH → ℂ) := slE_mem_rootSpace
    rw [hbot] at hmem
    have : slE.e = 0 := congrArg Sl2.e hmem
    norm_num at this

private def negAlphaWeight : LieModule.Weight ℂ cartanH Sl2 where
  toFun := -alphaWt
  genWeightSpace_ne_bot' := by
    intro hbot
    have hmem : slF ∈ LieModule.genWeightSpace Sl2 (-alphaWt : cartanH → ℂ) := slF_mem_rootSpace
    rw [hbot] at hmem
    have : slF.f = 0 := congrArg Sl2.f hmem
    norm_num at this

private lemma alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro hz
  have h0 : (alphaWeight : cartanH → ℂ) slHC = 0 := by rw [hz]; rfl
  change 2 * (1 : ℂ) = 0 at h0
  norm_num at h0

private lemma negAlphaWeight_isNonZero : negAlphaWeight.IsNonZero := by
  intro hz
  have h0 : (negAlphaWeight : cartanH → ℂ) slHC = 0 := by rw [hz]; rfl
  change -(2 * (1 : ℂ)) = 0 at h0
  norm_num at h0

private def alphaRoot : cartanH.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩
private def negAlphaRoot : cartanH.root := ⟨negAlphaWeight, by simpa using negAlphaWeight_isNonZero⟩

private lemma cartanH_eq_smul (x : cartanH) : x = x.1.h • slHC := by
  apply Subtype.ext
  apply Sl2.ext <;> simp [slHC, x.2.1, x.2.2]

private lemma sl2_root_eq_or (γ : cartanH.root) : γ = alphaRoot ∨ γ = negAlphaRoot := by
  obtain ⟨v, hv, hv0⟩ := γ.1.exists_ne_zero
  have hlie : ⁅slHC, v⁆ = γ.1 slHC • v :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hv slHC
  have h1 : (⁅slH, v⁆).h = γ.1 slHC * v.h := congrArg Sl2.h hlie
  have h2 : (⁅slH, v⁆).e = γ.1 slHC * v.e := congrArg Sl2.e hlie
  have h3 : (⁅slH, v⁆).f = γ.1 slHC * v.f := congrArg Sl2.f hlie
  simp only [Sl2.lie_h, Sl2.lie_e, Sl2.lie_f, slH_h, slH_e, slH_f] at h1 h2 h3
  have hval : γ.1 slHC = 2 ∨ γ.1 slHC = -2 := by
    by_cases he : v.e ≠ 0
    · left; apply mul_right_cancel₀ he; linear_combination -h2
    · by_cases hf : v.f ≠ 0
      · right; apply mul_right_cancel₀ hf; linear_combination -h3
      · push Not at he hf
        have hh : v.h ≠ 0 := fun hh0 => hv0 (Sl2.ext hh0 he hf)
        have hγ0 : γ.1 slHC = 0 := by apply mul_right_cancel₀ hh; linear_combination -h1
        exfalso
        have hnz : γ.1.IsNonZero := (Finset.mem_filter.mp γ.2).2
        apply hnz
        ext x
        rw [cartanH_eq_smul x]
        have hsm : (γ.1 : cartanH → ℂ) (x.1.h • slHC) = x.1.h * γ.1 slHC :=
          (LieModule.Weight.toLinear ℂ cartanH Sl2 γ.1).map_smul x.1.h slHC
        change (γ.1 : cartanH → ℂ) (x.1.h • slHC) = 0
        rw [hsm, hγ0, mul_zero]
  rcases hval with hval | hval
  · left
    apply Subtype.ext
    ext x
    rw [cartanH_eq_smul x]
    have hsm : (γ.1 : cartanH → ℂ) (x.1.h • slHC) = x.1.h * γ.1 slHC :=
      (LieModule.Weight.toLinear ℂ cartanH Sl2 γ.1).map_smul x.1.h slHC
    change (γ.1 : cartanH → ℂ) (x.1.h • slHC) = 2 * (x.1.h * 1)
    rw [hsm, hval]
    ring
  · right
    apply Subtype.ext
    ext x
    rw [cartanH_eq_smul x]
    have hsm : (γ.1 : cartanH → ℂ) (x.1.h • slHC) = x.1.h * γ.1 slHC :=
      (LieModule.Weight.toLinear ℂ cartanH Sl2 γ.1).map_smul x.1.h slHC
    change (γ.1 : cartanH → ℂ) (x.1.h • slHC) = -(2 * (x.1.h * 1))
    rw [hsm, hval]
    ring

private lemma sl2Triple : IsSl2Triple slH slE slF where
  h_ne_zero := by intro h; have := congrArg Sl2.h h; simp at this
  lie_e_f := by apply Sl2.ext <;> simp
  lie_h_e_nsmul := by apply Sl2.ext <;> simp
  lie_h_f_nsmul := by apply Sl2.ext <;> simp

private lemma coroot_alpha : LieAlgebra.IsKilling.coroot alphaWeight = slHC := by
  have h := sl2Triple.h_eq_coroot alphaWeight_isNonZero slE_mem_rootSpace slF_mem_rootSpace
  exact Subtype.ext h.symm

private lemma coroot_negAlpha : LieAlgebra.IsKilling.coroot negAlphaWeight = -slHC := by
  have h := sl2Triple.symm.h_eq_coroot negAlphaWeight_isNonZero slF_mem_rootSpace
    (by
      have hneg : (-negAlphaWeight : cartanH → ℂ) = (alphaWt : cartanH → ℂ) := by
        ext x; change -(-(2 * x.1.h)) = 2 * x.1.h; ring
      rw [hneg]
      exact slE_mem_rootSpace)
  exact Subtype.ext h.symm

private noncomputable def sl2Base : (LieAlgebra.IsKilling.rootSystem cartanH).Base where
  support := {alphaRoot}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (LieAlgebra.IsKilling.rootSystem cartanH).ne_zero alphaRoot
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (LieAlgebra.IsKilling.rootSystem cartanH).flip.ne_zero alphaRoot
  root_mem_or_neg_mem := fun γ => by
    rcases sl2_root_eq_or γ with rfl | rfl
    · left
      exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp, rfl⟩
    · right
      have hneg : -((LieAlgebra.IsKilling.rootSystem cartanH).root negAlphaRoot) =
          (LieAlgebra.IsKilling.rootSystem cartanH).root alphaRoot := by
        ext x; change -(-(2 * x.1.h)) = 2 * x.1.h; ring
      rw [hneg]
      exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp, rfl⟩
  coroot_mem_or_neg_mem := fun γ => by
    rcases sl2_root_eq_or γ with rfl | rfl
    · left
      exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp, rfl⟩
    · right
      have hneg : -((LieAlgebra.IsKilling.rootSystem cartanH).coroot negAlphaRoot) =
          (LieAlgebra.IsKilling.rootSystem cartanH).coroot alphaRoot := by
        change -(LieAlgebra.IsKilling.coroot negAlphaWeight) = LieAlgebra.IsKilling.coroot alphaWeight
        rw [coroot_negAlpha, coroot_alpha, neg_neg]
      rw [hneg]
      exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp, rfl⟩

private lemma isPos_alphaRoot : sl2Base.IsPos alphaRoot :=
  sl2Base.isPos_of_mem_support (by simp [sl2Base])

private lemma not_isPos_negAlphaRoot : ¬ sl2Base.IsPos negAlphaRoot := by
  let P := LieAlgebra.IsKilling.rootSystem cartanH
  have hrefl : P.reflectionPerm alphaRoot alphaRoot = negAlphaRoot := by
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply_self]
    ext x
    rfl
  have hneg_h := sl2Base.height_reflectionPerm_self alphaRoot
  change sl2Base.height (P.reflectionPerm alphaRoot alphaRoot) = -sl2Base.height alphaRoot at hneg_h
  rw [hrefl] at hneg_h
  have hpos := (sl2Base.isPos_iff).mp isPos_alphaRoot
  rw [sl2Base.isPos_iff]
  omega

private lemma mem_nPlus_iff_coord (x : Sl2) (hx : x ∈ nPlus Sl2 cartanH sl2Base) :
    x.h = 0 ∧ x.f = 0 := by
  let subE : LieSubalgebra ℂ Sl2 :=
    { carrier := {y : Sl2 | y.h = 0 ∧ y.f = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun _ _ hy => ⟨by simp [hy.1], by simp [hy.2]⟩
      lie_mem' := fun {y z} hy hz => ⟨by simp [hy.2, hz.2], by simp [hy.1, hz.1]⟩ }
  have hle : nPlus Sl2 cartanH sl2Base ≤ subE := by
    rw [nPlus, LieSubalgebra.lieSpan_le]
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨γ, hγ, hyγ⟩ := hy
    rcases sl2_root_eq_or γ with rfl | rfl
    · have hlie : ⁅slHC, y⁆ = (2 : ℂ) • y := by
        simpa [alphaRoot, alphaWeight, alphaWt, slHC] using
          LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hyγ slHC
      have hh : (⁅slH, y⁆).h = 2 * y.h := congrArg Sl2.h hlie
      have hf : (⁅slH, y⁆).f = 2 * y.f := congrArg Sl2.f hlie
      simp only [Sl2.lie_h, Sl2.lie_f, slH_h, slH_e, slH_f] at hh hf
      exact ⟨by linear_combination -hh / 2, by linear_combination -hf / 4⟩
    · exact (not_isPos_negAlphaRoot hγ).elim
  exact hle hx

private lemma mem_parabolic_empty_f_eq_zero (x : Sl2) (hx : x ∈ parabolic Sl2 cartanH sl2Base ∅) :
    x.f = 0 := by
  let subB : LieSubalgebra ℂ Sl2 :=
    { carrier := {y : Sl2 | y.f = 0}
      add_mem' := fun {a b} ha hb => by
        change a.f = 0 at ha; change b.f = 0 at hb; change a.f + b.f = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {y} hy => by
        change y.f = 0 at hy; change c * y.f = 0; rw [hy, mul_zero]
      lie_mem' := fun {y z} hy hz => by
        change y.f = 0 at hy; change z.f = 0 at hz
        change -2 * (y.h * z.f - y.f * z.h) = 0; rw [hy, hz]; ring }
  have hle : parabolic Sl2 cartanH sl2Base ∅ ≤ subB := by
    rw [parabolic, LieSubalgebra.lieSpan_le]
    intro y hy
    rcases hy with (hyH | hyP) | hyI
    · exact hyH.2
    · exact (mem_nPlus_iff_coord y (LieSubalgebra.subset_lieSpan hyP)).2
    · simp at hyI
  exact hle hx

private lemma slH_mem_parabolic_empty : slH ∈ parabolic Sl2 cartanH sl2Base ∅ := by
  rw [parabolic]
  exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨rfl, rfl⟩))

private lemma slE_mem_parabolic_empty : slE ∈ parabolic Sl2 cartanH sl2Base ∅ := by
  rw [parabolic]
  exact LieSubalgebra.subset_lieSpan
    (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨alphaRoot, Set.mem_iUnion.mpr ⟨isPos_alphaRoot, slE_mem_rootSpace⟩⟩)))

/-! Enveloping algebra actions for the two modules used below. -/

private lemma uea_lie_h_e :
    UniversalEnvelopingAlgebra.ι ℂ slH * UniversalEnvelopingAlgebra.ι ℂ slE -
      UniversalEnvelopingAlgebra.ι ℂ slE * UniversalEnvelopingAlgebra.ι ℂ slH =
      (2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ slE := by
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := Sl2)).map_lie slH slE
  have hbr : ⁅slH, slE⁆ = (2 : ℂ) • slE := by apply Sl2.ext <;> simp
  rw [hbr, map_smul] at h
  exact h.symm

private lemma uea_lie_h_f :
    UniversalEnvelopingAlgebra.ι ℂ slH * UniversalEnvelopingAlgebra.ι ℂ slF -
      UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slH =
      (-2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ slF := by
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := Sl2)).map_lie slH slF
  have hbr : ⁅slH, slF⁆ = (-2 : ℂ) • slF := by apply Sl2.ext <;> simp
  rw [hbr, map_smul] at h
  exact h.symm

private lemma uea_lie_e_f :
    UniversalEnvelopingAlgebra.ι ℂ slE * UniversalEnvelopingAlgebra.ι ℂ slF -
      UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slE =
      UniversalEnvelopingAlgebra.ι ℂ slH := by
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := Sl2)).map_lie slE slF
  have hbr : ⁅slE, slF⁆ = slH := by apply Sl2.ext <;> simp
  rw [hbr] at h
  exact h.symm

private noncomputable def mkSl2AlgHom {V : Type} [AddCommGroup V] [Module ℂ V]
    (fH fE fF : Module.End ℂ V)
    (hef : fE * fF - fF * fE = fH)
    (hhe : fH * fE - fE * fH = (2 : ℂ) • fE)
    (hhf : fH * fF - fF * fH = (-2 : ℂ) • fF) :
    UniversalEnvelopingAlgebra ℂ Sl2 →ₐ[ℂ] Module.End ℂ V :=
  letI := LieRing.ofAssociativeRing (A := Module.End ℂ V)
  letI := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := Module.End ℂ V)
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun x => x.h • fH + x.e • fE + x.f • fF
      map_add' := fun x y => by
        change (x.h + y.h) • fH + (x.e + y.e) • fE + (x.f + y.f) • fF = _
        simp only [add_smul]; abel
      map_smul' := fun c x => by
        change (c * x.h) • fH + (c * x.e) • fE + (c * x.f) • fF = _
        simp only [smul_add, mul_smul]; rfl
      map_lie' := fun {x y} => by
        change (x.e * y.f - x.f * y.e) • fH +
            (2 * (x.h * y.e - x.e * y.h)) • fE +
            (-2 * (x.h * y.f - x.f * y.h)) • fF =
          (x.h • fH + x.e • fE + x.f • fF) * (y.h • fH + y.e • fE + y.f • fF) -
          (y.h • fH + y.e • fE + y.f • fF) * (x.h • fH + x.e • fE + x.f • fF)
        ext v
        have h1v := LinearMap.congr_fun hef v
        have h2v := LinearMap.congr_fun hhe v
        have h3v := LinearMap.congr_fun hhf v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
          LinearMap.add_apply, map_add, map_smul] at h1v h2v h3v ⊢
        have h2' : (2 * (x.h * y.e - x.e * y.h)) • fE v =
            (x.h * y.e - x.e * y.h) • (fH (fE v) - fE (fH v)) := by
          rw [h2v, smul_smul]; congr 1; ring
        have h3' : (-2 * (x.h * y.f - x.f * y.h)) • fF v =
            (x.h * y.f - x.f * y.h) • (fH (fF v) - fF (fH v)) := by
          rw [h3v, smul_smul]; congr 1; ring
        conv_lhs => rw [← h1v, h2', h3']
        module }

private lemma mkSl2AlgHom_ι {V : Type} [AddCommGroup V] [Module ℂ V]
    (fH fE fF : Module.End ℂ V) (hef hhe hhf) (x : Sl2) :
    mkSl2AlgHom fH fE fF hef hhe hhf (UniversalEnvelopingAlgebra.ι ℂ x) =
      x.h • fH + x.e • fE + x.f • fF := by
  simp [mkSl2AlgHom]

private structure Sl2Mod (V : Type) (tag : ℕ) where
  val : V

private lemma Sl2Mod.ext {V : Type} {tag : ℕ} {x y : Sl2Mod V tag} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance {V : Type} {tag : ℕ} [Zero V] : Zero (Sl2Mod V tag) := ⟨⟨0⟩⟩
private instance {V : Type} {tag : ℕ} [Add V] : Add (Sl2Mod V tag) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance {V : Type} {tag : ℕ} [Neg V] : Neg (Sl2Mod V tag) := ⟨fun a => ⟨-a.val⟩⟩
private instance {V : Type} {tag : ℕ} [Sub V] : Sub (Sl2Mod V tag) := ⟨fun a b => ⟨a.val - b.val⟩⟩

@[simp] private lemma Sl2Mod.zero_val {V : Type} {tag : ℕ} [Zero V] : (0 : Sl2Mod V tag).val = 0 := rfl
@[simp] private lemma Sl2Mod.add_val {V : Type} {tag : ℕ} [Add V] (a b : Sl2Mod V tag) :
    (a + b).val = a.val + b.val := rfl
@[simp] private lemma Sl2Mod.neg_val {V : Type} {tag : ℕ} [Neg V] (a : Sl2Mod V tag) :
    (-a).val = -a.val := rfl
@[simp] private lemma Sl2Mod.sub_val {V : Type} {tag : ℕ} [Sub V] (a b : Sl2Mod V tag) :
    (a - b).val = a.val - b.val := rfl

private instance {V : Type} {tag : ℕ} [AddCommGroup V] : AddCommGroup (Sl2Mod V tag) where
  add_assoc := fun _ _ _ => Sl2Mod.ext (add_assoc _ _ _)
  zero_add := fun _ => Sl2Mod.ext (zero_add _)
  add_zero := fun _ => Sl2Mod.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun _ => Sl2Mod.ext (neg_add_cancel _)
  add_comm := fun _ _ => Sl2Mod.ext (add_comm _ _)
  sub_eq_add_neg := fun _ _ => Sl2Mod.ext (sub_eq_add_neg _ _)

private noncomputable abbrev mkSl2ModModule {V : Type} [AddCommGroup V] [Module ℂ V] (tag : ℕ)
    (fH fE fF : Module.End ℂ V)
    (hef : fE * fF - fF * fE = fH)
    (hhe : fH * fE - fE * fH = (2 : ℂ) • fE)
    (hhf : fH * fF - fF * fH = (-2 : ℂ) • fF) :
    Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag) :=
  let ρ := mkSl2AlgHom fH fE fF hef hhe hhf
  { smul := fun r x => ⟨ρ r x.val⟩
    one_smul := fun x => Sl2Mod.ext (by change ρ 1 x.val = x.val; rw [map_one]; rfl)
    mul_smul := fun r s x => Sl2Mod.ext (by change ρ (r * s) x.val = ρ r (ρ s x.val); rw [map_mul]; rfl)
    smul_zero := fun r => Sl2Mod.ext (by change ρ r 0 = 0; exact map_zero (ρ r))
    smul_add := fun r x y => Sl2Mod.ext (by change ρ r (x.val + y.val) = ρ r x.val + ρ r y.val; exact map_add (ρ r) x.val y.val)
    add_smul := fun r s x => Sl2Mod.ext (by change ρ (r + s) x.val = ρ r x.val + ρ s x.val; rw [map_add]; rfl)
    zero_smul := fun x => Sl2Mod.ext (by change ρ 0 x.val = 0; rw [map_zero]; rfl) }

private noncomputable instance {V : Type} {tag : ℕ} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag)] :
    Module ℂ (Sl2Mod V tag) :=
  Module.restrictScalars ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag)

private noncomputable instance {V : Type} {tag : ℕ} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag)] :
    IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag) :=
  IsScalarTower.restrictScalars ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag)

private noncomputable instance {V : Type} {tag : ℕ} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod V tag)]
    (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2)) :
    IsScalarTower ℂ S (Sl2Mod V tag) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private lemma smul_csmul_comm {M : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2)}
    (r : UniversalEnvelopingAlgebra ℂ Sl2) (c : ℂ) (m : M) :
    r • (c • m) = c • (r • m) := by
  change r • (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • m) =
    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • (r • m)
  rw [smul_smul, smul_smul, Algebra.commutes]

private lemma mkSl2_hom_ext {M N : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2)}
    (φ : M →ₗ[ℂ] N)
    (hH : ∀ m : M, φ (UniversalEnvelopingAlgebra.ι ℂ slH • m) = UniversalEnvelopingAlgebra.ι ℂ slH • φ m)
    (hE : ∀ m : M, φ (UniversalEnvelopingAlgebra.ι ℂ slE • m) = UniversalEnvelopingAlgebra.ι ℂ slE • φ m)
    (hF : ∀ m : M, φ (UniversalEnvelopingAlgebra.ι ℂ slF • m) = UniversalEnvelopingAlgebra.ι ℂ slF • φ m) :
    ∃ ψ : M ⟶ N, ∀ m : M, ψ.hom m = φ m := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := {r | ∀ m : M, φ (r • m) = r • φ m}
      mul_mem' := fun {a b} ha hb m => by rw [mul_smul, ha, hb, mul_smul]
      one_mem' := fun m => by simp
      add_mem' := fun {a b} ha hb m => by rw [add_smul, map_add, ha, hb, add_smul]
      zero_mem' := fun m => by simp
      algebraMap_mem' := fun c m => by
        change φ (c • m) = c • φ m
        exact map_smul φ c m }
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    intro r _
    let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
    let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
    let _ := LieRing.ofAssociativeRing (A := S)
    let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := S)
    let fLie : Sl2 →ₗ⁅ℂ⁆ S :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, fun m => by
          rw [sl2_decomp x]
          simp only [map_add, map_smul, add_smul, smul_assoc, map_add, map_smul, hH, hE, hF]⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x)
        map_lie' := fun {x y} => Subtype.ext <|
          (UniversalEnvelopingAlgebra.ι ℂ (L := Sl2)).map_lie x y }
    have hcomp : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ fLie) =
        AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ Sl2) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp [fLie]
    have hr := AlgHom.congr_fun hcomp r
    change (UniversalEnvelopingAlgebra.lift ℂ fLie r).1 = r at hr
    rw [← hr]
    exact (UniversalEnvelopingAlgebra.lift ℂ fLie r).2
  refine ⟨ModuleCat.ofHom
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r m => by
        have hr : r ∈ S := by rw [hS]; trivial
        exact hr m }, fun _ => rfl⟩

private lemma uea_parabolic_empty_mem_sub {M : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2)}
    (W : Submodule ℂ M)
    (hH : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slH • w ∈ W)
    (hE : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slE • w ∈ W)
    {m : M} (hm : m ∈ W) :
    ∀ u ∈ Submodule.span (ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)) ({m} : Set M), u ∈ W := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := {r | ∀ w ∈ W, r • w ∈ W}
      mul_mem' := fun {a b} ha hb w hw => by rw [mul_smul]; exact ha _ (hb w hw)
      one_mem' := fun w hw => by simpa using hw
      add_mem' := fun {a b} ha hb w hw => by rw [add_smul]; exact W.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun _ _ => by simp
      algebraMap_mem' := fun c w hw => W.smul_mem c hw }
  have hle : ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅) ≤ S := by
    rintro _ ⟨r, rfl⟩
    let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
    let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
    let _ := LieRing.ofAssociativeRing (A := S)
    let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := S)
    let φ := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (parabolic Sl2 cartanH sl2Base ∅).incl)
    let fLie : parabolic Sl2 cartanH sl2Base ∅ →ₗ⁅ℂ⁆ S :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ (x : Sl2), fun w hw => by
          have hf : (x : Sl2).f = 0 := mem_parabolic_empty_f_eq_zero x.1 x.2
          have hx : (x : Sl2) = x.1.h • slH + x.1.e • slE := by
            apply Sl2.ext <;> simp [hf]
          rw [hx, map_add, map_smul, map_smul, add_smul]
          refine W.add_mem ?_ ?_
          · rw [show (x.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • w =
                x.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • w) from by
                rw [Algebra.smul_def, mul_smul]; rfl]
            exact W.smul_mem _ (hH w hw)
          · rw [show (x.1.e • UniversalEnvelopingAlgebra.ι ℂ slE) • w =
                x.1.e • (UniversalEnvelopingAlgebra.ι ℂ slE • w) from by
                rw [Algebra.smul_def, mul_smul]; rfl]
            exact W.smul_mem _ (hE w hw)⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        map_lie' := fun {x y} => Subtype.ext <| (UniversalEnvelopingAlgebra.ι ℂ).map_lie x.1 y.1 }
    have hcomp : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ fLie) = φ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp [φ, fLie]
    have hr := AlgHom.congr_fun hcomp r
    change φ r ∈ S
    rw [← hr]
    exact (UniversalEnvelopingAlgebra.lift ℂ fLie r).2
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => rcases Set.mem_singleton_iff.mp hx with rfl; exact hm
  | zero => exact W.zero_mem
  | add _ _ _ _ ha hb => exact W.add_mem ha hb
  | smul r x _ hx => exact hle r.2 x hx

private def wtOf (c : ℂ) : Module.Dual ℂ cartanH where
  toFun x := c * x.1.h
  map_add' x y := by change c * (x.1.h + y.1.h) = c * x.1.h + c * y.1.h; ring
  map_smul' r x := by change c * (r * x.1.h) = r * (c * x.1.h); ring

private noncomputable instance : Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod ℂ 0) :=
  mkSl2ModModule (V := ℂ) 0 0 0 0 (by simp) (by simp) (by simp)

private noncomputable abbrev L0Raw : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2) :=
  ModuleCat.of (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod ℂ 0)

private lemma L0Raw_smul_ι (x : Sl2) (v : L0Raw) :
    UniversalEnvelopingAlgebra.ι ℂ x • v = 0 := by
  apply Sl2Mod.ext
  change (mkSl2AlgHom (V := ℂ) 0 0 0 _ _ _ (UniversalEnvelopingAlgebra.ι ℂ x)) v.val = 0
  rw [mkSl2AlgHom_ι]; simp

private lemma L0Raw_csmul (c : ℂ) (v : L0Raw) : (c • v).val = c * v.val := by
  change (mkSl2AlgHom (V := ℂ) 0 0 0 _ _ _ (algebraMap ℂ _ c)) v.val = c * v.val
  rw [AlgHom.commutes]; rfl

private lemma L0Raw_in_O : isInCategoryO Sl2 cartanH sl2Base ∅ L0Raw := by
  have hfinC : FiniteDimensional ℂ L0Raw :=
    Module.Finite.of_surjective
      ({ toFun := fun c : ℂ => (⟨c⟩ : L0Raw)
         map_add' := fun _ _ => rfl
         map_smul' := fun c v => Sl2Mod.ext (by rw [L0Raw_csmul]; rfl) } : ℂ →ₗ[ℂ] L0Raw)
      (fun x => ⟨x.val, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun N => ?_⟩
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (N.restrictScalars ℂ)
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      have : x ∈ N.restrictScalars ℂ := by rw [← hs]; exact Submodule.subset_span hx
      exact this
    · intro x hx
      have hx' : x ∈ Submodule.span ℂ (s : Set L0Raw) := by rw [hs]; exact hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span hu
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c u _ hu =>
        change algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • u ∈ _
        exact Submodule.smul_mem _ _ hu
  · ext v
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_iSup_of_mem (wtOf 0) fun h => ?_
    rw [L0Raw_smul_ι]
    apply Sl2Mod.ext
    rw [L0Raw_csmul]; simp [wtOf]
  · intro m
    exact Module.Finite.of_injective
      (Submodule.subtype ((Submodule.span (ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)) ({m} : Set L0Raw)).restrictScalars ℂ))
      Subtype.val_injective

private noncomputable abbrev L0 : CategoryO Sl2 cartanH sl2Base ∅ := ⟨L0Raw, L0Raw_in_O⟩

private lemma L0_isSimpleHighestWeight :
    IsSimpleHighestWeight Sl2 cartanH sl2Base ∅ L0 (wtOf 0) := by
  let v1 : L0Raw := ⟨1⟩
  have hv1 : v1 ≠ 0 := by intro h; have := congrArg Sl2Mod.val h; norm_num [v1] at this
  refine ⟨?_, ⟨v1, hv1, ?_, ?_⟩⟩
  · have hnt : Nontrivial (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L0Raw) :=
      ⟨⟨⊥, ⊤, fun h => hv1 (by
        have : v1 ∈ (⊥ : Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L0Raw) := by rw [h]; trivial
        exact this)⟩⟩
    let _ : IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L0Raw) :=
      @IsSimpleOrder.of_forall_eq_top (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L0Raw) _ _ hnt
        fun N hN => by
          obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          have hv_val : v.val ≠ 0 := fun h => hv0 (Sl2Mod.ext h)
          rw [eq_top_iff]
          intro w _
          have hw : w = algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (w.val * v.val⁻¹) • v := by
            apply Sl2Mod.ext
            change w.val = ((w.val * v.val⁻¹) • v).val
            rw [L0Raw_csmul]
            field_simp [hv_val]
          rw [hw]
          exact N.smul_mem _ hvN
    exact ⟨⟩
  · intro h
    rw [L0Raw_smul_ι]
    apply Sl2Mod.ext
    rw [L0Raw_csmul]; simp [wtOf]
  · intro x
    exact L0Raw_smul_ι x.1 v1

private noncomputable def MH : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => (Finsupp.lsingle n).comp ((-2 - 2 * (n : ℂ)) • LinearMap.id)

private noncomputable def MF : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => Finsupp.lsingle (n + 1)

private noncomputable def ME : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => match n with
    | 0 => 0
    | k + 1 => (Finsupp.lsingle k).comp ((-((k + 1 : ℂ) * (k + 2 : ℂ))) • LinearMap.id)

private lemma MH_single (n : ℕ) (c : ℂ) :
    MH (Finsupp.single n c) = Finsupp.single n ((-2 - 2 * (n : ℂ)) * c) := by
  simp [MH]

private lemma MF_single (n : ℕ) (c : ℂ) :
    MF (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [MF]

private lemma ME_single_zero (c : ℂ) : ME (Finsupp.single 0 c) = 0 := by
  simp [ME]

private lemma ME_single_succ (k : ℕ) (c : ℂ) :
    ME (Finsupp.single (k + 1) c) = Finsupp.single k ((-((k + 1 : ℂ) * (k + 2 : ℂ))) * c) := by
  simp [ME]

private lemma M_ef : ME * MF - MF * ME = MH := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  cases n with
  | zero =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, MF_single, ME_single_zero, ME_single_succ, MH_single, map_zero, sub_zero]
    congr 1; push_cast; ring
  | succ k =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, MF_single, ME_single_succ, MH_single, ← Finsupp.single_sub]
    congr 1; push_cast; ring

private lemma M_he : MH * ME - ME * MH = (2 : ℂ) • ME := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  cases n with
  | zero =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, ME_single_zero, MH_single, map_zero,
      sub_self, smul_zero]
  | succ k =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, ME_single_succ, MH_single,
      ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1; push_cast; ring

private lemma M_hf : MH * MF - MF * MH = (-2 : ℂ) • MF := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    Module.End.mul_apply, LinearMap.smul_apply, MF_single, MH_single,
    ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
  congr 1; push_cast; ring

private noncomputable instance : Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (ℕ →₀ ℂ) 2) :=
  mkSl2ModModule 2 MH ME MF M_ef M_he M_hf

private noncomputable abbrev Mneg2Raw : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2) :=
  ModuleCat.of (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (ℕ →₀ ℂ) 2)

private lemma Mneg2Raw_smul_H (v : Mneg2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slH • v).val = MH v.val := by
  change (mkSl2AlgHom MH ME MF M_ef M_he M_hf (UniversalEnvelopingAlgebra.ι ℂ slH)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma Mneg2Raw_smul_E (v : Mneg2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slE • v).val = ME v.val := by
  change (mkSl2AlgHom MH ME MF M_ef M_he M_hf (UniversalEnvelopingAlgebra.ι ℂ slE)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma Mneg2Raw_smul_F (v : Mneg2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slF • v).val = MF v.val := by
  change (mkSl2AlgHom MH ME MF M_ef M_he M_hf (UniversalEnvelopingAlgebra.ι ℂ slF)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma Mneg2Raw_csmul (c : ℂ) (v : Mneg2Raw) : (c • v).val = c • v.val := by
  change (mkSl2AlgHom MH ME MF M_ef M_he M_hf (algebraMap ℂ _ c)) v.val = c • v.val
  rw [AlgHom.commutes]; rfl

private lemma ME_pow_single_lt : ∀ (k j : ℕ) (c : ℂ), j < k → (ME ^ k) (Finsupp.single j c) = 0 := by
  intro k
  induction k with
  | zero => intro j _ hj; omega
  | succ k ih =>
    intro j c hj
    rw [pow_succ, Module.End.mul_apply]
    cases j with
    | zero => rw [ME_single_zero, map_zero]
    | succ j' =>
      rw [ME_single_succ]
      exact ih j' _ (by omega)

private lemma ME_pow_single_eq (k : ℕ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ c : ℂ, (ME ^ k) (Finsupp.single k c) = Finsupp.single 0 (a * c) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, fun c => by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, hpow⟩ := ih
    refine ⟨a * (-((k + 1 : ℂ) * (k + 2 : ℂ))), ?_, fun c => ?_⟩
    · refine mul_ne_zero ha (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
      · exact_mod_cast Nat.succ_ne_zero k
      · exact_mod_cast Nat.succ_ne_zero (k + 1)
    · rw [pow_succ, Module.End.mul_apply, ME_single_succ, hpow, mul_assoc]

private lemma Mneg2Raw_pow_E_smul (k : ℕ) (v : Mneg2Raw) :
    (((UniversalEnvelopingAlgebra.ι ℂ slE) ^ k) • v).val = (ME ^ k) v.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul, Mneg2Raw_smul_E, ih]; rfl

private lemma Mneg2Raw_pow_F_smul (k : ℕ) (v : Mneg2Raw) :
    (((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k) • v).val = (MF ^ k) v.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul, Mneg2Raw_smul_F, ih]; rfl

private lemma MF_pow_single_zero (k : ℕ) (c : ℂ) :
    (MF ^ k) (Finsupp.single 0 c) = Finsupp.single k c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, MF_single]

private lemma Mneg2Raw_sum_val {ι : Type*} (s : Finset ι) (f : ι → Mneg2Raw) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma Mneg2Raw_isSimple : IsSimpleModule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw := by
  let w0 : Mneg2Raw := ⟨Finsupp.single 0 (1 : ℂ)⟩
  have hw0_ne : w0 ≠ 0 := by intro h; have := congrArg Sl2Mod.val h; simp [w0] at this
  have hnt : Nontrivial (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw) :=
    ⟨⟨⊥, ⊤, fun h => hw0_ne (by
      have : w0 ∈ (⊥ : Submodule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw) := by rw [h]; trivial
      exact this)⟩⟩
  have hso : IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw) := by
    refine @IsSimpleOrder.of_forall_eq_top (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw) _ _ hnt
      fun N hN => ?_
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hv_val : v.val ≠ 0 := fun h => hv0 (Sl2Mod.ext h)
    have hsupp : v.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv_val
    let k := v.val.support.max' hsupp
    have hk_mem : k ∈ v.val.support := Finset.max'_mem _ hsupp
    have hvk : v.val k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
    obtain ⟨a, ha, hpow⟩ := ME_pow_single_eq k
    have hEk_mem : ((UniversalEnvelopingAlgebra.ι ℂ slE) ^ k) • v ∈ N := N.smul_mem _ hvN
    have hEk_eq : ((UniversalEnvelopingAlgebra.ι ℂ slE) ^ k) • v =
        ⟨Finsupp.single 0 (a * v.val k)⟩ := by
      apply Sl2Mod.ext
      rw [Mneg2Raw_pow_E_smul]
      have hvsum : v.val = ∑ j ∈ v.val.support, Finsupp.single j (v.val j) := (Finsupp.sum_single v.val).symm
      conv_lhs => rw [hvsum]
      rw [map_sum, ← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ j ∈ v.val.support.erase k, (ME ^ k) (Finsupp.single j (v.val j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < k := lt_of_le_of_ne (Finset.le_max' _ j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)
        exact ME_pow_single_lt k j (v.val j) hlt
      rw [hrest, add_zero, hpow]
    rw [hEk_eq] at hEk_mem
    have hw0_in : w0 ∈ N := by
      have hne : a * v.val k ≠ 0 := mul_ne_zero ha hvk
      have hsm := N.smul_mem (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (a * v.val k)⁻¹) hEk_mem
      convert hsm using 1
      apply Sl2Mod.ext
      change w0.val = ((a * v.val k)⁻¹ • (⟨Finsupp.single 0 (a * v.val k)⟩ : Mneg2Raw)).val
      rw [Mneg2Raw_csmul, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hne]
    have hwn_in : ∀ n : ℕ, (⟨Finsupp.single n (1 : ℂ)⟩ : Mneg2Raw) ∈ N := by
      intro n
      have h := N.smul_mem ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ n) hw0_in
      convert h using 1
      apply Sl2Mod.ext
      rw [Mneg2Raw_pow_F_smul, MF_pow_single_zero]
    rw [eq_top_iff]
    intro u _
    have husum : u = ∑ n ∈ u.val.support, algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (u.val n) •
        (⟨Finsupp.single n (1 : ℂ)⟩ : Mneg2Raw) := by
      apply Sl2Mod.ext
      rw [Mneg2Raw_sum_val]
      conv_lhs => rw [← Finsupp.sum_single u.val]
      refine Finset.sum_congr rfl fun n _ => ?_
      change Finsupp.single n (u.val n) = (u.val n • (⟨Finsupp.single n (1 : ℂ)⟩ : Mneg2Raw)).val
      rw [Mneg2Raw_csmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [husum]
    exact N.sum_mem fun n _ => N.smul_mem _ (hwn_in n)
  let _ : IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw) := hso
  exact ⟨⟩

private lemma Mneg2Raw_in_O : isInCategoryO Sl2 cartanH sl2Base ∅ Mneg2Raw := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun N => ?_⟩
    have := Mneg2Raw_isSimple
    rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
    · exact Submodule.fg_bot
    · refine ⟨{⟨Finsupp.single 0 (1 : ℂ)⟩}, ?_⟩
      rcases IsSimpleOrder.eq_bot_or_eq_top
          (Submodule.span (UniversalEnvelopingAlgebra ℂ Sl2) ({⟨Finsupp.single 0 (1 : ℂ)⟩} : Set Mneg2Raw)) with h | h
      · exfalso
        have hmem : (⟨Finsupp.single 0 (1 : ℂ)⟩ : Mneg2Raw) ∈ (⊥ : Submodule _ Mneg2Raw) :=
          h ▸ Submodule.subset_span (Set.mem_singleton _)
        have := congrArg Sl2Mod.val hmem
        simp at this
      · simpa only [Finset.coe_singleton] using h
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have hvsum : v = ∑ n ∈ v.val.support, (⟨Finsupp.single n (v.val n)⟩ : Mneg2Raw) := by
      apply Sl2Mod.ext
      rw [Mneg2Raw_sum_val]
      exact (Finsupp.sum_single v.val).symm
    rw [hvsum]
    refine Submodule.sum_mem _ fun n _ => ?_
    refine Submodule.mem_iSup_of_mem (wtOf (-2 - 2 * (n : ℂ))) fun h => ?_
    have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
    rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • (⟨Finsupp.single n (v.val n)⟩ : Mneg2Raw) =
        h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨Finsupp.single n (v.val n)⟩ : Mneg2Raw)) from by
        rw [Algebra.smul_def, mul_smul]; rfl]
    apply Sl2Mod.ext
    rw [Mneg2Raw_csmul, Mneg2Raw_smul_H, MH_single, Mneg2Raw_csmul]
    simp only [Finsupp.smul_single, smul_eq_mul]
    congr 1
    change h.1.h * ((-2 - 2 * (n : ℂ)) * v.val n) = ((-2 - 2 * (n : ℂ)) * h.1.h) * v.val n
    ring
  · intro m
    let K : ℕ := m.val.support.sup id
    let W : Submodule ℂ Mneg2Raw :=
      { carrier := {u : Mneg2Raw | ∀ n, K < n → u.val n = 0}
        add_mem' := fun ha hb n hn => by simp [ha n hn, hb n hn]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c u hu n hn => by
          change (c • u).val n = 0
          rw [Mneg2Raw_csmul]; simp [hu n hn] }
    have hmW : m ∈ W := fun n hn => by
      by_contra hne
      have hle : n ≤ K := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      omega
    have hHW : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slH • w ∈ W := by
      intro w hw n hn
      rw [Mneg2Raw_smul_H]
      have : MH w.val = ∑ j ∈ w.val.support, Finsupp.single j ((-2 - 2 * (j : ℂ)) * w.val j) := by
        conv_lhs => rw [← Finsupp.sum_single w.val]
        change MH (∑ j ∈ w.val.support, Finsupp.single j (w.val j)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => MH_single j (w.val j)
      rw [this, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ n := fun h => Finsupp.mem_support_iff.mp hj (hw j (h ▸ hn))
      simp [hne]
    have hEW : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slE • w ∈ W := by
      intro w hw n hn
      rw [Mneg2Raw_smul_E]
      have : ME w.val = ∑ j ∈ w.val.support, ME (Finsupp.single j (w.val j)) := by
        conv_lhs => rw [← Finsupp.sum_single w.val]
        change ME (∑ j ∈ w.val.support, Finsupp.single j (w.val j)) = _
        rw [map_sum]
      rw [this, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      cases j with
      | zero => simp [ME_single_zero]
      | succ k =>
        rw [ME_single_succ]
        have hne : k ≠ n := fun h => Finsupp.mem_support_iff.mp hj (hw (k + 1) (by omega))
        simp [hne]
    have hsub := uea_parabolic_empty_mem_sub W hHW hEW hmW
    let proj : Submodule.span (ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)) ({m} : Set Mneg2Raw) →ₗ[ℂ]
        (Fin (K + 1) → ℂ) :=
      { toFun := fun u i => u.1.val i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun c u => by ext i; change (c • u.1).val i.1 = c * u.1.val i.1; rw [Mneg2Raw_csmul]; rfl }
    refine Module.Finite.of_injective proj fun a b hab => Subtype.ext (Sl2Mod.ext ?_)
    ext n
    by_cases hn : n < K + 1
    · exact congrFun hab ⟨n, hn⟩
    · rw [hsub a.1 a.2 n (by omega), hsub b.1 b.2 n (by omega)]

private noncomputable abbrev Mneg2 : CategoryO Sl2 cartanH sl2Base ∅ := ⟨Mneg2Raw, Mneg2Raw_in_O⟩

private lemma Mneg2_isGeneralizedVerma :
    IsGeneralizedVerma Sl2 cartanH sl2Base ∅ Mneg2 (wtOf (-2)) := by
  let S := ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)
  let w0 : Mneg2Raw := ⟨Finsupp.single 0 (1 : ℂ)⟩
  let W0 : Submodule ℂ Mneg2Raw := Submodule.span ℂ {w0}
  have hHW0 : ∀ w ∈ W0, UniversalEnvelopingAlgebra.ι ℂ slH • w ∈ W0 := by
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hcomm : UniversalEnvelopingAlgebra.ι ℂ slH • (c • w0) =
        c • (UniversalEnvelopingAlgebra.ι ℂ slH • w0) := by
      change UniversalEnvelopingAlgebra.ι ℂ slH • (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • w0) =
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • (UniversalEnvelopingAlgebra.ι ℂ slH • w0)
      rw [smul_smul, smul_smul, Algebra.commutes]
    rw [hcomm, Submodule.mem_span_singleton]
    refine ⟨-2 * c, Sl2Mod.ext ?_⟩
    rw [Mneg2Raw_csmul, Mneg2Raw_csmul, Mneg2Raw_smul_H, MH_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  have hEW0 : ∀ w ∈ W0, UniversalEnvelopingAlgebra.ι ℂ slE • w ∈ W0 := by
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hcomm : UniversalEnvelopingAlgebra.ι ℂ slE • (c • w0) =
        c • (UniversalEnvelopingAlgebra.ι ℂ slE • w0) := by
      change UniversalEnvelopingAlgebra.ι ℂ slE • (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • w0) =
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c • (UniversalEnvelopingAlgebra.ι ℂ slE • w0)
      rw [smul_smul, smul_smul, Algebra.commutes]
    rw [hcomm]
    have h0 : UniversalEnvelopingAlgebra.ι ℂ slE • w0 = 0 :=
      Sl2Mod.ext (by rw [Mneg2Raw_smul_E, ME_single_zero]; rfl)
    rw [h0, smul_zero]
    exact W0.zero_mem
  let V : Submodule S Mneg2Raw := Submodule.span S ({w0} : Set Mneg2Raw)
  have hVW0 : ∀ v : V, v.1 ∈ W0 := fun v =>
    uea_parabolic_empty_mem_sub W0 hHW0 hEW0 (Submodule.subset_span (Set.mem_singleton _)) v.1 v.2
  have hw0V : w0 ∈ V := Submodule.subset_span (Set.mem_singleton _)
  have hw0_ne : (⟨w0, hw0V⟩ : V) ≠ 0 := by
    intro h; have := congrArg (fun x : V => x.1.val 0) h; norm_num [w0] at this
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · let proj : V →ₗ[ℂ] ℂ :=
      { toFun := fun v => v.1.val 0
        map_add' := fun _ _ => rfl
        map_smul' := fun c v => by change (c • v.1).val 0 = c * v.1.val 0; rw [Mneg2Raw_csmul]; rfl }
    refine Module.Finite.of_injective proj fun a b hab => Subtype.ext ?_
    obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp (hVW0 a)
    obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp (hVW0 b)
    have hca' : a.1.val 0 = ca := by rw [← hca, Mneg2Raw_csmul]; simp [w0]
    have hcb' : b.1.val 0 = cb := by rw [← hcb, Mneg2Raw_csmul]; simp [w0]
    have hc : ca = cb := hca'.symm.trans (hab.trans hcb')
    rw [← hca, ← hcb, hc]
  · have hnt : Nontrivial (Submodule S V) :=
      ⟨⟨⊥, ⊤, fun h => hw0_ne (by
        have : (⟨w0, hw0V⟩ : V) ∈ (⊥ : Submodule S V) := by rw [h]; trivial
        exact this)⟩⟩
    let _ : IsSimpleOrder (Submodule S V) :=
      @IsSimpleOrder.of_forall_eq_top (Submodule S V) _ _ hnt fun K hK => by
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hVW0 v)
        have hc0 : c ≠ 0 := by
          intro hc0; subst hc0
          apply hv0
          apply Subtype.ext
          simpa using hc.symm
        have hw0K : (⟨w0, hw0V⟩ : V) ∈ K := by
          have hsm := K.smul_mem (⟨algebraMap ℂ _ c⁻¹, S.algebraMap_mem c⁻¹⟩ : S) hvK
          convert hsm using 1
          apply Subtype.ext
          change w0 = c⁻¹ • v.1
          rw [← hc, inv_smul_smul₀ hc0]
        rw [eq_top_iff]
        intro u _
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hVW0 u)
        have hsm := K.smul_mem (⟨algebraMap ℂ _ d, S.algebraMap_mem d⟩ : S) hw0K
        convert hsm using 1
        apply Subtype.ext
        exact hd.symm
    exact ⟨⟩
  · refine ⟨⟨w0, hw0V⟩, hw0_ne, ?_, ?_⟩
    · intro h
      have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
      rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • w0 =
          h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • w0) from by
          rw [Algebra.smul_def, mul_smul]; rfl]
      apply Sl2Mod.ext
      rw [Mneg2Raw_csmul, Mneg2Raw_smul_H, MH_single, Mneg2Raw_csmul]
      simp only [w0, Finsupp.smul_single, smul_eq_mul, wtOf]
      congr 1
      dsimp
      ring
    · intro x
      have hcoord := mem_nPlus_iff_coord x.1 x.2
      have hx : (x : Sl2) = x.1.e • slE := by apply Sl2.ext <;> simp [hcoord.1, hcoord.2]
      rw [hx, map_smul, show (x.1.e • UniversalEnvelopingAlgebra.ι ℂ slE) • w0 =
          x.1.e • (UniversalEnvelopingAlgebra.ι ℂ slE • w0) from by
          rw [Algebra.smul_def, mul_smul]; rfl]
      apply Sl2Mod.ext
      rw [Mneg2Raw_csmul, Mneg2Raw_smul_E, ME_single_zero, smul_zero]; rfl
  · intro N φ
    let n0 : N := φ ⟨w0, hw0V⟩
    have hH_n0 : UniversalEnvelopingAlgebra.ι ℂ slH • n0 = (-2 : ℂ) • n0 := by
      have hH_mem : UniversalEnvelopingAlgebra.ι ℂ slH ∈ S := by
        let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
        let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
        exact ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨slH, slH_mem_parabolic_empty⟩, by simp⟩
      have hmap := φ.map_smul ⟨UniversalEnvelopingAlgebra.ι ℂ slH, hH_mem⟩ ⟨w0, hw0V⟩
      have hval : (⟨UniversalEnvelopingAlgebra.ι ℂ slH, hH_mem⟩ : S) • (⟨w0, hw0V⟩ : V) =
          (⟨algebraMap ℂ _ (-2 : ℂ), S.algebraMap_mem (-2 : ℂ)⟩ : S) • (⟨w0, hw0V⟩ : V) := by
        apply Subtype.ext
        apply Sl2Mod.ext
        change (UniversalEnvelopingAlgebra.ι ℂ slH • w0).val = ((-2 : ℂ) • w0).val
        rw [Mneg2Raw_smul_H, MH_single, Mneg2Raw_csmul]
        simp [w0]
      rw [hval, φ.map_smul] at hmap
      exact hmap.symm
    have hE_n0 : UniversalEnvelopingAlgebra.ι ℂ slE • n0 = 0 := by
      have hE_mem : UniversalEnvelopingAlgebra.ι ℂ slE ∈ S := by
        let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
        let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
        exact ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨slE, slE_mem_parabolic_empty⟩, by simp⟩
      have hmap := φ.map_smul ⟨UniversalEnvelopingAlgebra.ι ℂ slE, hE_mem⟩ ⟨w0, hw0V⟩
      have hval : (⟨UniversalEnvelopingAlgebra.ι ℂ slE, hE_mem⟩ : S) • (⟨w0, hw0V⟩ : V) = 0 := by
        apply Subtype.ext
        apply Sl2Mod.ext
        change (UniversalEnvelopingAlgebra.ι ℂ slE • w0).val = 0
        rw [Mneg2Raw_smul_E, ME_single_zero]
      rw [hval, map_zero] at hmap
      exact hmap.symm
    have hH_Fk : ∀ k : ℕ, UniversalEnvelopingAlgebra.ι ℂ slH •
        ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0) =
        (-2 - 2 * (k : ℂ)) • ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0) := by
      intro k
      induction k with
      | zero => simpa using hH_n0
      | succ k ih =>
        rw [pow_succ', mul_smul]
        have hcomm : UniversalEnvelopingAlgebra.ι ℂ slH * UniversalEnvelopingAlgebra.ι ℂ slF =
            UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slH +
            (-2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ slF :=
          eq_add_of_sub_eq' uea_lie_h_f
        rw [← mul_smul, hcomm, add_smul, mul_smul, ih,
          show ((-2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ slF) • ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0) =
            (-2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ slF • ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0)) from by
            rw [Algebra.smul_def, mul_smul]; rfl,
          smul_csmul_comm, ← add_smul]
        congr 1; push_cast; ring
    have hE_Fk : ∀ k : ℕ, UniversalEnvelopingAlgebra.ι ℂ slE •
        ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ (k + 1) • n0) =
        (-((k + 1 : ℂ) * (k + 2 : ℂ))) • ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0) := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add, pow_one, pow_zero, one_smul]
        have hcomm : UniversalEnvelopingAlgebra.ι ℂ slE * UniversalEnvelopingAlgebra.ι ℂ slF =
            UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slE +
            UniversalEnvelopingAlgebra.ι ℂ slH :=
          eq_add_of_sub_eq' uea_lie_e_f
        rw [← mul_smul, hcomm, add_smul, mul_smul, hE_n0, smul_zero, zero_add, hH_n0]
        congr 1; norm_num
      | succ k ih =>
        rw [pow_succ' (UniversalEnvelopingAlgebra.ι ℂ slF) (k + 1), mul_smul]
        have hcomm : UniversalEnvelopingAlgebra.ι ℂ slE * UniversalEnvelopingAlgebra.ι ℂ slF =
            UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slE +
            UniversalEnvelopingAlgebra.ι ℂ slH :=
          eq_add_of_sub_eq' uea_lie_e_f
        rw [← mul_smul, hcomm, add_smul, mul_smul, ih, hH_Fk (k + 1),
          smul_csmul_comm, ← mul_smul, ← pow_succ', ← add_smul]
        congr 1; push_cast; ring
    let fC0 : (ℕ →₀ ℂ) →ₗ[ℂ] N :=
      Finsupp.lsum ℂ fun k =>
        LinearMap.toSpanSingleton ℂ N ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0)
    let fC : Mneg2Raw →ₗ[ℂ] N :=
      { toFun := fun m => fC0 m.val
        map_add' := fun a b => map_add fC0 a.val b.val
        map_smul' := fun c m => by
          change fC0 (c • m).val = c • fC0 m.val
          rw [Mneg2Raw_csmul, map_smul] }
    have hfC_single : ∀ k c, fC ⟨Finsupp.single k c⟩ = c • ((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k • n0) := by
      intro k c; simp [fC, fC0]
    obtain ⟨ψ, hψ⟩ := mkSl2_hom_ext fC
      (fun m => by
        have hmsum : m = ∑ k ∈ m.val.support, (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) :=
          Sl2Mod.ext (by rw [Mneg2Raw_sum_val]; exact (Finsupp.sum_single m.val).symm)
        conv_lhs => rw [hmsum, Finset.smul_sum, map_sum]
        conv_rhs => rw [hmsum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hact : UniversalEnvelopingAlgebra.ι ℂ slH • (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) =
            ⟨Finsupp.single k ((-2 - 2 * (k : ℂ)) * m.val k)⟩ :=
          Sl2Mod.ext (by rw [Mneg2Raw_smul_H, MH_single])
        rw [hact, hfC_single, hfC_single, smul_csmul_comm, hH_Fk k, smul_smul, mul_comm])
      (fun m => by
        have hmsum : m = ∑ k ∈ m.val.support, (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) :=
          Sl2Mod.ext (by rw [Mneg2Raw_sum_val]; exact (Finsupp.sum_single m.val).symm)
        conv_lhs => rw [hmsum, Finset.smul_sum, map_sum]
        conv_rhs => rw [hmsum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        cases k with
        | zero =>
          have hact : UniversalEnvelopingAlgebra.ι ℂ slE • (⟨Finsupp.single 0 (m.val 0)⟩ : Mneg2Raw) = 0 :=
            Sl2Mod.ext (by rw [Mneg2Raw_smul_E, ME_single_zero]; rfl)
          rw [hact, map_zero, hfC_single, pow_zero, one_smul, smul_csmul_comm, hE_n0, smul_zero]
        | succ k =>
          have hact : UniversalEnvelopingAlgebra.ι ℂ slE • (⟨Finsupp.single (k + 1) (m.val (k + 1))⟩ : Mneg2Raw) =
              ⟨Finsupp.single k ((-((k + 1 : ℂ) * (k + 2 : ℂ))) * m.val (k + 1))⟩ :=
            Sl2Mod.ext (by rw [Mneg2Raw_smul_E, ME_single_succ])
          rw [hact, hfC_single, hfC_single, smul_csmul_comm, hE_Fk k, smul_smul, mul_comm])
      (fun m => by
        have hmsum : m = ∑ k ∈ m.val.support, (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) :=
          Sl2Mod.ext (by rw [Mneg2Raw_sum_val]; exact (Finsupp.sum_single m.val).symm)
        conv_lhs => rw [hmsum, Finset.smul_sum, map_sum]
        conv_rhs => rw [hmsum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hact : UniversalEnvelopingAlgebra.ι ℂ slF • (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) =
            ⟨Finsupp.single (k + 1) (m.val k)⟩ :=
          Sl2Mod.ext (by rw [Mneg2Raw_smul_F, MF_single])
        rw [hact, hfC_single, hfC_single, smul_csmul_comm, ← mul_smul, ← pow_succ'])
    refine ⟨ψ, ?_, ?_⟩
    · intro v
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hVW0 v)
      have hv_eq : v = (⟨algebraMap ℂ _ c, S.algebraMap_mem c⟩ : S) • (⟨w0, hw0V⟩ : V) :=
        Subtype.ext hc.symm
      rw [hv_eq, φ.map_smul]
      change ψ.hom (c • w0) = c • n0
      rw [hψ, map_smul, hfC_single]
      simp [n0]
    · intro ψ' hψ'
      ext m
      have hmsum : m = ∑ k ∈ m.val.support, (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) :=
        Sl2Mod.ext (by rw [Mneg2Raw_sum_val]; exact (Finsupp.sum_single m.val).symm)
      rw [hmsum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsk : (⟨Finsupp.single k (m.val k)⟩ : Mneg2Raw) =
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (m.val k) * (UniversalEnvelopingAlgebra.ι ℂ slF) ^ k) • w0 := by
        apply Sl2Mod.ext
        rw [mul_smul]
        change Finsupp.single k (m.val k) = (m.val k • (((UniversalEnvelopingAlgebra.ι ℂ slF) ^ k) • w0)).val
        rw [Mneg2Raw_csmul, Mneg2Raw_pow_F_smul, MF_pow_single_zero,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsk, map_smul, map_smul, hψ' ⟨w0, hw0V⟩, hψ, hfC_single]
      simp [n0]

private noncomputable def simpleReflection : Weyl cartanH :=
  RootPairing.weylGroup.ofIdx (LieAlgebra.IsKilling.rootSystem cartanH) alphaRoot

private lemma rho_eq : rho sl2Base = wtOf 1 := by
  classical
  have hpos : Finset.univ.filter (fun a : cartanH.root => sl2Base.IsPos a) =
      {alphaRoot} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      rcases sl2_root_eq_or a with ha' | ha'
      · exact ha'
      · exact (not_isPos_negAlphaRoot (ha' ▸ ha)).elim
    · rintro rfl
      exact isPos_alphaRoot
  rw [rho, hpos, Finset.sum_singleton]
  ext h
  change (1 / 2 : ℂ) * (2 * h.1.h) = 1 * h.1.h
  ring

private lemma antidominant_neg2 : IsAntidominant sl2Base (wtOf (-2)) := by
  intro a ha n heq
  rcases sl2_root_eq_or a with rfl | rfl
  · rw [rho_eq] at heq
    change (wtOf (-2) + wtOf 1) (LieAlgebra.IsKilling.coroot alphaWeight) = _ at heq
    rw [coroot_alpha] at heq
    change (-2 : ℂ) * 1 + 1 * 1 = _ at heq
    have hn := congrArg Complex.re heq
    norm_num at hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · exact not_isPos_negAlphaRoot ha

private lemma dot_one_neg2 : dotAction sl2Base 1 (wtOf (-2)) = wtOf (-2) := by
  simp [dotAction]

private lemma dot_reflection_neg2 : dotAction sl2Base simpleReflection (wtOf (-2)) = wtOf 0 := by
  rw [dotAction, simpleReflection, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, rho_eq]
  ext h
  change (-2 : ℂ) * h.1.h + 1 * h.1.h -
    (wtOf (-2) + wtOf 1) (LieAlgebra.IsKilling.coroot alphaWeight) *
      (2 * h.1.h) - 1 * h.1.h = 0 * h.1.h
  rw [coroot_alpha]
  change (-2 : ℂ) * h.1.h + 1 * h.1.h -
    ((-2 : ℂ) * 1 + 1 * 1) * (2 * h.1.h) - 1 * h.1.h = 0 * h.1.h
  ring

private lemma simpleReflection_ne_one : simpleReflection ≠ 1 := by
  intro heq
  have he := dot_reflection_neg2
  rw [heq, dot_one_neg2] at he
  have hc := congrArg (fun f : Module.Dual ℂ cartanH => f slHC) he
  change (-2 : ℂ) * 1 = 0 * 1 at hc
  norm_num at hc

private lemma one_bruhat_reflection : BruhatLE sl2Base 1 simpleReflection := by
  let a : ↥sl2Base.support := ⟨alphaRoot, by simp [sl2Base]⟩
  have hz : coxeterLength sl2Base 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (s := {n | ∃ l : List ↥sl2Base.support,
      wordValue l = 1 ∧ l.length = n}) ⟨[], rfl, rfl⟩
  have hs : (coxeterLength sl2Base simpleReflection) ∈ {n | ∃ l : List ↥sl2Base.support,
      wordValue l = simpleReflection ∧ l.length = n} :=
    Nat.sInf_mem ⟨1, ⟨[a], by simp [wordValue, a, simpleReflection], rfl⟩⟩
  have hle : coxeterLength sl2Base simpleReflection ≤ 1 :=
    Nat.sInf_le (s := {n | ∃ l : List ↥sl2Base.support,
      wordValue l = simpleReflection ∧ l.length = n})
      ⟨[a], by simp [wordValue, a, simpleReflection], rfl⟩
  have hlen : coxeterLength sl2Base simpleReflection = 1 := by
    by_contra hn
    obtain ⟨l, hl, hlen⟩ := hs
    have hl0 : l.length = 0 := by omega
    have hnil := List.length_eq_zero_iff.mp hl0
    subst l
    exact simpleReflection_ne_one hl.symm
  exact ⟨[], [a], rfl, by simp [wordValue, a, simpleReflection], hz.symm, hlen.symm,
    List.nil_sublist _⟩

private lemma parabolic_empty : (parabolicWeyl (∅ : Finset cartanH.root)) = ⊥ := by
  simp [parabolicWeyl]

private lemma empty_longest : IsParabolicLongest sl2Base ∅ 1 := by
  refine ⟨Subgroup.one_mem _, ?_⟩
  intro a ha
  rw [parabolic_empty, Subgroup.mem_bot] at ha
  rw [ha]

private lemma empty_min (w : Weyl cartanH) : IsMinRep sl2Base ∅ w := by
  intro a ha
  rw [parabolic_empty, Subgroup.mem_bot] at ha
  simp [ha]

private lemma Mneg2_isSimpleHighestWeight :
    IsSimpleHighestWeight Sl2 cartanH sl2Base ∅ Mneg2 (wtOf (-2)) := by
  obtain ⟨V, _, _, ⟨v, hv, hweight, hkill⟩, _⟩ := Mneg2_isGeneralizedVerma
  exact ⟨Mneg2Raw_isSimple, ⟨v.1, fun hz => hv (Subtype.ext hz), hweight, hkill⟩⟩

private noncomputable def topVector : Mneg2Raw := ⟨Finsupp.single 0 1⟩

private lemma topVector_ne_zero : topVector ≠ 0 := by
  intro h
  have he := congrArg (fun v : Mneg2Raw => v.val 0) h
  simp [topVector] at he

private lemma id_Mneg2_ne_zero : (𝟙 Mneg2 : Mneg2 ⟶ Mneg2) ≠ 0 := by
  intro h
  exact topVector_ne_zero (congrArg (fun f : Mneg2 ⟶ Mneg2 => f.hom.hom topVector) h)

private lemma hom_Mneg2_L0_eq_zero (f : Mneg2 ⟶ L0) : f = 0 := by
  let f₀ := f.hom.hom
  have hH : UniversalEnvelopingAlgebra.ι ℂ slH • topVector = (-2 : ℂ) • topVector := by
    apply Sl2Mod.ext
    rw [Mneg2Raw_smul_H, Mneg2Raw_csmul]
    simp [topVector, MH_single]
  have hfH : f₀ ((-2 : ℂ) • topVector) = 0 := by
    rw [← hH, map_smul]
    exact L0Raw_smul_ι slH (f₀ topVector)
  have hf0 : f₀ topVector = 0 := by
    have he := (f₀.restrictScalars ℂ).map_smul (-2 : ℂ) topVector
    change f₀ ((-2 : ℂ) • topVector) = (-2 : ℂ) • f₀ topVector at he
    rw [hfH] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have hn : LinearMap.ker f₀ ≠ ⊥ := by
    intro hbot
    have hk : topVector ∈ LinearMap.ker f₀ := LinearMap.mem_ker.mpr hf0
    rw [hbot, Submodule.mem_bot] at hk
    exact topVector_ne_zero hk
  let _ := Mneg2Raw_isSimple
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ker_eq_top.mp ((IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hn)

private lemma extRank_self_pos : 0 < Module.rank ℂ (Abelian.Ext Mneg2 Mneg2 0) := by
  let e : Abelian.Ext Mneg2 Mneg2 0 ≃ₗ[ℂ] (Mneg2 ⟶ Mneg2) := Abelian.Ext.linearEquiv₀
  rw [rank_pos_iff_exists_ne_zero]
  refine ⟨e.symm (𝟙 _), ?_⟩
  intro h
  apply id_Mneg2_ne_zero
  simpa using congrArg e h

private lemma extRank_L0_zero : Module.rank ℂ (Abelian.Ext Mneg2 L0 0) = 0 := by
  let e : Abelian.Ext Mneg2 L0 0 ≃ₗ[ℂ] (Mneg2 ⟶ L0) := Abelian.Ext.linearEquiv₀
  rw [rank_zero_iff_forall_zero]
  intro v
  apply e.injective
  rw [map_zero]
  exact hom_Mneg2_L0_eq_zero (e v)

end OMA.P_mo_315460

open OMA.P_mo_315460 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315460.main) := by
  intro claim
  have h := claim Sl2 cartanH sl2Base ∅ (Finset.empty_subset _)
    (wtOf (-2)) antidominant_neg2 1 1 1 simpleReflection
    empty_longest (empty_min 1) (empty_min 1) (empty_min simpleReflection)
    (by simpa using one_bruhat_reflection) Mneg2 Mneg2 L0
    (by simpa only [one_mul, dot_one_neg2] using Mneg2_isGeneralizedVerma)
    (by simpa only [one_mul, dot_one_neg2] using Mneg2_isSimpleHighestWeight)
    (by simpa only [one_mul, dot_reflection_neg2] using L0_isSimpleHighestWeight) 0
  rw [extRank_L0_zero] at h
  exact (not_lt_of_ge h) extRank_self_pos
