import OMAStatements.S_mo_315483
import Mathlib

open CategoryTheory
open scoped ModuleCat
open OMA.S_mo_315483

namespace MO315483Disproof

/-! ### Part 1: Explicit complex Lie algebra sl_2 -/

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

/-! ### Part 2: U(Sl2)-module wrapper and the four explicit modules -/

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

/-! #### Weights μ = -2, lam = 0, ν = 2 -/

private def wtOf (c : ℂ) : Module.Dual ℂ cartanH where
  toFun x := c * x.1.h
  map_add' x y := by change c * (x.1.h + y.1.h) = c * x.1.h + c * y.1.h; ring
  map_smul' r x := by change c * (r * x.1.h) = r * (c * x.1.h); ring

private lemma weightLe_neg2_0 : WeightLe Sl2 cartanH sl2Base (wtOf (-2)) (wtOf 0) := by
  have hsub : wtOf 0 - wtOf (-2) = (LieAlgebra.IsKilling.rootSystem cartanH).root alphaRoot := by
    ext x; change 0 * x.1.h - (-2) * x.1.h = 2 * x.1.h; ring
  rw [WeightLe, hsub]
  exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp [sl2Base], rfl⟩

private lemma weightLe_0_2 : WeightLe Sl2 cartanH sl2Base (wtOf 0) (wtOf 2) := by
  have hsub : wtOf 2 - wtOf 0 = (LieAlgebra.IsKilling.rootSystem cartanH).root alphaRoot := by
    ext x; change 2 * x.1.h - 0 * x.1.h = 2 * x.1.h; ring
  rw [WeightLe, hsub]
  exact AddSubmonoid.subset_closure ⟨alphaRoot, by simp [sl2Base], rfl⟩

/-! #### Module 1: L(0) on Sl2Mod ℂ 0 -/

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

/-! #### Module 2: L(2) on Sl2Mod (Fin 3 → ℂ) 1 -/

private def L2H : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := ![2 * v 0, 0, -2 * v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def L2E : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := ![2 * v 1, 2 * v 2, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def L2F : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := ![0, v 0, v 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private lemma L2_ef : L2E * L2F - L2F * L2E = L2H := by
  ext v i; fin_cases i <;> simp [L2H, L2E, L2F]

private lemma L2_he : L2H * L2E - L2E * L2H = (2 : ℂ) • L2E := by
  ext v i; fin_cases i <;> simp [L2H, L2E]

private lemma L2_hf : L2H * L2F - L2F * L2H = (-2 : ℂ) • L2F := by
  ext v i; fin_cases i <;> simp [L2H, L2F]

private noncomputable instance : Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (Fin 3 → ℂ) 1) :=
  mkSl2ModModule 1 L2H L2E L2F L2_ef L2_he L2_hf

private noncomputable abbrev L2Raw : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2) :=
  ModuleCat.of (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (Fin 3 → ℂ) 1)

private lemma L2Raw_smul_H (v : L2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slH • v).val = L2H v.val := by
  change (mkSl2AlgHom L2H L2E L2F L2_ef L2_he L2_hf (UniversalEnvelopingAlgebra.ι ℂ slH)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma L2Raw_smul_E (v : L2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slE • v).val = L2E v.val := by
  change (mkSl2AlgHom L2H L2E L2F L2_ef L2_he L2_hf (UniversalEnvelopingAlgebra.ι ℂ slE)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma L2Raw_smul_F (v : L2Raw) :
    (UniversalEnvelopingAlgebra.ι ℂ slF • v).val = L2F v.val := by
  change (mkSl2AlgHom L2H L2E L2F L2_ef L2_he L2_hf (UniversalEnvelopingAlgebra.ι ℂ slF)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma L2Raw_csmul (c : ℂ) (v : L2Raw) : (c • v).val = c • v.val := by
  change (mkSl2AlgHom L2H L2E L2F L2_ef L2_he L2_hf (algebraMap ℂ _ c)) v.val = c • v.val
  rw [AlgHom.commutes]; rfl

private lemma L2Raw_in_O : isInCategoryO Sl2 cartanH sl2Base ∅ L2Raw := by
  have hfinC : FiniteDimensional ℂ L2Raw :=
    Module.Finite.of_surjective
      ({ toFun := fun v : Fin 3 → ℂ => (⟨v⟩ : L2Raw)
         map_add' := fun _ _ => rfl
         map_smul' := fun c v => Sl2Mod.ext (by rw [L2Raw_csmul]; rfl) } : (Fin 3 → ℂ) →ₗ[ℂ] L2Raw)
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
      have hx' : x ∈ Submodule.span ℂ (s : Set L2Raw) := by rw [hs]; exact hx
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
    have hv : v = (⟨![v.val 0, 0, 0]⟩ : L2Raw) + ⟨![0, v.val 1, 0]⟩ + ⟨![0, 0, v.val 2]⟩ := by
      apply Sl2Mod.ext; ext i; fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.mem_iSup_of_mem (wtOf 2) fun h => ?_
      have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
      rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • (⟨![v.val 0, 0, 0]⟩ : L2Raw) =
          h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨![v.val 0, 0, 0]⟩ : L2Raw)) from by
          rw [Algebra.smul_def, mul_smul]; rfl]
      apply Sl2Mod.ext
      rw [L2Raw_csmul, L2Raw_smul_H, L2Raw_csmul]
      ext i; fin_cases i <;> simp [L2H, wtOf]; ring
    · refine Submodule.mem_iSup_of_mem (wtOf 0) fun h => ?_
      have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
      rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • (⟨![0, v.val 1, 0]⟩ : L2Raw) =
          h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨![0, v.val 1, 0]⟩ : L2Raw)) from by
          rw [Algebra.smul_def, mul_smul]; rfl]
      apply Sl2Mod.ext
      rw [L2Raw_csmul, L2Raw_smul_H, L2Raw_csmul]
      ext i; fin_cases i <;> simp [L2H, wtOf]
    · refine Submodule.mem_iSup_of_mem (wtOf (-2)) fun h => ?_
      have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
      rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • (⟨![0, 0, v.val 2]⟩ : L2Raw) =
          h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨![0, 0, v.val 2]⟩ : L2Raw)) from by
          rw [Algebra.smul_def, mul_smul]; rfl]
      apply Sl2Mod.ext
      rw [L2Raw_csmul, L2Raw_smul_H, L2Raw_csmul]
      ext i; fin_cases i <;> simp [L2H, wtOf]; ring
  · intro m
    exact Module.Finite.of_injective
      (Submodule.subtype ((Submodule.span (ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)) ({m} : Set L2Raw)).restrictScalars ℂ))
      Subtype.val_injective

private noncomputable abbrev L2 : CategoryO Sl2 cartanH sl2Base ∅ := ⟨L2Raw, L2Raw_in_O⟩

private lemma L2_isSimpleHighestWeight :
    IsSimpleHighestWeight Sl2 cartanH sl2Base ∅ L2 (wtOf 2) := by
  let e0 : L2Raw := ⟨![1, 0, 0]⟩
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrFun (congrArg Sl2Mod.val h) 0; norm_num [e0] at this
  refine ⟨?_, ⟨e0, he0_ne, ?_, ?_⟩⟩
  · have hnt : Nontrivial (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L2Raw) :=
      ⟨⟨⊥, ⊤, fun h => he0_ne (by
        have : e0 ∈ (⊥ : Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L2Raw) := by rw [h]; trivial
        exact this)⟩⟩
    let _ : IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L2Raw) :=
      @IsSimpleOrder.of_forall_eq_top (Submodule (UniversalEnvelopingAlgebra ℂ Sl2) L2Raw) _ _ hnt
        fun N hN => by
          obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          have he0_in : e0 ∈ N := by
            by_cases h2 : v.val 2 ≠ 0
            · have hEE : UniversalEnvelopingAlgebra.ι ℂ slE • (UniversalEnvelopingAlgebra.ι ℂ slE • v) ∈ N :=
                N.smul_mem _ (N.smul_mem _ hvN)
              have heq : UniversalEnvelopingAlgebra.ι ℂ slE • (UniversalEnvelopingAlgebra.ι ℂ slE • v) =
                  algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (4 * v.val 2) • e0 := by
                apply Sl2Mod.ext
                rw [L2Raw_smul_E, L2Raw_smul_E]
                change L2E (L2E v.val) = ((4 * v.val 2) • e0).val
                rw [L2Raw_csmul]
                ext i; fin_cases i <;> simp [L2E, e0]; ring
              rw [heq] at hEE
              have h4 : (4 : ℂ) * v.val 2 ≠ 0 := mul_ne_zero (by norm_num) h2
              have hsm := N.smul_mem (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (4 * v.val 2)⁻¹) hEE
              rw [smul_smul, ← map_mul, inv_mul_cancel₀ h4, map_one, one_smul] at hsm
              exact hsm
            · push Not at h2
              by_cases h1 : v.val 1 ≠ 0
              · have hE : UniversalEnvelopingAlgebra.ι ℂ slE • v ∈ N := N.smul_mem _ hvN
                have heq : UniversalEnvelopingAlgebra.ι ℂ slE • v =
                    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (2 * v.val 1) • e0 := by
                  apply Sl2Mod.ext
                  rw [L2Raw_smul_E]
                  change L2E v.val = ((2 * v.val 1) • e0).val
                  rw [L2Raw_csmul]
                  ext i; fin_cases i <;> simp [L2E, e0, h2]
                rw [heq] at hE
                have h2' : (2 : ℂ) * v.val 1 ≠ 0 := mul_ne_zero (by norm_num) h1
                have hsm := N.smul_mem (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (2 * v.val 1)⁻¹) hE
                rw [smul_smul, ← map_mul, inv_mul_cancel₀ h2', map_one, one_smul] at hsm
                exact hsm
              · push Not at h1
                have h0 : v.val 0 ≠ 0 := by
                  intro h0
                  apply hv0
                  apply Sl2Mod.ext
                  ext i; fin_cases i <;> assumption
                have heq : v = algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (v.val 0) • e0 := by
                  apply Sl2Mod.ext
                  change v.val = ((v.val 0) • e0).val
                  rw [L2Raw_csmul]
                  ext i; fin_cases i <;> simp [e0, h1, h2]
                rw [heq] at hvN
                have hsm := N.smul_mem (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (v.val 0)⁻¹) hvN
                rw [smul_smul, ← map_mul, inv_mul_cancel₀ h0, map_one, one_smul] at hsm
                exact hsm
          have he1_in : (⟨![0, 1, 0]⟩ : L2Raw) ∈ N := by
            have h := N.smul_mem (UniversalEnvelopingAlgebra.ι ℂ slF) he0_in
            convert h using 1
            apply Sl2Mod.ext
            rw [L2Raw_smul_F]
            ext i; fin_cases i <;> simp [L2F, e0]
          have he2_in : (⟨![0, 0, 1]⟩ : L2Raw) ∈ N := by
            have h := N.smul_mem (UniversalEnvelopingAlgebra.ι ℂ slF) he1_in
            convert h using 1
            apply Sl2Mod.ext
            rw [L2Raw_smul_F]
            ext i; fin_cases i <;> simp [L2F]
          rw [eq_top_iff]
          intro w _
          have hw : w = algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (w.val 0) • e0 +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (w.val 1) • (⟨![0, 1, 0]⟩ : L2Raw) +
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (w.val 2) • (⟨![0, 0, 1]⟩ : L2Raw) := by
            apply Sl2Mod.ext
            simp only [Sl2Mod.add_val]
            change w.val = (w.val 0 • e0).val + (w.val 1 • (⟨![0, 1, 0]⟩ : L2Raw)).val +
              (w.val 2 • (⟨![0, 0, 1]⟩ : L2Raw)).val
            rw [L2Raw_csmul, L2Raw_csmul, L2Raw_csmul]
            ext i; fin_cases i <;> simp [e0]
          rw [hw]
          exact N.add_mem (N.add_mem (N.smul_mem _ he0_in) (N.smul_mem _ he1_in)) (N.smul_mem _ he2_in)
    exact ⟨⟩
  · intro h
    have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
    rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • e0 =
        h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • e0) from by
        rw [Algebra.smul_def, mul_smul]; rfl]
    apply Sl2Mod.ext
    rw [L2Raw_csmul, L2Raw_smul_H, L2Raw_csmul]
    ext i; fin_cases i <;> simp [L2H, e0, wtOf]; ring
  · intro x
    have hcoord := mem_nPlus_iff_coord x.1 x.2
    have hx : (x : Sl2) = x.1.e • slE := by apply Sl2.ext <;> simp [hcoord.1, hcoord.2]
    rw [hx, map_smul, show (x.1.e • UniversalEnvelopingAlgebra.ι ℂ slE) • e0 =
        x.1.e • (UniversalEnvelopingAlgebra.ι ℂ slE • e0) from by
        rw [Algebra.smul_def, mul_smul]; rfl]
    apply Sl2Mod.ext
    rw [L2Raw_csmul, L2Raw_smul_E]
    ext i; fin_cases i <;> simp [L2E, e0]

/-! #### Module 3: Verma module M(-2) on Sl2Mod (ℕ →₀ ℂ) 2 -/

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

/-! #### Module 4: Non-split extension D = M(0)∨ of M(-2) by L(0) on Sl2Mod (ℕ →₀ ℂ) 3 -/

private noncomputable def DH : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => (Finsupp.lsingle n).comp ((-2 * (n : ℂ)) • LinearMap.id)

private noncomputable def DF : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => match n with
    | 0 => 0
    | k + 1 => Finsupp.lsingle (k + 2)

private noncomputable def DE : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => match n with
    | 0 => 0
    | 1 => Finsupp.lsingle 0
    | k + 2 => (Finsupp.lsingle (k + 1)).comp ((-((k + 1 : ℂ) * (k + 2 : ℂ))) • LinearMap.id)

private lemma DH_single (n : ℕ) (c : ℂ) :
    DH (Finsupp.single n c) = Finsupp.single n ((-2 * (n : ℂ)) * c) := by
  simp [DH]

private lemma DF_single_zero (c : ℂ) : DF (Finsupp.single 0 c) = 0 := by
  simp [DF]

private lemma DF_single_succ (k : ℕ) (c : ℂ) :
    DF (Finsupp.single (k + 1) c) = Finsupp.single (k + 2) c := by
  simp [DF]

private lemma DE_single_zero (c : ℂ) : DE (Finsupp.single 0 c) = 0 := by
  simp [DE]

private lemma DE_single_one (c : ℂ) : DE (Finsupp.single 1 c) = Finsupp.single 0 c := by
  simp [DE]

private lemma DE_single_succ2 (k : ℕ) (c : ℂ) :
    DE (Finsupp.single (k + 2) c) =
      Finsupp.single (k + 1) ((-((k + 1 : ℂ) * (k + 2 : ℂ))) * c) := by
  simp [DE]

private lemma D_ef : DE * DF - DF * DE = DH := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  match n with
  | 0 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, DF_single_zero, DE_single_zero, DH_single, map_zero, sub_self]
    simp
  | 1 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, DF_single_succ, DE_single_succ2, DE_single_one, DF_single_zero,
      DH_single, sub_zero]
    congr 1; norm_num
  | k + 2 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, DF_single_succ, DE_single_succ2, DH_single, ← Finsupp.single_sub]
    congr 1; push_cast; ring

private lemma D_he : DH * DE - DE * DH = (2 : ℂ) • DE := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  match n with
  | 0 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, DE_single_zero, DH_single, map_zero,
      sub_self, smul_zero]
  | 1 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, DE_single_one, DH_single,
      ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1; norm_num
  | k + 2 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, DE_single_succ2, DH_single,
      ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1; push_cast; ring

private lemma D_hf : DH * DF - DF * DH = (-2 : ℂ) • DF := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro c
  match n with
  | 0 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, DF_single_zero, DH_single, map_zero,
      sub_self, smul_zero]
  | k + 1 =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.smul_apply, DF_single_succ, DH_single,
      ← Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul]
    congr 1; push_cast; ring

private noncomputable instance : Module (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (ℕ →₀ ℂ) 3) :=
  mkSl2ModModule 3 DH DE DF D_ef D_he D_hf

private noncomputable abbrev DmodRaw : ModuleCat.{0} (UniversalEnvelopingAlgebra ℂ Sl2) :=
  ModuleCat.of (UniversalEnvelopingAlgebra ℂ Sl2) (Sl2Mod (ℕ →₀ ℂ) 3)

private lemma DmodRaw_smul_H (v : DmodRaw) :
    (UniversalEnvelopingAlgebra.ι ℂ slH • v).val = DH v.val := by
  change (mkSl2AlgHom DH DE DF D_ef D_he D_hf (UniversalEnvelopingAlgebra.ι ℂ slH)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma DmodRaw_smul_E (v : DmodRaw) :
    (UniversalEnvelopingAlgebra.ι ℂ slE • v).val = DE v.val := by
  change (mkSl2AlgHom DH DE DF D_ef D_he D_hf (UniversalEnvelopingAlgebra.ι ℂ slE)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma DmodRaw_smul_F (v : DmodRaw) :
    (UniversalEnvelopingAlgebra.ι ℂ slF • v).val = DF v.val := by
  change (mkSl2AlgHom DH DE DF D_ef D_he D_hf (UniversalEnvelopingAlgebra.ι ℂ slF)) v.val = _
  rw [mkSl2AlgHom_ι]; simp

private lemma DmodRaw_csmul (c : ℂ) (v : DmodRaw) : (c • v).val = c • v.val := by
  change (mkSl2AlgHom DH DE DF D_ef D_he D_hf (algebraMap ℂ _ c)) v.val = c • v.val
  rw [AlgHom.commutes]; rfl

private lemma DmodRaw_sum_val {ι : Type*} (s : Finset ι) (f : ι → DmodRaw) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def sesInclC : L0Raw →ₗ[ℂ] DmodRaw where
  toFun c := ⟨Finsupp.single 0 c.val⟩
  map_add' _ _ := Sl2Mod.ext (Finsupp.single_add _ _ _)
  map_smul' c v := Sl2Mod.ext (by
    change Finsupp.single 0 (c • v).val = (c • (⟨Finsupp.single 0 v.val⟩ : DmodRaw)).val
    rw [L0Raw_csmul, DmodRaw_csmul, Finsupp.smul_single, smul_eq_mul])

private lemma sesInclRaw_exists : ∃ ψ : L0Raw ⟶ DmodRaw, ∀ m : L0Raw, ψ.hom m = sesInclC m :=
  mkSl2_hom_ext sesInclC
    (fun m => Sl2Mod.ext (by rw [L0Raw_smul_ι, map_zero, DmodRaw_smul_H]; simp [sesInclC, DH_single]))
    (fun m => Sl2Mod.ext (by rw [L0Raw_smul_ι, map_zero, DmodRaw_smul_E]; simp [sesInclC, DE_single_zero]))
    (fun m => Sl2Mod.ext (by rw [L0Raw_smul_ι, map_zero, DmodRaw_smul_F]; simp [sesInclC, DF_single_zero]))

private noncomputable def sesInclRaw : L0Raw ⟶ DmodRaw := sesInclRaw_exists.choose

private lemma sesInclRaw_apply (c : L0Raw) : sesInclRaw.hom c = ⟨Finsupp.single 0 c.val⟩ :=
  sesInclRaw_exists.choose_spec c

private noncomputable def sesProjC0 : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => match n with
    | 0 => 0
    | k + 1 => Finsupp.lsingle k

private lemma sesProjC0_single_zero (c : ℂ) : sesProjC0 (Finsupp.single 0 c) = 0 := by
  simp [sesProjC0]

private lemma sesProjC0_single_succ (k : ℕ) (c : ℂ) :
    sesProjC0 (Finsupp.single (k + 1) c) = Finsupp.single k c := by
  simp [sesProjC0]

private lemma sesProjC0_apply (v : ℕ →₀ ℂ) (k : ℕ) : (sesProjC0 v) k = v (k + 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  change (sesProjC0 (∑ j ∈ v.support, Finsupp.single j (v j))) k = v (k + 1)
  rw [map_sum, Finsupp.finsetSum_apply]
  by_cases hk : k + 1 ∈ v.support
  · rw [← Finset.add_sum_erase _ _ hk, sesProjC0_single_succ, Finsupp.single_eq_same]
    have hrest : ∑ j ∈ v.support.erase (k + 1), (sesProjC0 (Finsupp.single j (v j))) k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      cases j with
      | zero => simp [sesProjC0_single_zero]
      | succ j' =>
        rw [sesProjC0_single_succ]
        have hne : j' ≠ k := fun h => Finset.ne_of_mem_erase hj (by omega)
        simp [hne]
    rw [hrest, add_zero]
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    cases j with
    | zero => simp [sesProjC0_single_zero]
    | succ j' =>
      rw [sesProjC0_single_succ]
      have hne : j' ≠ k := fun h => hk (h ▸ hj)
      simp [hne]

private noncomputable def sesProjC : DmodRaw →ₗ[ℂ] Mneg2Raw where
  toFun v := ⟨sesProjC0 v.val⟩
  map_add' a b := Sl2Mod.ext (map_add sesProjC0 a.val b.val)
  map_smul' c v := Sl2Mod.ext (by
    change sesProjC0 (c • v).val = (c • (⟨sesProjC0 v.val⟩ : Mneg2Raw)).val
    rw [DmodRaw_csmul, Mneg2Raw_csmul, map_smul])

private lemma sesProjRaw_exists : ∃ ψ : DmodRaw ⟶ Mneg2Raw, ∀ m : DmodRaw, ψ.hom m = sesProjC m :=
  mkSl2_hom_ext sesProjC
    (fun m => Sl2Mod.ext (by
      change sesProjC0 (UniversalEnvelopingAlgebra.ι ℂ slH • m).val =
        (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨sesProjC0 m.val⟩ : Mneg2Raw)).val
      rw [DmodRaw_smul_H, Mneg2Raw_smul_H]
      conv_lhs => rw [← Finsupp.sum_single m.val]
      conv_rhs => rw [← Finsupp.sum_single m.val]
      change sesProjC0 (DH (∑ n ∈ m.val.support, Finsupp.single n (m.val n))) =
        MH (sesProjC0 (∑ n ∈ m.val.support, Finsupp.single n (m.val n)))
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      cases n with
      | zero => simp [DH_single, sesProjC0_single_zero]
      | succ k =>
        rw [DH_single, sesProjC0_single_succ, sesProjC0_single_succ, MH_single]
        congr 1; push_cast; ring))
    (fun m => Sl2Mod.ext (by
      change sesProjC0 (UniversalEnvelopingAlgebra.ι ℂ slE • m).val =
        (UniversalEnvelopingAlgebra.ι ℂ slE • (⟨sesProjC0 m.val⟩ : Mneg2Raw)).val
      rw [DmodRaw_smul_E, Mneg2Raw_smul_E]
      conv_lhs => rw [← Finsupp.sum_single m.val]
      conv_rhs => rw [← Finsupp.sum_single m.val]
      change sesProjC0 (DE (∑ n ∈ m.val.support, Finsupp.single n (m.val n))) =
        ME (sesProjC0 (∑ n ∈ m.val.support, Finsupp.single n (m.val n)))
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      match n with
      | 0 => simp [DE_single_zero, sesProjC0_single_zero]
      | 1 => simp [DE_single_one, sesProjC0_single_zero, sesProjC0_single_succ, ME_single_zero]
      | k + 2 =>
        rw [DE_single_succ2, sesProjC0_single_succ, sesProjC0_single_succ, ME_single_succ]))
    (fun m => Sl2Mod.ext (by
      change sesProjC0 (UniversalEnvelopingAlgebra.ι ℂ slF • m).val =
        (UniversalEnvelopingAlgebra.ι ℂ slF • (⟨sesProjC0 m.val⟩ : Mneg2Raw)).val
      rw [DmodRaw_smul_F, Mneg2Raw_smul_F]
      conv_lhs => rw [← Finsupp.sum_single m.val]
      conv_rhs => rw [← Finsupp.sum_single m.val]
      change sesProjC0 (DF (∑ n ∈ m.val.support, Finsupp.single n (m.val n))) =
        MF (sesProjC0 (∑ n ∈ m.val.support, Finsupp.single n (m.val n)))
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      cases n with
      | zero => simp [DF_single_zero, sesProjC0_single_zero]
      | succ k =>
        rw [DF_single_succ, sesProjC0_single_succ, sesProjC0_single_succ, MF_single]))

private noncomputable def sesProjRaw : DmodRaw ⟶ Mneg2Raw := sesProjRaw_exists.choose

private lemma sesProjRaw_apply (v : DmodRaw) : sesProjRaw.hom v = ⟨sesProjC0 v.val⟩ :=
  sesProjRaw_exists.choose_spec v

private lemma sesInclRaw_inj : Function.Injective sesInclRaw.hom := by
  intro a b hab
  rw [sesInclRaw_apply, sesInclRaw_apply] at hab
  apply Sl2Mod.ext
  simpa using congrFun (congrArg (fun x : DmodRaw => (x.val : ℕ → ℂ)) hab) 0

private lemma sesProjRaw_surj : Function.Surjective sesProjRaw.hom := by
  intro u
  refine ⟨⟨∑ k ∈ u.val.support, Finsupp.single (k + 1) (u.val k)⟩, Sl2Mod.ext ?_⟩
  rw [sesProjRaw_apply]
  change sesProjC0 (∑ k ∈ u.val.support, Finsupp.single (k + 1) (u.val k)) = u.val
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single u.val]
  refine Finset.sum_congr rfl fun k _ => sesProjC0_single_succ k (u.val k)

private lemma ses_range_eq_ker : LinearMap.range sesInclRaw.hom = LinearMap.ker sesProjRaw.hom := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c, rfl⟩
    apply Sl2Mod.ext
    rw [sesProjRaw_apply, sesInclRaw_apply]
    exact sesProjC0_single_zero c.val
  · intro hv
    refine ⟨⟨v.val 0⟩, Sl2Mod.ext ?_⟩
    rw [sesInclRaw_apply]
    ext n
    cases n with
    | zero => simp
    | succ k =>
      have hk := congrFun (congrArg (fun x : Mneg2Raw => (x.val : ℕ → ℂ)) hv) k
      rw [sesProjRaw_apply, sesProjC0_apply] at hk
      simp [hk]

private lemma DmodRaw_in_O : isInCategoryO Sl2 cartanH sl2Base ∅ DmodRaw := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsNoetherian (UniversalEnvelopingAlgebra ℂ Sl2) L0Raw := L0Raw_in_O.1
    have : IsNoetherian (UniversalEnvelopingAlgebra ℂ Sl2) Mneg2Raw := Mneg2Raw_in_O.1
    exact isNoetherian_of_range_eq_ker sesInclRaw.hom sesProjRaw.hom ses_range_eq_ker
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have hvsum : v = ∑ n ∈ v.val.support, (⟨Finsupp.single n (v.val n)⟩ : DmodRaw) :=
      Sl2Mod.ext (by rw [DmodRaw_sum_val]; exact (Finsupp.sum_single v.val).symm)
    rw [hvsum]
    refine Submodule.sum_mem _ fun n _ => ?_
    refine Submodule.mem_iSup_of_mem (wtOf (-2 * (n : ℂ))) fun h => ?_
    have hh : (h : Sl2) = h.1.h • slH := by apply Sl2.ext <;> simp [h.2.1, h.2.2]
    rw [hh, map_smul, show (h.1.h • UniversalEnvelopingAlgebra.ι ℂ slH) • (⟨Finsupp.single n (v.val n)⟩ : DmodRaw) =
        h.1.h • (UniversalEnvelopingAlgebra.ι ℂ slH • (⟨Finsupp.single n (v.val n)⟩ : DmodRaw)) from by
        rw [Algebra.smul_def, mul_smul]; rfl]
    apply Sl2Mod.ext
    rw [DmodRaw_csmul, DmodRaw_smul_H, DH_single, DmodRaw_csmul]
    simp only [Finsupp.smul_single, smul_eq_mul]
    congr 1
    change h.1.h * ((-2 * (n : ℂ)) * v.val n) = ((-2 * (n : ℂ)) * h.1.h) * v.val n
    ring
  · intro m
    let K : ℕ := m.val.support.sup id
    let W : Submodule ℂ DmodRaw :=
      { carrier := {u : DmodRaw | ∀ n, K < n → u.val n = 0}
        add_mem' := fun ha hb n hn => by simp [ha n hn, hb n hn]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c u hu n hn => by
          change (c • u).val n = 0
          rw [DmodRaw_csmul]; simp [hu n hn] }
    have hmW : m ∈ W := fun n hn => by
      by_contra hne
      have hle : n ≤ K := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      omega
    have hHW : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slH • w ∈ W := by
      intro w hw n hn
      rw [DmodRaw_smul_H]
      have : DH w.val = ∑ j ∈ w.val.support, Finsupp.single j ((-2 * (j : ℂ)) * w.val j) := by
        conv_lhs => rw [← Finsupp.sum_single w.val]
        change DH (∑ j ∈ w.val.support, Finsupp.single j (w.val j)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => DH_single j (w.val j)
      rw [this, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ n := fun h => Finsupp.mem_support_iff.mp hj (hw j (h ▸ hn))
      simp [hne]
    have hEW : ∀ w ∈ W, UniversalEnvelopingAlgebra.ι ℂ slE • w ∈ W := by
      intro w hw n hn
      rw [DmodRaw_smul_E]
      have : DE w.val = ∑ j ∈ w.val.support, DE (Finsupp.single j (w.val j)) := by
        conv_lhs => rw [← Finsupp.sum_single w.val]
        change DE (∑ j ∈ w.val.support, Finsupp.single j (w.val j)) = _
        rw [map_sum]
      rw [this, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      match j with
      | 0 => simp [DE_single_zero]
      | 1 =>
        rw [DE_single_one]
        have hne : (0 : ℕ) ≠ n := by omega
        simp [hne]
      | k + 2 =>
        rw [DE_single_succ2]
        have hne : k + 1 ≠ n := fun h => Finsupp.mem_support_iff.mp hj (hw (k + 2) (by omega))
        simp [hne]
    have hsub := uea_parabolic_empty_mem_sub W hHW hEW hmW
    let proj : Submodule.span (ueaSubalgebra (parabolic Sl2 cartanH sl2Base ∅)) ({m} : Set DmodRaw) →ₗ[ℂ]
        (Fin (K + 1) → ℂ) :=
      { toFun := fun u i => u.1.val i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun c u => by ext i; change (c • u.1).val i.1 = c * u.1.val i.1; rw [DmodRaw_csmul]; rfl }
    refine Module.Finite.of_injective proj fun a b hab => Subtype.ext (Sl2Mod.ext ?_)
    ext n
    by_cases hn : n < K + 1
    · exact congrFun hab ⟨n, hn⟩
    · rw [hsub a.1 a.2 n (by omega), hsub b.1 b.2 n (by omega)]

private noncomputable abbrev Dmod : CategoryO Sl2 cartanH sl2Base ∅ := ⟨DmodRaw, DmodRaw_in_O⟩

/-! ### Part 3: Ext^1(M(-2), L(0)) is nonzero -/

private noncomputable abbrev sesShortComplex : ShortComplex (CategoryO Sl2 cartanH sl2Base ∅) :=
  ShortComplex.mk (X₁ := L0) (X₂ := Dmod) (X₃ := Mneg2)
    (ObjectProperty.homMk sesInclRaw) (ObjectProperty.homMk sesProjRaw) <| by
    ext c
    apply Sl2Mod.ext
    change (sesProjRaw.hom (sesInclRaw.hom c)).val = 0
    rw [sesProjRaw_apply, sesInclRaw_apply, sesProjC0_single_zero]

private lemma sesShortExact : sesShortComplex.ShortExact := by
  let P := isInCategoryO Sl2 cartanH sl2Base ∅
  have hker : Limits.IsLimit (Limits.KernelFork.ofι sesShortComplex.f sesShortComplex.zero) := by
    refine Limits.KernelFork.IsLimit.ofι _ _ (fun {Z} k hk => ?_) ?_ ?_
    · refine ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := fun z => ⟨(k.hom.hom z).val 0⟩
          map_add' := fun a b => Sl2Mod.ext (by simp)
          map_smul' := fun r z => Sl2Mod.ext ?_ })
      have hkz : k.hom.hom z ∈ LinearMap.range sesInclRaw.hom := by
        rw [ses_range_eq_ker, LinearMap.mem_ker]
        have h0 := ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hk) z
        simpa [sesShortComplex] using h0
      obtain ⟨c, hc⟩ := hkz
      have hc0 : c = ⟨(k.hom.hom z).val 0⟩ := by
        apply Sl2Mod.ext
        rw [← hc, sesInclRaw_apply]; simp
      have hr : k.hom.hom (r • z) = sesInclRaw.hom (r • c) := by
        rw [map_smul, map_smul, hc]
      rw [hr, sesInclRaw_apply, hc0]
      simp
    · intro Z k hk
      ext z
      have hkz : k.hom.hom z ∈ LinearMap.range sesInclRaw.hom := by
        rw [ses_range_eq_ker, LinearMap.mem_ker]
        have h0 := ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hk) z
        simpa [sesShortComplex] using h0
      obtain ⟨c, hc⟩ := hkz
      change sesInclRaw.hom ⟨(k.hom.hom z).val 0⟩ = k.hom.hom z
      rw [← hc]
      apply Sl2Mod.ext
      rw [sesInclRaw_apply, sesInclRaw_apply]
      simp
    · intro Z k hk m hm
      ext z
      apply sesInclRaw_inj
      have h1 := ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hm) z
      have hkz : k.hom.hom z ∈ LinearMap.range sesInclRaw.hom := by
        rw [ses_range_eq_ker, LinearMap.mem_ker]
        have h0 := ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hk) z
        simpa [sesShortComplex] using h0
      obtain ⟨c, hc⟩ := hkz
      change sesInclRaw.hom (m.hom.hom z) = sesInclRaw.hom ⟨(k.hom.hom z).val 0⟩
      rw [show sesInclRaw.hom (m.hom.hom z) = k.hom.hom z from h1, ← hc]
      apply Sl2Mod.ext
      rw [sesInclRaw_apply, sesInclRaw_apply]
      simp
  have hmono : Mono sesShortComplex.f := Limits.Fork.IsLimit.mono hker
  have hepiRaw : Epi (P.ι.map sesShortComplex.g) :=
    (ModuleCat.epi_iff_surjective sesProjRaw).mpr sesProjRaw_surj
  have hepi : Epi sesShortComplex.g := Functor.epi_of_epi_map P.ι hepiRaw
  exact { exact := ShortComplex.exact_of_f_is_kernel sesShortComplex hker, mono_f := hmono, epi_g := hepi }

private lemma ext_Mneg2_L0_ne_zero : sesShortExact.extClass ≠ 0 := by
  intro hzero
  have hex := Abelian.Ext.covariant_sequence_exact₃' Mneg2 sesShortExact 0 1 (zero_add 1)
  rw [ShortComplex.ab_exact_iff_function_exact] at hex
  have hmem : ((Abelian.Ext.mk₀ (𝟙 Mneg2)).comp sesShortExact.extClass (zero_add 1)) = 0 := by
    rw [hzero, Abelian.Ext.comp_zero]
  obtain ⟨s', hs'⟩ := (hex (Abelian.Ext.mk₀ (𝟙 Mneg2))).mp hmem
  let s : Mneg2 ⟶ Dmod := Abelian.Ext.homEquiv₀ s'
  have hsp : s ≫ sesShortComplex.g = 𝟙 Mneg2 := by
    apply Abelian.Ext.homEquiv₀.symm.injective
    have h1 : Abelian.Ext.mk₀ s = s' := Abelian.Ext.homEquiv₀.symm_apply_apply s'
    have h2 : Abelian.Ext.mk₀ (s ≫ sesShortComplex.g) =
        (Abelian.Ext.mk₀ s).comp (Abelian.Ext.mk₀ sesShortComplex.g) (add_zero 0) :=
      (Abelian.Ext.mk₀_comp_mk₀ s sesShortComplex.g).symm
    change Abelian.Ext.mk₀ (s ≫ sesShortComplex.g) = Abelian.Ext.mk₀ (𝟙 Mneg2)
    rw [h2, h1]
    exact hs'
  let u : DmodRaw := s.hom.hom ⟨Finsupp.single 0 (1 : ℂ)⟩
  have hpu : sesProjC0 u.val = Finsupp.single 0 (1 : ℂ) := by
    have h := congrArg Sl2Mod.val
      (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hsp) ⟨Finsupp.single 0 (1 : ℂ)⟩)
    change (sesProjRaw.hom u).val = Finsupp.single 0 (1 : ℂ) at h
    rw [sesProjRaw_apply] at h
    exact h
  have hu1 : u.val 1 = 1 := by
    have h := congrFun (congrArg DFunLike.coe hpu) 0
    rw [sesProjC0_apply] at h
    simpa using h
  have hu_ge2 : ∀ k : ℕ, u.val (k + 2) = 0 := by
    intro k
    have h := congrFun (congrArg DFunLike.coe hpu) (k + 1)
    rw [sesProjC0_apply] at h
    simpa using h
  have hEu : DE u.val = 0 := by
    have hE0 : UniversalEnvelopingAlgebra.ι ℂ slE • (⟨Finsupp.single 0 (1 : ℂ)⟩ : Mneg2Raw) = 0 :=
      Sl2Mod.ext (by rw [Mneg2Raw_smul_E, ME_single_zero]; rfl)
    have hmap := congrArg Sl2Mod.val
      (s.hom.hom.map_smul (UniversalEnvelopingAlgebra.ι ℂ slE) ⟨Finsupp.single 0 (1 : ℂ)⟩)
    rw [hE0, map_zero, DmodRaw_smul_E] at hmap
    exact hmap.symm
  have hu_eq : u.val = Finsupp.single 0 (u.val 0) + Finsupp.single 1 (1 : ℂ) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp [hu1]
    | k + 2 => simp [hu_ge2 k]
  rw [hu_eq, map_add, DE_single_zero, DE_single_one, zero_add] at hEu
  have h10 : (1 : ℂ) = 0 := by simpa using congrFun (congrArg DFunLike.coe hEu) 0
  exact one_ne_zero h10

/-! ### Part 4: Ext^1(M(-2), L(2)) is zero via the central Casimir element -/

private noncomputable def casimir : UniversalEnvelopingAlgebra ℂ Sl2 :=
  (4 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ slF * UniversalEnvelopingAlgebra.ι ℂ slE) +
    UniversalEnvelopingAlgebra.ι ℂ slH * UniversalEnvelopingAlgebra.ι ℂ slH +
    (2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ slH

private lemma casimir_comm_H :
    casimir * UniversalEnvelopingAlgebra.ι ℂ slH = UniversalEnvelopingAlgebra.ι ℂ slH * casimir := by
  set H := UniversalEnvelopingAlgebra.ι ℂ slH
  set E := UniversalEnvelopingAlgebra.ι ℂ slE
  set F := UniversalEnvelopingAlgebra.ι ℂ slF
  have hHE : H * E = E * H + (2 : ℂ) • E := eq_add_of_sub_eq' uea_lie_h_e
  have hHF : H * F = F * H + (-2 : ℂ) • F := eq_add_of_sub_eq' uea_lie_h_f
  have hFEH : F * E * H = H * (F * E) := by
    calc
      F * E * H = F * (E * H) := mul_assoc F E H
      _ = F * (H * E - (2 : ℂ) • E) := by rw [hHE]; simp
      _ = F * H * E - (2 : ℂ) • (F * E) := by rw [mul_sub, mul_smul_comm, mul_assoc]
      _ = (H * F - (-2 : ℂ) • F) * E - (2 : ℂ) • (F * E) := by rw [hHF]; simp
      _ = H * (F * E) - (-2 : ℂ) • (F * E) - (2 : ℂ) • (F * E) := by
            rw [sub_mul, smul_mul_assoc, mul_assoc]
      _ = H * (F * E) := by
            rw [sub_sub, ← add_smul]; norm_num
  change ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H) * H =
    H * ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H)
  rw [add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, hFEH, mul_assoc]

private lemma casimir_comm_E :
    casimir * UniversalEnvelopingAlgebra.ι ℂ slE = UniversalEnvelopingAlgebra.ι ℂ slE * casimir := by
  set H := UniversalEnvelopingAlgebra.ι ℂ slH
  set E := UniversalEnvelopingAlgebra.ι ℂ slE
  set F := UniversalEnvelopingAlgebra.ι ℂ slF
  have hHE : H * E = E * H + (2 : ℂ) • E := eq_add_of_sub_eq' uea_lie_h_e
  have hEF : E * F = F * E + H := eq_add_of_sub_eq' uea_lie_e_f
  have hH2E : H * H * E = E * (H * H) + (4 : ℂ) • (E * H) + (4 : ℂ) • E := by
    calc
      H * H * E = H * (H * E) := mul_assoc H H E
      _ = H * (E * H + (2 : ℂ) • E) := by rw [hHE]
      _ = (H * E) * H + (2 : ℂ) • (H * E) := by rw [mul_add, mul_smul_comm, mul_assoc]
      _ = (E * H + (2 : ℂ) • E) * H + (2 : ℂ) • (E * H + (2 : ℂ) • E) := by rw [hHE]
      _ = E * (H * H) + (2 : ℂ) • (E * H) + ((2 : ℂ) • (E * H) + (4 : ℂ) • E) := by
            rw [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_assoc]; norm_num
      _ = E * (H * H) + (4 : ℂ) • (E * H) + (4 : ℂ) • E := by
            rw [← add_assoc, add_assoc (E * (H * H)), ← add_smul]; norm_num
  have hEFE : E * (F * E) = F * E * E + H * E := by
    rw [← mul_assoc, hEF, add_mul]
  change ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H) * E =
    E * ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H)
  rw [add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, hEFE, hH2E, hHE]
  module

private lemma casimir_comm_F :
    casimir * UniversalEnvelopingAlgebra.ι ℂ slF = UniversalEnvelopingAlgebra.ι ℂ slF * casimir := by
  set H := UniversalEnvelopingAlgebra.ι ℂ slH
  set E := UniversalEnvelopingAlgebra.ι ℂ slE
  set F := UniversalEnvelopingAlgebra.ι ℂ slF
  have hHF : H * F = F * H + (-2 : ℂ) • F := eq_add_of_sub_eq' uea_lie_h_f
  have hEF : E * F = F * E + H := eq_add_of_sub_eq' uea_lie_e_f
  have hH2F : H * H * F = F * (H * H) + (-4 : ℂ) • (F * H) + (4 : ℂ) • F := by
    calc
      H * H * F = H * (H * F) := mul_assoc H H F
      _ = H * (F * H + (-2 : ℂ) • F) := by rw [hHF]
      _ = (H * F) * H + (-2 : ℂ) • (H * F) := by rw [mul_add, mul_smul_comm, mul_assoc]
      _ = (F * H + (-2 : ℂ) • F) * H + (-2 : ℂ) • (F * H + (-2 : ℂ) • F) := by rw [hHF]
      _ = F * (H * H) + (-2 : ℂ) • (F * H) + ((-2 : ℂ) • (F * H) + (4 : ℂ) • F) := by
            rw [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_assoc]; norm_num
      _ = F * (H * H) + (-4 : ℂ) • (F * H) + (4 : ℂ) • F := by
            rw [← add_assoc, add_assoc (F * (H * H)), ← add_smul]; norm_num
  have hFEF : F * E * F = F * (F * E) + F * H := by
    rw [mul_assoc, hEF, mul_add]
  change ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H) * F =
    F * ((4 : ℂ) • (F * E) + H * H + (2 : ℂ) • H)
  rw [add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, hFEF, hH2F, hHF]
  module

private lemma casimir_central (r : UniversalEnvelopingAlgebra ℂ Sl2) :
    casimir * r = r * casimir := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := {a | casimir * a = a * casimir}
      mul_mem' := fun {a b} ha hb => by
        change casimir * a = a * casimir at ha
        change casimir * b = b * casimir at hb
        change casimir * (a * b) = (a * b) * casimir
        rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      one_mem' := by change casimir * 1 = 1 * casimir; simp
      add_mem' := fun {a b} ha hb => by
        change casimir * a = a * casimir at ha
        change casimir * b = b * casimir at hb
        change casimir * (a + b) = (a + b) * casimir
        rw [mul_add, add_mul, ha, hb]
      zero_mem' := by change casimir * 0 = 0 * casimir; simp
      algebraMap_mem' := fun c => (Algebra.commutes c casimir).symm }
  let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra ℂ Sl2)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := UniversalEnvelopingAlgebra ℂ Sl2)
  let _ := LieRing.ofAssociativeRing (A := S)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ) (A := S)
  let fLie : Sl2 →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, by
        change casimir * UniversalEnvelopingAlgebra.ι ℂ x = UniversalEnvelopingAlgebra.ι ℂ x * casimir
        rw [sl2_decomp x]
        simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          casimir_comm_H, casimir_comm_E, casimir_comm_F]⟩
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

private noncomputable def casimirEnd (X : CategoryO Sl2 cartanH sl2Base ∅) : X ⟶ X :=
  ObjectProperty.homMk <| ModuleCat.ofHom
    { toFun := fun x => casimir • x
      map_add' := fun x y => smul_add casimir x y
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_smul, casimir_central r] }

private noncomputable def casimirNat :
    𝟭 (CategoryO Sl2 cartanH sl2Base ∅) ⟶ 𝟭 (CategoryO Sl2 cartanH sl2Base ∅) where
  app X := casimirEnd X
  naturality _ _ f := by
    ext x
    exact (f.hom.hom.map_smul casimir x).symm

private lemma casimirEnd_Mneg2 : casimirEnd Mneg2 = 0 := by
  ext m
  apply Sl2Mod.ext
  change (casimir • m).val = 0
  have hmsum : m = ∑ n ∈ m.val.support, (⟨Finsupp.single n (m.val n)⟩ : Mneg2Raw) :=
    Sl2Mod.ext (by rw [Mneg2Raw_sum_val]; exact (Finsupp.sum_single m.val).symm)
  rw [hmsum, Finset.smul_sum, Mneg2Raw_sum_val]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hcs : ∀ (v : Mneg2Raw),
      (casimir • v).val = (4 : ℂ) • MF (ME v.val) + MH (MH v.val) + (2 : ℂ) • MH v.val := by
    intro v
    have hsm : ∀ (c : ℂ) (r : UniversalEnvelopingAlgebra ℂ Sl2) (u : Mneg2Raw),
        (c • r) • u = c • (r • u) := fun c r u => by rw [Algebra.smul_def, mul_smul]; rfl
    simp only [casimir, add_smul, Sl2Mod.add_val, hsm, mul_smul]
    rw [Mneg2Raw_csmul, Mneg2Raw_csmul, Mneg2Raw_smul_F, Mneg2Raw_smul_E,
      Mneg2Raw_smul_H, Mneg2Raw_smul_H]
  rw [hcs]
  cases n with
  | zero =>
    rw [ME_single_zero, map_zero, smul_zero, zero_add, MH_single, MH_single,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
    have : (-2 - 2 * ((0 : ℕ) : ℂ)) * ((-2 - 2 * ((0 : ℕ) : ℂ)) * m.val 0) +
        2 * ((-2 - 2 * ((0 : ℕ) : ℂ)) * m.val 0) = 0 := by push_cast; ring
    rw [this, Finsupp.single_zero]
  | succ k =>
    rw [ME_single_succ, MF_single, MH_single, MH_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      ← Finsupp.single_add, ← Finsupp.single_add]
    have h0 : 4 * (-((k + 1 : ℂ) * (k + 2 : ℂ)) * m.val (k + 1)) +
        (-2 - 2 * ((k + 1 : ℕ) : ℂ)) * ((-2 - 2 * ((k + 1 : ℕ) : ℂ)) * m.val (k + 1)) +
        2 * ((-2 - 2 * ((k + 1 : ℕ) : ℂ)) * m.val (k + 1)) = 0 := by push_cast; ring
    rw [h0, Finsupp.single_zero]

private lemma casimirEnd_L2 : casimirEnd L2 = (8 : ℕ) • 𝟙 L2 := by
  ext v
  apply Sl2Mod.ext
  change (casimir • v).val = ((8 : ℕ) • v).val
  have hsm : ∀ (c : ℂ) (r : UniversalEnvelopingAlgebra ℂ Sl2) (u : L2Raw),
      (c • r) • u = c • (r • u) := fun c r u => by rw [Algebra.smul_def, mul_smul]; rfl
  simp only [casimir, add_smul, Sl2Mod.add_val, hsm, mul_smul]
  rw [show ((8 : ℕ) • v).val = ((8 : ℂ) • v).val from by rw [← Nat.cast_smul_eq_nsmul ℂ 8 v]; rfl]
  rw [L2Raw_csmul, L2Raw_csmul, L2Raw_csmul, L2Raw_smul_F, L2Raw_smul_E,
    L2Raw_smul_H, L2Raw_smul_H]
  ext i; fin_cases i <;> simp [L2H, L2E, L2F] <;> ring

private lemma ext_eq_zero_of_natEnd_zero_smul
    {C : Type*} [Category C] [Abelian C] [Linear ℂ C] [HasExt C]
    (η : 𝟭 C ⟶ 𝟭 C) {X Y : C}
    (hX : η.app X = 0) (c : ℕ) (hc : (c : ℂ) ≠ 0) (hY : η.app Y = c • 𝟙 Y)
    (α : Abelian.Ext X Y 1) : α = 0 := by
  let _ := HasDerivedCategory.standard C
  let ηC : 𝟭 (CochainComplex C ℤ) ⟶ 𝟭 (CochainComplex C ℤ) :=
    { app := fun K =>
        { f := fun i => η.app (K.X i)
          comm' := fun i j _ => (η.naturality (K.d i j)).symm }
      naturality := fun _ _ f => by
        apply HomologicalComplex.hom_ext
        intro i
        exact η.naturality (f.f i) }
  let _ : Localization.Lifting (DerivedCategory.Q (C := C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (DerivedCategory.Q (C := C)) (𝟭 (DerivedCategory C)) :=
    ⟨Functor.rightUnitor _⟩
  let ηD : 𝟭 (DerivedCategory C) ⟶ 𝟭 (DerivedCategory C) :=
    Localization.liftNatTrans (DerivedCategory.Q (C := C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q (𝟭 _) (𝟭 _)
      (Functor.whiskerRight ηC DerivedCategory.Q)
  have hηD : ∀ K : CochainComplex C ℤ,
      ηD.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (ηC.app K) := by
    intro K
    change ηD.app (DerivedCategory.Q.obj K) =
      (Functor.whiskerRight ηC DerivedCategory.Q).app K
    rw [Localization.liftNatTrans_app]
    simp
  let K1 := (CochainComplex.singleFunctor C 0).obj X
  let K2 := ((CochainComplex.singleFunctor C 0).obj Y)⟦(1 : ℤ)⟧
  have hK1 : ηC.app K1 = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    change η.app (K1.X i) = 0
    by_cases hi : i = 0
    · subst hi
      exact hX
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi).eq_of_src _ _
  have hK2 : ηC.app K2 = c • 𝟙 K2 := by
    apply HomologicalComplex.hom_ext
    intro i
    change η.app (K2.X i) = c • 𝟙 (K2.X i)
    by_cases hi : i + 1 = 0
    · change η.app (((CochainComplex.singleFunctor C 0).obj Y).X (i + 1)) =
        c • 𝟙 (((CochainComplex.singleFunctor C 0).obj Y).X (i + 1))
      rw [hi]
      exact hY
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (i + 1) hi).eq_of_src _ _
  let αhom : DerivedCategory.Q.obj K1 ⟶
      ((DerivedCategory.Q (C := C)).obj ((CochainComplex.singleFunctor C 0).obj Y))⟦(1 : ℤ)⟧ :=
    α.hom
  let ψ : DerivedCategory.Q.obj K1 ⟶ DerivedCategory.Q.obj K2 :=
    αhom ≫ ((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).inv.app
      ((CochainComplex.singleFunctor C 0).obj Y)
  have hnat := ηD.naturality ψ
  rw [hηD K1, hηD K2, hK1, hK2, Functor.map_zero, Limits.zero_comp,
    Functor.map_nsmul, Functor.id_map, (DerivedCategory.Q (C := C)).map_id K2,
    Preadditive.comp_nsmul] at hnat
  have hψ0 : c • ψ = 0 := by
    change c • (ψ ≫ 𝟙 (DerivedCategory.Q.obj K2)) = 0 at hnat
    rwa [Category.comp_id] at hnat
  have hhom0 : c • α.hom = 0 := by
    have h := congrArg (fun x => x ≫ ((DerivedCategory.Q (C := C)).commShiftIso (1 : ℤ)).hom.app
      ((CochainComplex.singleFunctor C 0).obj Y)) hψ0
    rw [Preadditive.nsmul_comp, Limits.zero_comp] at h
    dsimp only [ψ] at h
    rw [Category.assoc, Iso.inv_hom_id_app] at h
    change c • (αhom ≫ 𝟙 _) = 0 at h
    rw [Category.comp_id] at h
    exact h
  have h8c : (c : ℂ) • α = 0 := by
    apply Abelian.Ext.ext
    rw [Abelian.Ext.smul_hom, Abelian.Ext.zero_hom, Nat.cast_smul_eq_nsmul]
    exact hhom0
  calc
    α = (c : ℂ)⁻¹ • ((c : ℂ) • α) := (inv_smul_smul₀ hc α).symm
    _ = (c : ℂ)⁻¹ • (0 : Abelian.Ext X Y 1) := by rw [h8c]
    _ = 0 := smul_zero _

private lemma ext_Mneg2_L2_eq_zero (α : Abelian.Ext Mneg2 L2 1) : α = 0 :=
  ext_eq_zero_of_natEnd_zero_smul casimirNat casimirEnd_Mneg2 8 (by norm_num) casimirEnd_L2 α

end MO315483Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315483.main) := by
  intro hmain
  obtain ⟨f, hf⟩ := hmain MO315483Disproof.Sl2 MO315483Disproof.cartanH MO315483Disproof.sl2Base
    ∅ (Finset.empty_subset _)
    (MO315483Disproof.wtOf (-2)) (MO315483Disproof.wtOf 0) (MO315483Disproof.wtOf 2)
    MO315483Disproof.weightLe_neg2_0 MO315483Disproof.weightLe_0_2
    MO315483Disproof.Mneg2 MO315483Disproof.L0 MO315483Disproof.L2
    MO315483Disproof.Mneg2_isGeneralizedVerma
    MO315483Disproof.L0_isSimpleHighestWeight
    MO315483Disproof.L2_isSimpleHighestWeight
  have heq : f MO315483Disproof.sesShortExact.extClass = f 0 := by
    rw [MO315483Disproof.ext_Mneg2_L2_eq_zero (f MO315483Disproof.sesShortExact.extClass), map_zero]
  exact MO315483Disproof.ext_Mneg2_L0_ne_zero (hf heq)
