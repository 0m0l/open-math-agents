import OMAStatements.S_arxiv_1804_07423
import Mathlib

namespace Arxiv180407423Aux

open OMA.S_arxiv_1804_07423

private lemma semisimple_der_bij {K L : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] :
    Function.Bijective (fun w : L =>
      (⟨LieAlgebra.ad K L w, fun x y => by
        change ⁅w, ⁅x, y⁆⁆ = ⁅x, ⁅w, y⁆⁆ - ⁅y, ⁅w, x⁆⁆
        rw [leibniz_lie, ← lie_skew ⁅w, x⁆ y]; abel⟩ : LieDerivation K L L)) := by
  have : LieAlgebra.HasTrivialRadical K L := inferInstance
  have : LieAlgebra.IsKilling K L := LieAlgebra.HasTrivialRadical.instIsKilling K L
  let φ : L →ₗ⁅K⁆ LieDerivation K L L := LieDerivation.ad K L
  have hEq : (fun w : L =>
      (⟨LieAlgebra.ad K L w, fun x y => by
        change ⁅w, ⁅x, y⁆⁆ = ⁅x, ⁅w, y⁆⁆ - ⁅y, ⁅w, x⁆⁆
        rw [leibniz_lie, ← lie_skew ⁅w, x⁆ y]; abel⟩ : LieDerivation K L L)) = φ := by
    funext w
    apply LieDerivation.ext
    intro x
    simp [φ]
  rw [hEq]
  constructor
  · intro w₁ w₂ h
    have h0 : φ (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp ((LieDerivation.IsKilling.ad_apply_eq_zero_iff K L (w₁ - w₂)).mp h0)
  · intro D
    exact LieDerivation.IsKilling.exists_eq_ad D

private lemma main_part2_abs {V L : Type} [AddCommGroup V] [Module ℂ V]
    (wt : ℤ → Submodule ℂ V) (Y : ℤ → V →ₗ[ℂ] V →ₗ[ℂ] V)
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    (e : L ≃ₗ[ℂ] wt 1)
    (hbr : ∀ u v : L, (e ⁅u, v⁆).val = Y 0 (e u).val (e v).val)
    (hgen : ∀ S : Submodule ℂ V, wt 1 ≤ S →
      (∀ n : ℤ, ∀ u ∈ S, ∀ v ∈ S, Y n u v ∈ S) → S = ⊤)
    (hzero : ∀ w : wt 1, Y 0 w.val ∈ derSpace wt Y) :
    let Φ : (wt 1) →ₗ[ℂ] derSpace wt Y :=
      { toFun := fun w => ⟨Y 0 w.val, hzero w⟩
        map_add' := fun a b => Subtype.ext (by
          change Y 0 (a.val + b.val) = Y 0 a.val + Y 0 b.val
          exact map_add (Y 0) a.val b.val)
        map_smul' := fun c a => Subtype.ext (by
          change Y 0 (c • a.val) = c • Y 0 a.val
          exact map_smul (Y 0) c a.val) }
    Function.Bijective Φ ∧
      Nonempty ((wt 1) ≃ₗ[ℂ] (derSpace wt Y ⧸ (⊥ : Submodule ℂ (derSpace wt Y)))) := by
  have : LieAlgebra.HasTrivialRadical ℂ L := inferInstance
  have : LieAlgebra.IsKilling ℂ L := LieAlgebra.HasTrivialRadical.instIsKilling ℂ L
  intro Φ
  have hbij : Function.Bijective Φ := by
    constructor
    · intro w₁ w₂ h
      have hY : Y 0 w₁.val = Y 0 w₂.val := congrArg Subtype.val h
      have h0 : LieDerivation.ad ℂ L (e.symm w₁ - e.symm w₂) = 0 := by
        apply LieDerivation.ext; intro u
        apply e.injective; apply Subtype.ext
        have : (LieDerivation.ad ℂ L (e.symm w₁ - e.symm w₂)) u = ⁅e.symm w₁ - e.symm w₂, u⁆ := by
          simp
        rw [this, LieDerivation.zero_apply, sub_lie, map_sub, map_zero, AddSubgroupClass.coe_sub,
          hbr, hbr, e.apply_symm_apply, e.apply_symm_apply, hY, sub_self]
        rfl
      have heq := sub_eq_zero.mp ((LieDerivation.IsKilling.ad_apply_eq_zero_iff ℂ L _).mp h0)
      exact e.symm.injective heq
    · rintro ⟨f, hfwt, hfder⟩
      let D : LieDerivation ℂ L L :=
        { toFun := fun u => e.symm ⟨f (e u).val, hfwt 1 (e u).val (e u).property⟩
          map_add' := fun a b => by
            rw [← map_add]; congr 1; apply Subtype.ext
            rw [map_add]
            exact map_add f (e a).val (e b).val
          map_smul' := fun c a => by
            rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
            rw [map_smul]
            exact map_smul f c (e a).val
          leibniz' := fun a b => by
            apply e.injective; apply Subtype.ext
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [e.apply_symm_apply, map_sub, AddSubgroupClass.coe_sub]
            change f (e ⁅a, b⁆).val =
              (e ⁅a, e.symm ⟨f (e b).val, hfwt 1 (e b).val (e b).property⟩⁆).val -
              (e ⁅b, e.symm ⟨f (e a).val, hfwt 1 (e a).val (e a).property⟩⁆).val
            rw [hbr, hbr, hbr, e.apply_symm_apply, e.apply_symm_apply, hfder 0 (e a).val (e b).val]
            have hsk : Y 0 (e b).val (f (e a).val) = -Y 0 (f (e a).val) (e b).val := by
              have := congrArg (fun x : L => (e x).val)
                (lie_skew (e.symm ⟨f (e a).val, hfwt 1 (e a).val (e a).property⟩) b)
              rw [hbr, map_neg, NegMemClass.coe_neg, hbr, e.apply_symm_apply] at this
              exact neg_eq_iff_eq_neg.mp this
            rw [hsk]; abel }
      obtain ⟨wL, hwL⟩ := LieDerivation.IsKilling.exists_eq_ad D
      let w : wt 1 := e wL
      have hagree : ∀ u ∈ wt 1, f u = Y 0 w.val u := by
        intro u hu
        have := congrArg (fun d : LieDerivation ℂ L L => (e (d (e.symm ⟨u, hu⟩))).val) hwL
        have had_u : (LieDerivation.ad ℂ L wL) (e.symm ⟨u, hu⟩) = ⁅wL, e.symm ⟨u, hu⟩⁆ := by simp
        rw [had_u, hbr, e.apply_symm_apply] at this
        dsimp only [D] at this
        change Y 0 w.val u = (e (e.symm ⟨f (e (e.symm ⟨u, hu⟩)).val, _⟩)).val at this
        rw [e.apply_symm_apply] at this
        change Y 0 w.val u = f (e (e.symm ⟨u, hu⟩)).val at this
        have hu' : (e (e.symm ⟨u, hu⟩)).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
        rw [hu'] at this
        exact this.symm
      let S : Submodule ℂ V := LinearMap.ker (f - Y 0 w.val)
      have hle : wt 1 ≤ S := by
        intro u hu
        change f u - Y 0 w.val u = 0
        exact sub_eq_zero.mpr (hagree u hu)
      have hclosed : ∀ n : ℤ, ∀ u ∈ S, ∀ v ∈ S, Y n u v ∈ S := by
        intro n u hu v hv
        have hu' : f u = Y 0 w.val u := sub_eq_zero.mp hu
        have hv' : f v = Y 0 w.val v := sub_eq_zero.mp hv
        change f (Y n u v) - Y 0 w.val (Y n u v) = 0
        rw [hfder n u v, (hzero w).2 n u v, hu', hv', sub_self]
      have htop : S = ⊤ := hgen S hle hclosed
      refine ⟨w, Subtype.ext ?_⟩
      apply LinearMap.ext; intro v
      have hv : v ∈ S := htop ▸ Submodule.mem_top
      exact (sub_eq_zero.mp hv).symm
  refine ⟨hbij, ⟨(LinearEquiv.ofBijective Φ hbij).trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm⟩⟩



private def bracketMat (X Y : sl2C) : sl2C :=
  ⟨X.val * Y.val - Y.val * X.val, by
    change Matrix.trace (X.val * Y.val - Y.val * X.val) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

private local instance instLieRingSl2 : LieRing sl2C where
  bracket := bracketMat
  add_lie X Y Z := Subtype.ext (by
    change (X.val + Y.val) * Z.val - Z.val * (X.val + Y.val) =
      (X.val * Z.val - Z.val * X.val) + (Y.val * Z.val - Z.val * Y.val)
    noncomm_ring)
  lie_add X Y Z := Subtype.ext (by
    change X.val * (Y.val + Z.val) - (Y.val + Z.val) * X.val =
      (X.val * Y.val - Y.val * X.val) + (X.val * Z.val - Z.val * X.val)
    noncomm_ring)
  lie_self X := Subtype.ext (by
    change X.val * X.val - X.val * X.val = 0
    exact sub_self _)
  leibniz_lie X Y Z := Subtype.ext (by
    change X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val =
      (X.val * Y.val - Y.val * X.val) * Z.val - Z.val * (X.val * Y.val - Y.val * X.val) +
      (Y.val * (X.val * Z.val - Z.val * X.val) - (X.val * Z.val - Z.val * X.val) * Y.val)
    noncomm_ring)

private local instance instLieAlgSl2 : LieAlgebra ℂ sl2C where
  lie_smul c X Y := Subtype.ext (by
    change X.val * (c • Y.val) - (c • Y.val) * X.val =
      c • (X.val * Y.val - Y.val * X.val)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub])

private def sl2E : sl2C := ⟨!![0, 1; 0, 0], by
  change Matrix.trace (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
  simp [Matrix.trace]⟩
private def sl2F : sl2C := ⟨!![0, 0; 1, 0], by
  change Matrix.trace (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0
  simp [Matrix.trace]⟩
private def sl2H : sl2C := ⟨!![1, 0; 0, -1], by
  change Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = 0
  simp [Matrix.trace]⟩

private def sl2BasisVec : Fin 3 → sl2C
  | 0 => sl2E
  | 1 => sl2F
  | 2 => sl2H

private def sl2ReprLin : sl2C →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X i := match i with
    | 0 => X.val 0 1
    | 1 => X.val 1 0
    | 2 => X.val 0 0
  map_add' X Y := by funext i; fin_cases i <;> rfl
  map_smul' c X := by funext i; fin_cases i <;> rfl

private def sl2FromLin : (Fin 3 → ℂ) →ₗ[ℂ] sl2C where
  toFun v := v 0 • sl2E + v 1 • sl2F + v 2 • sl2H
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_add, smul_eq_mul, smul_smul, RingHom.id_apply]

private def sl2EquivFin3 : sl2C ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.ofLinearMap sl2ReprLin sl2FromLin
    (by
      apply LinearMap.ext; intro v
      funext i
      fin_cases i <;>
        simp [sl2ReprLin, sl2FromLin, sl2E, sl2F, sl2H])
    (by
      apply LinearMap.ext; intro X
      apply Subtype.ext; ext i j
      have htr : X.val.trace = 0 := X.property
      rw [Matrix.trace, Fin.sum_univ_two] at htr
      fin_cases i <;> fin_cases j <;>
        simp [sl2ReprLin, sl2FromLin, sl2E, sl2F, sl2H]
      exact (eq_neg_of_add_eq_zero_right htr).symm)

private noncomputable def sl2Basis : Module.Basis (Fin 3) ℂ sl2C :=
  Module.Basis.ofEquivFun sl2EquivFin3

private lemma sl2Basis_apply (i : Fin 3) : sl2Basis i = sl2BasisVec i := by
  apply sl2EquivFin3.injective
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Basis, sl2EquivFin3, sl2ReprLin, sl2FromLin, sl2BasisVec, sl2E, sl2F, sl2H]

private lemma sl2_killingForm_eq (X Y : sl2C) :
    killingForm ℂ sl2C X Y =
      4 * X.val 0 1 * Y.val 1 0 + 4 * X.val 1 0 * Y.val 0 1 + 8 * X.val 0 0 * Y.val 0 0 := by
  have htrX : X.val.trace = 0 := X.property
  rw [Matrix.trace, Fin.sum_univ_two] at htrX
  have htr : X.val 1 1 = -X.val 0 0 := eq_neg_of_add_eq_zero_right htrX
  have htrY0 : Y.val.trace = 0 := Y.property
  rw [Matrix.trace, Fin.sum_univ_two] at htrY0
  have htrY : Y.val 1 1 = -Y.val 0 0 := eq_neg_of_add_eq_zero_right htrY0
  change LinearMap.trace ℂ sl2C ((LieAlgebra.ad ℂ sl2C X).comp (LieAlgebra.ad ℂ sl2C Y)) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ sl2Basis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    sl2Basis_apply, sl2BasisVec]
  change (sl2EquivFin3 ⁅X, ⁅Y, sl2E⁆⁆) 0 +
    (sl2EquivFin3 ⁅X, ⁅Y, sl2F⁆⁆) 1 +
    (sl2EquivFin3 ⁅X, ⁅Y, sl2H⁆⁆) 2 = _
  simp [sl2EquivFin3, sl2ReprLin, Bracket.bracket, bracketMat, sl2E, sl2F, sl2H,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, htr, htrY]
  ring

private local instance instIsKillingSl2 : LieAlgebra.IsKilling ℂ sl2C where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro X hX
    have hmem : ∀ Y : sl2C, killingForm ℂ sl2C X Y = 0 := fun Y => by
      have := (LieIdeal.mem_killingCompl ℂ sl2C ⊤).mp hX Y (LieSubmodule.mem_top Y)
      rwa [LieModule.traceForm_comm] at this
    have h1 : 4 * X.val 1 0 = 0 := by
      have := hmem sl2E
      rw [sl2_killingForm_eq] at this
      simpa [sl2E] using this
    have h2 : 4 * X.val 0 1 = 0 := by
      have := hmem sl2F
      rw [sl2_killingForm_eq] at this
      simpa [sl2F] using this
    have h3 : 8 * X.val 0 0 = 0 := by
      have := hmem sl2H
      rw [sl2_killingForm_eq] at this
      simpa [sl2H] using this
    have h10 : X.val 1 0 = 0 := by linear_combination h1 / 4
    have h01 : X.val 0 1 = 0 := by linear_combination h2 / 4
    have h00 : X.val 0 0 = 0 := by linear_combination h3 / 8
    have h11 : X.val 1 1 = 0 := by
      have htr : X.val.trace = 0 := X.property
      rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply] at htr
      linear_combination htr - h00
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private def sl2Wt : ℤ → Submodule ℂ (ℂ × sl2C)
  | 0 => LinearMap.range (LinearMap.inl ℂ ℂ sl2C)
  | 1 => LinearMap.range (LinearMap.inr ℂ ℂ sl2C)
  | _ => ⊥

private def sl2Y0 : (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) :=
  LinearMap.mk₂ ℂ (fun x y => (0, bracketMat x.2 y.2))
    (fun x₁ x₂ y => Prod.ext (by simp) (by
      change bracketMat (x₁.2 + x₂.2) y.2 = bracketMat x₁.2 y.2 + bracketMat x₂.2 y.2
      exact add_lie x₁.2 x₂.2 y.2))
    (fun c x y => Prod.ext (by simp) (by
      change bracketMat (c • x.2) y.2 = c • bracketMat x.2 y.2
      exact smul_lie c x.2 y.2))
    (fun x y₁ y₂ => Prod.ext (by simp) (by
      change bracketMat x.2 (y₁.2 + y₂.2) = bracketMat x.2 y₁.2 + bracketMat x.2 y₂.2
      exact lie_add x.2 y₁.2 y₂.2))
    (fun c x y => Prod.ext (by simp) (by
      change bracketMat x.2 (c • y.2) = c • bracketMat x.2 y.2
      exact lie_smul c x.2 y.2))

private def sl2Y1 : (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) :=
  LinearMap.mk₂ ℂ (fun x y => ((x.2.val * y.2.val).trace, 0))
    (fun x₁ x₂ y => Prod.ext (by simp [add_mul, Matrix.trace_add]) (by simp))
    (fun c x y => Prod.ext (by simp [Matrix.trace_smul]) (by simp))
    (fun x y₁ y₂ => Prod.ext (by simp [mul_add, Matrix.trace_add]) (by simp))
    (fun c x y => Prod.ext (by simp [Matrix.trace_smul]) (by simp))

private def sl2Ym1 : (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) :=
  LinearMap.mk₂ ℂ (fun x y => (x.1 * y.1, x.1 • y.2 + y.1 • x.2))
    (fun x₁ x₂ y => Prod.ext (by simp [add_mul]) (by simp [add_smul]; abel))
    (fun c x y => Prod.ext (by simp [mul_assoc]) (by simp [smul_add, smul_smul, mul_comm]))
    (fun x y₁ y₂ => Prod.ext (by simp [mul_add]) (by simp [add_smul, smul_add]; abel))
    (fun c x y => Prod.ext (by simp [mul_left_comm]) (by simp [smul_add, smul_smul, mul_comm]))

private def sl2Y : ℤ → (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C)
  | 0 => sl2Y0
  | 1 => sl2Y1
  | -1 => sl2Ym1
  | _ => 0

private lemma sl2_hzero : ∀ w : sl2Wt 1, sl2Y 0 w.val ∈ derSpace sl2Wt sl2Y := by
  intro w
  obtain ⟨W, hW⟩ := w.property
  have hw2 : w.val.2 = W := by rw [← hW]; rfl
  constructor
  · intro k v hv
    match k with
    | (0 : ℤ) =>
      obtain ⟨a, ha⟩ := hv
      refine ⟨0, ?_⟩
      rw [← ha]
      exact Prod.ext rfl (by
        change (0 : sl2C) = bracketMat w.val.2 0
        exact (lie_zero w.val.2).symm)
    | (1 : ℤ) =>
      obtain ⟨X, hX⟩ := hv
      refine ⟨bracketMat W X, ?_⟩
      rw [← hX]
      exact Prod.ext rfl (by
        change bracketMat W X = bracketMat w.val.2 X
        rw [hw2])
    | Int.ofNat (n + 2) =>
      simp only [sl2Wt, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    | Int.negSucc n =>
      simp only [sl2Wt, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
  · intro n u v
    match n with
    | (0 : ℤ) =>
      apply Prod.ext
      · simp [sl2Y, sl2Y0]
      · exact leibniz_lie w.val.2 u.2 v.2
    | (1 : ℤ) =>
      apply Prod.ext
      · change 0 = ((bracketMat w.val.2 u.2).val * v.2.val).trace +
            (u.2.val * (bracketMat w.val.2 v.2).val).trace
        simp only [bracketMat, sub_mul, mul_sub, Matrix.trace_sub]
        have h1 : (w.val.2.val * (u.2.val * v.2.val)).trace =
            (u.2.val * (v.2.val * w.val.2.val)).trace := by
          calc (w.val.2.val * (u.2.val * v.2.val)).trace
              = ((u.2.val * v.2.val) * w.val.2.val).trace := Matrix.trace_mul_comm _ _
            _ = (u.2.val * (v.2.val * w.val.2.val)).trace := by rw [Matrix.mul_assoc]
        have h2 : (u.2.val * w.val.2.val * v.2.val).trace =
            (u.2.val * (w.val.2.val * v.2.val)).trace := by
          rw [Matrix.mul_assoc]
        rw [Matrix.mul_assoc w.val.2.val u.2.val v.2.val, h1, h2]
        ring
      · simp [sl2Y, sl2Y1, sl2Y0, bracketMat]
    | (-1 : ℤ) =>
      apply Prod.ext
      · simp [sl2Y, sl2Ym1, sl2Y0]
      · change bracketMat w.val.2 (u.1 • v.2 + v.1 • u.2) =
            (0 : ℂ) • v.2 + v.1 • bracketMat w.val.2 u.2 +
            (u.1 • bracketMat w.val.2 v.2 + (0 : ℂ) • u.2)
        have h1 : bracketMat w.val.2 (u.1 • v.2 + v.1 • u.2) =
            u.1 • bracketMat w.val.2 v.2 + v.1 • bracketMat w.val.2 u.2 := by
          change ⁅w.val.2, u.1 • v.2 + v.1 • u.2⁆ = u.1 • ⁅w.val.2, v.2⁆ + v.1 • ⁅w.val.2, u.2⁆
          rw [lie_add, lie_smul, lie_smul]
        rw [h1]
        simp [add_comm]
    | Int.ofNat (k + 2) =>
      have h0 : sl2Y (Int.ofNat (k + 2)) = 0 := rfl
      rw [h0]
      simp
    | Int.negSucc (k + 1) =>
      have h0 : sl2Y (Int.negSucc (k + 1)) = 0 := rfl
      rw [h0]
      simp

private noncomputable def wt1EquivSl2 : sl2C ≃ₗ[ℂ] sl2Wt 1 :=
  LinearEquiv.ofBijective
    ({ toFun := fun X => ⟨(0, X), ⟨X, rfl⟩⟩
       map_add' := fun X Y => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
       map_smul' := fun c X => Subtype.ext (Prod.ext (smul_zero c).symm rfl) } : sl2C →ₗ[ℂ] sl2Wt 1)
    ⟨fun _ _ h => congrArg (fun p : sl2Wt 1 => p.val.2) h,
     fun ⟨p, hp⟩ => by
       obtain ⟨X, hX⟩ := hp
       exact ⟨X, Subtype.ext hX⟩⟩

private lemma sl2_gen : ∀ S : Submodule ℂ (ℂ × sl2C), sl2Wt 1 ≤ S →
    (∀ n : ℤ, ∀ u ∈ S, ∀ v ∈ S, sl2Y n u v ∈ S) → S = ⊤ := by
  intro S hle hclosed
  apply eq_top_iff.mpr
  intro x _
  have he : ((0 : ℂ), sl2E) ∈ S := hle ⟨sl2E, rfl⟩
  have hf : ((0 : ℂ), sl2F) ∈ S := hle ⟨sl2F, rfl⟩
  have hvac : ((1 : ℂ), (0 : sl2C)) ∈ S := by
    have htr : (sl2E.val * sl2F.val).trace = 1 := by
      simp [sl2E, sl2F, Matrix.trace, Fin.sum_univ_two]
    have hY1 : sl2Y 1 (0, sl2E) (0, sl2F) = (1, 0) := Prod.ext htr rfl
    rw [← hY1]
    exact hclosed 1 _ he _ hf
  have hx1 : (x.1, (0 : sl2C)) ∈ S := by simpa using S.smul_mem x.1 hvac
  have hx2 : ((0 : ℂ), x.2) ∈ S := hle ⟨x.2, rfl⟩
  simpa using S.add_mem hx1 hx2

private lemma part3 :
    ∃ (wt : ℤ → Submodule ℂ (ℂ × sl2C))
      (Y : ℤ → (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C))
      (hzero : ∀ w : wt 1, Y 0 w.val ∈ derSpace wt Y),
      Nontrivial (wt 1) ∧ wt 0 ≠ ⊥ ∧
      (∀ x : ℂ × sl2C, x ∈ wt 0 ↔ x.2 = 0) ∧
      (∀ x : ℂ × sl2C, x ∈ wt 1 ↔ x.1 = 0) ∧
      (∀ x y : ℂ × sl2C, (Y 0 x y).1 = 0 ∧ (Y 0 x y).2.val = x.2.val * y.2.val - y.2.val * x.2.val) ∧
      (∀ x y : ℂ × sl2C, (Y 1 x y).1 = (x.2.val * y.2.val).trace ∧ (Y 1 x y).2 = 0) ∧
      (∀ x y : ℂ × sl2C, (Y (-1) x y).1 = x.1 * y.1 ∧ (Y (-1) x y).2 = x.1 • y.2 + y.1 • x.2) ∧
      (∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 → Y n = 0) ∧
      (∀ S : Submodule ℂ (ℂ × sl2C), wt 1 ≤ S →
        (∀ n : ℤ, ∀ u ∈ S, ∀ v ∈ S, Y n u v ∈ S) → S = ⊤) ∧
      Function.Bijective (fun w : wt 1 => (⟨Y 0 w.val, hzero w⟩ : derSpace wt Y)) := by
  have : Module.Finite ℂ sl2C := Module.Finite.equiv sl2EquivFin3.symm
  have : LieAlgebra.IsSemisimple ℂ sl2C := inferInstance
  refine ⟨sl2Wt, sl2Y, sl2_hzero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sl2_gen, ?_⟩
  · refine ⟨⟨wt1EquivSl2 sl2E, 0, fun h => ?_⟩⟩
    have h01 : (wt1EquivSl2 sl2E).val.2.val 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
      congrArg (fun p : sl2Wt 1 => p.val.2.val 0 1) h
    have h1 : (wt1EquivSl2 sl2E).val.2.val 0 1 = 1 := rfl
    rw [h1] at h01
    simp only [Matrix.zero_apply] at h01
    exact (one_ne_zero : (1 : ℂ) ≠ 0) h01
  · intro hbot
    have hmem : ((1 : ℂ), (0 : sl2C)) ∈ sl2Wt 0 := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro x
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro h; exact ⟨x.1, Prod.ext rfl h.symm⟩
  · intro x
    constructor
    · rintro ⟨X, rfl⟩; rfl
    · intro h; exact ⟨x.2, Prod.ext h.symm rfl⟩
  · intro x y; exact ⟨rfl, rfl⟩
  · intro x y; exact ⟨rfl, rfl⟩
  · intro x y; exact ⟨rfl, rfl⟩
  · intro n h0 h1 hm1
    match n with
    | (0 : ℤ) => exact absurd rfl h0
    | (1 : ℤ) => exact absurd rfl h1
    | (-1 : ℤ) => exact absurd rfl hm1
    | Int.ofNat (k + 2) => rfl
    | Int.negSucc (k + 1) => rfl
  · exact (main_part2_abs sl2Wt sl2Y wt1EquivSl2 (fun _ _ => rfl) sl2_gen sl2_hzero).1

end Arxiv180407423Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07423.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ L _ _ _ _
    exact Arxiv180407423Aux.semisimple_der_bij
  · intro V _ _ wt Y L _ _ _ _ e hbr hgen hzero
    exact Arxiv180407423Aux.main_part2_abs wt Y e hbr hgen hzero
  · exact Arxiv180407423Aux.part3
