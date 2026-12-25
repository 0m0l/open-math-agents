import OMAStatements.S_arxiv_1804_07423
import Mathlib

section

open OMA.S_arxiv_1804_07423

private def bracketMat (X Y : sl2C) : sl2C :=
  ⟨X.val * Y.val - Y.val * X.val, by
    change Matrix.trace (X.val * Y.val - Y.val * X.val) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

private local instance instLieRingSl2 : LieRing sl2C where
  bracket := bracketMat
  add_lie _ _ _ := Subtype.ext (by simp [bracketMat]; noncomm_ring)
  lie_add _ _ _ := Subtype.ext (by simp [bracketMat]; noncomm_ring)
  lie_self _ := Subtype.ext (by simp [bracketMat])
  leibniz_lie _ _ _ := Subtype.ext (by simp [bracketMat]; noncomm_ring)

private local instance instLieAlgSl2 : LieAlgebra ℂ sl2C where
  lie_smul _ _ _ := Subtype.ext (by simp [Bracket.bracket, bracketMat, smul_sub])

private def sl2E : sl2C := ⟨!![0, 1; 0, 0], by simp [Matrix.trace_fin_two]⟩
private def sl2F : sl2C := ⟨!![0, 0; 1, 0], by simp [Matrix.trace_fin_two]⟩
private def sl2H : sl2C := ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two]⟩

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
  killingCompl_top_eq_bot := (LieSubmodule.eq_bot_iff _).2 fun X hX => by
    have h := (LieIdeal.mem_killingCompl ℂ sl2C ⊤).1 hX
    have h1 := h sl2E (LieSubmodule.mem_top _)
    have h2 := h sl2F (LieSubmodule.mem_top _)
    have h3 := h sl2H (LieSubmodule.mem_top _)
    have htr : X.val.trace = 0 := X.2
    simp [sl2_killingForm_eq, sl2E, sl2F, sl2H, Matrix.trace_fin_two] at h1 h2 h3 htr
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
    linear_combination htr - h3

private def sl2Wt : ℤ → Submodule ℂ (ℂ × sl2C)
  | 0 => LinearMap.range (LinearMap.inl ℂ ℂ sl2C)
  | 1 => LinearMap.range (LinearMap.inr ℂ ℂ sl2C)
  | _ => ⊥

private def sl2Y0 : (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) →ₗ[ℂ] (ℂ × sl2C) :=
  LinearMap.mk₂ ℂ (fun x y => (0, ⁅x.2, y.2⁆)) (by simp) (by simp) (by simp) (by simp)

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
  constructor
  · intro k v hv
    match k with
    | (0 : ℤ) =>
      obtain ⟨a, rfl⟩ := hv
      exact ⟨0, Prod.ext rfl (lie_zero _).symm⟩
    | (1 : ℤ) => exact ⟨_, rfl⟩
    | Int.ofNat (n + 2) | Int.negSucc n =>
      simp only [sl2Wt, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
  · intro n u v
    match n with
    | (0 : ℤ) =>
      apply Prod.ext
      · simp [sl2Y, sl2Y0]
      · exact leibniz_lie w.val.2 u.2 v.2
    | (1 : ℤ) =>
      refine Prod.ext ?_ (by simp [sl2Y, sl2Y1, sl2Y0])
      change 0 = ((bracketMat w.val.2 u.2).val * v.2.val).trace +
        (u.2.val * (bracketMat w.val.2 v.2).val).trace
      simp [bracketMat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    | (-1 : ℤ) => apply Prod.ext <;> simp [sl2Y, sl2Ym1, sl2Y0, add_comm]
    | Int.ofNat (k + 2) | Int.negSucc (k + 1) =>
      show sl2Y 0 _ 0 = 0 + 0
      simp

private noncomputable def wt1EquivSl2 : sl2C ≃ₗ[ℂ] sl2Wt 1 :=
  LinearEquiv.ofInjective (LinearMap.inr ℂ ℂ sl2C) LinearMap.inr_injective

private lemma sl2_gen : ∀ S : Submodule ℂ (ℂ × sl2C), sl2Wt 1 ≤ S →
    (∀ n : ℤ, ∀ u ∈ S, ∀ v ∈ S, sl2Y n u v ∈ S) → S = ⊤ := by
  intro S hle hclosed
  have hvac : ((1 : ℂ), (0 : sl2C)) ∈ S := by
    rw [← (Prod.ext (by simp [sl2Y, sl2Y1, sl2E, sl2F, Matrix.trace, Fin.sum_univ_two]) rfl :
      sl2Y 1 (0, sl2E) (0, sl2F) = (1, 0))]
    exact hclosed 1 _ (hle ⟨sl2E, rfl⟩) _ (hle ⟨sl2F, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  simpa using S.add_mem (S.smul_mem x.1 hvac) (hle ⟨x.2, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07423.main := by
  refine ⟨fun K _ _ L _ _ _ _ => ⟨fun a b h => (LieModule.toEnd_eq_iff K L L).1
    (congrArg LieDerivation.toLinearMap h), fun D => by
      obtain ⟨x, rfl⟩ := LieDerivation.IsKilling.exists_eq_ad D
      exact ⟨x, by ext; simp⟩⟩,
    (fun H => ⟨H, ?_⟩ : _ → _ ∧ _) fun V _ _ wt Y L _ _ _ _ e hbr hgen hzero => ?_⟩
  · exact ⟨sl2Wt, sl2Y, sl2_hzero, ⟨⟨wt1EquivSl2 sl2E, 0, fun h => one_ne_zero
      (congrArg (fun p : sl2Wt 1 => p.1.2.1 0 1) h : (1 : ℂ) = 0)⟩⟩,
      (Submodule.ne_bot_iff _).2 ⟨(1, 0), ⟨1, rfl⟩, fun h => one_ne_zero (congrArg Prod.fst h)⟩,
      fun x => ⟨by rintro ⟨a, rfl⟩; rfl, fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩,
      fun x => ⟨by rintro ⟨X, rfl⟩; rfl, fun h => ⟨x.2, Prod.ext h.symm rfl⟩⟩,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun n h0 h1 hm1 => by
        match n with
        | 0 => exact absurd rfl h0
        | 1 => exact absurd rfl h1
        | -1 => exact absurd rfl hm1
        | Int.ofNat (k + 2) | Int.negSucc (k + 1) => rfl,
      sl2_gen,
      (H _ sl2Wt sl2Y _ wt1EquivSl2 (fun _ _ => rfl) sl2_gen sl2_hzero).1⟩
  · intro Φ
    suffices hb : Function.Bijective Φ from
      ⟨hb, ⟨(LinearEquiv.ofBijective Φ hb).trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm⟩⟩
    refine ⟨fun a b h => e.symm.injective ((LieModule.toEnd_eq_iff ℂ L L).1 (LinearMap.ext fun u =>
      e.injective (Subtype.ext (by simp [hbr, Subtype.mk.inj h])))), ?_⟩
    rintro ⟨f, hf1, hf2⟩
    obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad
      (⟨e.symm.conj (f.restrict (hf1 1)), fun a b => by
        rw [← lie_skew b]
        apply e.injective
        apply Subtype.ext
        simp [hbr, hf2, add_comm, -lie_skew]⟩ : LieDerivation ℂ L L)
    refine ⟨e x, Subtype.ext (LinearMap.eqLocus_eq_top.1 (hgen (LinearMap.eqLocus (Y 0 (e x)) f)
      (fun v hv => ?_) fun n u (hu : _ = f u) v (hv : _ = f v) => by
        rw [LinearMap.mem_eqLocus, hf2, (hzero (e x)).2, hu, hv]))⟩
    simpa [hbr] using congrArg (fun z => (e z).val) (DFunLike.congr_fun hx (e.symm ⟨v, hv⟩))

end
