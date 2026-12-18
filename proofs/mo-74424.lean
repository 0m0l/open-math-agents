import OMAStatements.S_mo_74424
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

open scoped TensorProduct

namespace OMA.S_mo_74424

noncomputable section

section Evaluation

variable {m n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]

@[simp] private lemma evalEven_evenA (a : Matrix (Fin m) (Fin m) S) (d : Matrix (Fin n) (Fin n) S)
    (ha : IsUnit a.det) (hd : IsUnit d.det) (i j : Fin m) :
    evalEven a d ha hd (evenA m n i j) = a i j := by
  simp [evalEven, evenA, polynomialA, evalPolynomials, RingHom.mapMatrix_apply, IsLocalization.Away.liftAlgHom_apply]

@[simp] private lemma evalEven_evenD (a : Matrix (Fin m) (Fin m) S) (d : Matrix (Fin n) (Fin n) S)
    (ha : IsUnit a.det) (hd : IsUnit d.det) (i j : Fin n) :
    evalEven a d ha hd (evenD m n i j) = d i j := by
  simp [evalEven, evenD, polynomialD, evalPolynomials, RingHom.mapMatrix_apply, IsLocalization.Away.liftAlgHom_apply]

end Evaluation

private lemma evenHom_ext {m n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : EvenCoordinates m n →ₐ[ℂ] S}
    (hA : ∀ i j, f (evenA m n i j) = g (evenA m n i j))
    (hD : ∀ i j, f (evenD m n i j) = g (evenD m n i j)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator m n))
  let ι : EvenPolynomials m n →ₐ[ℂ] EvenCoordinates m n := IsScalarTower.toAlgHom _ _ _
  change (f.comp ι).toRingHom = (g.comp ι).toRingHom
  apply congrArg AlgHom.toRingHom
  apply MvPolynomial.algHom_ext
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · exact hA i j
  · exact hD i j

private lemma even_right_counit (m n : ℕ) (h : EvenCoordinates m n) :
    TensorProduct.rid ℂ (EvenCoordinates m n)
      ((evenCounit m n).toLinearMap.lTensor (EvenCoordinates m n) (evenComul m n h)) = h := by
  let collapse : EvenCoordinates m n ⊗[ℂ] EvenCoordinates m n →ₐ[ℂ] EvenCoordinates m n :=
    (Algebra.TensorProduct.rid ℂ ℂ (EvenCoordinates m n)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) (evenCounit m n))
  have collapse_tmul (a b : EvenCoordinates m n) :
      collapse (a ⊗ₜ[ℂ] b) = evenCounit m n b • a := by
    simp [collapse]
  have hid : collapse.comp (evenComul m n) = AlgHom.id ℂ _ := by
    apply evenHom_ext
    · intro i j
      simp [evenComul, Matrix.mul_apply, map_sum, collapse_tmul, evenCounit, Matrix.one_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    · intro i j
      simp [evenComul, Matrix.mul_apply, map_sum, collapse_tmul, evenCounit, Matrix.one_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
  have hlinear : collapse.toLinearMap =
      (TensorProduct.rid ℂ (EvenCoordinates m n)).toLinearMap.comp
        ((evenCounit m n).toLinearMap.lTensor (EvenCoordinates m n)) := by
    apply TensorProduct.ext'
    intro a b
    simp [collapse_tmul]
  calc
    _ = collapse (evenComul m n h) := (LinearMap.congr_fun hlinear (evenComul m n h)).symm
    _ = h := DFunLike.congr_fun hid h

section Cotensor

variable {H E W : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W]
variable (δ : H →ₗ[ℂ] H ⊗[ℂ] H) (ε : H →ₗ[ℂ] ℂ) (β : W →ₗ[ℂ] W ⊗[ℂ] H)

private def coactGrouped : W ⊗[ℂ] H →ₗ[ℂ] (W ⊗[ℂ] H) ⊗[ℂ] H :=
  (TensorProduct.assoc ℂ W H H).symm.toLinearMap.comp (δ.lTensor W)

private def applyCounit (M : Type*) [AddCommGroup M] [Module ℂ M] : M ⊗[ℂ] H →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp (ε.lTensor M)

@[simp] private lemma applyCounit_tmul (M : Type*) [AddCommGroup M] [Module ℂ M]
    (w : M) (h : H) :
    applyCounit ε M (w ⊗ₜ[ℂ] h) = ε h • w := by
  simp [applyCounit]

private lemma cotensor_reassociation (x : W ⊗[ℂ] (H ⊗[ℂ] E)) :
    let z := (TensorProduct.assoc ℂ W H E).symm x
    TensorProduct.assoc ℂ W H (H ⊗[ℂ] E) (β.rTensor (H ⊗[ℂ] E) x) =
        (((TensorProduct.assoc ℂ H H E).toLinearMap.comp (δ.rTensor E)).lTensor W) x ↔
      ((β.rTensor H).rTensor E) z = ((coactGrouped (W := W) δ).rTensor E) z := by
  let a := TensorProduct.assoc ℂ W H E
  let b := (TensorProduct.assoc ℂ (W ⊗[ℂ] H) H E).trans
    (TensorProduct.assoc ℂ W H (H ⊗[ℂ] E))
  let left := (TensorProduct.assoc ℂ W H (H ⊗[ℂ] E)).toLinearMap.comp
    (β.rTensor (H ⊗[ℂ] E))
  let right := ((TensorProduct.assoc ℂ H H E).toLinearMap.comp (δ.rTensor E)).lTensor W
  have left_eq : left.comp a.toLinearMap = b.toLinearMap.comp ((β.rTensor H).rTensor E) := by
    apply TensorProduct.ext_threefold
    intro w h f
    simp [left, a, b]
  have right_eq : right.comp a.toLinearMap =
      b.toLinearMap.comp ((coactGrouped (W := W) δ).rTensor E) := by
    apply TensorProduct.ext_threefold
    intro w h f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, a, TensorProduct.assoc_tmul, right,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, coactGrouped]
    induction δ h using TensorProduct.induction_on with
    | zero => simp
    | tmul h₁ h₂ => simp [b]
    | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hy, hz]
  change left x = right x ↔ _
  rw [← a.apply_symm_apply x]
  change (left.comp a.toLinearMap) (a.symm x) = (right.comp a.toLinearMap) (a.symm x) ↔ _
  rw [left_eq, right_eq]
  simp [a]

private lemma tensor_coact_injective (hβ : ∀ w, applyCounit ε W (β w) = w) :
    Function.Injective (β.rTensor E) := by
  have hleft : (applyCounit ε W).comp β = LinearMap.id := LinearMap.ext hβ
  apply Function.LeftInverse.injective (g := (applyCounit ε W).rTensor E)
  intro F
  change (((applyCounit ε W).rTensor E).comp (β.rTensor E)) F = F
  rw [← LinearMap.rTensor_comp, hleft]
  simp

private lemma grouped_extend_iff (z : (W ⊗[ℂ] H) ⊗[ℂ] E)
    (hassoc : ∀ w, TensorProduct.assoc ℂ W H H (β.rTensor H (β w)) = δ.lTensor W (β w))
    (hβ : ∀ w, applyCounit ε W (β w) = w)
    (hδ : ∀ h, applyCounit ε H (δ h) = h) :
    ((β.rTensor H).rTensor E) z = ((coactGrouped (W := W) δ).rTensor E) z ↔
      ∃! F : W ⊗[ℂ] E, β.rTensor E F = z := by
  have first : (applyCounit ε (W ⊗[ℂ] H)).comp (β.rTensor H) =
      β.comp (applyCounit ε W) := by
    apply TensorProduct.ext'
    intro w h
    simp
  have second : (applyCounit ε (W ⊗[ℂ] H)).comp (coactGrouped (W := W) δ) = LinearMap.id := by
    apply TensorProduct.ext'
    intro w h
    simp only [LinearMap.comp_apply, LinearMap.id_apply, coactGrouped, LinearEquiv.coe_coe,
      LinearMap.lTensor_tmul]
    conv_rhs => rw [← hδ h]
    generalize δ h = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.tmul_smul]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
  have eq_on_image : (β.rTensor H).comp β = (coactGrouped (W := W) δ).comp β := by
    apply LinearMap.ext
    intro w
    simpa [coactGrouped] using congrArg (TensorProduct.assoc ℂ W H H).symm (hassoc w)
  have injective := tensor_coact_injective ε β (E := E) hβ
  constructor
  · intro hz
    have recovered : β.rTensor E ((applyCounit ε W).rTensor E z) = z := by
      have h := congrArg ((applyCounit ε (W ⊗[ℂ] H)).rTensor E) hz
      change (((applyCounit ε (W ⊗[ℂ] H)).rTensor E).comp ((β.rTensor H).rTensor E)) z =
        (((applyCounit ε (W ⊗[ℂ] H)).rTensor E).comp
          ((coactGrouped (W := W) δ).rTensor E)) z at h
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, first, second,
        LinearMap.rTensor_comp] at h
      simpa using h
    exact ⟨_, recovered, fun F hF => injective (hF.trans recovered.symm)⟩
  · rintro ⟨F, rfl, _⟩
    change ((((β.rTensor H).rTensor E).comp (β.rTensor E)) F) =
      ((((coactGrouped (W := W) δ).rTensor E).comp (β.rTensor E)) F)
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, eq_on_image]

end Cotensor

private lemma odd_finrank (m n : ℕ) :
    Module.finrank ℂ (OddCoordinates m n) = 2 ^ (2 * m * n) := by
  classical
  let I := OddIndex m n
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let b : Module.Basis (Fin (Fintype.card I)) ℂ (I → ℂ) := (Pi.basisFun ℂ I).reindex e
  rw [Module.finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset, Fintype.card_fin]
  congr 1
  simp [I, OddIndex, Fintype.card_sum, Fintype.card_prod]
  ring

end

end OMA.S_mo_74424

open OMA.S_mo_74424

theorem OMA.solution : type_of% @OMA.S_mo_74424.main := by
  intro m n W _ _ _ β
  have hparam : ∀ x : W ⊗[ℂ] SuperCoordinates m n,
      x ∈ induced m n β ↔ ∃! F : W ⊗[ℂ] OddCoordinates m n, extend m n β F = x := by
    intro x
    let a := TensorProduct.assoc ℂ W (EvenCoordinates m n) (OddCoordinates m n)
    have h := cotensor_reassociation (evenComul m n).toLinearMap β.coact x
    simp only [induced, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe, leftCoact]
    dsimp only at h
    rw [h]
    rw [grouped_extend_iff (evenComul m n).toLinearMap (evenCounit m n).toLinearMap β.coact
      (a.symm x) β.coassoc β.counit (even_right_counit m n)]
    apply existsUnique_congr
    intro F
    exact a.toEquiv.eq_symm_apply
  refine ⟨hparam, ?_⟩
  have hinj : Function.Injective (extend m n β) :=
    (TensorProduct.assoc ℂ W (EvenCoordinates m n) (OddCoordinates m n)).injective.comp
      (tensor_coact_injective (evenCounit m n).toLinearMap β.coact β.counit)
  let extension := (extend m n β).codRestrict (induced m n β) fun F =>
    (hparam (extend m n β F)).mpr ⟨F, rfl, fun F' hF' => hinj hF'⟩
  have bij : Function.Bijective extension := by
    constructor
    · intro F F' hF
      exact hinj (congrArg Subtype.val hF)
    · intro x
      obtain ⟨F, hF, _⟩ := (hparam x).mp x.2
      exact ⟨F, Subtype.ext hF⟩
  rw [← (LinearEquiv.ofBijective extension bij).finrank_eq, Module.finrank_tensorProduct,
    odd_finrank]
  exact Nat.mul_comm _ _
