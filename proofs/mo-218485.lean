import OMAStatements.S_mo_218485
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs

theorem OMA.solution : type_of% @OMA.S_mo_218485.main := by
  constructor
  · intro n E phi
    let ev : Module.Dual ℤ (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun f i => f (Pi.single i 1)
        map_add' := fun f g => by ext i; rfl
        map_smul' := fun c f => by ext i; rfl
        invFun := fun v =>
          { toFun := fun y => dotProduct v y
            map_add' := fun y₁ y₂ => dotProduct_add v y₁ y₂
            map_smul' := fun c y => by
              simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
        left_inv := fun f => LinearMap.ext fun y => by
          have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℤ) := by
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hy]
          rw [map_sum]
          simp only [map_smul, smul_eq_mul, dotProduct, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        right_inv := fun v => by
          ext i
          simp [dotProduct, Pi.single_apply] }
    have hcomp : ∀ x : Fin n → ℤ, ev (phi x) = E.transpose.mulVec x := by
      intro x
      ext i
      simp only [ev, phi, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hbij_iff : Function.Bijective phi ↔ Function.Bijective (Matrix.toLin' E.transpose) := by
      have heq : (ev : Module.Dual ℤ (Fin n → ℤ) → (Fin n → ℤ)) ∘ phi =
          Matrix.toLin' E.transpose := by
        ext x i
        exact congr_fun (hcomp x) i
      rw [← heq]
      constructor
      · exact fun h => ev.bijective.comp h
      · intro h
        have h2 := ev.symm.bijective.comp h
        have h3 : (⇑ev.symm ∘ (⇑ev ∘ ⇑phi)) = ⇑phi := by
          funext x
          exact ev.symm_apply_apply (phi x)
        rwa [h3] at h2
    rw [hbij_iff]
    have hlin_unit : Function.Bijective (Matrix.toLin' E.transpose) ↔ IsUnit E.transpose := by
      constructor
      · intro hbij
        let e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := LinearEquiv.ofBijective _ hbij
        let N : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' e.symm.toLinearMap
        have hMN : E.transpose * N = 1 := by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
          exact LinearMap.ext fun x => e.apply_symm_apply x
        have hNM : N * E.transpose = 1 := by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
          exact LinearMap.ext fun x => e.symm_apply_apply x
        exact ⟨⟨E.transpose, N, hMN, hNM⟩, rfl⟩
      · rintro ⟨u, hu⟩
        refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ), ?_, ?_⟩
        · intro x
          change (Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ) ∘ₗ Matrix.toLin' E.transpose) x = x
          rw [← Matrix.toLin'_mul, ← hu, Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
        · intro x
          change (Matrix.toLin' E.transpose ∘ₗ Matrix.toLin' (↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ)) x = x
          rw [← Matrix.toLin'_mul, ← hu, Units.mul_inv, Matrix.toLin'_one, LinearMap.id_apply]
    rw [hlin_unit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Int.isUnit_iff]
  · intro g J
    have htrans : J.transpose = -J := by
      dsimp only [J]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
      simp
    have halt : ∀ x : Fin g ⊕ Fin g → ℤ, dotProduct x (J.mulVec x) = 0 := by
      intro x
      have h1 : dotProduct x (J.mulVec x) = dotProduct (J.transpose.mulVec x) x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [htrans, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (J.mulVec x) x] at h1
      omega
    have hsq : J * J = -1 := by
      dsimp only [J]
      rw [Matrix.fromBlocks_multiply]
      simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    have hdet : J.det = 1 := by
      let L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 1 0 (-1) 1
      let U : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 1 1 0 1
      have hfac : J = L * U * L := by
        dsimp only [J, L, U]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp
      have hL : L.det = 1 := by
        dsimp only [L]
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      have hU : U.det = 1 := by
        dsimp only [U]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      rw [hfac, Matrix.det_mul, Matrix.det_mul, hL, hU, mul_one, mul_one]
    refine ⟨htrans, halt, hsq, hdet, ?_⟩
    refine ⟨{
      toFun := fun x =>
        { toFun := fun y => dotProduct x (J.mulVec y)
          map_add' := fun y₁ y₂ => by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c y => by
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => add_dotProduct x₁ x₂ (J.mulVec y)
      map_smul' := fun c x => LinearMap.ext fun y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_dotProduct,
          smul_eq_mul, RingHom.id_apply]
      invFun := fun f => J.mulVec (fun i => f (Pi.single i 1))
      left_inv := fun x => by
        have hv : (fun i => dotProduct x (J.mulVec (Pi.single i 1))) = -J.mulVec x := by
          ext i
          rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
          have h1 : dotProduct x (J.col i) = (J.transpose.mulVec x) i := by
            simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
          rw [h1, htrans, Matrix.neg_mulVec]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hv, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg]
      right_inv := fun f => LinearMap.ext fun y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hy : y = ∑ i : Fin g ⊕ Fin g, y i • Pi.single i (1 : ℤ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        have hdot : dotProduct (J.mulVec (fun i => f (Pi.single i 1))) (J.mulVec y) =
            dotProduct (fun i => f (Pi.single i 1)) y := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            htrans, neg_mul, hsq, neg_neg, Matrix.one_mulVec]
        rw [hdot]
        conv_rhs => rw [hy]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    }⟩
