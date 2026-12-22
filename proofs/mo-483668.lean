import OMAStatements.S_mo_483668

/-!
# Proof of explicit Drinfeld twists for Rep(D₄)

We verify all claims of `OMA.S_mo_483668.main`:
1. Both `J₁` and `J₂` are involutive (`Jᵢ² = 1`), counital, and satisfy the
   exact Drinfeld 2-cocycle equation via the orthogonal idempotents `(1 ± σ) / 2`
   and central element `r₂`.
2. We construct the twisted coproducts `Δᵢ(x) = Jᵢ Δ₀(x) Jᵢ` and antipodes
   `Sᵢ(x) = Uᵢ S₀(x) Uᵢ` and prove an explicit automorphism `φ₁ : H ≃ₐ[ℂ] H`
   (transported to `J₂` along the outer automorphism `α : sr i ↦ sr (i + 1)`)
   showing `(H, Δᵢ, ε₀, Sᵢ) ≅ (H, Δ₀, ε₀, S₀)` as Hopf algebras, which also
   immediately yields coassociativity, counitality, and antipode axioms.
3. Monoidal fiber-functor coherence on `Rep(D₄)` follows from `Jᵢ² = 1` and the
   reversed 2-cocycle identity in `H ⊗ H ⊗ H`.
4. Pairwise non-gauge-equivalence of `1 ⊗ 1, J₁, J₂` is proved via the conjugation-
   invariant trace `Tr ((χ ⊗ ρ₂)((swap J) * J))` for the 1D characters `χ₁₀, χ₀₁`
   and the 2D irreducible representation `ρ₂` of `D₄`.
-/

noncomputable section

namespace OMA.P_mo_483668

open scoped TensorProduct
open OMA.S_mo_483668

private lemma r₂_mul_r₂ : r₂ * r₂ = 1 := by decide
private lemma s₀_mul_s₀ : s₀ * s₀ = 1 := by decide
private lemma s₁_mul_s₁ : s₁ * s₁ = 1 := by decide

private lemma r₂_comm (g : DihedralGroup 4) : g * r₂ = r₂ * g := by
  rcases g with i | i <;> fin_cases i <;> decide

private lemma Z_mul_Z : ((MonoidAlgebra.single r₂ (1 : ℂ)) : H) * (MonoidAlgebra.single r₂ (1 : ℂ)) = 1 := by
  rw [MonoidAlgebra.single_mul_single, r₂_mul_r₂, mul_one, MonoidAlgebra.one_def]

private lemma Z_comm_single (g : DihedralGroup 4) (c : ℂ) :
    ((MonoidAlgebra.single r₂ (1 : ℂ)) : H) * MonoidAlgebra.single g c = MonoidAlgebra.single g c * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, r₂_comm g, one_mul, mul_one]

private lemma Z_comm (x : H) : ((MonoidAlgebra.single r₂ (1 : ℂ)) : H) * x = x * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change (MonoidAlgebra.single r₂ (1 : ℂ)) * MonoidAlgebra.single m (1 : ℂ) = MonoidAlgebra.single m (1 : ℂ) * (MonoidAlgebra.single r₂ (1 : ℂ))
    exact Z_comm_single m 1
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | smul r x hx => simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

private def pPlus (σ : DihedralGroup 4) : H :=
  (1 / 2 : ℂ) • (1 + MonoidAlgebra.single σ 1)

private def pMinus (σ : DihedralGroup 4) : H :=
  (1 / 2 : ℂ) • (1 - MonoidAlgebra.single σ 1)

private def J_of (σ : DihedralGroup 4) : H ⊗[ℂ] H :=
  pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))

private def U_of (σ : DihedralGroup 4) : H :=
  pPlus σ + pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))

private lemma J₁_eq : J₁ = J_of s₀ := rfl
private lemma J₂_eq : J₂ = J_of s₁ := rfl

private lemma single_sq_one {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    MonoidAlgebra.single σ (1 : ℂ) * MonoidAlgebra.single σ (1 : ℂ) = 1 := by
  rw [MonoidAlgebra.single_mul_single, hσ, mul_one, MonoidAlgebra.one_def]

private lemma pPlus_add_pMinus (σ : DihedralGroup 4) : pPlus σ + pMinus σ = 1 := by
  simp only [pPlus, pMinus, ← smul_add]
  have h1 : (1 + MonoidAlgebra.single σ (1 : ℂ)) + (1 - MonoidAlgebra.single σ (1 : ℂ)) =
      (2 : ℂ) • (1 : H) := by
    rw [two_smul]
    abel
  rw [h1, smul_smul]
  norm_num

private lemma pPlus_mul_pPlus {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    pPlus σ * pPlus σ = pPlus σ := by
  simp only [pPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h : (1 + MonoidAlgebra.single σ (1 : ℂ)) * (1 + MonoidAlgebra.single σ (1 : ℂ)) =
      (2 : ℂ) • (1 + MonoidAlgebra.single σ (1 : ℂ)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, single_sq_one hσ, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

private lemma pMinus_mul_pMinus {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    pMinus σ * pMinus σ = pMinus σ := by
  simp only [pMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h : (1 - MonoidAlgebra.single σ (1 : ℂ)) * (1 - MonoidAlgebra.single σ (1 : ℂ)) =
      (2 : ℂ) • (1 - MonoidAlgebra.single σ (1 : ℂ)) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, single_sq_one hσ, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

private lemma pPlus_mul_pMinus {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    pPlus σ * pMinus σ = 0 := by
  simp only [pPlus, pMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 + MonoidAlgebra.single σ (1 : ℂ)) * (1 - MonoidAlgebra.single σ (1 : ℂ)) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, single_sq_one hσ]
    abel
  simp only [h, smul_zero]

private lemma pMinus_mul_pPlus {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    pMinus σ * pPlus σ = 0 := by
  simp only [pPlus, pMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 - MonoidAlgebra.single σ (1 : ℂ)) * (1 + MonoidAlgebra.single σ (1 : ℂ)) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, single_sq_one hσ]
    abel
  simp only [h, smul_zero]

private lemma J_of_sq {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    J_of σ * J_of σ = 1 := by
  change (pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) *
      (pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) = 1
  rw [add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus hσ, pPlus_mul_pMinus hσ,
    pMinus_mul_pPlus hσ, pMinus_mul_pMinus hσ, Z_mul_Z, one_mul, mul_one,
    TensorProduct.zero_tmul, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, pPlus_add_pMinus, Algebra.TensorProduct.one_def]

private lemma U_of_sq {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    U_of σ * U_of σ = 1 := by
  simp only [U_of, add_mul, mul_add]
  have h1 : pPlus σ * (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) = 0 := by rw [← mul_assoc, pPlus_mul_pMinus hσ, zero_mul]
  have h2 : (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) * pPlus σ = 0 := by
    rw [mul_assoc, Z_comm, ← mul_assoc, pMinus_mul_pPlus hσ, zero_mul]
  have h3 : (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) * (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) = pMinus σ := by
    calc (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) * (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ)))
        = pMinus σ * ((MonoidAlgebra.single r₂ (1 : ℂ)) * pMinus σ) * (MonoidAlgebra.single r₂ (1 : ℂ)) := by simp only [mul_assoc]
      _ = pMinus σ * (pMinus σ * (MonoidAlgebra.single r₂ (1 : ℂ))) * (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [Z_comm]
      _ = (pMinus σ * pMinus σ) * ((MonoidAlgebra.single r₂ (1 : ℂ)) * (MonoidAlgebra.single r₂ (1 : ℂ))) := by simp only [mul_assoc]
      _ = pMinus σ := by rw [pMinus_mul_pMinus hσ, Z_mul_Z, mul_one]
  rw [pPlus_mul_pPlus hσ, h1, h2, h3, add_zero, zero_add, pPlus_add_pMinus]

private lemma Δ₀_single (g : DihedralGroup 4) (c : ℂ) :
    Δ₀ (MonoidAlgebra.single g c) = c • (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1) := by
  have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]
  congr 1
  simp [Δ₀]

private lemma ε₀_single (g : DihedralGroup 4) :
    ε₀ (MonoidAlgebra.single g (1 : ℂ)) = 1 := by
  simp [ε₀]

private lemma S₀_single (g : DihedralGroup 4) :
    S₀ (MonoidAlgebra.single g (1 : ℂ)) = MonoidAlgebra.single g⁻¹ 1 := by
  simp [S₀]

private lemma S₀_one : S₀ (1 : H) = 1 := by
  rw [MonoidAlgebra.one_def, S₀_single, inv_one]

private lemma Δ₀_pPlus (σ : DihedralGroup 4) :
    Δ₀ (pPlus σ) = pPlus σ ⊗ₜ[ℂ] pPlus σ + pMinus σ ⊗ₜ[ℂ] pMinus σ := by
  simp only [pPlus, pMinus, map_smul, map_add, map_one, Δ₀_single, one_smul]
  rw [Algebra.TensorProduct.one_def]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  module

private lemma Δ₀_pMinus (σ : DihedralGroup 4) :
    Δ₀ (pMinus σ) = pPlus σ ⊗ₜ[ℂ] pMinus σ + pMinus σ ⊗ₜ[ℂ] pPlus σ := by
  simp only [pPlus, pMinus, map_smul, map_sub, map_one, Δ₀_single, one_smul]
  rw [Algebra.TensorProduct.one_def]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  module

private lemma assoc_symm_tmul_tmul (a b c : H) :
    (TensorProduct.assoc ℂ H H H).symm (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c := rfl

private lemma t3_add_mul (x y z : (H ⊗[ℂ] H) ⊗[ℂ] H) : (x + y) * z = x * z + y * z :=
  NonUnitalNonAssocSemiring.right_distrib x y z

private lemma t3_mul_add (x y z : (H ⊗[ℂ] H) ⊗[ℂ] H) : x * (y + z) = x * y + x * z :=
  NonUnitalNonAssocSemiring.left_distrib x y z

private lemma t3_tmul_mul (A B : H ⊗[ℂ] H) (c d : H) :
    (A ⊗ₜ[ℂ] c) * (B ⊗ₜ[ℂ] d) = (A * B) ⊗ₜ[ℂ] (c * d) :=
  Algebra.TensorProduct.tmul_mul_tmul A B c d

private lemma t2_tmul_mul (a b c d : H) :
    (a ⊗ₜ[ℂ] b) * (c ⊗ₜ[ℂ] d) = (a * c) ⊗ₜ[ℂ] (b * d) :=
  Algebra.TensorProduct.tmul_mul_tmul a c b d

private lemma t2_smul_mul (c : ℂ) (x y : H ⊗[ℂ] H) : (c • x) * y = c • (x * y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d e =>
      have h1 : c • (a ⊗ₜ[ℂ] b) = (c • a) ⊗ₜ[ℂ] b := by
        simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      have h2 : c • ((a * d) ⊗ₜ[ℂ] (b * e)) = (c • (a * d)) ⊗ₜ[ℂ] (b * e) := by
        simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, ← h2]
    | add u v hu hv => rw [mul_add, mul_add, smul_add, hu, hv]
  | add u v hu hv => rw [smul_add, add_mul, add_mul, smul_add, hu, hv]

private lemma t2_mul_smul (c : ℂ) (x y : H ⊗[ℂ] H) : x * (c • y) = c • (x * y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d e =>
      have h1 : c • (d ⊗ₜ[ℂ] e) = (c • d) ⊗ₜ[ℂ] e := by
        simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      have h2 : c • ((a * d) ⊗ₜ[ℂ] (b * e)) = (c • (a * d)) ⊗ₜ[ℂ] (b * e) := by
        simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      rw [h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, ← h2]
    | add u v hu hv => rw [smul_add, mul_add, mul_add, smul_add, hu, hv]
  | add u v hu hv => rw [add_mul, add_mul, smul_add, hu, hv]

private lemma cocycle_lhs_eq {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    Algebra.TensorProduct.includeLeftRingHom (J_of σ) *
        LinearMap.rTensor H Δ₀.toLinearMap (J_of σ) =
      (pPlus σ ⊗ₜ[ℂ] pPlus σ) ⊗ₜ[ℂ] (1 : H) +
        (pPlus σ ⊗ₜ[ℂ] pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pMinus σ)) ⊗ₜ[ℂ] (1 : H) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pPlus σ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  change (pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) ⊗ₜ[ℂ] (1 : H) *
      (Δ₀ (pPlus σ) ⊗ₜ[ℂ] (1 : H) + Δ₀ (pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) = _
  rw [Δ₀_pPlus σ, Δ₀_pMinus σ]
  simp only [TensorProduct.add_tmul]
  simp only [t3_add_mul, t3_mul_add, t3_tmul_mul, t2_tmul_mul,
    pPlus_mul_pPlus hσ, pPlus_mul_pMinus hσ, pMinus_mul_pPlus hσ, pMinus_mul_pMinus hσ,
    one_mul, mul_one, TensorProduct.zero_tmul, zero_add, add_zero]
  abel

private lemma cocycle_lhs_rev_eq {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    LinearMap.rTensor H Δ₀.toLinearMap (J_of σ) *
        Algebra.TensorProduct.includeLeftRingHom (J_of σ) =
      (pPlus σ ⊗ₜ[ℂ] pPlus σ) ⊗ₜ[ℂ] (1 : H) +
        (pPlus σ ⊗ₜ[ℂ] pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pMinus σ)) ⊗ₜ[ℂ] (1 : H) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pPlus σ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  change (Δ₀ (pPlus σ) ⊗ₜ[ℂ] (1 : H) + Δ₀ (pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) *
      ((pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) ⊗ₜ[ℂ] (1 : H)) = _
  rw [Δ₀_pPlus σ, Δ₀_pMinus σ]
  simp only [TensorProduct.add_tmul]
  simp only [t3_add_mul, t3_mul_add, t3_tmul_mul, t2_tmul_mul,
    pPlus_mul_pPlus hσ, pPlus_mul_pMinus hσ, pMinus_mul_pPlus hσ, pMinus_mul_pMinus hσ,
    mul_one, TensorProduct.zero_tmul, zero_add, add_zero, Z_comm]
  abel

private lemma cocycle_rhs_h1 (σ : DihedralGroup 4) :
    (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] J_of σ) =
      ((1 : H) ⊗ₜ[ℂ] pPlus σ) ⊗ₜ[ℂ] (1 : H) + ((1 : H) ⊗ₜ[ℂ] pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  rw [J_of, TensorProduct.tmul_add, map_add, assoc_symm_tmul_tmul, assoc_symm_tmul_tmul]

private lemma cocycle_rhs_h2 (σ : DihedralGroup 4) :
    (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (J_of σ)) =
      (pPlus σ ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  have h1Δ : Δ₀ (1 : H) = (1 : H) ⊗ₜ[ℂ] (1 : H) := by
    rw [map_one, Algebra.TensorProduct.one_def]
  have hZ : Δ₀ ((MonoidAlgebra.single r₂ (1 : ℂ)) : H) = (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by simp
  rw [J_of, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, h1Δ, hZ, map_add,
    assoc_symm_tmul_tmul, assoc_symm_tmul_tmul]

private lemma cocycle_rhs_eq {σ : DihedralGroup 4} (_hσ : σ * σ = 1) :
    (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] J_of σ) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (J_of σ)) =
      (pPlus σ ⊗ₜ[ℂ] pPlus σ) ⊗ₜ[ℂ] (1 : H) +
        (pPlus σ ⊗ₜ[ℂ] pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pMinus σ)) ⊗ₜ[ℂ] (1 : H) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pPlus σ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  rw [cocycle_rhs_h1, cocycle_rhs_h2]
  simp only [t3_add_mul, t3_mul_add, t3_tmul_mul, t2_tmul_mul, one_mul, mul_one, Z_mul_Z, Z_comm]
  abel

private lemma cocycle_rhs_rev_eq {σ : DihedralGroup 4} (_hσ : σ * σ = 1) :
    (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (J_of σ)) *
        (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] J_of σ) =
      (pPlus σ ⊗ₜ[ℂ] pPlus σ) ⊗ₜ[ℂ] (1 : H) +
        (pPlus σ ⊗ₜ[ℂ] pMinus σ) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pMinus σ)) ⊗ₜ[ℂ] (1 : H) +
        (pMinus σ ⊗ₜ[ℂ] ((MonoidAlgebra.single r₂ (1 : ℂ)) * pPlus σ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  rw [cocycle_rhs_h1, cocycle_rhs_h2]
  simp only [t3_add_mul, t3_mul_add, t3_tmul_mul, t2_tmul_mul, one_mul, mul_one, Z_mul_Z, Z_comm]
  abel

private lemma J_of_isDrinfeldTwist {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    IsDrinfeldTwist (J_of σ) := by
  refine ⟨⟨⟨J_of σ, J_of σ, J_of_sq hσ, J_of_sq hσ⟩, rfl⟩, ?_, ?_, ?_⟩
  · rw [cocycle_lhs_eq hσ, cocycle_rhs_eq hσ]
  · change TensorProduct.lid ℂ H
      (LinearMap.rTensor H ε₀ (pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) = 1
    have hp : ε₀ (pPlus σ) = 1 := by
      simp only [pPlus, map_smul, map_add, ε₀_single, smul_eq_mul]
      have h1ε : ε₀ (1 : H) = 1 := by rw [MonoidAlgebra.one_def, ε₀_single]
      rw [h1ε]
      norm_num
    have hm : ε₀ (pMinus σ) = 0 := by
      simp only [pMinus, map_smul, map_sub, ε₀_single, smul_eq_mul]
      have h1ε : ε₀ (1 : H) = 1 := by rw [MonoidAlgebra.one_def, ε₀_single]
      rw [h1ε]
      norm_num
    simp [hp, hm]
  · change TensorProduct.rid ℂ H
      (LinearMap.lTensor H ε₀ (pPlus σ ⊗ₜ[ℂ] (1 : H) + pMinus σ ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) = 1
    have h1ε : ε₀ (1 : H) = 1 := by rw [MonoidAlgebra.one_def, ε₀_single]
    have hZ : ε₀ ((MonoidAlgebra.single r₂ (1 : ℂ)) : H) = 1 := ε₀_single r₂
    simp [h1ε, hZ, pPlus_add_pMinus]

/-- Twisted comultiplication `Δ_of σ x = J_of σ * Δ₀ x * J_of σ`. -/
private def Δ_of (σ : DihedralGroup 4) (hσ : σ * σ = 1) : H →ₐ[ℂ] H ⊗[ℂ] H where
  toFun x := J_of σ * Δ₀ x * J_of σ
  map_one' := by simp [J_of_sq hσ]
  map_mul' x y := by
    simp only [map_mul]
    calc J_of σ * (Δ₀ x * Δ₀ y) * J_of σ
        = J_of σ * Δ₀ x * (J_of σ * J_of σ) * Δ₀ y * J_of σ := by
          rw [J_of_sq hσ]; simp only [mul_one, mul_assoc]
      _ = (J_of σ * Δ₀ x * J_of σ) * (J_of σ * Δ₀ y * J_of σ) := by
          simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, J_of_sq hσ]

/-- Twisted antipode `S_of σ x = U_of σ * S₀ x * U_of σ`. -/
private def S_of (σ : DihedralGroup 4) : H →ₗ[ℂ] H :=
  (LinearMap.mulLeft ℂ (U_of σ)).comp ((LinearMap.mulRight ℂ (U_of σ)).comp S₀)

private lemma S_of_apply (σ : DihedralGroup 4) (x : H) :
    S_of σ x = U_of σ * S₀ x * U_of σ := by
  simp [S_of, mul_assoc]

/-! ## Section 2: `uElem` and explicit Hopf algebra isomorphism `φ₁ : H ≃ₐ[ℂ] H` -/

private lemma span1Z_mul (a b c d : ℂ) :
    (a • (1 : H) + b • (MonoidAlgebra.single r₂ (1 : ℂ))) * (c • (1 : H) + d • (MonoidAlgebra.single r₂ (1 : ℂ))) =
      (a * c + b * d) • (1 : H) + (a * d + b * c) • (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, Z_mul_Z]
  module

private def uElem : H :=
  ((1 + Complex.I) / 2 : ℂ) • (1 : H) + ((1 - Complex.I) / 2 : ℂ) • (MonoidAlgebra.single r₂ (1 : ℂ))

private def uInvElem : H :=
  ((1 - Complex.I) / 2 : ℂ) • (1 : H) + ((1 + Complex.I) / 2 : ℂ) • (MonoidAlgebra.single r₂ (1 : ℂ))

private lemma uElem_comm (x : H) : uElem * x = x * uElem := by
  simp only [uElem, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, Z_comm]

private lemma uInvElem_comm (x : H) : uInvElem * x = x * uInvElem := by
  simp only [uInvElem, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, Z_comm]

private lemma uElem_mul_uInvElem : uElem * uInvElem = 1 := by
  simp only [uElem, uInvElem, span1Z_mul]
  have h1 : ((1 + Complex.I) / 2 : ℂ) * ((1 - Complex.I) / 2) +
      ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) = 1 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  have h2 : ((1 + Complex.I) / 2 : ℂ) * ((1 + Complex.I) / 2) +
      ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2) = 0 := by
    ring_nf; simp [Complex.I_sq]
  rw [h1, h2, one_smul, zero_smul, add_zero]

private lemma uInvElem_mul_uElem : uInvElem * uElem = 1 := by
  rw [uInvElem_comm, uElem_mul_uInvElem]

private lemma uElem_sq : uElem * uElem = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  simp only [uElem, span1Z_mul]
  have h1 : ((1 + Complex.I) / 2 : ℂ) * ((1 + Complex.I) / 2) +
      ((1 - Complex.I) / 2) * ((1 - Complex.I) / 2) = 0 := by
    ring_nf; simp [Complex.I_sq]
  have h2 : ((1 + Complex.I) / 2 : ℂ) * ((1 - Complex.I) / 2) +
      ((1 - Complex.I) / 2) * ((1 + Complex.I) / 2) = 1 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [h1, h2, zero_smul, one_smul, zero_add]

private lemma uInvElem_sq : uInvElem * uInvElem = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  simp only [uInvElem, span1Z_mul]
  have h1 : ((1 - Complex.I) / 2 : ℂ) * ((1 - Complex.I) / 2) +
      ((1 + Complex.I) / 2) * ((1 + Complex.I) / 2) = 0 := by
    ring_nf; simp [Complex.I_sq]
  have h2 : ((1 - Complex.I) / 2 : ℂ) * ((1 + Complex.I) / 2) +
      ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = 1 := by
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [h1, h2, zero_smul, one_smul, zero_add]

private lemma uInvElem_mul_Z : uInvElem * (MonoidAlgebra.single r₂ (1 : ℂ)) = uElem := by
  simp only [uInvElem, uElem, add_mul, Algebra.smul_mul_assoc, one_mul, Z_mul_Z]
  rw [add_comm]

private lemma uElem_mul_Z : uElem * (MonoidAlgebra.single r₂ (1 : ℂ)) = uInvElem := by
  simp only [uElem, uInvElem, add_mul, Algebra.smul_mul_assoc, one_mul, Z_mul_Z]
  rw [add_comm]

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> dsimp <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

private def pOf (a : H) (i : ZMod 4) : H :=
  if i = 0 then 1 else if i = 1 then a else if i = 2 then (MonoidAlgebra.single r₂ (1 : ℂ)) else a * (MonoidAlgebra.single r₂ (1 : ℂ))

@[simp] private lemma pOf_0 (a : H) : pOf a 0 = 1 := if_pos rfl
@[simp] private lemma pOf_1 (a : H) : pOf a 1 = a := by
  simp [pOf, show (1 : ZMod 4) ≠ 0 by decide]
@[simp] private lemma pOf_2 (a : H) : pOf a 2 = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  simp [pOf, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
@[simp] private lemma pOf_3 (a : H) : pOf a 3 = a * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  simp [pOf, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

private lemma pOf_mul {a : H} (ha2 : a * a = (MonoidAlgebra.single r₂ (1 : ℂ))) (i j : ZMod 4) :
    pOf a i * pOf a j = pOf a (i + j) := by
  have haZ : a * (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) * a := (Z_comm a).symm
  have ha3a : (a * (MonoidAlgebra.single r₂ (1 : ℂ))) * a = 1 := by rw [haZ, mul_assoc, ha2, Z_mul_Z]
  have haaZ : a * (a * (MonoidAlgebra.single r₂ (1 : ℂ))) = 1 := by rw [← mul_assoc, ha2, Z_mul_Z]
  have hZaZ : (MonoidAlgebra.single r₂ (1 : ℂ)) * (a * (MonoidAlgebra.single r₂ (1 : ℂ))) = a := by rw [haZ, ← mul_assoc, Z_mul_Z, one_mul]
  have haZZ : (a * (MonoidAlgebra.single r₂ (1 : ℂ))) * (MonoidAlgebra.single r₂ (1 : ℂ)) = a := by rw [mul_assoc, Z_mul_Z, mul_one]
  have haZaZ : (a * (MonoidAlgebra.single r₂ (1 : ℂ))) * (a * (MonoidAlgebra.single r₂ (1 : ℂ))) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [mul_assoc, hZaZ, ha2]
  have h11 : (1 + 1 : ZMod 4) = 2 := by decide
  have h12 : (1 + 2 : ZMod 4) = 3 := by decide
  have h13 : (1 + 3 : ZMod 4) = 0 := by decide
  have h21 : (2 + 1 : ZMod 4) = 3 := by decide
  have h22 : (2 + 2 : ZMod 4) = 0 := by decide
  have h23 : (2 + 3 : ZMod 4) = 1 := by decide
  have h31 : (3 + 1 : ZMod 4) = 0 := by decide
  have h32 : (3 + 2 : ZMod 4) = 1 := by decide
  have h33 : (3 + 3 : ZMod 4) = 2 := by decide
  rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq_cases j with rfl | rfl | rfl | rfl <;>
    simp only [h11, h12, h13, h21, h22, h23, h31, h32, h33, zero_add, add_zero,
      pOf_0, pOf_1, pOf_2, pOf_3, one_mul, mul_one,
      ha2, haZ.symm, ha3a, haaZ, hZaZ, haZZ, haZaZ, Z_mul_Z]

private lemma pOf_mul_s {a s : H} (has : a * s = s * a * (MonoidAlgebra.single r₂ (1 : ℂ))) (i : ZMod 4) :
    pOf a i * s = s * pOf a (-i) := by
  have hsZ : s * (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) * s := (Z_comm s).symm
  have n0 : -(0 : ZMod 4) = 0 := by decide
  have n1 : -(1 : ZMod 4) = 3 := by decide
  have n2 : -(2 : ZMod 4) = 2 := by decide
  have n3 : -(3 : ZMod 4) = 1 := by decide
  rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
  · simp [n0]
  · simp only [pOf_1, n1, pOf_3, has, mul_assoc]
  · simp only [pOf_2, n2, hsZ]
  · simp only [pOf_3, n3, pOf_1]
    rw [mul_assoc, ← hsZ, ← mul_assoc, has, mul_assoc, mul_assoc, Z_mul_Z, mul_one]

/-- Helper to construct a group homomorphism `DihedralGroup 4 →* H` from generators `a, s`. -/
private def mkD4Hom (a s : H) (ha2 : a * a = (MonoidAlgebra.single r₂ (1 : ℂ))) (hs2 : s * s = 1)
    (has : a * s = s * a * (MonoidAlgebra.single r₂ (1 : ℂ))) :
    DihedralGroup 4 →* H where
  toFun
    | DihedralGroup.r i => pOf a i
    | DihedralGroup.sr i => s * pOf a i
  map_one' := by change pOf a 0 = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [DihedralGroup.r_mul_r, pOf_mul ha2]
    · simp only [DihedralGroup.r_mul_sr]
      rw [← mul_assoc, pOf_mul_s has i, mul_assoc, pOf_mul ha2, neg_add_eq_sub]
    · simp only [DihedralGroup.sr_mul_r]
      rw [mul_assoc, pOf_mul ha2]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [mul_assoc s (pOf a i), ← mul_assoc (pOf a i), pOf_mul_s has i,
        ← mul_assoc, ← mul_assoc s s, hs2, one_mul, pOf_mul ha2, neg_add_eq_sub]

private def a₁ : H := uInvElem * MonoidAlgebra.single s₁ 1
private def b₁ : H := uElem * MonoidAlgebra.single s₁ 1

private lemma a₁_sq : a₁ * a₁ = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  calc a₁ * a₁
      = (uInvElem * MonoidAlgebra.single s₁ 1) * (uInvElem * MonoidAlgebra.single s₁ 1) := rfl
    _ = uInvElem * (MonoidAlgebra.single s₁ 1 * uInvElem) * MonoidAlgebra.single s₁ 1 := by
        simp only [mul_assoc]
    _ = uInvElem * (uInvElem * MonoidAlgebra.single s₁ 1) * MonoidAlgebra.single s₁ 1 := by
        rw [← uInvElem_comm]
    _ = (uInvElem * uInvElem) * (MonoidAlgebra.single s₁ 1 * MonoidAlgebra.single s₁ 1) := by
        simp only [mul_assoc]
    _ = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [uInvElem_sq, single_sq_one s₁_mul_s₁, mul_one]

private lemma b₁_sq : b₁ * b₁ = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  calc b₁ * b₁
      = (uElem * MonoidAlgebra.single s₁ 1) * (uElem * MonoidAlgebra.single s₁ 1) := rfl
    _ = uElem * (MonoidAlgebra.single s₁ 1 * uElem) * MonoidAlgebra.single s₁ 1 := by
        simp only [mul_assoc]
    _ = uElem * (uElem * MonoidAlgebra.single s₁ 1) * MonoidAlgebra.single s₁ 1 := by
        rw [← uElem_comm]
    _ = (uElem * uElem) * (MonoidAlgebra.single s₁ 1 * MonoidAlgebra.single s₁ 1) := by
        simp only [mul_assoc]
    _ = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [uElem_sq, single_sq_one s₁_mul_s₁, mul_one]

private lemma s₁_s₀ : s₁ * s₀ = s₀ * s₁ * r₂ := by decide

private lemma a₁_s₀ : a₁ * MonoidAlgebra.single s₀ (1 : ℂ) = MonoidAlgebra.single s₀ 1 * a₁ * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  have h1 : MonoidAlgebra.single s₁ (1 : ℂ) * MonoidAlgebra.single s₀ 1 =
      MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
    simp only [MonoidAlgebra.single_mul_single, mul_one, s₁_s₀]
  calc (uInvElem * MonoidAlgebra.single s₁ 1) * MonoidAlgebra.single s₀ 1
      = uInvElem * (MonoidAlgebra.single s₁ 1 * MonoidAlgebra.single s₀ 1) := by rw [mul_assoc]
    _ = uInvElem * (MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ))) := by rw [h1]
    _ = (uInvElem * MonoidAlgebra.single s₀ 1) * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        simp only [mul_assoc]
    _ = (MonoidAlgebra.single s₀ 1 * uInvElem) * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        rw [uInvElem_comm]
    _ = MonoidAlgebra.single s₀ 1 * (uInvElem * MonoidAlgebra.single s₁ 1) * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        simp only [mul_assoc]

private lemma b₁_s₀ : b₁ * MonoidAlgebra.single s₀ (1 : ℂ) = MonoidAlgebra.single s₀ 1 * b₁ * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  have h1 : MonoidAlgebra.single s₁ (1 : ℂ) * MonoidAlgebra.single s₀ 1 =
      MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
    simp only [MonoidAlgebra.single_mul_single, mul_one, s₁_s₀]
  calc (uElem * MonoidAlgebra.single s₁ 1) * MonoidAlgebra.single s₀ 1
      = uElem * (MonoidAlgebra.single s₁ 1 * MonoidAlgebra.single s₀ 1) := by rw [mul_assoc]
    _ = uElem * (MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ))) := by rw [h1]
    _ = (uElem * MonoidAlgebra.single s₀ 1) * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        simp only [mul_assoc]
    _ = (MonoidAlgebra.single s₀ 1 * uElem) * MonoidAlgebra.single s₁ 1 * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        rw [uElem_comm]
    _ = MonoidAlgebra.single s₀ 1 * (uElem * MonoidAlgebra.single s₁ 1) * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
        simp only [mul_assoc]

private def ψ₁ : DihedralGroup 4 →* H :=
  mkD4Hom a₁ (MonoidAlgebra.single s₀ 1) a₁_sq (single_sq_one s₀_mul_s₀) a₁_s₀

private def ψ₁_inv : DihedralGroup 4 →* H :=
  mkD4Hom b₁ (MonoidAlgebra.single s₀ 1) b₁_sq (single_sq_one s₀_mul_s₀) b₁_s₀

private def φ₁Hom : H →ₐ[ℂ] H := MonoidAlgebra.lift ℂ H (DihedralGroup 4) ψ₁
private def φ₁InvHom : H →ₐ[ℂ] H := MonoidAlgebra.lift ℂ H (DihedralGroup 4) ψ₁_inv

@[simp] private lemma lift_single {A : Type*} [Semiring A] [Algebra ℂ A]
    (f : DihedralGroup 4 →* A) (g : DihedralGroup 4) :
    MonoidAlgebra.lift ℂ A (DihedralGroup 4) f (MonoidAlgebra.single g 1) = f g := by
  rw [← MonoidAlgebra.of_apply, MonoidAlgebra.lift_of]

private lemma algHom_ext_D4 {A : Type} [Semiring A] [Algebra ℂ A] {f g : H →ₐ[ℂ] A}
    (h : ∀ m : DihedralGroup 4, f (MonoidAlgebra.single m 1) = g (MonoidAlgebra.single m 1)) :
    f = g := by
  apply AlgHom.ext
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of m => exact h m
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

private lemma linearMap_ext_D4 {M : Type} [AddCommGroup M] [Module ℂ M] {f g : H →ₗ[ℂ] M}
    (h : ∀ m : DihedralGroup 4, f (MonoidAlgebra.single m 1) = g (MonoidAlgebra.single m 1)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of m => exact h m
  | add x y hx hy => simp [hx, hy]
  | smul r x hx => simp [hx]

private lemma φ₁_uElem : φ₁Hom uElem = uElem := by
  have hZ : φ₁Hom (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
    simp [φ₁Hom, ψ₁, mkD4Hom, r₂]
  simp only [uElem, map_add, map_smul, map_one, hZ]

private lemma φ₁Inv_uInvElem : φ₁InvHom uInvElem = uInvElem := by
  have hZ : φ₁InvHom (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
    simp [φ₁InvHom, ψ₁_inv, mkD4Hom, r₂]
  simp only [uInvElem, map_add, map_smul, map_one, hZ]

private lemma φ₁Hom_pOf (a : H) (f : H →ₐ[ℂ] H) (hZ : f (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ))) (i : ZMod 4) :
    f (pOf a i) = pOf (f a) i := by
  rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp [map_one, map_mul, hZ]

private lemma φ₁_comp_inv : φ₁Hom.comp φ₁InvHom = AlgHom.id ℂ H := by
  apply algHom_ext_D4
  intro m
  have hZ : φ₁Hom (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by simp [φ₁Hom, ψ₁, mkD4Hom, r₂]
  have hs₀ : φ₁Hom (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₀ 1 := by
    simp [φ₁Hom, ψ₁, mkD4Hom, s₀]
  have hs₁ : φ₁Hom (MonoidAlgebra.single s₁ 1) = MonoidAlgebra.single s₀ 1 * a₁ := by
    simp [φ₁Hom, ψ₁, mkD4Hom, s₁]
  have hb₁ : φ₁Hom b₁ = MonoidAlgebra.single (DihedralGroup.r 1) 1 := by
    calc φ₁Hom (uElem * MonoidAlgebra.single s₁ 1)
        = φ₁Hom uElem * φ₁Hom (MonoidAlgebra.single s₁ 1) := map_mul _ _ _
      _ = uElem * (MonoidAlgebra.single s₀ 1 * (uInvElem * MonoidAlgebra.single s₁ 1)) := by
          rw [φ₁_uElem, hs₁, a₁]
      _ = (uElem * uInvElem) * (MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1) := by
          rw [← mul_assoc (MonoidAlgebra.single s₀ 1) uInvElem, ← uInvElem_comm]
          simp only [mul_assoc]
      _ = MonoidAlgebra.single (DihedralGroup.r 1) 1 := by
          rw [uElem_mul_uInvElem, one_mul, MonoidAlgebra.single_mul_single, one_mul]
          have e : s₀ * s₁ = DihedralGroup.r 1 := by decide
          rw [e]
  have hpOf (i : ZMod 4) : φ₁Hom (pOf b₁ i) = MonoidAlgebra.single (DihedralGroup.r i) 1 := by
    rw [φ₁Hom_pOf b₁ φ₁Hom hZ, hb₁]
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [MonoidAlgebra.one_def]
    · simp
    · simp only [pOf_2]
    · simp only [pOf_3, MonoidAlgebra.single_mul_single, one_mul]
      congr 1
  rcases m with i | i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁InvHom, lift_single, ψ₁_inv, mkD4Hom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    exact hpOf i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁InvHom, lift_single, ψ₁_inv, mkD4Hom,
      MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hs₀, hpOf i, MonoidAlgebra.single_mul_single,
      one_mul]
    have e : s₀ * DihedralGroup.r i = DihedralGroup.sr i := by
      fin_cases i <;> decide
    rw [e]

private lemma φ₁Inv_comp : φ₁InvHom.comp φ₁Hom = AlgHom.id ℂ H := by
  apply algHom_ext_D4
  intro m
  have hZ : φ₁InvHom (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by simp [φ₁InvHom, ψ₁_inv, mkD4Hom, r₂]
  have hs₀ : φ₁InvHom (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₀ 1 := by
    simp [φ₁InvHom, ψ₁_inv, mkD4Hom, s₀]
  have hs₁ : φ₁InvHom (MonoidAlgebra.single s₁ 1) = MonoidAlgebra.single s₀ 1 * b₁ := by
    simp [φ₁InvHom, ψ₁_inv, mkD4Hom, s₁]
  have ha₁ : φ₁InvHom a₁ = MonoidAlgebra.single (DihedralGroup.r 1) 1 := by
    calc φ₁InvHom (uInvElem * MonoidAlgebra.single s₁ 1)
        = φ₁InvHom uInvElem * φ₁InvHom (MonoidAlgebra.single s₁ 1) := map_mul _ _ _
      _ = uInvElem * (MonoidAlgebra.single s₀ 1 * (uElem * MonoidAlgebra.single s₁ 1)) := by
          rw [φ₁Inv_uInvElem, hs₁, b₁]
      _ = (uInvElem * uElem) * (MonoidAlgebra.single s₀ 1 * MonoidAlgebra.single s₁ 1) := by
          rw [← mul_assoc (MonoidAlgebra.single s₀ 1) uElem, ← uElem_comm]
          simp only [mul_assoc]
      _ = MonoidAlgebra.single (DihedralGroup.r 1) 1 := by
          rw [uInvElem_mul_uElem, one_mul, MonoidAlgebra.single_mul_single, one_mul]
          have e : s₀ * s₁ = DihedralGroup.r 1 := by decide
          rw [e]
  have hpOf (i : ZMod 4) : φ₁InvHom (pOf a₁ i) = MonoidAlgebra.single (DihedralGroup.r i) 1 := by
    rw [φ₁Hom_pOf a₁ φ₁InvHom hZ, ha₁]
    rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [MonoidAlgebra.one_def]
    · simp
    · simp only [pOf_2]
    · simp only [pOf_3, MonoidAlgebra.single_mul_single, one_mul]
      congr 1
  rcases m with i | i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁Hom, lift_single, ψ₁, mkD4Hom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    exact hpOf i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁Hom, lift_single, ψ₁, mkD4Hom,
      MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hs₀, hpOf i, MonoidAlgebra.single_mul_single,
      one_mul]
    have e : s₀ * DihedralGroup.r i = DihedralGroup.sr i := by
      fin_cases i <;> decide
    rw [e]

private def φ₁ : H ≃ₐ[ℂ] H :=
  AlgEquiv.ofAlgHom φ₁Hom φ₁InvHom φ₁_comp_inv φ₁Inv_comp

private lemma J_of_mul_comm_of_comm {σ g : DihedralGroup 4} (hσg : σ * g = g * σ) :
    J_of σ * (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g 1) =
      (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g 1) * J_of σ := by
  have hp : pPlus σ * MonoidAlgebra.single g (1 : ℂ) = MonoidAlgebra.single g 1 * pPlus σ := by
    simp only [pPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
      one_mul, mul_one, MonoidAlgebra.single_mul_single, hσg]
  have hm : pMinus σ * MonoidAlgebra.single g (1 : ℂ) = MonoidAlgebra.single g 1 * pMinus σ := by
    simp only [pMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
      one_mul, mul_one, MonoidAlgebra.single_mul_single, hσg]
  simp only [J_of, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    hp, hm, Z_comm_single]

private lemma Δ₁_s₀ : Δ_of s₀ s₀_mul_s₀ (MonoidAlgebra.single s₀ 1) =
    MonoidAlgebra.single s₀ 1 ⊗ₜ[ℂ] MonoidAlgebra.single s₀ 1 := by
  change J_of s₀ * Δ₀ (MonoidAlgebra.single s₀ 1) * J_of s₀ = _
  rw [Δ₀_single, one_smul, J_of_mul_comm_of_comm rfl, mul_assoc, J_of_sq s₀_mul_s₀, mul_one]

private lemma Δ₁_Z : Δ_of s₀ s₀_mul_s₀ (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  change J_of s₀ * Δ₀ (MonoidAlgebra.single r₂ (1 : ℂ)) * J_of s₀ = _
  rw [Δ₀_single, one_smul, J_of_mul_comm_of_comm (r₂_comm s₀), mul_assoc, J_of_sq s₀_mul_s₀,
    mul_one]

/-- Conjugation of `g ⊗ g` by `J_of σ` when `g * σ = r₂ * σ * g`. -/
private lemma J_of_noncomm_single {σ g : DihedralGroup 4} (hσ : σ * σ = 1)
    (hcomm : g * σ = r₂ * σ * g) :
    J_of σ * (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g 1) * J_of σ =
      ((1 / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1 + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) - (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) *
        (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1) := by
  let S : H := MonoidAlgebra.single σ 1
  let ePlus : H ⊗[ℂ] H := (1 : H) ⊗ₜ[ℂ] 1 + (1 : H) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))
  let eMinus : H ⊗[ℂ] H := (1 : H) ⊗ₜ[ℂ] 1 - (1 : H) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))
  let T : H ⊗[ℂ] H := MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1
  have hS2 : S * S = 1 := single_sq_one hσ
  have hgS : MonoidAlgebra.single g (1 : ℂ) * S = ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * MonoidAlgebra.single g 1 := by
    simp only [S, MonoidAlgebra.single_mul_single, mul_one, hcomm]
  have hJ : J_of σ = (1 / 2 : ℂ) • (ePlus + (S ⊗ₜ[ℂ] (1 : H)) * eMinus) := by
    calc J_of σ
        = ((1 / 2 : ℂ) • (1 + S)) ⊗ₜ[ℂ] (1 : H) + ((1 / 2 : ℂ) • (1 - S)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) := rfl
      _ = (1 / 2 : ℂ) • ((1 + S) ⊗ₜ[ℂ] (1 : H) + (1 - S) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) := by
          rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← smul_add]
      _ = (1 / 2 : ℂ) • (ePlus + (S ⊗ₜ[ℂ] (1 : H)) * eMinus) := by
          congr 1
          simp only [ePlus, eMinus, TensorProduct.add_tmul, TensorProduct.sub_tmul,
            mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          abel
  have hePlus_sq : ePlus * ePlus = (2 : ℂ) • ePlus := by
    simp only [ePlus, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Z_mul_Z]
    rw [two_smul]
    abel
  have heMinus_sq : eMinus * eMinus = (2 : ℂ) • eMinus := by
    simp only [eMinus, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Z_mul_Z]
    rw [two_smul]
    abel
  have hePM : ePlus * eMinus = 0 := by
    simp only [ePlus, eMinus, add_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Z_mul_Z]
    abel
  have heMP : eMinus * ePlus = 0 := by
    simp only [ePlus, eMinus, sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Z_mul_Z]
    abel
  have hZS_comm_ep : (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) * ePlus = ePlus * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1) := by
    simp only [ePlus, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Z_comm]
  have hT_ep : T * ePlus = ePlus * T := by
    simp only [T, ePlus, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Z_comm_single]
  have hT_em : T * eMinus = eMinus * T := by
    simp only [T, eMinus, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Z_comm_single]
  have hT_S : T * (S ⊗ₜ[ℂ] (1 : H)) = (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1) * T := by
    simp only [T, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hgS]
  have hT_J : T * (ePlus + (S ⊗ₜ[ℂ] 1) * eMinus) =
      (ePlus + (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1) * eMinus) * T := by
    rw [mul_add, add_mul, hT_ep, ← mul_assoc, hT_S, mul_assoc, hT_em, ← mul_assoc]
  have hSS : (S ⊗ₜ[ℂ] (1 : H)) * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) = (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (1 : H) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc, ← Z_comm,
      mul_assoc, hS2, mul_one]
  have hprod :
      (ePlus + (S ⊗ₜ[ℂ] (1 : H)) * eMinus) * (ePlus + (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1) * eMinus) =
        (2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1 + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) - (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) := by
    rw [add_mul, mul_add ePlus, mul_add ((S ⊗ₜ[ℂ] (1 : H)) * eMinus), hePlus_sq]
    have c1 : ePlus * ((((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) * eMinus) = 0 := by
      rw [← mul_assoc, ← hZS_comm_ep, mul_assoc, hePM, mul_zero]
    have c2 : ((S ⊗ₜ[ℂ] (1 : H)) * eMinus) * ePlus = 0 := by
      rw [mul_assoc, heMP, mul_zero]
    have c3 : ((S ⊗ₜ[ℂ] (1 : H)) * eMinus) * ((((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) * eMinus) =
        (2 : ℂ) • (((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (1 : H)) * eMinus) := by
      have hcomm1 : eMinus * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) = (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1) * eMinus := by
        simp only [eMinus, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          Z_comm]
      calc ((S ⊗ₜ[ℂ] (1 : H)) * eMinus) * ((((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] (1 : H)) * eMinus)
          = (S ⊗ₜ[ℂ] 1) * (eMinus * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1)) * eMinus := by simp only [mul_assoc]
        _ = ((S ⊗ₜ[ℂ] 1) * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) ⊗ₜ[ℂ] 1)) * (eMinus * eMinus) := by
            rw [hcomm1]; simp only [mul_assoc]
        _ = (2 : ℂ) • (((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1) * eMinus) := by
            rw [hSS, heMinus_sq, t2_mul_smul]
    rw [c1, c2, c3, add_zero, zero_add, ← smul_add]
    congr 1
    simp only [ePlus, eMinus, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    abel
  change J_of σ * T * J_of σ = _
  rw [hJ, t2_smul_mul, t2_mul_smul, t2_smul_mul, smul_smul]
  rw [mul_assoc, hT_J, ← mul_assoc, hprod, t2_smul_mul, smul_smul]
  norm_num
  exact (t2_smul_mul _ _ _).symm

private lemma J₁_s₁_J₁ :
    J_of s₀ * (MonoidAlgebra.single s₁ (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single s₁ 1) * J_of s₀ =
      ((1 / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1 + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) - (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) *
        (MonoidAlgebra.single s₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single s₁ 1) :=
  J_of_noncomm_single s₀_mul_s₀ (by decide)

private lemma Δ₁_a₁ : Δ_of s₀ s₀_mul_s₀ a₁ = a₁ ⊗ₜ[ℂ] a₁ := by
  change J_of s₀ * Δ₀ (uInvElem * MonoidAlgebra.single s₁ 1) * J_of s₀ =
    (uInvElem * MonoidAlgebra.single s₁ 1) ⊗ₜ[ℂ] (uInvElem * MonoidAlgebra.single s₁ 1)
  have hΔu : Δ₀ uInvElem =
      ((1 - Complex.I) / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1) +
        ((1 + Complex.I) / 2 : ℂ) • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) := by
    simp only [uInvElem, map_add, map_smul, map_one, Δ₀_single, one_smul, Algebra.TensorProduct.one_def]
  have hZZ_J : J_of s₀ * ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) = ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) * J_of s₀ := by
    simp only [J_of, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Z_comm]
  have hΔu_comm : J_of s₀ * Δ₀ uInvElem = Δ₀ uInvElem * J_of s₀ := by
    rw [hΔu, mul_add, add_mul, t2_mul_smul, t2_smul_mul,
      t2_mul_smul, t2_smul_mul, ← Algebra.TensorProduct.one_def,
      mul_one, one_mul, hZZ_J]
  let Q : H ⊗[ℂ] H := (1 : H) ⊗ₜ[ℂ] 1 + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) - (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))
  have hQ_Z : Q * ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) = ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) * Q := by
    simp only [Q, add_mul, sub_mul, mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  have hΔu_Q : Δ₀ uInvElem * ((1 / 2 : ℂ) • Q) = ((1 / 2 : ℂ) • Q) * Δ₀ uInvElem := by
    simp only [hΔu, add_mul, mul_add, t2_mul_smul, t2_smul_mul,
      ← Algebra.TensorProduct.one_def, mul_one, one_mul, hQ_Z, smul_smul]
    rw [mul_comm (1 / 2 : ℂ) ((1 - Complex.I) / 2), mul_comm (1 / 2 : ℂ) ((1 + Complex.I) / 2)]
  have hprod : ((1 / 2 : ℂ) • Q) * Δ₀ uInvElem = uInvElem ⊗ₜ[ℂ] uInvElem := by
    let a : ℂ := (1 - Complex.I) / 2
    let b : ℂ := (1 + Complex.I) / 2
    have hQ1 : Q * ((1 : H) ⊗ₜ[ℂ] 1) = Q := by rw [← Algebra.TensorProduct.one_def, mul_one]
    have hQZ : Q * ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) = (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] 1 := by
      simp only [Q, add_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Z_mul_Z]
    have hL : ((1 / 2 : ℂ) • Q) * Δ₀ uInvElem =
        ((a - b) / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1) + ((a + b) / 2 : ℂ) • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1) +
          ((a + b) / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) + ((b - a) / 2 : ℂ) • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) := by
      rw [hΔu]
      change ((1 / 2 : ℂ) • Q) * (a • ((1 : H) ⊗ₜ[ℂ] 1) + b • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) = _
      rw [mul_add, t2_smul_mul, t2_mul_smul, smul_smul,
        t2_smul_mul, t2_mul_smul, smul_smul, hQ1, hQZ]
      simp only [Q, smul_add, smul_sub]
      have s1 : (1 / 2 : ℂ) * a = a / 2 := by ring
      have s2 : (1 / 2 : ℂ) * b = b / 2 := by ring
      have ha1 : (a - b) / 2 = a / 2 - b / 2 := by ring
      have hb1 : (a + b) / 2 = a / 2 + b / 2 := by ring
      have hc1 : (b - a) / 2 = b / 2 - a / 2 := by ring
      rw [s1, s2, ha1, hb1, hc1]
      module
    have hR : uInvElem ⊗ₜ[ℂ] uInvElem =
        (a * a) • ((1 : H) ⊗ₜ[ℂ] 1) + (b * a) • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1) +
          (a * b) • ((1 : H) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) + (b * b) • ((MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ))) := by
      change (a • (1 : H) + b • (MonoidAlgebra.single r₂ (1 : ℂ))) ⊗ₜ[ℂ] (a • (1 : H) + b • (MonoidAlgebra.single r₂ (1 : ℂ))) = _
      conv_lhs =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul]
      rw [mul_comm a b]
      abel
    have c1 : (a - b) / 2 = a * a := by
      simp only [a, b]; ring_nf; simp [Complex.I_sq]
    have c2 : (a + b) / 2 = b * a := by
      simp only [a, b]; ring_nf; simp [Complex.I_sq]; norm_num
    have c4 : (b - a) / 2 = b * b := by
      simp only [a, b]; ring_nf; simp [Complex.I_sq]
    rw [hL, hR, c1, c2, c4, mul_comm a b]
  calc J_of s₀ * Δ₀ (uInvElem * MonoidAlgebra.single s₁ 1) * J_of s₀
      = J_of s₀ * (Δ₀ uInvElem * Δ₀ (MonoidAlgebra.single s₁ 1)) * J_of s₀ := by rw [map_mul]
    _ = Δ₀ uInvElem * (J_of s₀ * Δ₀ (MonoidAlgebra.single s₁ 1) * J_of s₀) := by
        rw [← mul_assoc, hΔu_comm]; simp only [mul_assoc]
    _ = Δ₀ uInvElem * (((1 / 2 : ℂ) • Q) *
          (MonoidAlgebra.single s₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single s₁ 1)) := by
        rw [Δ₀_single, one_smul, J₁_s₁_J₁]
    _ = (((1 / 2 : ℂ) • Q) * Δ₀ uInvElem) *
          (MonoidAlgebra.single s₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single s₁ 1) := by
        rw [← mul_assoc, hΔu_Q]
    _ = (uInvElem ⊗ₜ[ℂ] uInvElem) * (MonoidAlgebra.single s₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single s₁ 1) := by
        rw [hprod]
    _ = a₁ ⊗ₜ[ℂ] a₁ := by rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl

private lemma Δ₁_pOf (i : ZMod 4) : Δ_of s₀ s₀_mul_s₀ (pOf a₁ i) = pOf a₁ i ⊗ₜ[ℂ] pOf a₁ i := by
  rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
  · simp [Algebra.TensorProduct.one_def]
  · simp [Δ₁_a₁]
  · simp [Δ₁_Z]
  · simp [map_mul, Δ₁_a₁, Δ₁_Z, Algebra.TensorProduct.tmul_mul_tmul]

private lemma Δ₁_φ₁ :
    ∀ x : H, Algebra.TensorProduct.map φ₁.toAlgHom φ₁.toAlgHom (Δ₀ x) = Δ_of s₀ s₀_mul_s₀ (φ₁ x) := by
  have hAlg : (Algebra.TensorProduct.map φ₁.toAlgHom φ₁.toAlgHom).comp Δ₀ =
      (Δ_of s₀ s₀_mul_s₀).comp φ₁.toAlgHom := by
    apply algHom_ext_D4
    intro m
    rcases m with i | i
    · have hφ : φ₁.toAlgHom (MonoidAlgebra.single (DihedralGroup.r i) 1) = pOf a₁ i := by
        simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
      simp only [AlgHom.comp_apply, Δ₀_single, one_smul, Algebra.TensorProduct.map_tmul,
        hφ, Δ₁_pOf]
    · have hφ : φ₁.toAlgHom (MonoidAlgebra.single (DihedralGroup.sr i) 1) =
          MonoidAlgebra.single s₀ 1 * pOf a₁ i := by
        simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
      simp only [AlgHom.comp_apply, Δ₀_single, one_smul, Algebra.TensorProduct.map_tmul,
        hφ, map_mul, Δ₁_s₀, Δ₁_pOf, Algebra.TensorProduct.tmul_mul_tmul]
  intro x
  exact AlgHom.congr_fun hAlg x

private lemma ε₀_φ₁ : ∀ x : H, ε₀ (φ₁ x) = ε₀ x := by
  have hAlg : (Bialgebra.counitAlgHom ℂ H).comp φ₁.toAlgHom = Bialgebra.counitAlgHom ℂ H := by
    apply algHom_ext_D4
    intro m
    have ha : (Bialgebra.counitAlgHom ℂ H) a₁ = 1 := by
      have hu : (Bialgebra.counitAlgHom ℂ H) uInvElem = 1 := by
        simp only [uInvElem, map_add, map_smul, map_one, smul_eq_mul]
        have hZ : (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single r₂ (1 : ℂ)) = 1 := by simp
        rw [hZ]
        ring
      have hs₁ : (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single s₁ 1) = 1 := by
        simp
      rw [a₁, map_mul, hu, hs₁, mul_one]
    have hZ : (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single r₂ (1 : ℂ)) = 1 := by simp
    have hp (i : ZMod 4) : (Bialgebra.counitAlgHom ℂ H) (pOf a₁ i) = 1 := by
      rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl <;>
        simp [map_one, map_mul, ha, hZ]
    rcases m with i | i
    · have hφ : φ₁.toAlgHom (MonoidAlgebra.single (DihedralGroup.r i) 1) = pOf a₁ i := by
        simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
      simp only [AlgHom.comp_apply, hφ, hp]
      exact (show (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single _ 1) = 1 by simp).symm
    · have hφ : φ₁.toAlgHom (MonoidAlgebra.single (DihedralGroup.sr i) 1) =
          MonoidAlgebra.single s₀ 1 * pOf a₁ i := by
        simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
      have hs₀ : (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single s₀ 1) = 1 := by simp
      simp only [AlgHom.comp_apply, hφ, map_mul, hs₀, hp, mul_one]
      exact (show (Bialgebra.counitAlgHom ℂ H) (MonoidAlgebra.single _ 1) = 1 by simp).symm
  intro x
  exact AlgHom.congr_fun hAlg x

private lemma S₀_mul (x y : H) : S₀ (x * y) = S₀ y * S₀ x := by
  change HopfAlgebra.antipode ℂ (x * y) = HopfAlgebra.antipode ℂ y * HopfAlgebra.antipode ℂ x
  exact HopfAlgebra.antipode_mul_antidistrib x y

private lemma S_of_mul {σ : DihedralGroup 4} (hσ : σ * σ = 1) (x y : H) :
    S_of σ (x * y) = S_of σ y * S_of σ x := by
  simp only [S_of_apply, S₀_mul]
  calc U_of σ * (S₀ y * S₀ x) * U_of σ
      = U_of σ * S₀ y * (U_of σ * U_of σ) * S₀ x * U_of σ := by
        rw [U_of_sq hσ]; simp only [mul_one, mul_assoc]
    _ = (U_of σ * S₀ y * U_of σ) * (U_of σ * S₀ x * U_of σ) := by simp only [mul_assoc]

private lemma S₁_one : S_of s₀ (1 : H) = 1 := by
  rw [S_of_apply, S₀_one, mul_one, U_of_sq s₀_mul_s₀]

private lemma S₁_s₀ : S_of s₀ (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₀ 1 := by
  have hs₀ : S₀ (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₀ 1 := by
    rw [S₀_single, show s₀⁻¹ = s₀ by decide]
  have hU_comm : U_of s₀ * MonoidAlgebra.single s₀ 1 = MonoidAlgebra.single s₀ 1 * U_of s₀ := by
    have hp : pPlus s₀ * MonoidAlgebra.single s₀ 1 = MonoidAlgebra.single s₀ 1 * pPlus s₀ := by
      simp only [pPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
        one_mul, mul_one]
    have hm : pMinus s₀ * MonoidAlgebra.single s₀ 1 = MonoidAlgebra.single s₀ 1 * pMinus s₀ := by
      simp only [pMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
        one_mul, mul_one]
    rw [U_of, add_mul, mul_add, hp, mul_assoc (pMinus s₀), Z_comm_single s₀ 1,
      ← mul_assoc (pMinus s₀), hm, mul_assoc]
  rw [S_of_apply, hs₀, hU_comm, mul_assoc, U_of_sq s₀_mul_s₀, mul_one]

private lemma S₁_Z : S_of s₀ (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  have hSZ : S₀ (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [S₀_single, show r₂⁻¹ = r₂ by decide]
  rw [S_of_apply, hSZ, ← Z_comm (U_of s₀), mul_assoc, U_of_sq s₀_mul_s₀, mul_one]

private lemma S₁_a₁ : S_of s₀ a₁ = a₁ * (MonoidAlgebra.single r₂ (1 : ℂ)) := by
  have hSu : S₀ uInvElem = uInvElem := by
    have hZ : S₀ (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [S₀_single, show r₂⁻¹ = r₂ by decide]
    simp only [uInvElem, map_add, map_smul, S₀_one, hZ]
  have hSs₁ : S₀ (MonoidAlgebra.single s₁ 1) = MonoidAlgebra.single s₁ 1 := by
    rw [S₀_single, show s₁⁻¹ = s₁ by decide]
  have hUs₁U : U_of s₀ * MonoidAlgebra.single s₁ 1 * U_of s₀ = (MonoidAlgebra.single r₂ (1 : ℂ)) * MonoidAlgebra.single s₁ 1 := by
    let S : H := MonoidAlgebra.single s₀ 1
    let uPlus : H := (1 : H) + (MonoidAlgebra.single r₂ (1 : ℂ))
    let uMinus : H := (1 : H) - (MonoidAlgebra.single r₂ (1 : ℂ))
    have h1 : MonoidAlgebra.single s₁ 1 * S = ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * MonoidAlgebra.single s₁ 1 := by
      simp only [S, MonoidAlgebra.single_mul_single, mul_one]
      have e : s₁ * s₀ = r₂ * s₀ * s₁ := by decide
      rw [e]
    have hS2 : S * S = 1 := single_sq_one s₀_mul_s₀
    have hU : U_of s₀ = (1 / 2 : ℂ) • (uPlus + S * uMinus) := by
      simp only [U_of, pPlus, pMinus, uPlus, uMinus, S, mul_sub, sub_mul, one_mul, mul_one,
        Algebra.smul_mul_assoc]
      rw [← smul_add]
      congr 1
      abel
    have hup_sq : uPlus * uPlus = (2 : ℂ) • uPlus := by
      simp only [uPlus, add_mul, mul_add, one_mul, mul_one, Z_mul_Z]
      rw [two_smul]
      abel
    have hum_sq : uMinus * uMinus = (2 : ℂ) • uMinus := by
      simp only [uMinus, sub_mul, mul_sub, one_mul, mul_one, Z_mul_Z]
      rw [two_smul]
      abel
    have hpm : uPlus * uMinus = 0 := by
      simp only [uPlus, uMinus, add_mul, mul_sub, one_mul, mul_one, Z_mul_Z]
      abel
    have hmp : uMinus * uPlus = 0 := by
      simp only [uPlus, uMinus, sub_mul, mul_add, one_mul, mul_one, Z_mul_Z]
      abel
    have hs₁_up : MonoidAlgebra.single s₁ 1 * uPlus = uPlus * MonoidAlgebra.single s₁ 1 := by
      simp only [uPlus, mul_add, add_mul, mul_one, one_mul, Z_comm_single]
    have hs₁_um : MonoidAlgebra.single s₁ 1 * uMinus = uMinus * MonoidAlgebra.single s₁ 1 := by
      simp only [uMinus, mul_sub, sub_mul, mul_one, one_mul, Z_comm_single]
    have hZS_up : ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uPlus = uPlus * ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) := by
      simp only [uPlus, mul_add, add_mul, mul_one, one_mul, Z_comm]
    have hum_ZS : uMinus * ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) = ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus := by
      simp only [uMinus, mul_sub, sub_mul, mul_one, one_mul, Z_comm]
    have hmove : MonoidAlgebra.single s₁ 1 * (uPlus + S * uMinus) =
        (uPlus + ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus) * MonoidAlgebra.single s₁ 1 := by
      rw [mul_add, add_mul, hs₁_up, ← mul_assoc, h1, mul_assoc, hs₁_um, ← mul_assoc]
    have hprod : (uPlus + S * uMinus) * (uPlus + ((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus) = (4 : ℂ) • (MonoidAlgebra.single r₂ (1 : ℂ)) := by
      rw [add_mul, mul_add uPlus, mul_add (S * uMinus), hup_sq]
      have c1 : uPlus * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus) = 0 := by
        rw [← mul_assoc, ← hZS_up, mul_assoc, hpm, mul_zero]
      have c2 : (S * uMinus) * uPlus = 0 := by
        rw [mul_assoc, hmp, mul_zero]
      have c3 : (S * uMinus) * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus) = (2 : ℂ) • ((MonoidAlgebra.single r₂ (1 : ℂ)) * uMinus) := by
        calc (S * uMinus) * (((MonoidAlgebra.single r₂ (1 : ℂ)) * S) * uMinus)
            = S * (uMinus * ((MonoidAlgebra.single r₂ (1 : ℂ)) * S)) * uMinus := by simp only [mul_assoc]
          _ = (S * ((MonoidAlgebra.single r₂ (1 : ℂ)) * S)) * (uMinus * uMinus) := by rw [hum_ZS]; simp only [mul_assoc]
          _ = (2 : ℂ) • ((MonoidAlgebra.single r₂ (1 : ℂ)) * uMinus) := by
              rw [hum_sq, Algebra.mul_smul_comm]
              congr 1
              rw [← mul_assoc S (MonoidAlgebra.single r₂ (1 : ℂ)) S, ← Z_comm S, mul_assoc (MonoidAlgebra.single r₂ (1 : ℂ)) S S, hS2, mul_one]
      rw [c1, c2, c3, add_zero, zero_add]
      have h4 : (4 : ℂ) • (MonoidAlgebra.single r₂ (1 : ℂ)) = (2 : ℂ) • ((1 : H) + (MonoidAlgebra.single r₂ (1 : ℂ)) + (MonoidAlgebra.single r₂ (1 : ℂ)) - 1) := by
        rw [show (1 : H) + (MonoidAlgebra.single r₂ (1 : ℂ)) + (MonoidAlgebra.single r₂ (1 : ℂ)) - 1 = (2 : ℂ) • (MonoidAlgebra.single r₂ (1 : ℂ)) by rw [two_smul]; abel, smul_smul]
        norm_num
      rw [← smul_add, h4]
      congr 1
      simp only [uPlus, uMinus, mul_sub, mul_one, Z_mul_Z]
      abel
    rw [hU, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    rw [mul_assoc, hmove, ← mul_assoc, hprod, Algebra.smul_mul_assoc, smul_smul]
    norm_num
  rw [S_of_apply, a₁, S₀_mul, hSu, hSs₁]
  calc U_of s₀ * (MonoidAlgebra.single s₁ 1 * uInvElem) * U_of s₀
      = U_of s₀ * (uInvElem * MonoidAlgebra.single s₁ 1) * U_of s₀ := by rw [uInvElem_comm]
    _ = uInvElem * (U_of s₀ * MonoidAlgebra.single s₁ 1 * U_of s₀) := by
        rw [← mul_assoc (U_of s₀) uInvElem, ← uInvElem_comm (U_of s₀), mul_assoc uInvElem,
          mul_assoc uInvElem]
    _ = (uInvElem * (MonoidAlgebra.single r₂ (1 : ℂ))) * MonoidAlgebra.single s₁ 1 := by rw [hUs₁U, mul_assoc]
    _ = (uInvElem * MonoidAlgebra.single s₁ 1) * (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [mul_assoc, Z_comm, ← mul_assoc]

private lemma S₁_φ₁ : ∀ x : H, φ₁ (S₀ x) = S_of s₀ (φ₁ x) := by
  have hLin : φ₁.toLinearMap.comp S₀ = (S_of s₀).comp φ₁.toLinearMap := by
    apply linearMap_ext_D4
    intro m
    have hS_pOf (i : ZMod 4) : S_of s₀ (pOf a₁ i) = pOf a₁ (-i) := by
      have ha3 : S_of s₀ (a₁ * (MonoidAlgebra.single r₂ (1 : ℂ))) = a₁ := by
        rw [S_of_mul s₀_mul_s₀, S₁_Z, S₁_a₁, ← Z_comm, ← mul_assoc, Z_mul_Z, one_mul]
      have n0 : -(0 : ZMod 4) = 0 := by decide
      have n1 : -(1 : ZMod 4) = 3 := by decide
      have n2 : -(2 : ZMod 4) = 2 := by decide
      have n3 : -(3 : ZMod 4) = 1 := by decide
      rcases zmod4_eq_cases i with rfl | rfl | rfl | rfl
      · simp [n0, S₁_one]
      · simp [n1, S₁_a₁]
      · simp [n2, S₁_Z]
      · simp [n3, ha3]
    have hφ_r (j : ZMod 4) : φ₁ (MonoidAlgebra.single (DihedralGroup.r j) 1) = pOf a₁ j := by
      simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
    have hφ_sr (j : ZMod 4) :
        φ₁ (MonoidAlgebra.single (DihedralGroup.sr j) 1) = MonoidAlgebra.single s₀ 1 * pOf a₁ j := by
      simp [φ₁, φ₁Hom, ψ₁, mkD4Hom]
    rcases m with i | i
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, S₀_single]
      have hinv : (DihedralGroup.r i)⁻¹ = DihedralGroup.r (-i) := rfl
      rw [hinv, hφ_r, hφ_r, hS_pOf]
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, S₀_single]
      have hinv : (DihedralGroup.sr i)⁻¹ = DihedralGroup.sr i := rfl
      rw [hinv, hφ_sr, S_of_mul s₀_mul_s₀, S₁_s₀, hS_pOf, pOf_mul_s a₁_s₀, neg_neg]
  intro x
  exact LinearMap.congr_fun hLin x

/-! ## Section 3: Outer automorphism `α` transporting `J₁` to `J₂` and Hopf axioms -/

private def alphaD4 : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i + 1)
  invFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i - 1)
  left_inv x := by rcases x with i | i <;> simp
  right_inv x := by rcases x with i | i <;> simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> simp <;> ring

private def alphaH : H ≃ₐ[ℂ] H := MonoidAlgebra.domCongr ℂ ℂ alphaD4

private lemma alphaH_single (g : DihedralGroup 4) (c : ℂ) :
    alphaH (MonoidAlgebra.single g c) = MonoidAlgebra.single (alphaD4 g) c := by
  simp [alphaH, MonoidAlgebra.domCongr_single]

private lemma alphaH_J₁ : Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom J₁ = J₂ := by
  have hZ : alphaH.toAlgHom (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by
    change alphaH (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ))
    rw [alphaH_single]; rfl
  have hs : alphaH.toAlgHom (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₁ 1 := by
    change alphaH (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₁ 1
    rw [alphaH_single]; rfl
  simp only [J₁, J₂, map_add, map_sub, Algebra.TensorProduct.map_tmul, map_smul, map_one, hZ, hs]

private lemma alphaH_U₁ : alphaH (U_of s₀) = U_of s₁ := by
  have hZ : alphaH (MonoidAlgebra.single r₂ (1 : ℂ)) = (MonoidAlgebra.single r₂ (1 : ℂ)) := by rw [alphaH_single]; rfl
  have hs : alphaH (MonoidAlgebra.single s₀ 1) = MonoidAlgebra.single s₁ 1 := by
    rw [alphaH_single]; rfl
  simp only [U_of, pPlus, pMinus, map_add, map_mul, map_smul, map_sub, map_one, hZ, hs]

private lemma alphaH_Δ₀ (x : H) :
    Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom (Δ₀ x) = Δ₀ (alphaH x) := by
  have hAlg : (Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom).comp Δ₀ =
      Δ₀.comp alphaH.toAlgHom := by
    apply algHom_ext_D4
    intro m
    simp [alphaH_single]
  exact AlgHom.congr_fun hAlg x

private lemma alphaH_ε₀ (x : H) : ε₀ (alphaH x) = ε₀ x := by
  have hAlg : (Bialgebra.counitAlgHom ℂ H).comp alphaH.toAlgHom = Bialgebra.counitAlgHom ℂ H := by
    apply algHom_ext_D4
    intro m
    simp [alphaH_single]
  exact AlgHom.congr_fun hAlg x

private lemma alphaH_S₀ (x : H) : alphaH (S₀ x) = S₀ (alphaH x) := by
  have hLin : alphaH.toLinearMap.comp S₀ = S₀.comp alphaH.toLinearMap := by
    apply linearMap_ext_D4
    intro m
    simp [alphaH_single, map_inv]
  exact LinearMap.congr_fun hLin x

private lemma alphaH_Δ₁ (x : H) :
    Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom (Δ_of s₀ s₀_mul_s₀ x) =
      Δ_of s₁ s₁_mul_s₁ (alphaH x) := by
  change Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom (J₁ * Δ₀ x * J₁) =
    J₂ * Δ₀ (alphaH x) * J₂
  rw [map_mul, map_mul, alphaH_J₁, alphaH_Δ₀]

private lemma alphaH_S₁ (x : H) : alphaH (S_of s₀ x) = S_of s₁ (alphaH x) := by
  simp only [S_of_apply, map_mul, alphaH_U₁, alphaH_S₀]

private lemma isHopfIso_J₁ : IsHopfAlgebraIsoToBase (Δ_of s₀ s₀_mul_s₀) (S_of s₀) :=
  ⟨φ₁, Δ₁_φ₁, ε₀_φ₁, S₁_φ₁⟩

private lemma isHopfIso_J₂ : IsHopfAlgebraIsoToBase (Δ_of s₁ s₁_mul_s₁) (S_of s₁) := by
  refine ⟨φ₁.trans alphaH, ?_, ?_, ?_⟩
  · intro x
    have hmap : ∀ t : H ⊗[ℂ] H,
        Algebra.TensorProduct.map (φ₁.trans alphaH).toAlgHom (φ₁.trans alphaH).toAlgHom t =
          Algebra.TensorProduct.map alphaH.toAlgHom alphaH.toAlgHom
            (Algebra.TensorProduct.map φ₁.toAlgHom φ₁.toAlgHom t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    rw [hmap, Δ₁_φ₁ x, alphaH_Δ₁]
    rfl
  · intro x
    simp only [AlgEquiv.coe_trans, Function.comp_apply, alphaH_ε₀, ε₀_φ₁]
  · intro x
    simp only [AlgEquiv.coe_trans, Function.comp_apply, S₁_φ₁, alphaH_S₁]

private lemma coassoc_H (x : H) :
    LinearMap.rTensor H Δ₀.toLinearMap (Δ₀ x) =
      (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Δ₀ x)) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change LinearMap.rTensor H Δ₀.toLinearMap (Δ₀ (MonoidAlgebra.single m 1)) = _
    simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

private lemma hlid_H (x : H) : TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (Δ₀ x)) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (Δ₀ (MonoidAlgebra.single m 1))) = _
    simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

private lemma hrid_H (x : H) : TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (Δ₀ x)) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (Δ₀ (MonoidAlgebra.single m 1))) = _
    simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

private lemma hant_r_H (x : H) :
    LinearMap.mul' ℂ H (LinearMap.rTensor H S₀ (Δ₀ x)) = ε₀ x • (1 : H) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change LinearMap.mul' ℂ H (LinearMap.rTensor H S₀ (Δ₀ (MonoidAlgebra.single m 1))) =
      ε₀ (MonoidAlgebra.single m 1) • (1 : H)
    simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | smul r a ha => simp only [map_smul, smul_smul, smul_eq_mul, ha]

private lemma hant_l_H (x : H) :
    LinearMap.mul' ℂ H (LinearMap.lTensor H S₀ (Δ₀ x)) = ε₀ x • (1 : H) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change LinearMap.mul' ℂ H (LinearMap.lTensor H S₀ (Δ₀ (MonoidAlgebra.single m 1))) =
      ε₀ (MonoidAlgebra.single m 1) • (1 : H)
    simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | smul r a ha => simp only [map_smul, smul_smul, smul_eq_mul, ha]

/-- Derive all twisted Hopf algebra axioms from `IsHopfAlgebraIsoToBase` and `J² = 1`. -/
private lemma twistedHopf_of_iso {σ : DihedralGroup 4} (hσ : σ * σ = 1)
    (hiso : IsHopfAlgebraIsoToBase (Δ_of σ hσ) (S_of σ)) :
    IsTwistedHopfAlgebra (J_of σ) (J_of σ) (Δ_of σ hσ) (S_of σ) := by
  rcases hiso with ⟨φ, hΔ, hε, hS⟩
  refine ⟨J_of_sq hσ, J_of_sq hσ, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hΔ]
    have hL : ∀ t : H ⊗[ℂ] H,
        LinearMap.rTensor H (Δ_of σ hσ).toLinearMap
          (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t) =
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom) φ.toAlgHom
          (LinearMap.rTensor H Δ₀.toLinearMap t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [← hΔ]
      | add u v hu hv =>
        simp only [map_add, hu, hv]
    have hR : ∀ t : H ⊗[ℂ] H,
        (TensorProduct.assoc ℂ H H H).symm
          (LinearMap.lTensor H (Δ_of σ hσ).toLinearMap
            (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t)) =
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom) φ.toAlgHom
          ((TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          LinearMap.lTensor_tmul]
        change (TensorProduct.assoc ℂ H H H).symm (φ a ⊗ₜ[ℂ] (Δ_of σ hσ) (φ b)) = _
        rw [← hΔ b]
        induction (Δ₀ b) using TensorProduct.induction_on with
        | zero => simp
        | tmul b₁ b₂ => simp
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
      | add u v hu hv =>
        simp only [map_add, hu, hv]
    rw [hL (Δ₀ x), hR (Δ₀ x), coassoc_H x]
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hΔ]
    have hf : ∀ t : H ⊗[ℂ] H,
        TensorProduct.lid ℂ H
          (LinearMap.rTensor H ε₀ (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t)) =
        φ (TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hε]
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (hf (Δ₀ x)).trans (congrArg φ (hlid_H x))
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hΔ]
    have hf : ∀ t : H ⊗[ℂ] H,
        TensorProduct.rid ℂ H
          (LinearMap.lTensor H ε₀ (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t)) =
        φ (TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hε]
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (hf (Δ₀ x)).trans (congrArg φ (hrid_H x))
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hΔ, hε]
    have hf : ∀ t : H ⊗[ℂ] H,
        LinearMap.mul' ℂ H
          (LinearMap.rTensor H (S_of σ) (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t)) =
        φ (LinearMap.mul' ℂ H (LinearMap.rTensor H S₀ t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
        change (S_of σ) (φ a) * φ b = φ (S₀ a * b)
        rw [← hS a, map_mul]
      | add u v hu hv => simp only [map_add, hu, hv]
    calc LinearMap.mul' ℂ H (LinearMap.rTensor H (S_of σ)
            (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom (Δ₀ x)))
        = φ (LinearMap.mul' ℂ H (LinearMap.rTensor H S₀ (Δ₀ x))) := hf (Δ₀ x)
      _ = φ (ε₀ x • (1 : H)) := by rw [hant_r_H x]
      _ = ε₀ x • (1 : H) := by simp [map_smul, map_one]
  · intro y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hΔ, hε]
    have hf : ∀ t : H ⊗[ℂ] H,
        LinearMap.mul' ℂ H
          (LinearMap.lTensor H (S_of σ) (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom t)) =
        φ (LinearMap.mul' ℂ H (LinearMap.lTensor H S₀ t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        change φ a * (S_of σ) (φ b) = φ (a * S₀ b)
        rw [← hS b, map_mul]
      | add u v hu hv => simp only [map_add, hu, hv]
    calc LinearMap.mul' ℂ H (LinearMap.lTensor H (S_of σ)
            (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom (Δ₀ x)))
        = φ (LinearMap.mul' ℂ H (LinearMap.lTensor H S₀ (Δ₀ x))) := hf (Δ₀ x)
      _ = φ (ε₀ x • (1 : H)) := by rw [hant_l_H x]
      _ = ε₀ x • (1 : H) := by simp [map_smul, map_one]

/-! ## Section 4: Monoidal fiber-functor coherence on `Rep(D₄)` -/

private def actLeft₂ (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V)) :
    H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) where
  toFun t := LinearMap.rTensor W (ψ t)
  map_one' := by ext uv w; simp
  map_mul' a b := by ext uv w; simp
  map_zero' := by ext uv w; simp
  map_add' a b := by ext uv w; simp
  commutes' c := by ext uv w; simp [Algebra.algebraMap_eq_smul_one]

private def act₃ (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W) :
    (H ⊗[ℂ] H) ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
  Algebra.TensorProduct.lift
    (actLeft₂ U V W (act₂ U V φU φV))
    (actRight (U ⊗[ℂ] V) W φW)
    (fun ab c => by
      ext uv w
      simp [actLeft₂, actRight, Module.End.mul_apply])

private lemma act₃_includeLeft (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W)
    (T : H ⊗[ℂ] H) :
    act₃ U V W φU φV φW (Algebra.TensorProduct.includeLeftRingHom T) =
      LinearMap.rTensor W (act₂ U V φU φV T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.includeLeftRingHom_apply]
    ext uv w
    simp [act₃, actLeft₂, actRight]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, LinearMap.rTensor_add]

private lemma act₃_rTensor_Δ₀ (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W)
    (T : H ⊗[ℂ] H) :
    act₃ U V W φU φV φW (LinearMap.rTensor H Δ₀.toLinearMap T) =
      act₂ (U ⊗[ℂ] V) W (tensorRep U V φU φV) φW T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    ext uv w
    simp [act₃, act₂, actLeft₂, actLeft, actRight, tensorRep, Module.End.mul_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]

private lemma act₃_assoc_symm_tmul (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W)
    (a : H) (S : H ⊗[ℂ] H) :
    (TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
        (LinearMap.rTensor (V ⊗[ℂ] W) (φU a) * LinearMap.lTensor U (act₂ V W φV φW S)) ∘ₗ
        (TensorProduct.assoc ℂ U V W).toLinearMap =
      act₃ U V W φU φV φW ((TensorProduct.assoc ℂ H H H).symm (a ⊗ₜ[ℂ] S)) := by
  induction S using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    ext u v w
    simp [act₃, act₂, actLeft₂, actLeft, actRight, Module.End.mul_apply]
  | add x y hx hy =>
    simp only [map_add, mul_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      TensorProduct.tmul_add] at hx hy ⊢
    rw [hx, hy]

private lemma act₃_assoc_symm_one_tmul (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W)
    (T : H ⊗[ℂ] H) :
    (TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
        LinearMap.lTensor U (act₂ V W φV φW T) ∘ₗ
        (TensorProduct.assoc ℂ U V W).toLinearMap =
      act₃ U V W φU φV φW ((TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] T)) := by
  have h1 := act₃_assoc_symm_tmul U V W φU φV φW 1 T
  have hr : LinearMap.rTensor (V ⊗[ℂ] W) (φU 1) * LinearMap.lTensor U (act₂ V W φV φW T) =
      LinearMap.lTensor U (act₂ V W φV φW T) := by
    ext u vw
    simp [Module.End.mul_apply]
  rw [hr] at h1
  exact h1

private lemma act₃_assoc_symm_lTensor_Δ₀ (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W)
    (T : H ⊗[ℂ] H) :
    (TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
        act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) T ∘ₗ
        (TensorProduct.assoc ℂ U V W).toLinearMap =
      act₃ U V W φU φV φW ((TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    have hact : act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) (a ⊗ₜ[ℂ] d) =
        LinearMap.rTensor (V ⊗[ℂ] W) (φU a) * LinearMap.lTensor U (act₂ V W φV φW (Δ₀ d)) := by
      simp [act₂, actLeft, actRight, tensorRep]
    rw [hact, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    exact act₃_assoc_symm_tmul U V W φU φV φW a (Δ₀ d)
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add] at hx hy ⊢
    rw [hx, hy]

private lemma J_of_isMonoidalFiberCoherence {σ : DihedralGroup 4} (hσ : σ * σ = 1) :
    IsMonoidalFiberCoherence (J_of σ) (Δ_of σ hσ) := by
  intro U V W _ _ _ _ _ _ φU φV φW
  refine ⟨?_, ?_, ?_⟩
  · have hsq : act₂ U V φU φV (J_of σ) * act₂ U V φU φV (J_of σ) = 1 := by
      rw [← map_mul, J_of_sq hσ, map_one]
    exact ⟨⟨act₂ U V φU φV (J_of σ), act₂ U V φU φV (J_of σ), hsq, hsq⟩, rfl⟩
  · intro h x
    change (act₂ U V φU φV (J_of σ) * act₂ U V φU φV (Δ_of σ hσ h)) x =
      (act₂ U V φU φV (Δ₀ h) * act₂ U V φU φV (J_of σ)) x
    rw [← map_mul, ← map_mul]
    congr 2
    change J_of σ * (J_of σ * Δ₀ h * J_of σ) = Δ₀ h * J_of σ
    rw [← mul_assoc, ← mul_assoc, J_of_sq hσ, one_mul]
  · have hEq := congrArg (act₃ U V W φU φV φW)
      ((cocycle_lhs_rev_eq hσ).trans (cocycle_rhs_rev_eq hσ).symm)
    simp only [map_mul, act₃_includeLeft, act₃_rTensor_Δ₀] at hEq
    rw [← act₃_assoc_symm_lTensor_Δ₀, ← act₃_assoc_symm_one_tmul] at hEq
    have hL :
        ((TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
              act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) (J_of σ) ∘ₗ
              (TensorProduct.assoc ℂ U V W).toLinearMap) *
            ((TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
              LinearMap.lTensor U (act₂ V W φV φW (J_of σ)) ∘ₗ
              (TensorProduct.assoc ℂ U V W).toLinearMap) =
          (TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
            (act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) (J_of σ) ∘ₗ
              LinearMap.lTensor U (act₂ V W φV φW (J_of σ)) ∘ₗ
              (TensorProduct.assoc ℂ U V W).toLinearMap) := by
      ext x
      simp [Module.End.mul_apply, LinearMap.comp_apply]
    rw [hL] at hEq
    have hEq2 := congrArg (fun f : Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) =>
      (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ f) hEq
    change (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ
        (act₂ (U ⊗[ℂ] V) W (tensorRep U V φU φV) φW (J_of σ) ∘ₗ
          LinearMap.rTensor W (act₂ U V φU φV (J_of σ))) =
      (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ
        ((TensorProduct.assoc ℂ U V W).symm.toLinearMap ∘ₗ
          (act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) (J_of σ) ∘ₗ
            LinearMap.lTensor U (act₂ V W φV φW (J_of σ)) ∘ₗ
            (TensorProduct.assoc ℂ U V W).toLinearMap)) at hEq2
    have hcomp : (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ U V W).symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    conv_rhs at hEq2 =>
      rw [← LinearMap.comp_assoc, hcomp, LinearMap.id_comp]
    exact hEq2

/-! ## Section 5: Distinctness of `Δ₀`, `Δ₁`, `Δ₂` -/

private def coeffD4 (g : DihedralGroup 4) : H →ₗ[ℂ] ℂ where
  toFun x := x.coeff g
  map_add' x y := by simp
  map_smul' c x := by simp

private def coeffPair (g₁ g₂ : DihedralGroup 4) : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (coeffD4 g₁) (coeffD4 g₂))

private lemma coeffPair_tmul (g₁ g₂ a₁ a₂ : DihedralGroup 4) (c₁ c₂ : ℂ) :
    coeffPair g₁ g₂ (MonoidAlgebra.single a₁ c₁ ⊗ₜ[ℂ] MonoidAlgebra.single a₂ c₂) =
      (if a₁ = g₁ then c₁ else 0) * (if a₂ = g₂ then c₂ else 0) := by
  change ((MonoidAlgebra.single a₁ c₁).coeff g₁) * ((MonoidAlgebra.single a₂ c₂).coeff g₂) = _
  simp only [MonoidAlgebra.coeff_single]
  split_ifs <;> simp_all

private lemma Δ_of_noncomm_ne {σ g : DihedralGroup 4} (hσ : σ * σ = 1)
    (hcomm : g * σ = r₂ * σ * g) (hneq : r₂ * g ≠ g) :
    Δ_of σ hσ (MonoidAlgebra.single g 1) ≠
      MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1 := by
  intro h
  have h1 : Δ_of σ hσ (MonoidAlgebra.single g 1) =
      ((1 / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] 1 + (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)) - (MonoidAlgebra.single r₂ (1 : ℂ)) ⊗ₜ[ℂ] (MonoidAlgebra.single r₂ (1 : ℂ)))) *
        (MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1) := by
    change J_of σ * Δ₀ (MonoidAlgebra.single g 1) * J_of σ = _
    rw [Δ₀_single, one_smul, J_of_noncomm_single hσ hcomm]
  rw [h1] at h
  have hv := congrArg (coeffPair g g) h
  rw [t2_smul_mul] at hv
  simp only [add_mul, sub_mul, t2_tmul_mul, one_mul, MonoidAlgebra.single_mul_single,
    map_smul, map_add, map_sub, smul_eq_mul] at hv
  simp [coeffPair_tmul, hneq] at hv

private lemma Δ₁_ne_Δ₀ : Δ_of s₀ s₀_mul_s₀ ≠ Δ₀ := by
  intro h
  exact Δ_of_noncomm_ne s₀_mul_s₀ (by decide) (by decide)
    ((AlgHom.congr_fun h (MonoidAlgebra.single (DihedralGroup.r 1) 1)).trans (by simp))

private lemma Δ₂_ne_Δ₀ : Δ_of s₁ s₁_mul_s₁ ≠ Δ₀ := by
  intro h
  exact Δ_of_noncomm_ne s₁_mul_s₁ (by decide) (by decide)
    ((AlgHom.congr_fun h (MonoidAlgebra.single (DihedralGroup.r 1) 1)).trans (by simp))

private lemma Δ₁_ne_Δ₂ : Δ_of s₀ s₀_mul_s₀ ≠ Δ_of s₁ s₁_mul_s₁ := by
  intro h
  exact Δ_of_noncomm_ne s₁_mul_s₁ (by decide) (by decide)
    ((AlgHom.congr_fun h (MonoidAlgebra.single s₀ 1)).symm.trans Δ₁_s₀)

/-! ## Section 6: Pairwise non-gauge-equivalence via representation traces -/

private def χ10Sign : DihedralGroup 4 →* ℤ where
  toFun
    | DihedralGroup.r i => if i = 0 ∨ i = 2 then 1 else -1
    | DihedralGroup.sr i => if i = 0 ∨ i = 2 then 1 else -1
  map_one' := by decide
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private def χ01Sign : DihedralGroup 4 →* ℤ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => -1
  map_one' := by decide
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> simp

private def χ10D4 : DihedralGroup 4 →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp χ10Sign

private def χ01D4 : DihedralGroup 4 →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp χ01Sign

private def r2Mat (i : ZMod 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i = 0 then !![1, 0; 0, 1]
  else if i = 1 then !![0, -1; 1, 0]
  else if i = 2 then !![-1, 0; 0, -1]
  else !![0, 1; -1, 0]

private def S2Z : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private def ρ2Z : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun
    | DihedralGroup.r i => r2Mat i
    | DihedralGroup.sr i => S2Z * r2Mat i
  map_one' := by
    change r2Mat 0 = 1
    ext a b
    fin_cases a <;> fin_cases b <;> decide
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      ext a b <;> fin_cases a <;> fin_cases b <;> decide

private def ρ2C : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := (ρ2Z g).map (Int.castRingHom ℂ)
  map_one' := by
    rw [map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    rw [map_mul]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private def χ10 : H →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ (DihedralGroup 4) χ10D4
private def χ01 : H →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ (DihedralGroup 4) χ01D4
private def ρ2 : H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  MonoidAlgebra.lift ℂ (Matrix (Fin 2) (Fin 2) ℂ) (DihedralGroup 4) ρ2C

private def ev (χ : H →ₐ[ℂ] ℂ) : H ⊗[ℂ] H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ)).comp χ) ρ2
    (fun a b => by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply]
      exact Algebra.commutes _ _)

private lemma cocomm_H (x : H) :
    Algebra.TensorProduct.comm ℂ H H (Δ₀ x) = Δ₀ x := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change Algebra.TensorProduct.comm ℂ H H (Δ₀ (MonoidAlgebra.single m 1)) = _
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

private lemma gauge_trace_invariant {J J' : H ⊗[ℂ] H}
    (hJ : J * J = 1) (hJ' : J' * J' = 1) (hg : GaugeEquiv J J') (χ : H →ₐ[ℂ] ℂ) :
    Matrix.trace (ev χ (Algebra.TensorProduct.comm ℂ H H J' * J')) =
      Matrix.trace (ev χ (Algebra.TensorProduct.comm ℂ H H J * J)) := by
  rcases hg with ⟨v, hv⟩
  have hv_inv : (v : H) * (↑v⁻¹ : H) = 1 := Units.mul_inv v
  have hinv_v : (↑v⁻¹ : H) * (v : H) = 1 := Units.inv_mul v
  have hvv_inv : ((v : H) ⊗ₜ[ℂ] (v : H)) * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hv_inv, Algebra.TensorProduct.one_def]
  have hΔ_inv' : Δ₀ (↑v⁻¹ : H) * Δ₀ (v : H) = 1 := by
    rw [← map_mul, hinv_v, map_one]
  have hJ'_inv : J' = Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
    have hmul : J' * (J' * (Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)))) =
        Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
      rw [← mul_assoc J' J', hJ', one_mul]
    have hprod : J' * (Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H))) = 1 := by
      rw [hv]
      calc (((v : H) ⊗ₜ[ℂ] (v : H)) * J * Δ₀ (↑v⁻¹ : H)) *
            (Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)))
          = ((v : H) ⊗ₜ[ℂ] (v : H)) * J * (Δ₀ (↑v⁻¹ : H) * Δ₀ (v : H)) * J *
              ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by simp only [mul_assoc]
        _ = ((v : H) ⊗ₜ[ℂ] (v : H)) * (J * J) * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
            rw [hΔ_inv', mul_one, mul_assoc ((v : H) ⊗ₜ[ℂ] (v : H))]
        _ = 1 := by rw [hJ, mul_one, hvv_inv]
    calc J' = J' * 1 := (mul_one J').symm
      _ = J' * (J' * (Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)))) := by rw [hprod]
      _ = Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := hmul
  have hswap : Algebra.TensorProduct.comm ℂ H H J' =
      ((v : H) ⊗ₜ[ℂ] (v : H)) * Algebra.TensorProduct.comm ℂ H H J * Δ₀ (↑v⁻¹ : H) := by
    rw [hv, map_mul, map_mul, cocomm_H]
    congr 1
  have hR : Algebra.TensorProduct.comm ℂ H H J' * J' =
      ((v : H) ⊗ₜ[ℂ] (v : H)) * (Algebra.TensorProduct.comm ℂ H H J * J) *
        ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
    calc (Algebra.TensorProduct.comm ℂ H H J') * J'
        = (((v : H) ⊗ₜ[ℂ] (v : H)) * Algebra.TensorProduct.comm ℂ H H J * Δ₀ (↑v⁻¹ : H)) * J' := by
          rw [hswap]
      _ = (((v : H) ⊗ₜ[ℂ] (v : H)) * Algebra.TensorProduct.comm ℂ H H J * Δ₀ (↑v⁻¹ : H)) *
            (Δ₀ (v : H) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H))) := by
          conv_lhs => rhs; rw [hJ'_inv]
      _ = ((v : H) ⊗ₜ[ℂ] (v : H)) * Algebra.TensorProduct.comm ℂ H H J *
            (Δ₀ (↑v⁻¹ : H) * Δ₀ (v : H)) * J * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
          simp only [mul_assoc]
      _ = ((v : H) ⊗ₜ[ℂ] (v : H)) * (Algebra.TensorProduct.comm ℂ H H J * J) *
            ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
          rw [hΔ_inv', mul_one, mul_assoc ((v : H) ⊗ₜ[ℂ] (v : H))]
  rw [hR, map_mul, map_mul]
  have hev1 : ev χ ((v : H) ⊗ₜ[ℂ] (v : H)) = χ v • ρ2 v := by
    simp [ev, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
  have hev2 : ev χ ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) = χ ↑v⁻¹ • ρ2 ↑v⁻¹ := by
    simp [ev, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
  rw [hev1, hev2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hχ : χ (↑v⁻¹ : H) * χ (v : H) = 1 := by
    rw [← map_mul, hinv_v, map_one]
  rw [hχ, one_smul, Matrix.trace_mul_comm (ρ2 v * ev χ _), ← mul_assoc, ← map_mul ρ2, hinv_v,
    map_one, one_mul]

private lemma ev_J_of (χ : H →ₐ[ℂ] ℂ) (σ : DihedralGroup 4)
    (hχr₂ : χ (MonoidAlgebra.single r₂ (1 : ℂ)) = 1) (hρ₂r₂ : ρ2 (MonoidAlgebra.single r₂ (1 : ℂ)) = -1) :
    ev χ (Algebra.TensorProduct.comm ℂ H H (J_of σ) * J_of σ) =
      (χ (MonoidAlgebra.single σ 1) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hJ : ev χ (J_of σ) = (χ (MonoidAlgebra.single σ 1) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [ev, J_of, map_add, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_one, hρ₂r₂,
      Algebra.smul_mul_assoc, one_mul, mul_one, smul_neg]
    rw [← neg_smul, ← add_smul]
    congr 1
    simp only [pPlus, pMinus, map_smul, map_add, map_sub, map_one, smul_eq_mul]
    ring
  have hswap : ev χ (Algebra.TensorProduct.comm ℂ H H (J_of σ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [J_of, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, map_add]
    simp only [ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      map_one, hχr₂, one_mul, ← map_add, pPlus_add_pMinus]
  rw [map_mul, hswap, hJ, one_mul]

private lemma χ10_Z : χ10 (MonoidAlgebra.single r₂ (1 : ℂ)) = 1 := by
  simp [χ10, χ10D4, χ10Sign, r₂]

private lemma χ01_Z : χ01 (MonoidAlgebra.single r₂ (1 : ℂ)) = 1 := by
  simp [χ01, χ01D4, χ01Sign, r₂]

private lemma ρ2_Z : ρ2 (MonoidAlgebra.single r₂ (1 : ℂ)) = -1 := by
  simp only [ρ2, lift_single, ρ2C, MonoidHom.coe_mk, OneHom.coe_mk]
  have hr : ρ2Z r₂ = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma tr_J₀ (χ : H →ₐ[ℂ] ℂ) :
    Matrix.trace (ev χ (Algebra.TensorProduct.comm ℂ H H (1 ⊗ₜ[ℂ] (1 : H)) *
      (1 ⊗ₜ[ℂ] (1 : H)))) = 2 := by
  have h1 : (1 : H) ⊗ₜ[ℂ] (1 : H) = 1 := (Algebra.TensorProduct.one_def (R := ℂ)).symm
  rw [h1, map_one, mul_one, map_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

private lemma not_gauge_1_J₁ : ¬ GaugeEquiv (1 ⊗ₜ[ℂ] (1 : H)) J₁ := by
  intro hg
  have h1sq : ((1 : H) ⊗ₜ[ℂ] (1 : H)) * ((1 : H) ⊗ₜ[ℂ] (1 : H)) = 1 := by
    rw [← Algebra.TensorProduct.one_def, mul_one]
  have htr := gauge_trace_invariant h1sq (J_of_sq s₀_mul_s₀) hg χ01
  rw [tr_J₀, ev_J_of χ01 s₀ χ01_Z ρ2_Z] at htr
  have hχ : χ01 (MonoidAlgebra.single s₀ 1) = -1 := by
    simp [χ01, χ01D4, χ01Sign, s₀]
  rw [hχ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  norm_num at htr

private lemma not_gauge_1_J₂ : ¬ GaugeEquiv (1 ⊗ₜ[ℂ] (1 : H)) J₂ := by
  intro hg
  have h1sq : ((1 : H) ⊗ₜ[ℂ] (1 : H)) * ((1 : H) ⊗ₜ[ℂ] (1 : H)) = 1 := by
    rw [← Algebra.TensorProduct.one_def, mul_one]
  have htr := gauge_trace_invariant h1sq (J_of_sq s₁_mul_s₁) hg χ10
  rw [tr_J₀, ev_J_of χ10 s₁ χ10_Z ρ2_Z] at htr
  have hχ : χ10 (MonoidAlgebra.single s₁ 1) = -1 := by
    have hs : χ10Sign s₁ = -1 := by decide
    simp [χ10, χ10D4, hs]
  rw [hχ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  norm_num at htr

private lemma not_gauge_J₁_J₂ : ¬ GaugeEquiv J₁ J₂ := by
  intro hg
  have htr := gauge_trace_invariant (J_of_sq s₀_mul_s₀) (J_of_sq s₁_mul_s₁) hg χ10
  rw [ev_J_of χ10 s₀ χ10_Z ρ2_Z, ev_J_of χ10 s₁ χ10_Z ρ2_Z] at htr
  have h1 : χ10 (MonoidAlgebra.single s₀ 1) = 1 := by
    have hs : χ10Sign s₀ = 1 := by decide
    simp [χ10, χ10D4, hs]
  have h2 : χ10 (MonoidAlgebra.single s₁ 1) = -1 := by
    have hs : χ10Sign s₁ = -1 := by decide
    simp [χ10, χ10D4, hs]
  rw [h1, h2, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  norm_num at htr

end OMA.P_mo_483668

/-- Verification of `OMA.S_mo_483668.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_483668.main := by
  refine ⟨OMA.P_mo_483668.J_of_isDrinfeldTwist OMA.P_mo_483668.s₀_mul_s₀,
    OMA.P_mo_483668.J_of_isDrinfeldTwist OMA.P_mo_483668.s₁_mul_s₁,
    OMA.P_mo_483668.not_gauge_1_J₁,
    OMA.P_mo_483668.not_gauge_1_J₂,
    OMA.P_mo_483668.not_gauge_J₁_J₂,
    OMA.P_mo_483668.Δ_of OMA.S_mo_483668.s₀ OMA.P_mo_483668.s₀_mul_s₀,
    OMA.P_mo_483668.Δ_of OMA.S_mo_483668.s₁ OMA.P_mo_483668.s₁_mul_s₁,
    OMA.P_mo_483668.S_of OMA.S_mo_483668.s₀,
    OMA.P_mo_483668.S_of OMA.S_mo_483668.s₁,
    OMA.P_mo_483668.twistedHopf_of_iso OMA.P_mo_483668.s₀_mul_s₀ OMA.P_mo_483668.isHopfIso_J₁,
    OMA.P_mo_483668.twistedHopf_of_iso OMA.P_mo_483668.s₁_mul_s₁ OMA.P_mo_483668.isHopfIso_J₂,
    OMA.P_mo_483668.J_of_isMonoidalFiberCoherence OMA.P_mo_483668.s₀_mul_s₀,
    OMA.P_mo_483668.J_of_isMonoidalFiberCoherence OMA.P_mo_483668.s₁_mul_s₁,
    OMA.P_mo_483668.Δ₁_ne_Δ₀,
    OMA.P_mo_483668.Δ₂_ne_Δ₀,
    OMA.P_mo_483668.Δ₁_ne_Δ₂,
    OMA.P_mo_483668.isHopfIso_J₁,
    OMA.P_mo_483668.isHopfIso_J₂⟩
