import OMAStatements.S_mo_483668

open OMA.S_mo_483668
open scoped TensorProduct

namespace OMA.P_mo_483668

noncomputable abbrev e (g : DihedralGroup 4) : H := MonoidAlgebra.single g 1

lemma e_one : e 1 = 1 := rfl

lemma e_mul (g h : DihedralGroup 4) : e g * e h = e (g * h) := by
  simp [e, MonoidAlgebra.single_mul_single]

lemma Δ₀_e (g : DihedralGroup 4) : Δ₀ (e g) = e g ⊗ₜ[ℂ] e g := by
  change Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) = _
  rw [MonoidAlgebra.comul_single]
  change TensorProduct.map (MonoidAlgebra.lsingle g) (MonoidAlgebra.lsingle g)
    ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
  simp [e]

lemma ε₀_e (g : DihedralGroup 4) : ε₀ (e g) = 1 := by
  change Coalgebra.counit (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) = 1
  rw [MonoidAlgebra.counit_single]
  rfl

lemma S₀_e (g : DihedralGroup 4) : S₀ (e g) = e g⁻¹ := by
  change HopfAlgebra.antipode ℂ (MonoidAlgebra.single g (1 : ℂ)) = _
  rw [MonoidAlgebra.antipode_single]
  rfl

lemma linearMap_eq_of_e {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : H →ₗ[ℂ] M} (h : ∀ x : DihedralGroup 4, f (e x) = g (e x)) : f = g := by
  ext x
  exact h x

lemma algHom_eq_of_e {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : H →ₐ[ℂ] A} (h : ∀ x : DihedralGroup 4, f (e x) = g (e x)) : f = g := by
  ext x
  exact h x

lemma r₂_mul_r₂ : r₂ * r₂ = 1 := by decide
lemma r₂_inv : r₂⁻¹ = r₂ := by decide
lemma r₂_ne_one : r₂ ≠ 1 := by decide
lemma s₀_mul_s₀ : s₀ * s₀ = 1 := by decide
lemma s₁_mul_s₁ : s₁ * s₁ = 1 := by decide
lemma s₀_ne_one : s₀ ≠ 1 := by decide
lemma s₀_ne_r₂ : s₀ ≠ r₂ := by decide
lemma s₁_ne_one : s₁ ≠ 1 := by decide
lemma s₁_ne_r₂ : s₁ ≠ r₂ := by decide

lemma r₂_comm (g : DihedralGroup 4) : r₂ * g = g * r₂ := by
  rcases g with i | i <;> fin_cases i <;> decide

lemma e_r₂_mul_e_r₂ : e r₂ * e r₂ = 1 := by
  rw [e_mul, r₂_mul_r₂, e_one]

lemma e_r₂_comm (x : H) : e r₂ * x = x * e r₂ := by
  have h : LinearMap.mulLeft ℂ (e r₂) = LinearMap.mulRight ℂ (e r₂) := by
    apply linearMap_eq_of_e
    intro g
    simp [e_mul, r₂_comm]
  exact LinearMap.congr_fun h x

lemma reflection_dichotomy_s₀ (g : DihedralGroup 4) :
    s₀ * g = g * s₀ ∨ s₀ * g = g * (s₀ * r₂) := by
  rcases g with i | i <;> fin_cases i <;> decide

lemma reflection_dichotomy_s₁ (g : DihedralGroup 4) :
    s₁ * g = g * s₁ ∨ s₁ * g = g * (s₁ * r₂) := by
  rcases g with i | i <;> fin_cases i <;> decide

-- Section 2: Parameterized twist Jof s

noncomputable def pPlus (s : DihedralGroup 4) : H := (1 / 2 : ℂ) • (1 + e s)
noncomputable def pMinus (s : DihedralGroup 4) : H := (1 / 2 : ℂ) • (1 - e s)

noncomputable def ePlus : H := (1 / 2 : ℂ) • (1 + e r₂)
noncomputable def eMinus : H := (1 / 2 : ℂ) • (1 - e r₂)

noncomputable def Jof (s : DihedralGroup 4) : H ⊗[ℂ] H :=
  pPlus s ⊗ₜ[ℂ] (1 : H) + pMinus s ⊗ₜ[ℂ] e r₂

lemma J₁_eq : J₁ = Jof s₀ := rfl
lemma J₂_eq : J₂ = Jof s₁ := rfl

lemma pPlus_add_pMinus (s : DihedralGroup 4) : pPlus s + pMinus s = 1 := by
  simp only [pPlus, pMinus, ← smul_add]
  have h : (1 : H) + e s + (1 - e s) = (2 : ℂ) • (1 : H) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma pPlus_mul_pPlus {s : DihedralGroup 4} (hs : s * s = 1) :
    pPlus s * pPlus s = pPlus s := by
  simp only [pPlus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, e_mul, hs, e_one]
  have h : (1 : H) + e s + (e s + 1) = (2 : ℂ) • (1 + e s) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma pMinus_mul_pMinus {s : DihedralGroup 4} (hs : s * s = 1) :
    pMinus s * pMinus s = pMinus s := by
  simp only [pMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, e_mul, hs, e_one]
  have h : (1 : H) - e s - (e s - 1) = (2 : ℂ) • (1 - e s) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma pPlus_mul_pMinus {s : DihedralGroup 4} (hs : s * s = 1) :
    pPlus s * pMinus s = 0 := by
  simp only [pPlus, pMinus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, e_mul, hs, e_one]
  have h : (1 : H) + e s - (e s + 1) = 0 := by abel
  rw [h, smul_zero]

lemma pMinus_mul_pPlus {s : DihedralGroup 4} (hs : s * s = 1) :
    pMinus s * pPlus s = 0 := by
  simp only [pPlus, pMinus, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, e_mul, hs, e_one]
  have h : (1 : H) - e s + (e s - 1) = 0 := by abel
  rw [h, smul_zero]

lemma ePlus_add_eMinus : ePlus + eMinus = 1 := pPlus_add_pMinus r₂
lemma ePlus_mul_ePlus : ePlus * ePlus = ePlus := pPlus_mul_pPlus r₂_mul_r₂
lemma eMinus_mul_eMinus : eMinus * eMinus = eMinus := pMinus_mul_pMinus r₂_mul_r₂
lemma ePlus_mul_eMinus : ePlus * eMinus = 0 := pPlus_mul_pMinus r₂_mul_r₂
lemma eMinus_mul_ePlus : eMinus * ePlus = 0 := pMinus_mul_pPlus r₂_mul_r₂

lemma ePlus_mul_e_r₂ : ePlus * e r₂ = ePlus := by
  simp only [ePlus, smul_mul_assoc, add_mul, one_mul, e_r₂_mul_e_r₂, add_comm]

lemma eMinus_mul_e_r₂ : eMinus * e r₂ = -eMinus := by
  simp only [eMinus, smul_mul_assoc, sub_mul, one_mul, e_r₂_mul_e_r₂, ← smul_neg, neg_sub]

lemma ePlus_comm (x : H) : ePlus * x = x * ePlus := by
  simp only [ePlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, e_r₂_comm]

lemma eMinus_comm (x : H) : eMinus * x = x * eMinus := by
  simp only [eMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, e_r₂_comm]

lemma Jof_mul_Jof {s : DihedralGroup 4} (hs : s * s = 1) : Jof s * Jof s = 1 := by
  simp only [Jof, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    pPlus_mul_pPlus hs, pMinus_mul_pMinus hs, pPlus_mul_pMinus hs, pMinus_mul_pPlus hs,
    TensorProduct.zero_tmul, add_zero, zero_add, one_mul, e_r₂_mul_e_r₂,
    ← TensorProduct.add_tmul, pPlus_add_pMinus]
  rfl

lemma isUnit_Jof {s : DihedralGroup 4} (hs : s * s = 1) : IsUnit (Jof s) :=
  ⟨⟨Jof s, Jof s, Jof_mul_Jof hs, Jof_mul_Jof hs⟩, rfl⟩

lemma ε₀_pPlus (s : DihedralGroup 4) : ε₀ (pPlus s) = 1 := by
  simp only [pPlus, map_smul, map_add, ← e_one, ε₀_e]
  norm_num

lemma ε₀_pMinus (s : DihedralGroup 4) : ε₀ (pMinus s) = 0 := by
  simp only [pMinus, map_smul, map_sub, ← e_one, ε₀_e]
  norm_num

lemma counit_left_Jof (s : DihedralGroup 4) :
    TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (Jof s)) = 1 := by
  simp only [Jof, map_add, LinearMap.rTensor_tmul, ε₀_pPlus, ε₀_pMinus,
    TensorProduct.lid_tmul, one_smul, zero_smul, add_zero]

lemma counit_right_Jof (s : DihedralGroup 4) :
    TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (Jof s)) = 1 := by
  simp only [Jof, map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [← e_one, ε₀_e, ε₀_e, one_smul, one_smul, pPlus_add_pMinus, e_one]

lemma Δ₀_pPlus (s : DihedralGroup 4) :
    Δ₀ (pPlus s) = pPlus s ⊗ₜ[ℂ] pPlus s + pMinus s ⊗ₜ[ℂ] pMinus s := by
  have h1 : Δ₀ (pPlus s) = (1 / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] (1 : H) + e s ⊗ₜ[ℂ] e s) := by
    simp only [pPlus, map_smul, map_add, map_one, Δ₀_e]
    rfl
  rw [h1]
  simp only [pPlus, pMinus, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  module

lemma Δ₀_pMinus (s : DihedralGroup 4) :
    Δ₀ (pMinus s) = pPlus s ⊗ₜ[ℂ] pMinus s + pMinus s ⊗ₜ[ℂ] pPlus s := by
  have h1 : Δ₀ (pMinus s) = (1 / 2 : ℂ) • ((1 : H) ⊗ₜ[ℂ] (1 : H) - e s ⊗ₜ[ℂ] e s) := by
    simp only [pMinus, map_smul, map_sub, map_one, Δ₀_e]
    rfl
  rw [h1]
  simp only [pPlus, pMinus, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  module

lemma h3_add_mul (x y z : (H ⊗[ℂ] H) ⊗[ℂ] H) : (x + y) * z = x * z + y * z :=
  @Distrib.right_distrib ((H ⊗[ℂ] H) ⊗[ℂ] H)
    (inferInstance : Semiring ((H ⊗[ℂ] H) ⊗[ℂ] H)).toDistrib x y z

lemma h3_mul_add (x y z : (H ⊗[ℂ] H) ⊗[ℂ] H) : x * (y + z) = x * y + x * z :=
  @Distrib.left_distrib ((H ⊗[ℂ] H) ⊗[ℂ] H)
    (inferInstance : Semiring ((H ⊗[ℂ] H) ⊗[ℂ] H)).toDistrib x y z

lemma Jof_cocycle {s : DihedralGroup 4} (hs : s * s = 1) :
    Algebra.TensorProduct.includeLeftRingHom (Jof s) * LinearMap.rTensor H Δ₀.toLinearMap (Jof s) =
      (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) := by
  have hL1 : Algebra.TensorProduct.includeLeftRingHom (Jof s) =
      (pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] (1 : H) := by
    simp [Jof, Algebra.TensorProduct.includeLeftRingHom_apply, TensorProduct.add_tmul]
  have hL2 : LinearMap.rTensor H Δ₀.toLinearMap (Jof s) =
      (pPlus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] (1 : H) +
      (pPlus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ + (pMinus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] e r₂ := by
    simp only [Jof, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Δ₀_pPlus, Δ₀_pMinus, TensorProduct.add_tmul]
    abel
  have hR1 : (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) =
      ((1 : H) ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + ((1 : H) ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ := by
    simp [Jof, TensorProduct.tmul_add]
  have hR2 : (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) =
      (pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] e r₂ := by
    simp only [Jof, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      map_one, Δ₀_e]
    change (TensorProduct.assoc ℂ H H H).symm (pPlus s ⊗ₜ[ℂ] ((1 : H) ⊗ₜ[ℂ] (1 : H))) +
      (TensorProduct.assoc ℂ H H H).symm (pMinus s ⊗ₜ[ℂ] (e r₂ ⊗ₜ[ℂ] e r₂)) = _
    simp
  rw [hL1, hL2, hR1, hR2]
  change ((pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] (1 : H)) *
      ((pPlus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] (1 : H) +
        (pPlus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ + (pMinus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] e r₂) =
    (((1 : H) ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + ((1 : H) ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂) *
      ((pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] e r₂)
  simp only [h3_add_mul, h3_mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    pPlus_mul_pPlus hs, pMinus_mul_pMinus hs, pPlus_mul_pMinus hs, pMinus_mul_pPlus hs,
    one_mul, mul_one, e_r₂_mul_e_r₂, TensorProduct.zero_tmul, add_zero, zero_add,
    e_r₂_comm (pPlus s), e_r₂_comm (pMinus s)]
  abel

lemma Jof_cocycle_comm {s : DihedralGroup 4} (hs : s * s = 1) :
    LinearMap.rTensor H Δ₀.toLinearMap (Jof s) * Algebra.TensorProduct.includeLeftRingHom (Jof s) =
      (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) *
        (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) := by
  have hL1 : Algebra.TensorProduct.includeLeftRingHom (Jof s) =
      (pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] (1 : H) := by
    simp [Jof, Algebra.TensorProduct.includeLeftRingHom_apply, TensorProduct.add_tmul]
  have hL2 : LinearMap.rTensor H Δ₀.toLinearMap (Jof s) =
      (pPlus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] (1 : H) +
      (pPlus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ + (pMinus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] e r₂ := by
    simp only [Jof, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Δ₀_pPlus, Δ₀_pMinus, TensorProduct.add_tmul]
    abel
  have hR1 : (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) =
      ((1 : H) ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + ((1 : H) ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ := by
    simp [Jof, TensorProduct.tmul_add]
  have hR2 : (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) =
      (pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] e r₂ := by
    simp only [Jof, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      map_one, Δ₀_e]
    change (TensorProduct.assoc ℂ H H H).symm (pPlus s ⊗ₜ[ℂ] ((1 : H) ⊗ₜ[ℂ] (1 : H))) +
      (TensorProduct.assoc ℂ H H H).symm (pMinus s ⊗ₜ[ℂ] (e r₂ ⊗ₜ[ℂ] e r₂)) = _
    simp
  rw [hL1, hL2, hR1, hR2]
  change ((pPlus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] (1 : H) +
        (pPlus s ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂ + (pMinus s ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] e r₂) *
      ((pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] (1 : H)) =
    ((pPlus s ⊗ₜ[ℂ] (1 : H)) ⊗ₜ[ℂ] (1 : H) + (pMinus s ⊗ₜ[ℂ] e r₂) ⊗ₜ[ℂ] e r₂) *
      (((1 : H) ⊗ₜ[ℂ] pPlus s) ⊗ₜ[ℂ] (1 : H) + ((1 : H) ⊗ₜ[ℂ] pMinus s) ⊗ₜ[ℂ] e r₂)
  simp only [h3_add_mul, h3_mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    pPlus_mul_pPlus hs, pMinus_mul_pMinus hs, pPlus_mul_pMinus hs, pMinus_mul_pPlus hs,
    one_mul, mul_one, e_r₂_mul_e_r₂, TensorProduct.zero_tmul, add_zero, zero_add,
    e_r₂_comm (pPlus s), e_r₂_comm (pMinus s)]
  abel

lemma isDrinfeldTwist_Jof {s : DihedralGroup 4} (hs : s * s = 1) : IsDrinfeldTwist (Jof s) :=
  ⟨isUnit_Jof hs, Jof_cocycle hs, counit_left_Jof s, counit_right_Jof s⟩

-- Section 3: Twisted coproduct, twisted antipode, and IsTwistedHopfAlgebra

noncomputable def Δof (s : DihedralGroup 4) (hs : s * s = 1) : H →ₐ[ℂ] H ⊗[ℂ] H where
  toFun x := Jof s * Δ₀ x * Jof s
  map_one' := by simp [Jof_mul_Jof hs]
  map_mul' x y := by
    simp only [map_mul, mul_assoc]
    have h : Jof s * (Jof s * (Δ₀ y * Jof s)) = Δ₀ y * Jof s := by
      rw [← mul_assoc, Jof_mul_Jof hs, one_mul]
    rw [h]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, smul_mul_assoc,
      mul_one, Jof_mul_Jof hs]

noncomputable def uof (s : DihedralGroup 4) : H := ePlus + eMinus * e s

lemma uof_mul_uof {s : DihedralGroup 4} (hs : s * s = 1) : uof s * uof s = 1 := by
  simp only [uof, add_mul, mul_add, ePlus_mul_ePlus]
  have h1 : ePlus * (eMinus * e s) = 0 := by rw [← mul_assoc, ePlus_mul_eMinus, zero_mul]
  have h2 : eMinus * e s * ePlus = 0 := by
    rw [mul_assoc, ← ePlus_comm, ← mul_assoc, eMinus_mul_ePlus, zero_mul]
  have h3 : eMinus * e s * (eMinus * e s) = eMinus := by
    rw [mul_assoc, ← mul_assoc (e s), ← eMinus_comm (e s), ← mul_assoc,
      ← mul_assoc eMinus eMinus, eMinus_mul_eMinus, mul_assoc, e_mul, hs, e_one, mul_one]
  rw [h1, h2, h3, add_zero, zero_add, ePlus_add_eMinus]

noncomputable def Sof (s : DihedralGroup 4) : H →ₗ[ℂ] H where
  toFun x := uof s * S₀ x * uof s
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp [mul_smul_comm]

lemma rTensor_Δof {s : DihedralGroup 4} (hs : s * s = 1) (y : H ⊗[ℂ] H) :
    LinearMap.rTensor H (Δof s hs).toLinearMap y =
      Algebra.TensorProduct.includeLeftRingHom (Jof s) *
        LinearMap.rTensor H Δ₀.toLinearMap y *
        Algebra.TensorProduct.includeLeftRingHom (Jof s) := by
  refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
  · simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
    rfl
  · simp [map_add, mul_add, add_mul, hx, hy]

lemma assoc_symm_lTensor_Δof {s : DihedralGroup 4} (hs : s * s = 1) (y : H ⊗[ℂ] H) :
    (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H (Δof s hs).toLinearMap y) =
      (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap y) *
        (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) := by
  have h1 : ∀ z : H ⊗[ℂ] (H ⊗[ℂ] H),
      (TensorProduct.assoc ℂ H H H).symm z = (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm z :=
    fun _ => rfl
  simp only [h1, ← map_mul]
  congr 1
  refine TensorProduct.induction_on y (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
  · simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  · simp [map_add, mul_add, add_mul, hx, hy]

lemma rTensor_Δ₀_mul (x y : H ⊗[ℂ] H) :
    LinearMap.rTensor H Δ₀.toLinearMap (x * y) =
      LinearMap.rTensor H Δ₀.toLinearMap x * LinearMap.rTensor H Δ₀.toLinearMap y := by
  change Algebra.TensorProduct.map Δ₀ (AlgHom.id ℂ H) (x * y) =
    Algebra.TensorProduct.map Δ₀ (AlgHom.id ℂ H) x * Algebra.TensorProduct.map Δ₀ (AlgHom.id ℂ H) y
  exact map_mul _ x y

lemma assoc_symm_lTensor_Δ₀_mul (x y : H ⊗[ℂ] H) :
    (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (x * y)) =
      (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap x) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap y) := by
  have h1 : ∀ z : H ⊗[ℂ] (H ⊗[ℂ] H),
      (TensorProduct.assoc ℂ H H H).symm z = (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm z :=
    fun _ => rfl
  simp only [h1, ← map_mul]
  congr 1
  change Algebra.TensorProduct.map (AlgHom.id ℂ H) Δ₀ (x * y) =
    Algebra.TensorProduct.map (AlgHom.id ℂ H) Δ₀ x * Algebra.TensorProduct.map (AlgHom.id ℂ H) Δ₀ y
  exact map_mul _ x y

lemma lid_rTensor_ε₀_mul (x y : H ⊗[ℂ] H) :
    TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (x * y)) =
      TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ x) *
        TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ y) := by
  let f : H ⊗[ℂ] H →ₐ[ℂ] H :=
    (Algebra.TensorProduct.lid ℂ H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℂ H) (AlgHom.id ℂ H))
  have hf : ∀ z : H ⊗[ℂ] H, TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ z) = f z := by
    intro z
    refine TensorProduct.induction_on z (by simp) (fun a b => by simp [f]) (fun u v hu hv => by simp [hu, hv])
  rw [hf, hf, hf, map_mul]

lemma rid_lTensor_ε₀_mul (x y : H ⊗[ℂ] H) :
    TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (x * y)) =
      TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ x) *
        TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ y) := by
  let f : H ⊗[ℂ] H →ₐ[ℂ] H :=
    (Algebra.TensorProduct.rid ℂ ℂ H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ H) (Bialgebra.counitAlgHom ℂ H))
  have hf : ∀ z : H ⊗[ℂ] H, TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ z) = f z := by
    intro z
    refine TensorProduct.induction_on z (by simp) (fun a b => by simp [f]) (fun u v hu hv => by simp [hu, hv])
  rw [hf, hf, hf, map_mul]

lemma Δof_e_comm {s : DihedralGroup 4} (hs : s * s = 1) {g : DihedralGroup 4}
    (hg : s * g = g * s) : Δof s hs (e g) = e g ⊗ₜ[ℂ] e g := by
  have hpg : pPlus s * e g = e g * pPlus s := by
    simp only [pPlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, e_mul, hg]
  have hmg : pMinus s * e g = e g * pMinus s := by
    simp only [pMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, e_mul, hg]
  have hJ : Jof s * (e g ⊗ₜ[ℂ] e g) = (e g ⊗ₜ[ℂ] e g) * Jof s := by
    simp only [Jof, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hpg, hmg, one_mul, mul_one, e_r₂_comm]
  change Jof s * Δ₀ (e g) * Jof s = _
  rw [Δ₀_e, hJ, mul_assoc, Jof_mul_Jof hs, mul_one]

lemma Δof_e_anticomm {s : DihedralGroup 4} (hs : s * s = 1) {g : DihedralGroup 4}
    (hg : s * g = g * (s * r₂)) :
    Δof s hs (e g) = (e g * ePlus) ⊗ₜ[ℂ] e g + (e g * eMinus) ⊗ₜ[ℂ] (e g * e r₂) := by
  change Jof s * Δ₀ (e g) * Jof s = _
  rw [Δ₀_e]
  have hpg : pPlus s * e g = e g * ((1 / 2 : ℂ) • (1 + e s * e r₂)) := by
    simp only [pPlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, e_mul, hg]
  have hmg : pMinus s * e g = e g * ((1 / 2 : ℂ) • (1 - e s * e r₂)) := by
    simp only [pMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, e_mul, hg]
  have h1 : ((1 / 2 : ℂ) • ((1 : H) + e s * e r₂)) * pPlus s +
      ((1 / 2 : ℂ) • ((1 : H) - e s * e r₂)) * pMinus s = ePlus := by
    simp only [pPlus, pMinus, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
      one_mul, mul_one, ← smul_add, ePlus]
    have hsr : e s * e r₂ * e s = e r₂ := by
      rw [mul_assoc, e_r₂_comm, ← mul_assoc, e_mul, hs, e_one, one_mul]
    rw [hsr]
    have hsum : (1 : H) + e s * e r₂ + (e s + e r₂) + ((1 : H) - e s * e r₂ - (e s - e r₂)) =
        (2 : ℂ) • ((1 : H) + e r₂) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have h2 : ((1 / 2 : ℂ) • ((1 : H) + e s * e r₂)) * pMinus s +
      ((1 / 2 : ℂ) • ((1 : H) - e s * e r₂)) * pPlus s = eMinus := by
    simp only [pPlus, pMinus, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
      one_mul, mul_one, ← smul_add, eMinus]
    have hsr : e s * e r₂ * e s = e r₂ := by
      rw [mul_assoc, e_r₂_comm, ← mul_assoc, e_mul, hs, e_one, one_mul]
    rw [hsr]
    have hsum : (1 : H) + e s * e r₂ - (e s + e r₂) + ((1 : H) - e s * e r₂ + (e s - e r₂)) =
        (2 : ℂ) • ((1 : H) - e r₂) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have hJ : Jof s * (e g ⊗ₜ[ℂ] e g) * Jof s =
      (e g * (((1 / 2 : ℂ) • (1 + e s * e r₂)) * pPlus s +
        ((1 / 2 : ℂ) • (1 - e s * e r₂)) * pMinus s)) ⊗ₜ[ℂ] e g +
      (e g * (((1 / 2 : ℂ) • (1 + e s * e r₂)) * pMinus s +
        ((1 / 2 : ℂ) • (1 - e s * e r₂)) * pPlus s)) ⊗ₜ[ℂ] (e g * e r₂) := by
    simp only [Jof, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      hpg, hmg, one_mul, mul_one, mul_assoc, e_r₂_comm (e g), e_r₂_mul_e_r₂,
      TensorProduct.add_tmul]
    abel
  rw [hJ, h1, h2]

lemma Sof_e_comm {s : DihedralGroup 4} (hs : s * s = 1) {g : DihedralGroup 4}
    (hg : s * g = g * s) : Sof s (e g) = e g⁻¹ := by
  have hginv : s * g⁻¹ = g⁻¹ * s := by
    calc s * g⁻¹ = g⁻¹ * (g * s) * g⁻¹ := by simp
    _ = g⁻¹ * (s * g) * g⁻¹ := by rw [← hg]
    _ = g⁻¹ * s := by simp [mul_assoc]
  have hu : uof s * e g⁻¹ = e g⁻¹ * uof s := by
    simp only [uof, add_mul, mul_add, ePlus_comm, mul_assoc, e_mul, hginv]
    rw [← e_mul, ← mul_assoc, eMinus_comm (e g⁻¹), mul_assoc]
  change uof s * S₀ (e g) * uof s = _
  rw [S₀_e, hu, mul_assoc, uof_mul_uof hs, mul_one]

lemma Sof_e_anticomm {s : DihedralGroup 4} (hs : s * s = 1) {g : DihedralGroup 4}
    (hg : s * g = g * (s * r₂)) : Sof s (e g) = e g⁻¹ * e r₂ := by
  have hginv : s * g⁻¹ = g⁻¹ * (s * r₂) := by
    calc s * g⁻¹ = g⁻¹ * (g * s) * g⁻¹ := by simp
    _ = g⁻¹ * (g * (s * r₂) * r₂) * g⁻¹ := by rw [mul_assoc g (s * r₂), mul_assoc s r₂ r₂, r₂_mul_r₂, mul_one]
    _ = g⁻¹ * (s * g * r₂) * g⁻¹ := by rw [← hg]
    _ = g⁻¹ * (s * (r₂ * g)) * g⁻¹ := by rw [mul_assoc s g r₂, r₂_comm]
    _ = g⁻¹ * (s * r₂) := by simp [mul_assoc]
  have hu : uof s * e g⁻¹ = e g⁻¹ * (ePlus - eMinus * e s) := by
    simp only [uof, add_mul, mul_sub, ePlus_comm]
    have h1 : eMinus * e s * e g⁻¹ = -(e g⁻¹ * (eMinus * e s)) := by
      rw [mul_assoc, e_mul, hginv, ← e_mul, ← e_mul, ← mul_assoc, eMinus_comm,
        mul_assoc (e g⁻¹), ← mul_assoc eMinus, mul_assoc eMinus, ← e_r₂_comm (e s),
        ← mul_assoc eMinus, eMinus_mul_e_r₂, neg_mul, mul_neg]
    rw [h1, sub_eq_add_neg]
  have hprod : (ePlus - eMinus * e s) * uof s = e r₂ := by
    simp only [uof, sub_mul, mul_add, ePlus_mul_ePlus]
    have h1 : ePlus * (eMinus * e s) = 0 := by rw [← mul_assoc, ePlus_mul_eMinus, zero_mul]
    have h2 : eMinus * e s * ePlus = 0 := by
      rw [mul_assoc, ← ePlus_comm, ← mul_assoc, eMinus_mul_ePlus, zero_mul]
    have h3 : eMinus * e s * (eMinus * e s) = eMinus := by
      rw [mul_assoc, ← mul_assoc (e s), ← eMinus_comm (e s), ← mul_assoc,
        ← mul_assoc eMinus eMinus, eMinus_mul_eMinus, mul_assoc, e_mul, hs, e_one, mul_one]
    rw [h1, h2, h3, sub_zero, zero_sub, ← sub_eq_add_neg]
    simp only [ePlus, eMinus, ← smul_sub]
    have h4 : (1 : H) + e r₂ - (1 - e r₂) = (2 : ℂ) • e r₂ := by
      rw [two_smul]; abel
    rw [h4, smul_smul]
    norm_num
  change uof s * S₀ (e g) * uof s = _
  rw [S₀_e, hu, mul_assoc, hprod]

lemma Sof_mul_e_r₂ {s : DihedralGroup 4} (x : H) : Sof s (x * e r₂) = Sof s x * e r₂ := by
  change uof s * S₀ (x * e r₂) * uof s = uof s * S₀ x * uof s * e r₂
  have hS : S₀ (x * e r₂) = S₀ x * e r₂ := by
    have h : LinearMap.comp S₀ (LinearMap.mulRight ℂ (e r₂)) =
        LinearMap.comp (LinearMap.mulRight ℂ (e r₂)) S₀ := by
      apply linearMap_eq_of_e
      intro g
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, e_mul, S₀_e, mul_inv_rev,
        r₂_inv, r₂_comm]
    exact LinearMap.congr_fun h x
  rw [hS, ← mul_assoc (uof s) (S₀ x) (e r₂), mul_assoc (uof s * S₀ x) (e r₂) (uof s),
    e_r₂_comm (uof s), ← mul_assoc]

lemma Sof_mul_ePlus {s : DihedralGroup 4} (x : H) : Sof s (x * ePlus) = Sof s x * ePlus := by
  simp only [ePlus, mul_smul_comm, mul_add, mul_one, map_smul, map_add, Sof_mul_e_r₂]

lemma Sof_mul_eMinus {s : DihedralGroup 4} (x : H) : Sof s (x * eMinus) = Sof s x * eMinus := by
  simp only [eMinus, mul_smul_comm, mul_sub, mul_one, map_smul, map_sub, Sof_mul_e_r₂]

lemma isTwistedHopfAlgebra_of {s : DihedralGroup 4} (hs : s * s = 1)
    (hdich : ∀ g : DihedralGroup 4, s * g = g * s ∨ s * g = g * (s * r₂)) :
    IsTwistedHopfAlgebra (Jof s) (Jof s) (Δof s hs) (Sof s) := by
  refine ⟨Jof_mul_Jof hs, Jof_mul_Jof hs, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [rTensor_Δof hs, assoc_symm_lTensor_Δof hs]
    change Algebra.TensorProduct.includeLeftRingHom (Jof s) *
        LinearMap.rTensor H Δ₀.toLinearMap (Jof s * Δ₀ x * Jof s) *
        Algebra.TensorProduct.includeLeftRingHom (Jof s) =
      (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s * Δ₀ x * Jof s)) *
        (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s)
    rw [rTensor_Δ₀_mul, rTensor_Δ₀_mul, assoc_symm_lTensor_Δ₀_mul, assoc_symm_lTensor_Δ₀_mul]
    have hcoassoc : LinearMap.rTensor H Δ₀.toLinearMap (Δ₀ x) =
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Δ₀ x)) := by
      have h := congrArg (TensorProduct.assoc ℂ H H H).symm (Coalgebra.coassoc_apply (R := ℂ) x)
      rw [LinearEquiv.symm_apply_apply] at h
      exact h
    calc Algebra.TensorProduct.includeLeftRingHom (Jof s) *
          (LinearMap.rTensor H Δ₀.toLinearMap (Jof s) * LinearMap.rTensor H Δ₀.toLinearMap (Δ₀ x) *
            LinearMap.rTensor H Δ₀.toLinearMap (Jof s)) *
          Algebra.TensorProduct.includeLeftRingHom (Jof s)
        = (Algebra.TensorProduct.includeLeftRingHom (Jof s) * LinearMap.rTensor H Δ₀.toLinearMap (Jof s)) *
          LinearMap.rTensor H Δ₀.toLinearMap (Δ₀ x) *
          (LinearMap.rTensor H Δ₀.toLinearMap (Jof s) * Algebra.TensorProduct.includeLeftRingHom (Jof s)) := by
          simp only [mul_assoc]
      _ = ((TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
            (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s))) *
          (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Δ₀ x)) *
          ((TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) *
            (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s)) := by
          rw [Jof_cocycle hs, Jof_cocycle_comm hs, hcoassoc]
      _ = (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
            ((TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) *
              (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Δ₀ x)) *
              (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s))) *
            (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) := by
          rw [← mul_assoc ((TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) *
              (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) *
              (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Δ₀ x))),
            mul_assoc ((TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s)),
            mul_assoc ((TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s))]
  · intro x
    change TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (Jof s * Δ₀ x * Jof s)) = x
    rw [lid_rTensor_ε₀_mul, lid_rTensor_ε₀_mul, counit_left_Jof s, one_mul, mul_one]
    have h := Coalgebra.rTensor_counit_comul (R := ℂ) x
    change LinearMap.rTensor H ε₀ (Δ₀ x) = 1 ⊗ₜ[ℂ] x at h
    rw [h, TensorProduct.lid_tmul, one_smul]
  · intro x
    change TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (Jof s * Δ₀ x * Jof s)) = x
    rw [rid_lTensor_ε₀_mul, rid_lTensor_ε₀_mul, counit_right_Jof s, one_mul, mul_one]
    have h := Coalgebra.lTensor_counit_comul (R := ℂ) x
    change LinearMap.lTensor H ε₀ (Δ₀ x) = x ⊗ₜ[ℂ] 1 at h
    rw [h, TensorProduct.rid_tmul, one_smul]
  · intro x
    have hlin : (LinearMap.mul' ℂ H).comp ((LinearMap.rTensor H (Sof s)).comp (Δof s hs).toLinearMap) =
        (LinearMap.toSpanSingleton ℂ H (1 : H)).comp ε₀ := by
      apply linearMap_eq_of_e
      intro g
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.toSpanSingleton_apply,
        ε₀_e, one_smul]
      rcases hdich g with hg | hg
      · rw [Δof_e_comm hs hg, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          Sof_e_comm hs hg, e_mul, inv_mul_cancel, e_one]
      · rw [Δof_e_anticomm hs hg, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, Sof_mul_ePlus, Sof_mul_eMinus,
          Sof_e_anticomm hs hg]
        have h1 : e g⁻¹ * e r₂ * ePlus = e g⁻¹ * (ePlus * e r₂) := by
          rw [mul_assoc, ← ePlus_comm]
        have h2 : e g⁻¹ * e r₂ * eMinus = e g⁻¹ * (eMinus * e r₂) := by
          rw [mul_assoc, ← eMinus_comm]
        rw [h1, h2, ePlus_mul_e_r₂, eMinus_mul_e_r₂]
        have h3 : e g⁻¹ * ePlus * e g = ePlus * (e g⁻¹ * e g) := by
          rw [← ePlus_comm (e g⁻¹), mul_assoc]
        have h4 : e g⁻¹ * (-eMinus) * (e g * e r₂) = (-eMinus * e r₂) * (e g⁻¹ * e g) := by
          rw [mul_neg, neg_mul, ← eMinus_comm (e g⁻¹), mul_assoc, ← mul_assoc (e g⁻¹),
            ← e_r₂_comm (e g⁻¹ * e g), ← mul_assoc, neg_mul, ← neg_mul]
        rw [h3, h4, e_mul, inv_mul_cancel, e_one, mul_one, mul_one, neg_mul,
          eMinus_mul_e_r₂, neg_neg, ePlus_add_eMinus]
    simpa [LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hlin x
  · intro x
    have hlin : (LinearMap.mul' ℂ H).comp ((LinearMap.lTensor H (Sof s)).comp (Δof s hs).toLinearMap) =
        (LinearMap.toSpanSingleton ℂ H (1 : H)).comp ε₀ := by
      apply linearMap_eq_of_e
      intro g
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.toSpanSingleton_apply,
        ε₀_e, one_smul]
      rcases hdich g with hg | hg
      · rw [Δof_e_comm hs hg, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          Sof_e_comm hs hg, e_mul, mul_inv_cancel, e_one]
      · rw [Δof_e_anticomm hs hg, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, Sof_mul_e_r₂, Sof_e_anticomm hs hg]
        have h1 : e g * ePlus * (e g⁻¹ * e r₂) = ePlus * (e g * e g⁻¹) * e r₂ := by
          rw [← ePlus_comm (e g), mul_assoc ePlus, ← mul_assoc (e g), ← mul_assoc ePlus]
        have h2 : e g * eMinus * (e g⁻¹ * e r₂ * e r₂) = eMinus * (e g * e g⁻¹) * (e r₂ * e r₂) := by
          rw [← eMinus_comm (e g), mul_assoc eMinus, mul_assoc (e g⁻¹), ← mul_assoc (e g),
            ← mul_assoc eMinus]
        rw [h1, h2, e_mul, mul_inv_cancel, e_one, mul_one, e_r₂_mul_e_r₂, mul_one, mul_one,
          ePlus_mul_e_r₂, ePlus_add_eMinus]
    simpa [LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hlin x

-- Section 4: Monoidal fiber coherence

lemma act₂_tmul (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (a b : H) (u : U) (v : V) :
    act₂ U V φU φV (a ⊗ₜ[ℂ] b) (u ⊗ₜ[ℂ] v) = φU a u ⊗ₜ[ℂ] φV b v := by
  simp [act₂, actLeft, actRight, Module.End.mul_apply]

lemma isMonoidalFiberCoherence_of {s : DihedralGroup 4} (hs : s * s = 1) :
    IsMonoidalFiberCoherence (Jof s) (Δof s hs) := by
  intro U V W _ _ _ _ _ _ φU φV φW
  refine ⟨?_, ?_, ?_⟩
  · have h1 : act₂ U V φU φV (Jof s) * act₂ U V φU φV (Jof s) = 1 := by
      rw [← map_mul, Jof_mul_Jof hs, map_one]
    exact ⟨⟨act₂ U V φU φV (Jof s), act₂ U V φU φV (Jof s), h1, h1⟩, rfl⟩
  · intro h x
    change (act₂ U V φU φV (Jof s) * act₂ U V φU φV (Δof s hs h)) x =
      (act₂ U V φU φV (Δ₀ h) * act₂ U V φU φV (Jof s)) x
    rw [← map_mul, ← map_mul]
    congr 2
    change Jof s * (Jof s * Δ₀ h * Jof s) = Δ₀ h * Jof s
    rw [← mul_assoc, ← mul_assoc, Jof_mul_Jof hs, one_mul]
  · let act3Left : H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
      { toFun := fun z => LinearMap.rTensor W (act₂ U V φU φV z)
        map_one' := by ext u v w; simp
        map_mul' := fun x y => by ext u v w; simp [Module.End.mul_apply]
        map_zero' := by ext u v w; simp
        map_add' := fun x y => by ext u v w; simp
        commutes' := fun c => by ext u v w; simp [Algebra.algebraMap_eq_smul_one] }
    let act3Right : H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] (V ⊗[ℂ] W)) :=
      { toFun := fun z => LinearMap.lTensor U (act₂ V W φV φW z)
        map_one' := by ext u v w; simp
        map_mul' := fun x y => by ext u v w; simp [Module.End.mul_apply]
        map_zero' := by ext u v w; simp
        map_add' := fun x y => by ext u v w; simp
        commutes' := fun c => by ext u v w; simp [Algebra.algebraMap_eq_smul_one] }
    let act3L : (H ⊗[ℂ] H) ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
      Algebra.TensorProduct.lift act3Left (actRight (U ⊗[ℂ] V) W φW)
        (fun a b => by ext u v w; simp [act3Left, actRight, Module.End.mul_apply])
    let act3R : H ⊗[ℂ] (H ⊗[ℂ] H) →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] (V ⊗[ℂ] W)) :=
      Algebra.TensorProduct.lift (actLeft U (V ⊗[ℂ] W) φU) act3Right
        (fun a b => by ext u v w; simp [act3Right, actLeft, Module.End.mul_apply])
    have hL1 : act₂ (U ⊗[ℂ] V) W (tensorRep U V φU φV) φW (Jof s) =
        act3L (LinearMap.rTensor H Δ₀.toLinearMap (Jof s)) := by
      have h : ∀ z : H ⊗[ℂ] H, act₂ (U ⊗[ℂ] V) W (tensorRep U V φU φV) φW z =
          act3L (LinearMap.rTensor H Δ₀.toLinearMap z) := by
        intro z
        refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
        · ext u v w
          simp [act₂, act3L, act3Left, actLeft, actRight, tensorRep, Module.End.mul_apply]
        · simp [map_add, hx, hy]
      exact h (Jof s)
    have hL2 : LinearMap.rTensor W (act₂ U V φU φV (Jof s)) =
        act3L (Algebra.TensorProduct.includeLeftRingHom (Jof s)) := by
      have h : ∀ z : H ⊗[ℂ] H, LinearMap.rTensor W (act₂ U V φU φV z) =
          act3L (Algebra.TensorProduct.includeLeftRingHom z) := by
        intro z
        refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
        · ext u v w
          simp [act₂, act3L, act3Left, actLeft, actRight, Module.End.mul_apply]
        · simp [map_add, hx, hy]
      exact h (Jof s)
    have hR1 : act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) (Jof s) =
        act3R (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) := by
      have h : ∀ z : H ⊗[ℂ] H, act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) z =
          act3R (LinearMap.lTensor H Δ₀.toLinearMap z) := by
        intro z
        refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
        · ext u v w
          simp [act₂, act3R, act3Right, actLeft, actRight, tensorRep, Module.End.mul_apply]
        · simp [map_add, hx, hy]
      exact h (Jof s)
    have hR2 : LinearMap.lTensor U (act₂ V W φV φW (Jof s)) =
        act3R (1 ⊗ₜ[ℂ] Jof s) := by
      have h : ∀ z : H ⊗[ℂ] H, LinearMap.lTensor U (act₂ V W φV φW z) =
          act3R (1 ⊗ₜ[ℂ] z) := by
        intro z
        refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
        · ext u v w
          simp [act₂, act3R, act3Right, actLeft, actRight, Module.End.mul_apply]
        · simp [TensorProduct.tmul_add, map_add, hx, hy]
      exact h (Jof s)
    have hinter : ∀ t : H ⊗[ℂ] (H ⊗[ℂ] H),
        (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ act3L ((TensorProduct.assoc ℂ H H H).symm t) =
          act3R t ∘ₗ (TensorProduct.assoc ℂ U V W).toLinearMap := by
      intro t
      refine TensorProduct.induction_on t (by simp) (fun a bc => ?_) (fun x y hx hy => ?_)
      · refine TensorProduct.induction_on bc (by simp) (fun b c => ?_) (fun x y hx hy => ?_)
        · ext u v w
          simp [act3L, act3R, act3Left, act3Right, actLeft, actRight, act₂_tmul, Module.End.mul_apply]
        · simp [TensorProduct.tmul_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
      · simp [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    rw [hL1, hL2, hR1, hR2]
    change (TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ
        (act3L (LinearMap.rTensor H Δ₀.toLinearMap (Jof s)) *
          act3L (Algebra.TensorProduct.includeLeftRingHom (Jof s))) =
      (act3R (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) * act3R (1 ⊗ₜ[ℂ] Jof s)) ∘ₗ
        (TensorProduct.assoc ℂ U V W).toLinearMap
    rw [← map_mul, ← map_mul, Jof_cocycle_comm hs]
    have hmul : (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap (Jof s)) *
        (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] Jof s) =
      (TensorProduct.assoc ℂ H H H).symm
        (LinearMap.lTensor H Δ₀.toLinearMap (Jof s) * (1 ⊗ₜ[ℂ] Jof s)) := by
      change (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm _ *
          (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm _ =
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm _
      rw [← map_mul]
    rw [hmul, hinter]

-- Section 5: Non-gauge-equivalence

noncomputable abbrev swapH : H ⊗[ℂ] H ≃ₐ[ℂ] H ⊗[ℂ] H :=
  Algebra.TensorProduct.comm ℂ H H

lemma swapH_Δ₀ (x : H) : swapH (Δ₀ x) = Δ₀ x := by
  have h : (swapH.toAlgHom.comp Δ₀) = Δ₀ := by
    apply algHom_eq_of_e
    intro g
    simp
  exact AlgHom.congr_fun h x

noncomputable def coeffPair (g₁ g₂ : DihedralGroup 4) : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun (a b : H) => a.coeff g₁ * b.coeff g₂)
    (fun a₁ a₂ b => by simp [add_mul])
    (fun c a b => by simp [mul_assoc])
    (fun a b₁ b₂ => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm]))

lemma coeffPair_tmul (g₁ g₂ : DihedralGroup 4) (a b : H) :
    coeffPair g₁ g₂ (a ⊗ₜ[ℂ] b) = a.coeff g₁ * b.coeff g₂ := rfl

lemma not_gaugeEquiv_one_Jof {s : DihedralGroup 4} (hs1 : s ≠ 1) (hs2 : s ≠ r₂) :
    ¬ GaugeEquiv (1 ⊗ₜ[ℂ] (1 : H)) (Jof s) := by
  rintro ⟨v, hv⟩
  have hswap : swapH (Jof s) = Jof s := by
    calc swapH (Jof s)
        = swapH (((v : H) ⊗ₜ[ℂ] (v : H)) * (1 ⊗ₜ[ℂ] (1 : H)) * Δ₀ (↑v⁻¹ : H)) := by rw [hv]
      _ = swapH ((v : H) ⊗ₜ[ℂ] (v : H)) * swapH (1 ⊗ₜ[ℂ] (1 : H)) * swapH (Δ₀ (↑v⁻¹ : H)) := by
          rw [map_mul, map_mul]
      _ = ((v : H) ⊗ₜ[ℂ] (v : H)) * (1 ⊗ₜ[ℂ] (1 : H)) * Δ₀ (↑v⁻¹ : H) := by
          rw [swapH_Δ₀]; simp [swapH]
      _ = Jof s := hv.symm
  have hc := congrArg (coeffPair s 1) hswap
  have h1 : coeffPair s 1 (Jof s) = (1 / 2 : ℂ) := by
    simp only [Jof, pPlus, pMinus, map_add, coeffPair_tmul, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.sub_apply, ← e_one, e, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg hs1.symm, if_neg r₂_ne_one]
    norm_num
  have h2 : coeffPair s 1 (swapH (Jof s)) = 0 := by
    simp only [Jof, map_add, swapH, Algebra.TensorProduct.comm_tmul, coeffPair_tmul,
      ← e_one, e, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg hs1.symm, if_neg hs2.symm, zero_mul, add_zero]
  rw [h1, h2] at hc
  norm_num at hc

def chiBool : DihedralGroup 4 → Bool
  | DihedralGroup.r i => decide (i.val % 2 = 1)
  | DihedralGroup.sr i => decide (i.val % 2 = 1)

lemma chiBool_mul (g h : DihedralGroup 4) :
    chiBool (g * h) = xor (chiBool g) (chiBool h) := by
  rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> decide

def chiVal (g : DihedralGroup 4) : ℂ := if chiBool g then -1 else 1

def chiGrp : DihedralGroup 4 →* ℂ where
  toFun := chiVal
  map_one' := by
    have h : chiBool 1 = false := by decide
    simp [chiVal, h]
  map_mul' g h := by
    simp only [chiVal, chiBool_mul]
    cases chiBool g <;> cases chiBool h <;> simp

noncomputable def chi : H →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ (DihedralGroup 4) chiGrp

lemma chi_e (g : DihedralGroup 4) : chi (e g) = chiVal g := by
  simp [chi, e, chiGrp]

lemma chi_s₀ : chi (e s₀) = 1 := by
  have h : chiBool s₀ = false := by decide
  simp [chi_e, chiVal, h]

lemma chi_s₁ : chi (e s₁) = -1 := by
  have h : chiBool s₁ = true := by decide
  simp [chi_e, chiVal, h]

lemma chi_r₂ : chi (e r₂) = 1 := by
  have h : chiBool r₂ = false := by decide
  simp [chi_e, chiVal, h]

noncomputable def chiLeft : H ⊗[ℂ] H →ₐ[ℂ] H :=
  (Algebra.TensorProduct.lid ℂ H).toAlgHom.comp (Algebra.TensorProduct.map chi (AlgHom.id ℂ H))

lemma chiLeft_tmul (a b : H) : chiLeft (a ⊗ₜ[ℂ] b) = chi a • b := by
  simp [chiLeft]

lemma not_gaugeEquiv_J₁_J₂ : ¬ GaugeEquiv J₁ J₂ := by
  rintro ⟨v, hv⟩
  have hswapJ2 : swapH J₂ = ((v : H) ⊗ₜ[ℂ] (v : H)) * swapH J₁ * Δ₀ (↑v⁻¹ : H) := by
    calc swapH J₂
        = swapH (((v : H) ⊗ₜ[ℂ] (v : H)) * J₁ * Δ₀ (↑v⁻¹ : H)) := by rw [hv]
      _ = swapH ((v : H) ⊗ₜ[ℂ] (v : H)) * swapH J₁ * swapH (Δ₀ (↑v⁻¹ : H)) := by
          rw [map_mul, map_mul]
      _ = ((v : H) ⊗ₜ[ℂ] (v : H)) * swapH J₁ * Δ₀ (↑v⁻¹ : H) := by
          rw [swapH_Δ₀]; simp [swapH]
  have hJ1_sq : J₁ * J₁ = 1 := Jof_mul_Jof s₀_mul_s₀
  have hJ2_sq : J₂ * J₂ = 1 := Jof_mul_Jof s₁_mul_s₁
  have hsJ1_sq : swapH J₁ * swapH J₁ = 1 := by rw [← map_mul, hJ1_sq, map_one]
  have hsJ2_sq : swapH J₂ * swapH J₂ = 1 := by rw [← map_mul, hJ2_sq, map_one]
  have hv_inv : ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) * ((v : H) ⊗ₜ[ℂ] (v : H)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul]; rfl
  have hΔ_inv : Δ₀ (↑v⁻¹ : H) * Δ₀ (v : H) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hswapJ2_inv : swapH J₂ = Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
    have hmul : (Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H))) * swapH J₂ = 1 := by
      rw [hswapJ2]
      calc Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) *
            (((v : H) ⊗ₜ[ℂ] (v : H)) * swapH J₁ * Δ₀ (↑v⁻¹ : H))
          = Δ₀ (v : H) * swapH J₁ *
              ((((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) * ((v : H) ⊗ₜ[ℂ] (v : H))) * swapH J₁) *
              Δ₀ (↑v⁻¹ : H) := by simp only [mul_assoc]
        _ = Δ₀ (v : H) * (swapH J₁ * swapH J₁) * Δ₀ (↑v⁻¹ : H) := by
            rw [hv_inv, one_mul]; simp only [mul_assoc]
        _ = Δ₀ (v : H) * Δ₀ (↑v⁻¹ : H) := by rw [hsJ1_sq, mul_one]
        _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    calc swapH J₂ = 1 * swapH J₂ := (one_mul _).symm
      _ = (Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H))) * swapH J₂ * swapH J₂ := by
          rw [hmul]
      _ = Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
          rw [mul_assoc, hsJ2_sq, mul_one]
  have hR : J₂ * swapH J₂ =
      ((v : H) ⊗ₜ[ℂ] (v : H)) * (J₁ * swapH J₁) * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by
    rw [hswapJ2_inv, hv]
    calc ((v : H) ⊗ₜ[ℂ] (v : H)) * J₁ * Δ₀ (↑v⁻¹ : H) *
          (Δ₀ (v : H) * swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)))
        = ((v : H) ⊗ₜ[ℂ] (v : H)) * J₁ * (Δ₀ (↑v⁻¹ : H) * Δ₀ (v : H)) *
          swapH J₁ * ((↑v⁻¹ : H) ⊗ₜ[ℂ] (↑v⁻¹ : H)) := by simp only [mul_assoc]
      _ = _ := by rw [hΔ_inv, mul_one]; simp only [mul_assoc]
  have hF := congrArg chiLeft hR
  have hFJ1 : chiLeft J₁ = 1 := by
    simp only [J₁_eq, Jof, pPlus, pMinus, map_add, chiLeft_tmul, map_smul, map_sub,
      map_one, chi_s₀]
    norm_num
  have hFsJ1 : chiLeft (swapH J₁) = 1 := by
    simp only [J₁_eq, Jof, map_add, swapH, Algebra.TensorProduct.comm_tmul, chiLeft_tmul,
      map_one, chi_r₂, one_smul, pPlus_add_pMinus]
  have hFJ2 : chiLeft J₂ = e r₂ := by
    simp only [J₂_eq, Jof, pPlus, pMinus, map_add, chiLeft_tmul, map_smul, map_sub,
      map_one, chi_s₁]
    norm_num
  have hFsJ2 : chiLeft (swapH J₂) = 1 := by
    simp only [J₂_eq, Jof, map_add, swapH, Algebra.TensorProduct.comm_tmul, chiLeft_tmul,
      map_one, chi_r₂, one_smul, pPlus_add_pMinus]
  simp only [map_mul, hFJ1, hFsJ1, hFJ2, hFsJ2, mul_one, chiLeft_tmul,
    smul_mul_smul_comm] at hF
  rw [← map_mul chi, Units.mul_inv, map_one, one_smul] at hF
  have hcoeff := congrArg (fun x : H => x.coeff r₂) hF
  simp only [← e_one, e, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_neg r₂_ne_one.symm] at hcoeff
  norm_num at hcoeff

-- Section 6: Pairwise distinct coproducts

lemma Δof_ne_Δ₀ {s : DihedralGroup 4} (hs : s * s = 1)
    (hr : s * DihedralGroup.r 1 = DihedralGroup.r 1 * (s * r₂)) :
    Δof s hs ≠ Δ₀ := by
  intro h
  have heq := congrArg (fun f : H →ₐ[ℂ] H ⊗[ℂ] H =>
    coeffPair (DihedralGroup.r 1) (DihedralGroup.r 1) (f (e (DihedralGroup.r 1)))) h
  rw [Δof_e_anticomm hs hr, Δ₀_e] at heq
  have hne : DihedralGroup.r (1 : ZMod 4) * r₂ ≠ DihedralGroup.r 1 := by decide
  simp only [map_add, coeffPair_tmul, ePlus, eMinus, mul_smul_comm, mul_add, mul_sub,
    mul_one, e_mul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, e, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg hne] at heq
  norm_num at heq

lemma Δ₁_ne_Δ₂ : Δof s₀ s₀_mul_s₀ ≠ Δof s₁ s₁_mul_s₁ := by
  intro h
  have heq := congrArg (fun f : H →ₐ[ℂ] H ⊗[ℂ] H => coeffPair s₁ s₁ (f (e s₁))) h
  have h1 : s₀ * s₁ = s₁ * (s₀ * r₂) := by decide
  have h2 : s₁ * s₁ = s₁ * s₁ := rfl
  rw [Δof_e_anticomm s₀_mul_s₀ h1, Δof_e_comm s₁_mul_s₁ h2] at heq
  have hne : s₁ * r₂ ≠ s₁ := by decide
  simp only [map_add, coeffPair_tmul, ePlus, eMinus, mul_smul_comm, mul_add, mul_sub,
    mul_one, e_mul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, e, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg hne] at heq
  norm_num at heq

-- Section 7: Abstract Hopf algebra isomorphisms to base

noncomputable def zElt : H := ePlus + Complex.I • eMinus
noncomputable def zInvElt : H := ePlus - Complex.I • eMinus

lemma zElt_comm (x : H) : zElt * x = x * zElt := by
  simp only [zElt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ePlus_comm, eMinus_comm]

lemma zInvElt_comm (x : H) : zInvElt * x = x * zInvElt := by
  simp only [zInvElt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ePlus_comm, eMinus_comm]

lemma zElt_mul_zElt : zElt * zElt = e r₂ := by
  simp only [zElt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    ePlus_mul_ePlus, eMinus_mul_eMinus, ePlus_mul_eMinus, eMinus_mul_ePlus,
    smul_zero, add_zero, zero_add, Complex.I_mul_I, neg_smul, one_smul]
  simp only [ePlus, eMinus, ← smul_neg, ← smul_add]
  have h : (1 : H) + e r₂ + -(1 - e r₂) = (2 : ℂ) • e r₂ := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma zInvElt_mul_zInvElt : zInvElt * zInvElt = e r₂ := by
  simp only [zInvElt, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    ePlus_mul_ePlus, eMinus_mul_eMinus, ePlus_mul_eMinus, eMinus_mul_ePlus,
    smul_zero, sub_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  simp only [ePlus, eMinus, ← smul_neg, ← smul_add]
  have h : (1 : H) + e r₂ + -(1 - e r₂) = (2 : ℂ) • e r₂ := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma zElt_mul_zInvElt : zElt * zInvElt = 1 := by
  simp only [zElt, zInvElt, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    ePlus_mul_ePlus, eMinus_mul_eMinus, ePlus_mul_eMinus, eMinus_mul_ePlus,
    smul_zero, add_zero, zero_add, Complex.I_mul_I, neg_smul, one_smul,
    sub_neg_eq_add, ePlus_add_eMinus]

lemma zInvElt_mul_zElt : zInvElt * zElt = 1 := by
  rw [zInvElt_comm, zElt_mul_zInvElt]

lemma ε₀_zElt : ε₀ zElt = 1 := by
  simp only [zElt, map_add, map_smul]
  rw [show ε₀ ePlus = 1 from ε₀_pPlus r₂, show ε₀ eMinus = 0 from ε₀_pMinus r₂]
  simp

lemma Δ₀_zElt_mul :
    Δ₀ zElt * (ePlus ⊗ₜ[ℂ] (1 : H) + eMinus ⊗ₜ[ℂ] e r₂) = zElt ⊗ₜ[ℂ] zElt := by
  have hΔ : Δ₀ zElt = (ePlus ⊗ₜ[ℂ] ePlus + eMinus ⊗ₜ[ℂ] eMinus) +
      Complex.I • (ePlus ⊗ₜ[ℂ] eMinus + eMinus ⊗ₜ[ℂ] ePlus) := by
    simp only [zElt, map_add, map_smul]
    rw [show Δ₀ ePlus = ePlus ⊗ₜ[ℂ] ePlus + eMinus ⊗ₜ[ℂ] eMinus from Δ₀_pPlus r₂,
      show Δ₀ eMinus = ePlus ⊗ₜ[ℂ] eMinus + eMinus ⊗ₜ[ℂ] ePlus from Δ₀_pMinus r₂]
  rw [hΔ]
  simp only [add_mul, mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    ePlus_mul_ePlus, eMinus_mul_eMinus, ePlus_mul_eMinus, eMinus_mul_ePlus,
    mul_one, ePlus_mul_e_r₂, eMinus_mul_e_r₂, TensorProduct.zero_tmul,
    add_zero, zero_add, TensorProduct.tmul_neg]
  simp only [zElt, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, smul_add,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

def isOddD4 : DihedralGroup 4 → Bool
  | DihedralGroup.r i => decide (i.val % 2 = 1)
  | DihedralGroup.sr i => decide (i.val % 2 = 1)

def swapOddD4 : DihedralGroup 4 → DihedralGroup 4
  | DihedralGroup.r i => if i.val % 2 = 1 then DihedralGroup.sr i else DihedralGroup.r i
  | DihedralGroup.sr i => if i.val % 2 = 1 then DihedralGroup.r i else DihedralGroup.sr i

lemma isOddD4_mul (g h : DihedralGroup 4) :
    isOddD4 (g * h) = xor (isOddD4 g) (isOddD4 h) := by
  rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> decide

lemma swapOddD4_mul (g h : DihedralGroup 4) :
    swapOddD4 (g * h) =
      (if isOddD4 g && isOddD4 h then r₂ else 1) * (swapOddD4 g * swapOddD4 h) := by
  rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> decide

lemma isOddD4_swapOddD4 (g : DihedralGroup 4) : isOddD4 (swapOddD4 g) = isOddD4 g := by
  rcases g with i | i <;> fin_cases i <;> decide

lemma swapOddD4_swapOddD4 (g : DihedralGroup 4) : swapOddD4 (swapOddD4 g) = g := by
  rcases g with i | i <;> fin_cases i <;> decide

lemma swapOddD4_even_comm (g : DihedralGroup 4) (hg : isOddD4 g = false) :
    s₀ * swapOddD4 g = swapOddD4 g * s₀ := by
  rcases g with i | i <;> fin_cases i <;> revert hg <;> decide

lemma swapOddD4_odd_anticomm (g : DihedralGroup 4) (hg : isOddD4 g = true) :
    s₀ * swapOddD4 g = swapOddD4 g * (s₀ * r₂) := by
  rcases g with i | i <;> fin_cases i <;> revert hg <;> decide

noncomputable def φ₁Grp : DihedralGroup 4 →* H where
  toFun g := (if isOddD4 g then zElt else 1) * e (swapOddD4 g)
  map_one' := by
    have h1 : isOddD4 1 = false := by decide
    have h2 : swapOddD4 1 = 1 := by decide
    simp [h1, h2, e_one]
  map_mul' g h := by
    rw [isOddD4_mul, swapOddD4_mul]
    cases hg : isOddD4 g <;> cases hh : isOddD4 h
    · simp
    · simp only [Bool.false_eq_true, Bool.false_and, Bool.false_xor, ↓reduceIte, one_mul]
      rw [← mul_assoc, ← zElt_comm, mul_assoc, e_mul]
    · simp only [Bool.false_eq_true, Bool.and_false, Bool.xor_false, ↓reduceIte, one_mul,
        mul_assoc, e_mul]
    · simp only [Bool.and_self, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [mul_assoc zElt, ← mul_assoc (e (swapOddD4 g)), ← zElt_comm (e (swapOddD4 g)),
        ← mul_assoc zElt, ← mul_assoc zElt, zElt_mul_zElt, mul_assoc, e_mul, e_mul]

noncomputable def ψ₁Grp : DihedralGroup 4 →* H where
  toFun g := (if isOddD4 g then zInvElt else 1) * e (swapOddD4 g)
  map_one' := by
    have h1 : isOddD4 1 = false := by decide
    have h2 : swapOddD4 1 = 1 := by decide
    simp [h1, h2, e_one]
  map_mul' g h := by
    rw [isOddD4_mul, swapOddD4_mul]
    cases hg : isOddD4 g <;> cases hh : isOddD4 h
    · simp
    · simp only [Bool.false_eq_true, Bool.false_and, Bool.false_xor, ↓reduceIte, one_mul]
      rw [← mul_assoc, ← zInvElt_comm, mul_assoc, e_mul]
    · simp only [Bool.false_eq_true, Bool.and_false, Bool.xor_false, ↓reduceIte, one_mul,
        mul_assoc, e_mul]
    · simp only [Bool.and_self, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [mul_assoc zInvElt, ← mul_assoc (e (swapOddD4 g)), ← zInvElt_comm (e (swapOddD4 g)),
        ← mul_assoc zInvElt, ← mul_assoc zInvElt, zInvElt_mul_zInvElt, mul_assoc, e_mul, e_mul]

noncomputable def φ₁Alg : H →ₐ[ℂ] H := MonoidAlgebra.lift ℂ H (DihedralGroup 4) φ₁Grp
noncomputable def ψ₁Alg : H →ₐ[ℂ] H := MonoidAlgebra.lift ℂ H (DihedralGroup 4) ψ₁Grp

lemma φ₁Alg_e (g : DihedralGroup 4) :
    φ₁Alg (e g) = (if isOddD4 g then zElt else 1) * e (swapOddD4 g) := by
  simp [φ₁Alg, e, φ₁Grp]

lemma ψ₁Alg_e (g : DihedralGroup 4) :
    ψ₁Alg (e g) = (if isOddD4 g then zInvElt else 1) * e (swapOddD4 g) := by
  simp [ψ₁Alg, e, ψ₁Grp]

lemma φ₁Alg_e_r₂ : φ₁Alg (e r₂) = e r₂ := by
  rw [φ₁Alg_e]
  have h1 : isOddD4 r₂ = false := by decide
  have h2 : swapOddD4 r₂ = r₂ := by decide
  simp [h1, h2]

lemma ψ₁Alg_e_r₂ : ψ₁Alg (e r₂) = e r₂ := by
  rw [ψ₁Alg_e]
  have h1 : isOddD4 r₂ = false := by decide
  have h2 : swapOddD4 r₂ = r₂ := by decide
  simp [h1, h2]

lemma φ₁Alg_zInvElt : φ₁Alg zInvElt = zInvElt := by
  simp only [zInvElt, ePlus, eMinus, map_add, map_sub, map_smul, map_one, φ₁Alg_e_r₂]

lemma ψ₁Alg_zElt : ψ₁Alg zElt = zElt := by
  simp only [zElt, ePlus, eMinus, map_add, map_sub, map_smul, map_one, ψ₁Alg_e_r₂]

noncomputable def φ₁ : H ≃ₐ[ℂ] H :=
  AlgEquiv.ofAlgHom φ₁Alg ψ₁Alg
    (by
      apply algHom_eq_of_e
      intro g
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ₁Alg_e]
      cases hg : isOddD4 g
      · simp [φ₁Alg_e, isOddD4_swapOddD4, hg, swapOddD4_swapOddD4]
      · simp [map_mul, φ₁Alg_zInvElt, φ₁Alg_e, isOddD4_swapOddD4, hg,
          swapOddD4_swapOddD4, ← mul_assoc, zInvElt_mul_zElt])
    (by
      apply algHom_eq_of_e
      intro g
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁Alg_e]
      cases hg : isOddD4 g
      · simp [ψ₁Alg_e, isOddD4_swapOddD4, hg, swapOddD4_swapOddD4]
      · simp [map_mul, ψ₁Alg_zElt, ψ₁Alg_e, isOddD4_swapOddD4, hg,
          swapOddD4_swapOddD4, ← mul_assoc, zElt_mul_zInvElt])

lemma isHopfAlgebraIsoToBase_Δ₁ :
    IsHopfAlgebraIsoToBase (Δof s₀ s₀_mul_s₀) (Sof s₀) := by
  refine ⟨φ₁, ?_, ?_, ?_⟩
  · have h : (Algebra.TensorProduct.map φ₁.toAlgHom φ₁.toAlgHom).comp Δ₀ =
        (Δof s₀ s₀_mul_s₀).comp φ₁.toAlgHom := by
      apply algHom_eq_of_e
      intro g
      simp only [AlgHom.comp_apply, Δ₀_e, Algebra.TensorProduct.map_tmul]
      change φ₁Alg (e g) ⊗ₜ[ℂ] φ₁Alg (e g) = Δof s₀ s₀_mul_s₀ (φ₁Alg (e g))
      rw [φ₁Alg_e]
      cases hg : isOddD4 g
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [Δof_e_comm s₀_mul_s₀ (swapOddD4_even_comm g hg)]
      · simp only [↓reduceIte, map_mul]
        have hΔz : Δof s₀ s₀_mul_s₀ zElt = Δ₀ zElt := by
          have hr : Δof s₀ s₀_mul_s₀ (e r₂) = e r₂ ⊗ₜ[ℂ] e r₂ :=
            Δof_e_comm s₀_mul_s₀ (r₂_comm s₀).symm
          simp only [zElt, ePlus, eMinus, map_add, map_sub, map_smul, map_one, hr, Δ₀_e]
        rw [hΔz, Δof_e_anticomm s₀_mul_s₀ (swapOddD4_odd_anticomm g hg)]
        have hfac : (e (swapOddD4 g) * ePlus) ⊗ₜ[ℂ] e (swapOddD4 g) +
            (e (swapOddD4 g) * eMinus) ⊗ₜ[ℂ] (e (swapOddD4 g) * e r₂) =
            (ePlus ⊗ₜ[ℂ] (1 : H) + eMinus ⊗ₜ[ℂ] e r₂) * (e (swapOddD4 g) ⊗ₜ[ℂ] e (swapOddD4 g)) := by
          simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, ePlus_comm, eMinus_comm,
            one_mul, e_r₂_comm]
        rw [hfac, ← mul_assoc, Δ₀_zElt_mul, Algebra.TensorProduct.tmul_mul_tmul]
    intro x
    exact AlgHom.congr_fun h x
  · have h : ε₀.comp φ₁.toAlgHom.toLinearMap = ε₀ := by
      apply linearMap_eq_of_e
      intro g
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      change ε₀ (φ₁Alg (e g)) = ε₀ (e g)
      rw [φ₁Alg_e, ε₀_e]
      cases hg : isOddD4 g
      · simp
      · have hεmul : ∀ a b : H, ε₀ (a * b) = ε₀ a * ε₀ b :=
          fun a b => map_mul (Bialgebra.counitAlgHom ℂ H) a b
        simp [hεmul, ε₀_zElt]
    intro x
    exact LinearMap.congr_fun h x
  · have h : φ₁.toAlgHom.toLinearMap.comp S₀ = (Sof s₀).comp φ₁.toAlgHom.toLinearMap := by
      apply linearMap_eq_of_e
      intro g
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, S₀_e]
      have hH := isTwistedHopfAlgebra_of s₀_mul_s₀ reflection_dichotomy_s₀
      have hΔg : Δof s₀ s₀_mul_s₀ (φ₁ (e g)) = φ₁ (e g) ⊗ₜ[ℂ] φ₁ (e g) := by
        have h1 := (by
          have hh : (Algebra.TensorProduct.map φ₁.toAlgHom φ₁.toAlgHom).comp Δ₀ =
              (Δof s₀ s₀_mul_s₀).comp φ₁.toAlgHom := by
            apply algHom_eq_of_e
            intro k
            simp only [AlgHom.comp_apply, Δ₀_e, Algebra.TensorProduct.map_tmul]
            change φ₁Alg (e k) ⊗ₜ[ℂ] φ₁Alg (e k) = Δof s₀ s₀_mul_s₀ (φ₁Alg (e k))
            rw [φ₁Alg_e]
            cases hk : isOddD4 k
            · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              rw [Δof_e_comm s₀_mul_s₀ (swapOddD4_even_comm k hk)]
            · simp only [↓reduceIte, map_mul]
              have hΔz : Δof s₀ s₀_mul_s₀ zElt = Δ₀ zElt := by
                have hr : Δof s₀ s₀_mul_s₀ (e r₂) = e r₂ ⊗ₜ[ℂ] e r₂ :=
                  Δof_e_comm s₀_mul_s₀ (r₂_comm s₀).symm
                simp only [zElt, ePlus, eMinus, map_add, map_sub, map_smul, map_one, hr, Δ₀_e]
              rw [hΔz, Δof_e_anticomm s₀_mul_s₀ (swapOddD4_odd_anticomm k hk)]
              have hfac : (e (swapOddD4 k) * ePlus) ⊗ₜ[ℂ] e (swapOddD4 k) +
                  (e (swapOddD4 k) * eMinus) ⊗ₜ[ℂ] (e (swapOddD4 k) * e r₂) =
                  (ePlus ⊗ₜ[ℂ] (1 : H) + eMinus ⊗ₜ[ℂ] e r₂) * (e (swapOddD4 k) ⊗ₜ[ℂ] e (swapOddD4 k)) := by
                simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, ePlus_comm, eMinus_comm,
                  one_mul, e_r₂_comm]
              rw [hfac, ← mul_assoc, Δ₀_zElt_mul, Algebra.TensorProduct.tmul_mul_tmul]
          exact AlgHom.congr_fun hh (e g))
        simpa [Δ₀_e] using h1.symm
      have hεg : ε₀ (φ₁ (e g)) = 1 := by
        change ε₀ (φ₁Alg (e g)) = 1
        rw [φ₁Alg_e]
        cases hg : isOddD4 g
        · simp
        · have hεmul : ∀ a b : H, ε₀ (a * b) = ε₀ a * ε₀ b :=
            fun a b => map_mul (Bialgebra.counitAlgHom ℂ H) a b
          simp [hεmul, ε₀_zElt]
      have hant := hH.2.2.2.2.2.2.1 (φ₁ (e g))
      rw [hΔg, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hεg, one_smul] at hant
      have hmul : φ₁ (e g) * φ₁ (e g⁻¹) = 1 := by
        rw [← map_mul, e_mul, mul_inv_cancel, e_one, map_one]
      calc φ₁ (e g⁻¹) = 1 * φ₁ (e g⁻¹) := (one_mul _).symm
        _ = (Sof s₀ (φ₁ (e g)) * φ₁ (e g)) * φ₁ (e g⁻¹) := by rw [hant]
        _ = Sof s₀ (φ₁ (e g)) * (φ₁ (e g) * φ₁ (e g⁻¹)) := by rw [mul_assoc]
        _ = Sof s₀ (φ₁ (e g)) := by rw [hmul, mul_one]
    intro x
    exact LinearMap.congr_fun h x

-- Outer automorphism transferring Δ₁, S₁ to Δ₂, S₂

def alphaD4 : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i + 1)
  invFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i - 1)
  left_inv g := by rcases g with i | i <;> simp
  right_inv g := by rcases g with i | i <;> simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> decide

noncomputable def alphaGrp : DihedralGroup 4 →* H where
  toFun g := e (alphaD4 g)
  map_one' := by simp [e_one]
  map_mul' g h := by simp

noncomputable def alphaInvGrp : DihedralGroup 4 →* H where
  toFun g := e (alphaD4.symm g)
  map_one' := by simp [e_one]
  map_mul' g h := by simp

noncomputable def alphaAlg : H ≃ₐ[ℂ] H :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift ℂ H (DihedralGroup 4) alphaGrp)
    (MonoidAlgebra.lift ℂ H (DihedralGroup 4) alphaInvGrp)
    (by
      apply algHom_eq_of_e
      intro g
      simp [e, alphaGrp, alphaInvGrp])
    (by
      apply algHom_eq_of_e
      intro g
      simp [e, alphaGrp, alphaInvGrp])

lemma alphaAlg_e (g : DihedralGroup 4) : alphaAlg (e g) = e (alphaD4 g) := by
  simp [alphaAlg, e, alphaGrp]

lemma alphaAlg_J₁ : Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom J₁ = J₂ := by
  have hs : alphaAlg.toAlgHom (e s₀) = e s₁ := by
    change alphaAlg (e s₀) = e s₁
    rw [alphaAlg_e]
    have h : alphaD4 s₀ = s₁ := by decide
    rw [h]
  have hr : alphaAlg.toAlgHom (e r₂) = e r₂ := by
    change alphaAlg (e r₂) = e r₂
    rw [alphaAlg_e]
    have h : alphaD4 r₂ = r₂ := by decide
    rw [h]
  simp only [J₁_eq, J₂_eq, Jof, pPlus, pMinus, map_add, Algebra.TensorProduct.map_tmul,
    map_smul, map_sub, map_one, hs, hr]

lemma alphaAlg_Δ₀ (x : H) :
    Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom (Δ₀ x) = Δ₀ (alphaAlg x) := by
  have h : (Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom).comp Δ₀ =
      Δ₀.comp alphaAlg.toAlgHom := by
    apply algHom_eq_of_e
    intro g
    simp [alphaAlg_e]
  exact AlgHom.congr_fun h x

lemma alphaAlg_Δ₁ (x : H) :
    Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom (Δof s₀ s₀_mul_s₀ x) =
      Δof s₁ s₁_mul_s₁ (alphaAlg x) := by
  change Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom (J₁ * Δ₀ x * J₁) =
    J₂ * Δ₀ (alphaAlg x) * J₂
  rw [map_mul, map_mul, alphaAlg_J₁, alphaAlg_Δ₀]

lemma alphaAlg_ε₀ (x : H) : ε₀ (alphaAlg x) = ε₀ x := by
  have h : ε₀.comp alphaAlg.toAlgHom.toLinearMap = ε₀ := by
    apply linearMap_eq_of_e
    intro g
    simp [alphaAlg_e]
  exact LinearMap.congr_fun h x

lemma alphaAlg_S₀ (x : H) : alphaAlg (S₀ x) = S₀ (alphaAlg x) := by
  have h : alphaAlg.toAlgHom.toLinearMap.comp S₀ = S₀.comp alphaAlg.toAlgHom.toLinearMap := by
    apply linearMap_eq_of_e
    intro g
    simp [alphaAlg_e]
  exact LinearMap.congr_fun h x

lemma alphaAlg_S₁ (x : H) : alphaAlg (Sof s₀ x) = Sof s₁ (alphaAlg x) := by
  have hs : alphaD4 s₀ = s₁ := by decide
  have hr : alphaD4 r₂ = r₂ := by decide
  have hu : alphaAlg (uof s₀) = uof s₁ := by
    simp only [uof, ePlus, eMinus, map_add, map_sub, map_smul, map_mul, map_one, alphaAlg_e, hs, hr]
  change alphaAlg (uof s₀ * S₀ x * uof s₀) = uof s₁ * S₀ (alphaAlg x) * uof s₁
  rw [map_mul, map_mul, hu, alphaAlg_S₀]

lemma isHopfAlgebraIsoToBase_Δ₂ :
    IsHopfAlgebraIsoToBase (Δof s₁ s₁_mul_s₁) (Sof s₁) := by
  rcases isHopfAlgebraIsoToBase_Δ₁ with ⟨φ, hΔ, hε, hS⟩
  refine ⟨φ.trans alphaAlg, ?_, ?_, ?_⟩
  · intro x
    have hcomp : Algebra.TensorProduct.map (φ.trans alphaAlg).toAlgHom (φ.trans alphaAlg).toAlgHom =
        (Algebra.TensorProduct.map alphaAlg.toAlgHom alphaAlg.toAlgHom).comp
          (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom) := by
      ext y <;> simp
    rw [hcomp, AlgHom.comp_apply, hΔ x, alphaAlg_Δ₁]
    rfl
  · intro x
    simp [alphaAlg_ε₀, hε]
  · intro x
    simp [hS, alphaAlg_S₁]

end OMA.P_mo_483668

theorem OMA.solution : type_of% @OMA.S_mo_483668.main := by
  open OMA.P_mo_483668 in
  refine ⟨isDrinfeldTwist_Jof s₀_mul_s₀,
    isDrinfeldTwist_Jof s₁_mul_s₁,
    not_gaugeEquiv_one_Jof s₀_ne_one s₀_ne_r₂,
    not_gaugeEquiv_one_Jof s₁_ne_one s₁_ne_r₂,
    not_gaugeEquiv_J₁_J₂,
    Δof s₀ s₀_mul_s₀, Δof s₁ s₁_mul_s₁, Sof s₀, Sof s₁,
    isTwistedHopfAlgebra_of s₀_mul_s₀ reflection_dichotomy_s₀,
    isTwistedHopfAlgebra_of s₁_mul_s₁ reflection_dichotomy_s₁,
    isMonoidalFiberCoherence_of s₀_mul_s₀,
    isMonoidalFiberCoherence_of s₁_mul_s₁,
    Δof_ne_Δ₀ s₀_mul_s₀ (by decide),
    Δof_ne_Δ₀ s₁_mul_s₁ (by decide),
    Δ₁_ne_Δ₂,
    isHopfAlgebraIsoToBase_Δ₁,
    isHopfAlgebraIsoToBase_Δ₂⟩
