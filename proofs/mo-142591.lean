import OMAStatements.S_mo_142591
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_142591.main := by
  intro k B G _ _ _ _ _ _ _ hcard
  let R : B →ₗ[k] B :=
    { toFun := fun b => (Fintype.card G : k)⁻¹ • ∑ g : G, g • b
      map_add' := fun a b => by
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c b => by
        simp only [RingHom.id_apply]
        have h : (∑ g : G, g • (c • b)) = c • ∑ g : G, g • b := by
          rw [show c • ∑ g : G, g • b = DistribSMul.toAddMonoidHom B c (∑ g : G, g • b) from rfl,
            map_sum]
          refine Finset.sum_congr rfl fun g _ => smul_comm g c b
        rw [h, smul_comm] }
  have hinv : ∀ b : B, ∀ g : G, g • R b = R b := by
    intro b h
    change h • ((Fintype.card G : k)⁻¹ • ∑ g : G, g • b) = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b
    rw [smul_comm]
    congr 1
    rw [show h • ∑ g : G, g • b = DistribSMul.toAddMonoidHom B h (∑ g : G, g • b) from rfl,
      map_sum]
    have hmul : ∀ g : G, DistribSMul.toAddMonoidHom B h (g • b) = (h * g) • b :=
      fun g => (mul_smul h g b).symm
    simp_rw [hmul]
    exact Fintype.sum_equiv
      { toFun := fun g => h * g
        invFun := fun g => h⁻¹ * g
        left_inv := fun g => by simp
        right_inv := fun g => by simp } _ _ (fun _ => rfl)
  have hfix : ∀ a : B, (∀ g : G, g • a = a) → R a = a := by
    intro a ha
    change (Fintype.card G : k)⁻¹ • ∑ g : G, g • a = a
    simp_rw [ha]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨R, fun _ => rfl, hinv, hfix, fun b => hfix (R b) (hinv b), ?_⟩
  intro a b ha
  change (Fintype.card G : k)⁻¹ • ∑ g : G, g • (a * b) =
    a * ((Fintype.card G : k)⁻¹ • ∑ g : G, g • b)
  simp_rw [smul_mul', ha]
  rw [← Finset.mul_sum, mul_smul_comm]
