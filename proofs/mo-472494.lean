import OMAStatements.S_mo_472494
import Mathlib

open OMA.S_mo_472494

theorem OMA.solution : type_of% @OMA.S_mo_472494.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ A A' _ _ _ _ _ _ qstar qpush hinv hps hsp
    have hm_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let e : A ≃ₗ[ℚ] invSubmodule G A' :=
      { toFun := fun x => ⟨qstar x, fun σ => hinv σ x⟩
        map_add' := fun x y => Subtype.ext (map_add qstar x y)
        map_smul' := fun c x => Subtype.ext (map_smul qstar c x)
        invFun := fun y => (Fintype.card G : ℚ)⁻¹ • qpush y.1
        left_inv := fun x => by
          dsimp only
          rw [hps x, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
        right_inv := fun y => by
          apply Subtype.ext
          dsimp only
          rw [map_smul, hsp y.1]
          have hsum : ∑ σ : G, σ • y.1 = (Fintype.card G : ℚ) • y.1 := by
            calc
              ∑ σ : G, σ • y.1 = ∑ _σ : G, y.1 := Finset.sum_congr rfl fun σ _ => y.2 σ
              _ = Fintype.card G • y.1 := by simp
              _ = (Fintype.card G : ℚ) • y.1 := by rw [← Nat.cast_smul_eq_nsmul ℚ]
          rw [hsum, smul_smul, inv_mul_cancel₀ hm_ne, one_smul] }
    exact ⟨e, fun x => rfl, fun y => rfl⟩
  · intro G _ _ R R' W W' _ _ _ _ _ _ _ _ _ _ qstar qpush H H' ι
      hinv hps hsp hι_inj hcompat n Δ π' hπ_inv hπ_idem hπ_orth hπ_sum hπ_H
    have hm_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hq_inj : Function.Injective qstar := by
      intro x y hxy
      have h1 := congrArg qpush hxy
      rw [hps x, hps y] at h1
      have h2 := congrArg ((Fintype.card G : ℚ)⁻¹ • ·) h1
      simpa only [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] using h2
    dsimp only
    have hq_π : ∀ i : Fin n, qstar ((Fintype.card G : ℚ)⁻¹ • qpush (π' i)) = π' i := by
      intro i
      rw [map_smul, hsp (π' i)]
      have hsum : ∑ σ : G, σ • π' i = (Fintype.card G : ℚ) • π' i := by
        calc
          ∑ σ : G, σ • π' i = ∑ _σ : G, π' i := Finset.sum_congr rfl fun σ _ => hπ_inv i σ
          _ = Fintype.card G • π' i := by simp
          _ = (Fintype.card G : ℚ) • π' i := by rw [← Nat.cast_smul_eq_nsmul ℚ]
      rw [hsum, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    refine ⟨hq_π, ?_, ?_, ?_, ?_⟩
    · intro i
      apply hq_inj
      rw [map_mul, hq_π i, hπ_idem i]
    · intro i j hij
      apply hq_inj
      rw [map_mul, hq_π i, hq_π j, hπ_orth i j hij, map_zero]
    · apply hq_inj
      rw [map_sum, map_one]
      calc
        ∑ i : Fin n, qstar ((Fintype.card G : ℚ)⁻¹ • qpush (π' i))
            = ∑ i : Fin n, π' i := Finset.sum_congr rfl fun i _ => hq_π i
        _ = 1 := hπ_sum
    · intro i
      apply hι_inj
      rw [hcompat, hq_π i, hπ_H i]
  · refine ⟨(1, 0), by norm_num, ?_⟩
    dsimp only
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
