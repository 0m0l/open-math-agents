import OMAStatements.S_mo_472494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472494.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ A A' _ _ _ _ _ _ qstar qpush h1 h2 h3
    have hm : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have key : ∀ y : OMA.S_mo_472494.invSubmodule G A', qstar ((Fintype.card G : ℚ)⁻¹ • qpush y.1) = y.1 := by
      intro y
      have hy : ∀ σ : G, σ • y.1 = y.1 := y.2
      rw [map_smul, h3]
      simp only [hy, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hm]
    refine ⟨{ toFun := fun x => ⟨qstar x, fun σ => h1 σ x⟩
              map_add' := fun a b => Subtype.ext (map_add qstar a b)
              map_smul' := fun c a => Subtype.ext (map_smul qstar c a)
              invFun := fun y => (Fintype.card G : ℚ)⁻¹ • qpush y.1
              left_inv := fun x => by
                show (Fintype.card G : ℚ)⁻¹ • qpush (qstar x) = x
                rw [h2, inv_smul_smul₀ hm]
              right_inv := fun y => Subtype.ext (key y) }, fun x => rfl, fun y => rfl⟩
  · intro G _ _ R R' W W' _ _ _ _ _ _ _ _ _ _ qstar qpush H H' ι h1 h2 h3 hι hH n Δ π' hinv hid horth hsum hcyc π
    have hm : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have key : ∀ i, qstar (π i) = π' i := by
      intro i
      show qstar ((Fintype.card G : ℚ)⁻¹ • qpush (π' i)) = π' i
      rw [map_smul, h3]
      simp only [hinv i, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hm]
    have inj : Function.Injective qstar := by
      intro a b hab
      have := congrArg qpush hab
      rw [h2, h2] at this
      have := congrArg ((Fintype.card G : ℚ)⁻¹ • ·) this
      simpa only [inv_smul_smul₀ hm] using this
    refine ⟨key, fun i => inj ?_, fun i j hij => inj ?_, inj ?_, fun i => hι ?_⟩
    · rw [map_mul, key, hid]
    · rw [map_mul, key, key, horth i j hij, map_zero]
    · rw [map_sum, map_one]; simp only [key]; exact hsum
    · rw [hH, key, hcyc]
  · refine ⟨(1, 0), by ext <;> norm_num, ?_⟩
    intro avg h
    have := congrArg Prod.fst h
    simp [avg] at this
