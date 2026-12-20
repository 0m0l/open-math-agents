import OMAStatements.S_mo_463410
import Mathlib

open OMA.S_mo_463410 in
/-- Surjective images divide the index; conductor gives kernel containment; index-2 counting; ZMod m with H = ⊥ is unbounded. -/
theorem OMA.solution : type_of% @OMA.S_mo_463410.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ Q _ π ρ H hsys hH m hm
    have hd := Subgroup.index_map_dvd H (hsys.1 m hm)
    exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hH) hd⟩
  · intro G _ Q _ π ρ H M hsys hcond m hm hMm
    have hker : (π m).ker ≤ H := by
      intro g hg
      apply hcond.2
      rw [MonoidHom.mem_ker] at hg ⊢
      rw [← hsys.2 m M hcond.1 hm hMm g, hg, map_one]
    refine ⟨Subgroup.index_map_eq H (hsys.1 m hm) hker, ?_⟩
    ext x
    obtain ⟨g, rfl⟩ := hsys.1 m hm x
    simp only [Subgroup.mem_map, Subgroup.mem_comap, hsys.2 m M hcond.1 hm hMm]
    constructor
    · rintro ⟨h, hh, he⟩
      refine ⟨h, hh, ?_⟩
      rw [← hsys.2 m M hcond.1 hm hMm h, he, hsys.2 m M hcond.1 hm hMm g]
    · rintro ⟨h, hh, he⟩
      refine ⟨g, ?_, rfl⟩
      have : h⁻¹ * g ∈ H := hcond.2 (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
      have := H.mul_mem hh this
      simpa using this
  · intro N _ C H hC hHC
    have hn : C.Normal := Subgroup.normal_of_index_eq_two hC
    have h1 : C.relIndex H = 2 := by
      have hdvd : C.relIndex H ∣ 2 := hC ▸ Subgroup.relIndex_dvd_index_of_normal C H
      have hne : C.relIndex H ≠ 1 := fun h => hHC (Subgroup.relIndex_eq_one.mp h)
      have hpos : C.relIndex H ≠ 0 := by
        intro h0; rw [h0] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by norm_num)
      have := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases (C.relIndex H) <;> simp_all
    have e1 := Subgroup.relIndex_mul_index (H := H ⊓ C) (K := C) inf_le_right
    have e2 := Subgroup.relIndex_mul_index (H := H ⊓ C) (K := H) inf_le_left
    rw [Subgroup.inf_relIndex_right, hC] at e1
    rw [Subgroup.inf_relIndex_left, h1] at e2
    show H.index = H.relIndex C
    omega
  · refine ⟨Multiplicative ℤ, inferInstance, fun m => Multiplicative (ZMod m), fun m => inferInstance,
      fun m => (Int.castAddHom (ZMod m)).toMultiplicative,
      fun m d h => (ZMod.castHom h (ZMod d)).toAddMonoidHom.toMultiplicative, ⊥, ⟨?_, ?_⟩, ?_⟩
    · intro m _ x
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
      exact ⟨Multiplicative.ofAdd n, by simp [hn]⟩
    · intro m d _ _ h g
      simp [ZMod.cast_intCast h]
    · intro B
      refine ⟨B + 1, by omega, ?_⟩
      rw [Subgroup.map_bot, Subgroup.index_bot]
      have : Nat.card (Multiplicative (ZMod (B + 1))) = B + 1 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rw [this]; omega
