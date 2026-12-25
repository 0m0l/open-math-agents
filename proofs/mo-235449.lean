import OMAStatements.S_mo_235449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235449.main := by
  refine ⟨?_, ?_, ?_, fun c₁ c₂ h ↦ Nat.totient_mul h⟩
  · intro R _ I J U1
    have hmem : ∀ (K : Ideal R) (u : Rˣ), u ∈ U1 K ↔ (u : R) - 1 ∈ K := fun K u ↦ by
      change Units.map (Ideal.Quotient.mk K).toMonoidHom u = 1 ↔ _
      rw [Units.ext_iff]
      change Ideal.Quotient.mk K (u : R) = Ideal.Quotient.mk K 1 ↔ _
      exact Ideal.Quotient.eq
    refine ⟨hmem I, fun hij u hu ↦ (hmem J u).mpr (hij ((hmem I u).mp hu)), fun u hu ↦ ?_⟩
    have hsub := (hmem (I * J) u).mp hu
    exact ⟨(hmem I u).mpr (Ideal.mul_le_left hsub), (hmem J u).mpr (Ideal.mul_le_right hsub)⟩
  · intro R _ _ α β
    rw [Ideal.span_singleton_eq_span_singleton]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u⁻¹, by rw [← hu, mul_comm α (u : R), ← mul_assoc, Units.inv_mul, one_mul]⟩
    · rintro ⟨u, rfl⟩; exact ⟨u⁻¹, by rw [mul_comm (u : R) β, mul_assoc, Units.mul_inv, mul_one]⟩
  · intro c hc
    have : NeZero c := ⟨by omega⟩
    have hcard : Nat.card (ZMod c)ˣ = Nat.totient c := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have hne : (-1 : (ZMod c)ˣ) ≠ 1 := fun h ↦ by
      have hv : (-1 : ZMod c) = (1 : ZMod c) := congrArg Units.val h
      have h2 : ((2 : ℕ) : ZMod c) = 0 := by
        calc ((2 : ℕ) : ZMod c) = (1 : ZMod c) + 1 := by norm_num
          _ = -1 + 1 := by rw [hv]
          _ = 0 := neg_add_cancel 1
      have hdvd : c ∣ 2 := (ZMod.natCast_eq_zero_iff 2 c).mp h2
      have hle : c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hord : orderOf (-1 : (ZMod c)ˣ) = 2 := by
      refine orderOf_eq_prime ?_ hne
      ext; simp
    have hsub_card : Nat.card (Subgroup.zpowers (-1 : (ZMod c)ˣ)) = 2 := by
      rw [Nat.card_zpowers, hord]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (-1 : (ZMod c)ˣ))
    rw [hcard, hsub_card] at hmul
    exact ⟨hcard, hne, by linarith⟩
