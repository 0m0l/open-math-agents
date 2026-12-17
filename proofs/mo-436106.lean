import OMAStatements.S_mo_436106
import Mathlib

namespace OMA.Aux436106

open scoped nonZeroDivisors
open NumberField OMA.S_mo_436106

theorem gen (K : Type*) [Field K] [NumberField K] :
    narrowClassNumber K = NumberField.classNumber K ↔ unitsRealizeElementSigns K := by
  have hle : (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) ≤
      (toPrincipalIdeal (𝓞 K) K).range := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hcl : NumberField.classNumber K = (toPrincipalIdeal (𝓞 K) K).range.index := by
    unfold NumberField.classNumber
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_congr (ClassGroup.equiv K).toEquiv
  have hne : (toPrincipalIdeal (𝓞 K) K).range.index ≠ 0 := by
    rw [← hcl]
    exact NumberField.classNumber_ne_zero K
  unfold narrowClassNumber
  rw [hcl, ← Subgroup.relIndex_mul_index hle]
  have h1 : ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
        (toPrincipalIdeal (𝓞 K) K).range * (toPrincipalIdeal (𝓞 K) K).range.index =
        (toPrincipalIdeal (𝓞 K) K).range.index ↔
      ((positiveElements K).map (toPrincipalIdeal (𝓞 K) K)).relIndex
        (toPrincipalIdeal (𝓞 K) K).range = 1 := by
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (by rw [h, one_mul])
    · intro h
      rw [h, one_mul]
  rw [h1, Subgroup.relIndex_eq_one]
  constructor
  · intro h x
    obtain ⟨y, hy, hyx⟩ := h ⟨x, rfl⟩
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton] at hyx
    obtain ⟨z, hz⟩ := hyx
    refine ⟨z⁻¹, fun v => ?_⟩
    have e : z⁻¹ • (x : K) = (y : K) := by
      rw [← hz, smul_smul, inv_mul_cancel, one_smul]
    rw [e]
    exact hy v
  · intro h
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := h x
    have hy : ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x : Kˣ) : K) = u • (x : K) := by
      rw [Units.val_mul, Units.smul_def, Algebra.smul_def]
      rfl
    refine ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x, ?_, ?_⟩
    · intro v
      rw [hy]
      exact hu v
    · rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
        FractionalIdeal.spanSingleton_eq_spanSingleton]
      refine ⟨u⁻¹, ?_⟩
      rw [hy, smul_smul, inv_mul_cancel, one_smul]

end OMA.Aux436106

theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  intro p hp ζ hζ
  letI := OMA.S_mo_436106.realNumberField hp hζ
  exact OMA.Aux436106.gen (OMA.S_mo_436106.realCyclo ζ)
