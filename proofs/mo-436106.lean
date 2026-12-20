import OMAStatements.S_mo_436106
import Mathlib

/-! For any number field: with `P` the principal ideals and `P⁺` those with a totally positive
generator, `h⁺ = [I : P⁺] = [P : P⁺] · [I : P] = [P : P⁺] · h` (the class group is `I / P`), so
`h⁺ = h` iff `P ≤ P⁺`, i.e. every principal ideal `(x)` has a totally positive generator `u x`
with `u` a unit, which is the sign condition. -/

open scoped nonZeroDivisors
open NumberField

namespace OMA.P436106

open OMA.S_mo_436106

theorem gen (K : Type*) [Field K] [NumberField K] :
    narrowClassNumber K = NumberField.classNumber K ↔ unitsRealizeElementSigns K := by
  set P := (toPrincipalIdeal (𝓞 K) K).range with hPdef
  set Pp := (positiveElements K).map (toPrincipalIdeal (𝓞 K) K) with hPpdef
  have hle : Pp ≤ P := Subgroup.map_le_range _ _
  have hcl : NumberField.classNumber K = P.index := by
    rw [Subgroup.index_eq_card, NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (ClassGroup.equiv K).toEquiv
  have hpos : 0 < P.index := by rw [← hcl]; exact Fintype.card_pos
  have hn : narrowClassNumber K = Pp.relIndex P * P.index :=
    (Subgroup.relIndex_mul_index hle).symm
  rw [hn, hcl]
  have key : Pp.relIndex P * P.index = P.index ↔ P ≤ Pp := by
    rw [← Subgroup.relIndex_eq_one]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_right hpos (h.trans (one_mul _).symm)
    · intro h; rw [h, one_mul]
  rw [key]
  constructor
  · intro h x
    have hx : toPrincipalIdeal (𝓞 K) K x ∈ Pp := h ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hx
    have hy' : ∀ v : K →+* ℝ, 0 < v (y : K) := hy
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton] at hyx
    obtain ⟨z, hz⟩ := hyx
    refine ⟨z⁻¹, fun v => ?_⟩
    rw [← hz, inv_smul_smul]
    exact hy' v
  · intro h I hI
    obtain ⟨x, rfl⟩ := hI
    obtain ⟨u, hu⟩ := h x
    have hne : u • (x : K) ≠ 0 := by
      intro h0
      have := congrArg (fun w : K => u⁻¹ • w) h0
      simp only [inv_smul_smul, smul_zero] at this
      exact x.ne_zero this
    have hmem : Units.mk0 _ hne ∈ positiveElements K := by
      show ∀ v : K →+* ℝ, 0 < v ((Units.mk0 _ hne : Kˣ) : K)
      intro v
      simpa using hu v
    refine Subgroup.mem_map.2 ⟨Units.mk0 _ hne, hmem, ?_⟩
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton]
    exact ⟨u⁻¹, by simp⟩

end OMA.P436106

theorem OMA.solution : type_of% @OMA.S_mo_436106.main := by
  intro p hp ζ hζ
  letI := OMA.S_mo_436106.realNumberField hp hζ
  exact OMA.P436106.gen _
