import OMAStatements.S_mo_321995

-- Credit: @bigdegenenergy

namespace OMA.R_mo_321995_R1

open CategoryTheory
open scoped NNReal ENNReal
open OMA.S_mo_321995 (CoresBound cx)

/-- Both regular modules of a two-sided self-injective algebra have complexity zero. -/
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
    Module.Injective A A ∧ Module.Injective Aᵐᵒᵖ Aᵐᵒᵖ →
      cx A (ModuleCat.of A A) = 0 ∧ cx Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) = 0

/-- The remaining complexity comparison, when at least one regular module is not injective. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
    ¬ (Module.Injective A A ∧ Module.Injective Aᵐᵒᵖ Aᵐᵒᵖ) →
      cx A (ModuleCat.of A A) = cx Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)

/-- Use the identity into the first injective term, and zero modules thereafter. -/
lemma cx_eq_zero_of_injective (B : Type) [Ring B] (M : ModuleCat.{0} B)
    (hM : Module.Injective B M) : cx B M = 0 := by
  let I : ℕ → ModuleCat.{0} B
    | 0 => M
    | _ + 1 => ModuleCat.of B PUnit
  have h : CoresBound B M 0 := by
    refine ⟨I, fun _ => 0, 𝟙 M, ?_, ?_, ?_, ?_, 0, 1, le_rfl, ?_⟩
    · change Function.Injective (id : M → M)
      exact Function.injective_id
    · change LinearMap.range (LinearMap.id : M →ₗ[B] M) =
        LinearMap.ker (0 : M →ₗ[B] PUnit)
      simp
    · intro i
      change LinearMap.range (0 : I i →ₗ[B] PUnit) =
        LinearMap.ker (0 : PUnit →ₗ[B] PUnit)
      exact Subsingleton.elim _ _
    · intro i
      cases i with
      | zero => exact hM
      | succ i =>
        change Module.Injective B PUnit.{1}
        constructor
        intros
        exact ⟨0, fun _ => Subsingleton.elim _ _⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        have hz : Module.length B (I (i + 1)) = 0 := by
          change Module.length B PUnit = 0
          exact Module.length_eq_zero
        rw [hz]
        simp
  apply le_antisymm _ zero_le
  unfold cx
  exact (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The proved branch of the reduction. -/
theorem selfInjectiveCase : H1 := by
  intro K A _ _ _ _ h
  exact ⟨cx_eq_zero_of_injective A (ModuleCat.of A A) h.1,
    cx_eq_zero_of_injective Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) h.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_321995.main := by
  classical
  intro h1 h2 K A _ _ _ _
  by_cases h : Module.Injective A A ∧ Module.Injective Aᵐᵒᵖ Aᵐᵒᵖ
  · obtain ⟨hl, hr⟩ := h1 K A h
    exact hl.trans hr.symm
  · exact h2 K A h

end OMA.R_mo_321995_R1
