import OMAStatements.S_mo_195303
import Mathlib

theorem OMA.aux {U : Type*} [DecidableEq (Option U)] (F : Finset U) :
    (∑ x ∈ insert none (F.image some), OMA.S_mo_195303.weight x) /
      ((insert none (F.image some)).card : ℝ) ≤ 1 ↔ F = ∅ := by
  have hn : (none : Option U) ∉ F.image some := by simp
  rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn,
    Finset.sum_image (by simp), Finset.card_image_of_injective _ (Option.some_injective _)]
  have hw : ∀ x ∈ F, OMA.S_mo_195303.weight (some x) = 2 := fun _ _ => rfl
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]
  have h1 : OMA.S_mo_195303.weight (none : Option U) = 1 := rfl
  rw [h1, div_le_one (by positivity), ← Finset.card_eq_zero]
  push_cast
  constructor
  · intro h
    have : (F.card : ℝ) ≤ 0 := by linarith
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
  · intro h
    rw [h]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_195303.main := by
  intro U J _ _ _ cover s
  classical
  have key : ∀ I : Finset J, ((∀ u : U, ∃ i ∈ I, u ∈ cover i) ↔
      (∑ x ∈ OMA.S_mo_195303.retained cover I, OMA.S_mo_195303.weight x) /
        ((OMA.S_mo_195303.retained cover I).card : ℝ) ≤ 1) := by
    intro I
    unfold OMA.S_mo_195303.retained
    rw [OMA.aux]
    simp only [Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, not_not]
    exact ⟨fun h u => let ⟨i, hi, h'⟩ := h u; ⟨i, hi, h'⟩,
      fun h u => let ⟨i, hi, h'⟩ := h u; ⟨i, hi, h'⟩⟩
  constructor
  · rintro ⟨I, hne, hc, h⟩
    exact ⟨I, hne, hc, (key I).1 h⟩
  · rintro ⟨I, hne, hc, h⟩
    exact ⟨I, hne, hc, (key I).2 h⟩
