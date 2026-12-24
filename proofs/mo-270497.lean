import OMAStatements.S_mo_270497
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  refine ⟨fun G _ _ => Group.exponent_dvd_card, ?_⟩
  intro G _ _
  constructor
  · intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hord : orderOf g = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
    have hdvd1 : Fintype.card G ∣ Monoid.exponent G := by
      rw [← hord]
      exact Monoid.order_dvd_exponent g
    exact Nat.dvd_antisymm Group.exponent_dvd_card hdvd1
  · intro hexp
    obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
      ⟨Fintype.card G, Fintype.card_pos, fun _ => pow_card_eq_one⟩
    rw [hexp, ← Nat.card_eq_fintype_card] at hg
    exact isCyclic_of_orderOf_eq_card g hg
