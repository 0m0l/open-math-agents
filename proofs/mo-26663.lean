import OMAStatements.S_mo_26663
import Mathlib
open OMA.S_mo_26663 Finset
theorem OMA.solution : type_of% @OMA.S_mo_26663.main := by
  classical
  intro S hn _ hT
  have k (t) (ht : t ∈ triangulations S) : ∑ v ∈ S, degree v t ≤ 2 * S.card.choose 3 := by
    obtain ⟨ht, -, -, -, h⟩ := mem_filter.1 ht
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := t) (r := (· ∈ ·))
    have e' := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S.powersetCard 3) (t := t) (r := (· ⊆ ·))
    simp only [bipartiteAbove, bipartiteBelow] at e e'
    simp only [degree]
    calc _ = ∑ c ∈ t, ((S.powersetCard 3).filter (· ⊆ c)).card := e.trans (sum_congr rfl fun c hc => ?_)
      _ ≤ ∑ f ∈ S.powersetCard 3, 2 := e'.symm.trans_le (sum_le_sum h)
      _ = _ := by simp [mul_comm]
    obtain ⟨hc, hc4⟩ := mem_powersetCard.1 (mem_powerset.1 ht hc)
    rw [filter_mem_eq_inter, inter_eq_right.2 hc, show (S.powersetCard 3).filter (· ⊆ c) = c.powersetCard 3 by ext; simp only [mem_filter, mem_powersetCard]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hc, h.2⟩, h.1⟩⟩, card_powersetCard, hc4]; rfl
  have := sum_le_sum k
  rw [sum_const, smul_eq_mul] at this
  rw [← div_div]
  gcongr
  rw [div_le_iff₀ (by exact_mod_cast hT.card_pos)]
  exact_mod_cast this.trans_eq (mul_comm _ _)
