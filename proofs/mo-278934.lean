import OMAStatements.S_mo_278934
import Mathlib
open OMA.S_mo_278934

theorem OMA.solution : type_of% @OMA.S_mo_278934.main := by
  intro k κ c hc he m n hm hn hnk
  rw [← he k le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := hc p
  unfold mon
  split_ifs with h
  · obtain ⟨a, ha, han⟩ := (Finset.le_sup_iff (by simp; omega)).1 h
    have hap := Multiset.mem_toFinset.1 ha
    have h1 := Multiset.card_nsmul_le_sum (s := p.parts.erase a) (a := 1) fun x hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
    have h2 := congrArg Multiset.sum (Multiset.cons_erase hap)
    rw [Multiset.sum_cons, p.parts_sum] at h2
    have h3 := Multiset.card_erase_add_one hap
    simp at h1 han
    have : (m.choose p.parts.card : ℝ) ≤ m ^ (k + 1 - n) * k.choose p.parts.card := by
      exact_mod_cast (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))))
    calc _ ≤ c p * ((m ^ (k + 1 - n) * k.choose p.parts.card) * _) := by gcongr
      _ = _ := by ring
  · positivity
