import OMAReductions.R_mo_387264_R1
import Mathlib

/-!
Lower bound. For `k = 0` take `{∅}`. Otherwise take the star of all sets of size at most `k` through a
fixed point `z`; its sets of size `r` are counted by `card_filter_powersetCard_subset`.
-/

open OMA.S_mo_387264 Finset in
theorem OMA.solution : OMA.R_mo_387264_R1.H1 := by
  intro n k hnk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨{∅}, ⟨by simp, by simp⟩, by simp [bound]⟩
  have z : Fin n := ⟨0, by omega⟩
  refine ⟨univ.filter fun A => z ∈ A ∧ #A ≤ k, ⟨fun A hA => (mem_filter.1 hA).2.2,
    fun A hA B hB _ h => disjoint_left.1 h (mem_filter.1 hA).2.1 (mem_filter.1 hB).2.1⟩, ?_⟩
  rw [card_eq_sum_card_fiberwise (t := Icc 1 k) fun A hA =>
    mem_Icc.2 ⟨card_pos.2 ⟨z, (mem_filter.1 hA).2.1⟩, (mem_filter.1 hA).2.2⟩, bound, if_neg (by omega)]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Icc] at hr
  refine (congrArg card ?_).trans ((card_filter_powersetCard_subset {z} univ r (by simp) (by simp; omega)).trans (by simp))
  ext A
  simp
  constructor <;> intro h <;> simp_all
