import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1_H2_R1.H2 := by
  intro m t hm
  rw [ArithmeticFunction.sigma_zero_apply]
  let s := Icc 1 t
  have cover : m.divisors ⊆ s ∪ s.image (fun q => m / q) := by
    intro d hd
    obtain ⟨⟨q, hq⟩, hn⟩ := Nat.mem_divisors.mp hd
    have dp : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases h : d ≤ t
    · exact mem_union_left _ (mem_Icc.mpr ⟨dp, h⟩)
    have qp : 0 < q := by
      by_contra! hz
      simp [show q = 0 by omega] at hq
      contradiction
    have small : q ≤ t := by
      by_contra! ht
      rw [hq, sq] at hm
      exact (not_lt_of_ge hm) (Nat.mul_lt_mul_of_lt_of_lt (by omega) ht)
    exact mem_union_right _ (mem_image.mpr
      ⟨q, mem_Icc.mpr ⟨qp, small⟩, by rw [hq, Nat.mul_div_cancel _ qp]⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have size : #s = t := by simp [s]
  exact (Nat.add_le_add_left card_image_le _).trans (by rw [size, two_mul])
