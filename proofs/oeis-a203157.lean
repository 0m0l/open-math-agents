import OMAStatements.S_oeis_a203157

-- Based on the product identity in the proofs of Stefano299 (#28304) and
-- JustinPP142857 (receipt 21977). Carry both identities in one induction.
open OMA.S_oeis_a203157

private theorem rows (n : ℕ) :
    2 * tri n = (n : ℤ) * (n + 1) ∧
    ((n : ℤ) + 1) * a n = 2 * n * (products n).1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ht, hp⟩ := ih
    simp only [a, products, tri, Int.natCast_succ] at hp ⊢
    constructor <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a203157.main := by
  rintro (_ | n) hn
  · omega
  obtain ⟨ht, hp⟩ := rows n
  simp only [a, products, tri, Int.natCast_succ, Nat.add_one_sub_one] at hp ⊢
  grind
