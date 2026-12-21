import OMAReductions.R_oeis_a322743_R1
import Mathlib

open OMA.S_oeis_a322743

/-- Only the lowest bit can change parity. At every other successful position
the flipped value must be two, and xor cancellation makes that position unique. -/
theorem OMA.solution : OMA.R_oeis_a322743_R1.H1 := by
  intro x _ hx
  let S := (Finset.range (Nat.digits 2 x).length).filter fun i => (x ^^^ 2 ^ i).Prime
  have hz : x.testBit 0 = false :=
    Nat.mod_two_eq_zero_iff_testBit_zero.mp (Nat.even_iff.mp hx)
  have value (i : ℕ) (hi : i ∈ S.erase 0) : x ^^^ 2 ^ i = 2 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    have hp : (x ^^^ 2 ^ i).Prime := (Finset.mem_filter.mp hmem).2
    have hm : (x ^^^ 2 ^ i) % 2 = 0 := by
      rw [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_xor, hz, Nat.testBit_two_pow_of_ne hne] <;> rfl
    exact hp.eq_two_or_odd.resolve_right (by omega)
  have h : (S.erase 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have he := congrArg (fun y : ℕ => x ^^^ y) ((value i hi).trans (value j hj).symm)
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at he
    have hb := congrArg (fun y : ℕ => y.testBit j) he
    simpa [Nat.testBit_two_pow] using hb
  change S.card ≤ 2
  rw [Finset.card_erase_eq_ite] at h
  split at h <;> omega
