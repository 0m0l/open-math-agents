import OMAReductions.R_oeis_a235709_R1_H2_R1
import Mathlib

/-!
Step H3 of the reduction oeis-a235709.R1.H2.R1: for the primes p above 700 in the listed residue
classes, q = 5 works, because 2 ^ 5 - 1 = 31 is a quadratic residue modulo p.

31 is a prime congruent to 3 modulo 4. By quadratic reciprocity, 31 is a square modulo p exactly
when p is 1 modulo 4 and a square modulo 31, or p is 3 modulo 4 and a non-square modulo 31.
The squares modulo 31 are 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28.
-/

open OMA.S_oeis_a235709

/-- Quadratic reciprocity for a prime r that is 3 modulo 4, as a natural-number witness. -/
theorem OMA.qr_of_reciprocity (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hr3 : r % 4 = 3)
    (hlt : r < p)
    (h : (p % 4 = 1 ∧ IsSquare ((p % r : ℕ) : ZMod r)) ∨
      (p % 4 = 3 ∧ ¬ IsSquare ((p % r : ℕ) : ZMod r))) :
    IsQuadraticResidue r p := by
  have := Fact.mk hp
  have := Fact.mk hr
  have hcast : ((p % r : ℕ) : ZMod r) = (p : ZMod r) := ZMod.natCast_mod p r
  rw [hcast] at h
  have hsq : IsSquare (r : ZMod p) := by
    rcases h with ⟨h4, hs⟩ | ⟨h4, hs⟩
    · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by omega)).mpr hs
    · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 hr3 (by omega)).mpr hs
  refine ⟨fun hd => by have := Nat.le_of_dvd hr.pos hd; omega, ?_⟩
  obtain ⟨y, hy⟩ := hsq
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, hy]
  ring

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1.H3 := by
  intro p hlarge hp h
  refine ⟨5, by norm_num, by omega, ?_⟩
  have hr : (2 ^ 5 - 1 : ℕ) = 31 := by norm_num
  rw [hr]
  refine OMA.qr_of_reciprocity p 31 hp (by norm_num) (by norm_num) (by omega) ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with ⟨h4, h⟩ | ⟨h4, h⟩
  · refine Or.inl ⟨h4, ?_⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      (unfold IsSquare; decide)
  · refine Or.inr ⟨h4, ?_⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      exact (by rintro ⟨y, hy⟩; revert y; decide)
