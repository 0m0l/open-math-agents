import OMAReductions.R_oeis_a235709_R1_H2_R1
import Mathlib

/-!
Step H1 of the reduction oeis-a235709.R1.H2.R1: for the primes p above 700 in the listed residue
classes, q = 2 works, because 2 ^ 2 - 1 = 3 is a quadratic residue modulo p.

3 is a prime congruent to 3 modulo 4. By quadratic reciprocity, 3 is a square modulo p exactly
when p is 1 modulo 4 and a square modulo 3, or p is 3 modulo 4 and a non-square modulo 3.
Here p is 1 or 11 modulo 12, that is (1 mod 4, 1 mod 3) or (3 mod 4, 2 mod 3).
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
theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1.H1 := by
  intro p hlarge hp h
  refine ⟨2, by norm_num, by omega, ?_⟩
  have hr : (2 ^ 2 - 1 : ℕ) = 3 := by norm_num
  rw [hr]
  refine OMA.qr_of_reciprocity p 3 hp (by norm_num) (by norm_num) (by omega) ?_
  have h3 : p % 3 = 1 ∧ p % 4 = 1 ∨ p % 3 = 2 ∧ p % 4 = 3 := by omega
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3]
  · exact Or.inl ⟨h4, 1, by decide⟩
  · exact Or.inr ⟨h4, by rintro ⟨y, hy⟩; revert y; decide⟩
