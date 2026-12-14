import OMAReductions.R_oeis_a402275_R1
import Mathlib

-- Step oeis-a402275.R1.H1: hypothesis H1 of reduction oeis-a402275.R1
-- Credit: @YevhenDiachenko0
-- Witness: the 25 consecutive primes 331, 337, ..., 467 (the cluster suggested in the reduction's
-- docstring by @gawydion). All consecutive gaps are at most 10 and the span is 136 > 111.
-- Admissibility: for a prime p ≤ 25 no element is divisible by p (residue 0 is missed); for a
-- prime p > 25 the 25 elements meet at most 25 < p residues (pigeonhole).

namespace OMA.K1A402275

/-- The 25 consecutive primes from 331 to 467. -/
def L : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

theorem L_card : L.toFinset.card = 25 := by decide

theorem admissible : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ L, x % p ≠ r := by
  intro p hp
  by_cases hsmall : p ≤ 25
  · refine ⟨0, hp.pos, ?_⟩
    interval_cases p <;> first | decide | (norm_num at hp)
  · replace hsmall := not_le.mp hsmall
    have hcard : (L.toFinset.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc (L.toFinset.image (· % p)).card ≤ L.toFinset.card := Finset.card_image_le
        _ = 25 := L_card
        _ < p := hsmall
    obtain ⟨r, hr, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨r, Finset.mem_range.mp hr, fun x hx hxr =>
      hnot (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, hxr⟩)⟩

theorem gaps : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1] - L[i] ≤ 10 := by
  intro i hi
  have h24 : i < 24 := by simp [L] at hi; omega
  interval_cases i <;> simp [L]

end OMA.K1A402275

theorem OMA.solution : OMA.R_oeis_a402275_R1.H1 :=
  ⟨OMA.K1A402275.L, 331, 467, rfl, rfl, by decide, OMA.K1A402275.admissible,
    OMA.K1A402275.gaps, by norm_num⟩
