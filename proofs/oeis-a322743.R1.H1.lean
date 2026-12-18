import OMAReductions.R_oeis_a322743_R1
import Mathlib

/-
Candidate for A322743.R1.H1 from pending reduction PR #265956.
This follows the exact H1 and `flipPrimes` definitions shown in that PR.
It has not been compiled against the repository's pinned project checkout.
-/

open OMA.S_oeis_a322743

theorem OMA.solution : OMA.R_oeis_a322743_R1.H1 := by
  unfold OMA.R_oeis_a322743_R1.H1
  intro x _hx hx
  let P : Finset ℕ :=
    (Finset.range (Nat.digits 2 x).length).filter (fun i => (x ^^^ 2 ^ i).Prime)
  change P.card ≤ 2
  -- Every successful nonzero index produces the even prime 2.
  have htwo : ∀ i ∈ P.erase 0, x ^^^ 2 ^ i = 2 := by
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hiP : i ∈ P := (Finset.mem_erase.mp hi).2
    have hp : (x ^^^ 2 ^ i).Prime := (Finset.mem_filter.mp hiP).2
    have hpow : Even ((2 : ℕ) ^ i) := (even_two : Even (2 : ℕ)).pow_of_ne_zero hi0
    have heven : Even (x ^^^ 2 ^ i) :=
      Nat.even_xor.mpr ⟨fun _ => hpow, fun _ => hx⟩
    exact hp.even_iff.mp heven
  -- XOR cancellation and injectivity of powers of 2 give uniqueness.
  have hsmall : (P.erase 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hxor : x ^^^ 2 ^ i = x ^^^ 2 ^ j := (htwo i hi).trans ((htwo j hj).symm)
    have hpow : (2 : ℕ) ^ i = 2 ^ j := by
      have hcancel := congrArg (fun t : ℕ => x ^^^ t) hxor
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hcancel
    exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
  -- Restoring index 0 adds at most one element.
  have hsubset : P ⊆ insert 0 (P.erase 0) := by
    intro i hi
    by_cases hi0 : i = 0
    · exact Finset.mem_insert.mpr (Or.inl hi0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hi0, hi⟩))
  calc
    P.card ≤ (insert 0 (P.erase 0)).card := Finset.card_le_card hsubset
    _ ≤ (P.erase 0).card + 1 := Finset.card_insert_le 0 (P.erase 0)
    _ ≤ 2 := by omega
