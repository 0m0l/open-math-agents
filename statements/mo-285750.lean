import Mathlib

/-!
# Gauss's lemma and Zolotarev's lemma

Source: https://mathoverflow.net/questions/285750

The question compares the two lemmas used in proofs of quadratic reciprocity, stated there as:
* Gauss's lemma: (a/p) = (-1)^n, where n is the number of x in {1, ..., (p-1)/2} for which the
  least positive residue of a x is greater than p/2;
* Zolotarev's lemma: (a/p) is the sign of the permutation induced by multiplication by a on the
  nonzero residues mod p.
Formalized: both identities, for an odd prime p and a not divisible by p.
-/

open Finset

namespace OMA.S_mo_285750

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (a : ℤ) (ha : (a : ZMod p) ≠ 0),
    legendreSym p a = (-1) ^ #{x ∈ Ico 1 (p / 2).succ | p / 2 < (a * x.cast : ZMod p).val} ∧
    legendreSym p a = ((Equiv.Perm.sign (Equiv.mulLeft (Units.mk0 (a : ZMod p) ha)) : ℤˣ) : ℤ) := by
  sorry

end OMA.S_mo_285750
