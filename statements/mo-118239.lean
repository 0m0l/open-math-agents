import Mathlib

/-!
For a prime modulus p and 1 ≤ t < p, at least max(1, 2t - (p - 1))
residues in the interval [1,t] have their inverse in the same interval.
Each residue is counted once, as the first entry of an ordered inverse pair.

Source: https://mathoverflow.net/questions/118239
-/

namespace OMA.S_mo_118239

def interval (p t : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 t).image fun a : ℕ => (a : ZMod p)

def inversePairs (p t : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (interval p t).filter fun a => a⁻¹ ∈ interval p t

theorem main : ∀ (p t : ℕ) [Fact p.Prime], 1 ≤ t → t < p →
    max 1 (2 * t - (p - 1)) ≤ (inversePairs p t).card := by sorry

end OMA.S_mo_118239
