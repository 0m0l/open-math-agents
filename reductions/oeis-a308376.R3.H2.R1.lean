import OMAReductions.R_oeis_a308376_R3

namespace OMA.R_oeis_a308376_R3_H2_R1

/-- Primes `p ≡ 1 (mod 4)` outside `{5, 7, 11, 43, 79}`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p % 4 = 1 → p ∉ ({5, 7, 11, 43, 79} : Finset ℕ) →
    ∃ x : ZMod p, x ≠ 0 ∧ IsSquare (x.val + (x⁻¹).val)

/-- Primes `p ≡ 3 (mod 4)` outside `{5, 7, 11, 43, 79}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p % 4 = 3 → p ∉ ({5, 7, 11, 43, 79} : Finset ℕ) →
    ∃ x : ZMod p, x ≠ 0 ∧ IsSquare (x.val + (x⁻¹).val)

theorem main : H1 → H2 → OMA.R_oeis_a308376_R3.H2 := by
  intro h1 h2 p hp hp3 hnot
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with hm1 | hm3
  · exact h1 p hp hp3 hm1 hnot
  · exact h2 p hp hp3 hm3 hnot

end OMA.R_oeis_a308376_R3_H2_R1
