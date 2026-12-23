import OMAStatements.S_oeis_a064237

-- Credit: @TheBeems
-- Wilson branch: desk #479029. H1 is Morley's congruence modulo p^2.
-- Related formalization: OeisA179524.conjecture2.R1, private morley_data.

namespace OMA.R_oeis_a064237_R1

def H1 : Prop :=
  ∀ m : ℕ, (m + m + 1).Prime → 2 ≤ m →
    ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
      ((m + m).choose m : ℤ) - (-1 : ℤ) ^ m * 4 ^ (m + m)

def H2 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < m ∧ 2 ≤ m ∧ (m + m + 1).Prime ∧
    ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
      (-1 : ℤ) ^ m * (4 ^ m * (m.factorial : ℤ)) ^ 2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064237.main := by
  intro h1 h2 hfin
  obtain ⟨B, hb⟩ := hfin.bddAbove
  obtain ⟨m, hm, h2m, hp, hs⟩ := h2 B
  have hc : ((m + m).choose m : ℤ) * m.factorial * m.factorial =
      ((m + m).factorial : ℤ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m m
  have hd : ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣ ((m + m).factorial : ℤ) + 1 := by
    have hu := dvd_add (dvd_mul_of_dvd_left (h1 m hp h2m) ((m.factorial : ℤ) ^ 2)) hs
    have factor (a b x y : ℤ) :
        a * y * y + 1 = (a - b * (x * x)) * y ^ 2 + (b * (x * y) ^ 2 + 1) := by
      ring
    rw [pow_add (4 : ℤ) m m] at hu
    rw [← hc, factor _ ((-1 : ℤ) ^ m) ((4 : ℤ) ^ m) _]
    exact hu
  have hnat : (m + m + 1) ^ 2 ∣ (m + m).factorial + 1 := by exact_mod_cast hd
  have hns : ¬ Squarefree ((m + m).factorial + 1) := by
    intro hsquare
    rw [pow_two] at hnat
    have hunit := hsquare (m + m + 1) hnat
    have := Nat.isUnit_iff.mp hunit
    omega
  have hle : m + m ≤ B :=
    hb (show m + m ∈ {k : ℕ | 1 ≤ k ∧ ¬ Squarefree (k.factorial + 1)} from ⟨by omega, hns⟩)
  omega

end OMA.R_oeis_a064237_R1
