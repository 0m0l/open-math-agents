import OMAReductions.R_oeis_a349661_R1_H2_R1

-- Reduction oeis-a349661.R1.H2.R1.H2.R1 of step oeis-a349661.R1.H2.R1.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a349661_R1_H2_R1_H2_R1

private theorem representation_iff (n : ℕ) :
    (∃ x y z w : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n) ↔
      (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
      (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  constructor
  · rintro ⟨x, y, z, w, h⟩
    cases w with
    | zero =>
      rw [pow_zero] at h
      rcases Nat.even_or_odd z with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hodd : 2*(x^4 + y^2 + 2*r^2) + 1 = 2*n := by rw [hr] at h; nlinarith
        omega
      · exact Or.inl ⟨x, y, r, by rw [hr] at h; nlinarith⟩
    | succ k =>
      rw [pow_succ 4 k] at h
      rcases Nat.even_or_odd z with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inr ⟨x, y, r, k, by rw [hr] at h; nlinarith⟩
      · have hodd : 2*(x^4 + y^2 + 2*r*(r+1) + 2*4^k) + 1 = 2*n := by
          rw [hr] at h
          nlinarith
        omega
  · rintro (⟨x, y, r, h⟩ | ⟨x, y, r, k, h⟩)
    · exact ⟨x, y, 2*r+1, 0, by rw [pow_zero]; nlinarith⟩
    · exact ⟨x, y, 2*r, k+1, by rw [pow_succ 4 k]; nlinarith⟩

private lemma square_mod_four (t : ℕ) : t^2 % 4 ≤ 1 := by
  rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, hq⟩
  · have heq : t^2 = 4*q^2 := by rw [hq]; ring
    omega
  · have heq : t^2 = 4*(q^2 + q) + 1 := by rw [hq]; ring
    omega

private lemma zero_power_mod_four {n x y r : ℕ}
    (h : n = x^4 + y^2 + 2*r*(r+1) + 1) : n%4 ≠ 0 := by
  have hp : (x^2)^2 = x^4 := by ring
  have hx : x^4 % 4 ≤ 1 := by
    rw [← hp]
    exact square_mod_four (x^2)
  have hy := square_mod_four y
  have hr : ∃ s, 2*r*(r+1) = 4*s := by
    rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q*(r+1), by rw [hq]; ring⟩
    · exact ⟨r*(q+1), by rw [hq]; ring⟩
  obtain ⟨s, hs⟩ := hr
  rw [hs] at h
  omega

private theorem representation_iff_of_multiple {n : ℕ} (hn : n%4 = 0) :
    (∃ x y z w : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n) ↔
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  rw [representation_iff]
  constructor
  · rintro (⟨x, y, r, h⟩ | h)
    · exact (zero_power_mod_four h hn).elim
    · exact h
  · exact Or.inr

/-- Outside the multiples of four, a shifted triangular form and the weighted
binary quadratic form are both available. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n%4 ≠ 0 →
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k)

/-- The remaining multiples of four require the form with a positive
power of four in the original equation. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n%4 = 0 → n%16 ≠ 0 →
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1_H2_R1.H2 := by
  intro other multiple n hn h16
  by_cases h4 : n%4 = 0
  · exact (representation_iff_of_multiple h4).mpr (multiple n hn h4 h16)
  · exact (representation_iff n).mpr (other n hn h4)

end OMA.R_oeis_a349661_R1_H2_R1_H2_R1
