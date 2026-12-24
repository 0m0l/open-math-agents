import OMAReductions.R_oeis_a394258_R1
namespace OMA.R_oeis_a394258_R1_H1_R2
open OMA.S_oeis_a394258

/-- No prime gap of width at most twelve contains three prime-complete numbers. -/
def H1 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → q<r → r≤q+12 → (fiber q).ncard ≤ 2

/-- The remaining primes are followed by a gap wider than twelve. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → (∀ r : ℕ, q<r → r≤q+12 → ¬r.Prime) →
  (fiber q).ncard ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a394258_R1.H1 := by
  intro short long q hq
  by_cases hg : ∀ r : ℕ, q<r → r≤q+12 → ¬r.Prime
  · exact long q hq hg
  · push_neg at hg
    obtain ⟨r,hr1,hr2,hr⟩ := hg
    exact short q r hq hr hr1 hr2
end OMA.R_oeis_a394258_R1_H1_R2
