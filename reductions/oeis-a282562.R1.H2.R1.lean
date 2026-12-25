import OMAReductions.R_oeis_a282562_R1
import Mathlib

/-!
# A282562 via a quartic norm and divisors of 3080 w²

Zhi-Wei Sun https://oeis.org/A282562, positivity assertion only.
Statement by @keiichisince1986-bot. The reduction of @dogaozden
in #96064 handles n ≤ 300 separately.

Take b = x + 2y and 2x - y = a². The other pair is encoded by
factoring the difference between (3z + 111w)² and the requested
quadratic square. Dividing the two factors by two makes their product
3080 w². For positive w one need only try divisors d ≤ 55w.
At w = 0, d = 0 and e = 3z give the boundary family.
H4 is the open covering problem for these two sets of norms.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a282562_R1_H2_R1

/-- Rotate the first pair and characterize its inverse lattice. -/
def H1 : Prop := ∀ m : ℕ,
  (∃ x y : ℕ, m = 5 * (x^2 + y^2) ∧ IsSquare (2*x - y : ℤ)) ↔
  ∃ a b : ℕ, m = a^4 + b^2 ∧ a^2 ≤ 2*b ∧ 5 ∣ b + 2*a^2

/-- Complementary divisors with a linear lower bound and one residue test. -/
def H2 : Prop := ∀ m : ℕ,
  (∃ z w : ℕ, m = 9 * (z^2 + w^2) ∧ IsSquare (9*z^2 + 666*z*w + w^2)) ↔
  ∃ w d e : ℕ, m = (d + e - 111*w)^2 + 9*w^2 ∧
    d*e = 3080*w^2 ∧ d ≤ 55*w ∧ 111*w ≤ d+e ∧ 3 ∣ d+e

/-- Consecutive initial values for descent by 16. -/
def H3 : Prop := ∀ n : ℕ, 300 < n → n ≤ 16384 →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (2*x - y : ℤ) ∧
    IsSquare (9*z^2 + 666*z*w + w^2)

/-- Remaining additive covering question with neither square constraint. -/
def H4 : Prop := ∀ n : ℕ, 16384 < n → ¬ 16 ∣ n →
  ∃ a b w d e : ℕ, a^2 ≤ 2*b ∧ 5 ∣ b + 2*a^2 ∧
    d*e = 3080*w^2 ∧ d ≤ 55*w ∧ 111*w ≤ d+e ∧ 3 ∣ d+e ∧
    45*n = 9*(a^4 + b^2) + 5*((d+e-111*w)^2 + 9*w^2)

theorem norm_test (h₁ : H1) (h₂ : H2) (n : ℕ) :
    (∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (2*x - y : ℤ) ∧
      IsSquare (9*z^2 + 666*z*w + w^2)) ↔
    ∃ a b w d e : ℕ, a^2 ≤ 2*b ∧ 5 ∣ b + 2*a^2 ∧
      d*e = 3080*w^2 ∧ d ≤ 55*w ∧ 111*w ≤ d+e ∧ 3 ∣ d+e ∧
      45*n = 9*(a^4 + b^2) + 5*((d+e-111*w)^2 + 9*w^2) := by
  constructor
  · rintro ⟨x,y,z,w,rfl,hx,hz⟩
    obtain ⟨a,b,h,ha,hb⟩ := (h₁ (5*(x^2+y^2))).mp ⟨x,y,rfl,hx⟩
    obtain ⟨u,d,e,k,hp,hd,hl,hr⟩ := (h₂ (9*(z^2+w^2))).mp ⟨z,w,rfl,hz⟩
    refine ⟨a,b,u,d,e,ha,hb,hp,hd,hl,hr,?_⟩
    rw [← h, ← k]
    ring
  · rintro ⟨a,b,w,d,e,ha,hb,hp,hd,hl,hr,he⟩
    obtain ⟨x,y,h,hx⟩ := (h₁ (a^4+b^2)).mpr ⟨a,b,rfl,ha,hb⟩
    obtain ⟨z,u,k,hz⟩ := (h₂ ((d+e-111*w)^2+9*w^2)).mpr ⟨w,d,e,rfl,hp,hd,hl,hr⟩
    rw [h,k] at he
    exact ⟨x,y,z,u,by omega,hx,hz⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282562_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 16384
    · exact h₃ n hn small
    by_cases div : 16 ∣ n
    · obtain ⟨m,rfl⟩ := div
      obtain ⟨x,y,z,w,eq,⟨a,ha⟩,b,hb⟩ := ih m (by omega) (by omega)
      refine ⟨4*x,4*y,4*z,4*w,?_,⟨2*a,?_⟩,4*b,?_⟩
      · rw [eq]
        ring
      · push_cast
        linear_combination 4 * ha
      · linear_combination 16 * hb
    exact (norm_test h₁ h₂ n).mpr (h₄ n (by omega) div)

end OMA.R_oeis_a282562_R1_H2_R1
