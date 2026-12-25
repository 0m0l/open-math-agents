import OMAReductions.R_oeis_a213525_R1
import Mathlib

-- Credit: @pankajarm
/-!
# OEIS A213525, a binary norm test for the sum of three nonagonal numbers

https://oeis.org/A213525, formalized by Sudharsan Rajendiran.
The parent reduction by @thatoneguy006 (#125799) completes the squares.

Write u = a+b+c, v = a-b, w = b-c for the indices. Then
  6n + 15u = 7u² + 14(v² + vw + w²).
Thus u ≡ n modulo 7 and increasing u by 7 decreases the required norm
by 7u+17. At the largest possible u the norm q is so small that any
integral representation of q works up to simultaneous negation, even
when one of the original indices has to be zero. For instance q = 1
works for the infinite family u = 6k+4, n = 42k² + 41k + 11.

H4 is the remaining search at smaller sums of indices when this first
test fails. The size and congruence conditions there are exactly the ones
needed for the three indices, with no extra restrictions on their order.
-/

namespace OMA.R_oeis_a213525_R1_H2_R1

/-- The last admissible sum of indices has a uniformly small norm target. -/
def H1 : Prop := ∀ n : ℕ, 1274522 < n → ∃ u q : ℤ, 0 ≤ u ∧ 0 ≤ q ∧
  6*(n:ℤ)+15*u = 7*u^2+14*q ∧ 6*(n:ℤ)+15*(u+7) < 7*(u+7)^2 ∧ 4*q ≤ u^2

/-- A free binary norm witness in the small range can always be oriented. -/
def H2 : Prop := ∀ (n : ℕ) (u v w : ℤ), 0 ≤ u →
  6*(n:ℤ)+15*u = 7*u^2+14*(v^2+v*w+w^2) → 4*(v^2+v*w+w^2) ≤ u^2 →
  (3 ∣ u-v-2*w ∧ 0 ≤ u+2*v+w ∧ 0 ≤ u-v+w ∧ 0 ≤ u-v-2*w) ∨
  (3 ∣ u+v+2*w ∧ 0 ≤ u-2*v-w ∧ 0 ≤ u+v-w ∧ 0 ≤ u+v+2*w)

/-- Decode any oriented witness into the signed squares of the parent. -/
def H3 : Prop := ∀ (n : ℕ) (u v w : ℤ),
  6*(n:ℤ)+15*u = 7*u^2+14*(v^2+v*w+w^2) → (3 ∣ u-v-2*w ∧ 0 ≤ u+2*v+w ∧ 0 ≤ u-v+w ∧ 0 ≤ u-v-2*w) →
  ∃ x y z : ℤ, (-5 ≤ x ∧ 14 ∣ x+5) ∧ (-5 ≤ y ∧ 14 ∣ y+5) ∧
    (-5 ≤ z ∧ 14 ∣ z+5) ∧ 56*(n:ℤ)+75 = x^2+y^2+z^2

/-- If the top level is not a norm, find a witness at a strictly smaller level. -/
def H4 : Prop := ∀ n : ℕ, 1274522 < n → ∀ u q : ℤ, 0 ≤ u → 0 ≤ q →
  6*(n:ℤ)+15*u = 7*u^2+14*q → 6*(n:ℤ)+15*(u+7) < 7*(u+7)^2 →
  (¬ ∃ v w : ℤ, q = v^2+v*w+w^2) →
  ∃ s v w : ℤ, 0 ≤ s ∧ s < u ∧ 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2) ∧
    3 ∣ s-v-2*w ∧ 0 ≤ s+2*v+w ∧ 0 ≤ s-v+w ∧ 0 ≤ s-v-2*w

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a213525_R1.H2 := by
  intro top orient decode lower n hn
  obtain ⟨u,q,hu,hq,eq,last,small⟩ := top n hn
  by_cases norm : ∃ v w : ℤ, q = v^2+v*w+w^2
  · obtain ⟨v,w,rfl⟩ := norm
    rcases orient n u v w hu eq small with h | h
    · exact decode n u v w eq h
    · exact decode n u (-v) (-w) (by simpa using eq) (by omega)
  · obtain ⟨s,v,w,_,_,e,h⟩ := lower n hn u q hu hq eq last norm
    exact decode n s v w e h

end OMA.R_oeis_a213525_R1_H2_R1
