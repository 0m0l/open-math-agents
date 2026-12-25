import OMAReductions.R_oeis_a282561_R1
import Mathlib

/-!
# A282561 via a finite family of quartic forms

Credit: @pankajarm. Zhi-Wei Sun's conjecture at https://oeis.org/A282561,
statement by @JeremyDevs, existence branch of @simonchenjh98's PR #163391.

Rotate the first pair to (2x-y, x+2y). The first coordinate must be a
square, while a single mod-five condition and a cone inequality suffice
to invert the rotation over the naturals.

Completing the other square gives (2z+181w)^2 - 4·8190w². Factoring
the difference of squares and halving the two same-parity factors
gives u+v=2z+181w and uv=8190w². Distribute 8190 between u and v
and use the reduced slope of the product equation to extract a common
scale and two squares.

The resulting 48 ordered pairs AB=8190 give a finite family of binary
quartic forms with a square multiplier. The remaining universality
question H4 is open. The reverse implication below makes the change of
variables exact, including zero coordinates. No uniqueness assumption
or scaling descent is needed.
-/

namespace OMA.R_oeis_a282561_R1_H1_R1
open OMA.S_oeis_a282561

/-- Integral rotation and inverse on the first pair. -/
def H1 : Prop :=
  (∀ x y : ℕ, IsSquare (2 * (x : ℤ) - y) →
    ∃ t b : ℕ, t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧ 5*(x^2+y^2) = t^4+b^2) ∧
  (∀ t b : ℕ, t^2 ≤ 2*b → 5 ∣ 2*t^2+b →
    ∃ x y : ℕ, IsSquare (2 * (x : ℤ) - y) ∧ 5*(x^2+y^2) = t^4+b^2)

/-- A divisor-pair criterion for the second square. -/
def H2 : Prop :=
  ∀ z w : ℕ, IsSquare (4 * z ^ 2 + 724 * z * w + w ^ 2) ↔
    ∃ u v : ℕ, u*v = 8190*w^2 ∧ u+v = 2*z + 181*w

/-- All solutions of the product equation, allowing the axes. -/
def H3 : Prop :=
  ∀ u v w : ℕ, u*v = 8190*w^2 ↔
    ∃ A B r s g : ℕ, A*B = 8190 ∧ u = g*A*r^2 ∧ v = g*B*s^2 ∧ w = g*r*s

/-- The remaining problem uses only a fourth power, a square and a scaled quartic. -/
def H4 : Prop :=
  ∀ n : ℕ, ∃ t b A B r s g : ℕ, A*B = 8190 ∧ t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧
    181*(g*r*s) ≤ g*A*r^2 + g*B*s^2 ∧
    let D := g*A*r^2 + g*B*s^2 - 181*(g*r*s)
    Even D ∧ 20*n = 4*(t^4+b^2) + 5*(D^2 + 4*(g*r*s)^2)

theorem converse : H1 → H2 → H3 → OMA.R_oeis_a282561_R1.H1 → H4 := by
  intro rot cone rays all n
  have hn : 0 < a n := all n
  obtain ⟨⟨x,y,z,w⟩, he, hxy, hzw⟩ :=
    Set.nonempty_of_ncard_ne_zero (show a n ≠ 0 from hn.ne')
  change x^2 + y^2 + z^2 + w^2 = n at he
  obtain ⟨t,b,hle,hdiv,hrot⟩ := rot.1 x y hxy
  obtain ⟨u,v,hprod,hsum⟩ := (cone z w).mp hzw
  obtain ⟨A,B,r,s,g,hAB,rfl,rfl,rfl⟩ := (rays u v w).mp hprod
  refine ⟨t,b,A,B,r,s,g,hAB,hle,hdiv,by omega,?_⟩
  have D : g*A*r^2 + g*B*s^2 - 181*(g*r*s) = z+z := by omega
  exact ⟨⟨z,D⟩, by rw [D, ← hrot, ← he]; ring⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282561_R1.H1 := by
  intro rot cone rays cover n
  obtain ⟨t,b,A,B,r,s,g,hAB,hle,hdiv,hge,⟨z,hz⟩,he⟩ := cover n
  obtain ⟨x,y,hxy,hrot⟩ := rot.2 t b hle hdiv
  have hprod := (rays (g*A*r^2) (g*B*s^2) (g*r*s)).mpr ⟨A,B,r,s,g,hAB,rfl,rfl,rfl⟩
  have hzw := (cone z (g*r*s)).mpr ⟨_,_,hprod,by omega⟩
  have hm : P n x y z (g*r*s) := by
    refine ⟨?_,hxy,hzw⟩
    rw [hz, ← hrot] at he
    nlinarith only [he]
  unfold a
  refine (Set.ncard_pos ?_).mpr ⟨(x,y,z,g*r*s), hm⟩
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨i,j,k,l⟩ ⟨h,_,_⟩
  change i^2+j^2+k^2+l^2 = n at h
  change i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ l ≤ n
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

end OMA.R_oeis_a282561_R1_H1_R1
