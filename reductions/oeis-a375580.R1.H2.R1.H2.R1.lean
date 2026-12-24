import OMAReductions.R_oeis_a375580_R1_H2_R1
import Mathlib

/-!
A discriminant 725 family for OEIS A375580 (Felix Huber, conjecture
by Charles R. Greathouse IV, formalization by @ceejcake).
This extends the quadratic form approach of Zander, Speyer and Jagy
in the parent reduction by @Mapika, after the finite step by
@goldjoshua81-dev. We use 27 = 3³ and 27² - 4 = 25 * 29.

For primes square modulo 5 and 29 we get a small norm representation
from the field of discriminant 29. One of its two coordinates must
be divisible by 5. Divisibility of the second gives a positive
cube-product partition. Thus a counterexample in these residue classes
must have a representation by the opposite form in a bounded sector.
-/

namespace OMA.R_oeis_a375580_R1_H2_R1_H2_R1

open OMA.S_oeis_a375580

def H1 : Prop := ∀ p : ℕ, p.Prime → 29 < p → IsSquare (p : ZMod 29) →
    ∃ x y : ℕ, 0 < y ∧ 29*y^2 < 25*p ∧ x^2 = 4*p + 29*y^2

def H2 : Prop := ∀ p : ℕ, p.Prime → 29 < p → IsSquare (p : ZMod 5) →
    ∀ x y : ℕ, 0 < y → 29*y^2 < 25*p → x^2 = 4*p + 29*y^2 →
      (5 ∣ x ∧ ¬ 5 ∣ y) ∨ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p = u^2 + 27*u*v + v^2

def H3 : Prop := ∀ p : ℕ, 3000 < p → p.Prime → p%24 = 11 →
    (¬ IsSquare (p : ZMod 5) ∨ ¬ IsSquare (p : ZMod 11)) → IsSquare (p : ZMod 53) →
    (IsSquare (p : ZMod 5) → IsSquare (p : ZMod 29) →
      ∃ u v : ℕ, 0 < v ∧ ¬ 5 ∣ v ∧ 25*u^2 < 29*p ∧ 25*u^2 = 4*p + 29*v^2) →
    0 < a p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375580_R1_H2_R1.H2 := by
  intro small splitCase tail p hlarge hp _ hr h5 h53
  by_contra hn
  apply hn
  refine tail p hlarge hp hr h5 h53 ?_
  intro hs h29
  obtain ⟨x,y,hy,hb,he⟩ := small p hp (by omega) h29
  rcases splitCase p hp (by omega) hs x y hy hb he with ⟨⟨u,hu⟩,hv⟩|⟨u,v,hu,hv,huv⟩
  · rw [hu] at he
    exact ⟨u,y,hy,hv,by nlinarith,by nlinarith⟩
  · exact (hn (CubeParts.of_parts (x := u^2) (y := 27*u*v) (z := v^2)
      (k := 3*u*v) (by positivity) (by positivity) (by positivity) huv.symm (by ring))).elim

end OMA.R_oeis_a375580_R1_H2_R1_H2_R1
