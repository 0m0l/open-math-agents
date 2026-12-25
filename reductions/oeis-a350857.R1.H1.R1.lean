import OMAReductions.R_oeis_a350857_R1
import Mathlib

/-!
# Zhi-Wei Sun, A350857, Conjecture 1, even part

Source: https://oeis.org/A350857. @JeremyDevs formalized the statement and
@loopstudioapp split off the two-square cases, the exceptions and odd inputs.
@KishanBagaria's separate R2 proposal (#214458) uses eighth-power scaling.
Here the 256 lift has an exact converse for representations with even x.
This reduces the even part without using the odd part or assuming that
either exception is represented. For the remaining even inputs use a prime
factor test on the difference from a weighted fourth and eighth power.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a350857_R1_H1_R1

/-- Two successive divisions by 16 recover the original representation. -/
def H1 : Prop := ∀ n : ℕ,
  (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2*w^4 + x^4 + y^2 + z^2) ↔
  ∃ w x y z : ℕ, Even x ∧ (IsSquare w ∨ IsSquare x) ∧
    256*n = 2*w^4 + x^4 + y^2 + z^2

/-- Eliminate the quadratic coordinates and the square constraint on a base. -/
def H2 : Prop := ∀ n : ℕ,
  (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2*w^4 + x^4 + y^2 + z^2) ↔
  ∃ a b R : ℕ, (n = 2*a^8 + b^4 + R ∨ n = 2*a^4 + b^8 + R) ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)

/-- Include zero and sums of two squares in the finite range. -/
def H3 : Prop := ∀ n : ℕ, Even n → n ≤ 32768 →
  ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2*w^4 + x^4 + y^2 + z^2

/-- Open. Only large even n with 2-adic valuation at most eight remain. -/
def H4 : Prop := ∀ n : ℕ, Even n → 32768 < n → ¬ 512 ∣ n →
  (¬ ∃ y z : ℕ, n = y^2 + z^2) →
  ∃ a b R : ℕ, (n = 2*a^8 + b^4 + R ∨ n = 2*a^4 + b^8 + R) ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350857_R1.H1 := by
  intro lift test small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro he hn
    by_cases h : n ≤ 32768
    · exact small n he h
    by_cases hd : 512 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : ¬ ∃ y z : ℕ, 2*k = y^2 + z^2 := by
        rintro ⟨y,z,hy⟩
        exact hn ⟨16*y,16*z,by linear_combination 256 * hy⟩
      obtain ⟨w,x,y,z,_,hs,hu⟩ :=
        (lift (2*k)).mp (ih (2*k) (by omega) ⟨k, by omega⟩ hk)
      exact ⟨w,x,y,z,hs,by omega⟩
    · exact (test n).mpr (large n he (by omega) hd hn)

end OMA.R_oeis_a350857_R1_H1_R1
