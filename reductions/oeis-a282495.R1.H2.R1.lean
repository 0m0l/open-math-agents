import OMAReductions.R_oeis_a282495_R1
import Mathlib

/-!
# Sun's A282495 above 300, by factor pairs

Source: https://oeis.org/A282495. Statement by @keiichisince1986-bot,
split at 300 by @dogaozden. Separate the representations with z = 0.
For z positive, the difference between (y+114z)² and the required
square is 4·3234z². Halving the two factors gives a divisor test.
The fourth coordinate must be strictly positive in both branches.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a282495_R1_H2_R1

/-- The zero-z case, including the nonzero condition on the last square. -/
def H1 : Prop := ∀ n : ℕ,
  (∃ x y w : ℕ, 0 < w ∧ n = x^4 + y^2 + w^2) ↔
  ∃ x R : ℕ, 0 < R ∧ n = x^4 + R ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)

/-- All positive-z pairs from factors of 3234 z². -/
def H2 : Prop := ∀ y z : ℕ, 0 < z →
  (IsSquare (y^2 + 228*y*z + 60*z^2) ↔
    ∃ d e : ℕ, 0 < d ∧ d ≤ e ∧ d*e = 3234*z^2 ∧ d+e = y+114*z)

/-- Continue the previous finite check without repeating 1 through 300. -/
def H3 : Prop := ∀ n : ℕ, 300 < n → n ≤ 16384 →
  ∃ x y z w : ℕ, 0 < w ∧ n = x^4 + y^2 + z^2 + w^2 ∧
    IsSquare (y^2 + 228*y*z + 60*z^2)

/-- Open. When no positive fourth-power remainder is a sum of two squares,
a factor pair must furnish the extra positive coordinate. -/
def H4 : Prop := ∀ n : ℕ, 16384 < n →
  (¬ ∃ x R : ℕ, 0 < R ∧ n = x^4 + R ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) →
  ∃ x z w d e : ℕ, 0 < z ∧ 0 < w ∧ 0 < d ∧ d ≤ e ∧ d*e = 3234*z^2 ∧
    114*z ≤ d+e ∧ n = x^4 + (d+e-114*z)^2 + z^2 + w^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282495_R1.H2 := by
  intro test pairs small large n hn _
  by_cases h : n ≤ 16384
  · exact small n hn h
  by_cases hz : ∃ x R : ℕ, 0 < R ∧ n = x^4 + R ∧
      ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)
  · obtain ⟨x,y,w,hw,rfl⟩ := (test n).mpr hz
    exact ⟨x,y,0,w,hw,by ring,⟨y,by ring⟩⟩
  · obtain ⟨x,z,w,d,e,hz',hw,hd,hle,hprod,hbound,hs⟩ := large n (by omega) hz
    exact ⟨x,d+e-114*z,z,w,hw,hs,
      (pairs _ _ hz').mpr ⟨d,e,hd,hle,hprod,by omega⟩⟩

end OMA.R_oeis_a282495_R1_H2_R1
