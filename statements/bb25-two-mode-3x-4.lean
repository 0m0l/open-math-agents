import Mathlib.Data.Nat.Notation

/-!
# A two-mode counter map from BB(2,5)

Problem: https://lefttosolve.com/cs/p/bb25-two-mode-3x-4
Source: https://wiki.bbchallenge.org/wiki/1RB3LA1LA1RA3RA_2LB2RA---4RB1LB
Credit: @thatoneguy006

B(2,7) goes to B(11,5). A(6,13) stops. For the B residue zero case, second coordinates entering B are at least five except for B(3a+4,2), which has residue one. Thus 7q+b-4 is safe. In the leftover even and odd rows the guards ensure safe subtraction.
-/

namespace OMA.S_bb25_two_mode_3x_4

inductive Mode where
  | A (a b : ℕ)
  | B (a b : ℕ)

def step (x : Mode) : Option (Mode) :=
  match x with
  | .A a b =>
    if 2*a+3 ≤ b then some (.A (3*a+4) (b-2*a-3))
    else if b = 2*a+2 then some (.B (3*a+4) 2)
    else if b = 2*a+1 then none
    else if b = 2*a then some (.B (3*a+1) 7)
    else if b+2 = 2*a then some (.B (3*a+1) 5)
    else if b % 2 = 0 then some (.B (a-b/2-2) (3*(b/2)+7))
    else some (.B (a-b/2-1) (3*(b/2)+5))
  | .B a b =>
    let q := a/3
    if a % 3 = 0 then some (.A 6 (7*q+b-4))
    else if a % 3 = 1 then some (.B (7*q+b+1) 7)
    else some (.B (7*q+b+4) 5)

def run : ℕ → Option (Mode)
  | 0 => some (.B 2 7)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb25_two_mode_3x_4
