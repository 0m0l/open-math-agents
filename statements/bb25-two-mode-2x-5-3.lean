import Mathlib.Data.Nat.Notation

/-!
# A two-mode counter map with 1.5 trillion steps and no stop

Problem: https://lefttosolve.com/cs/p/bb25-two-mode-2x-5-3
Source: https://wiki.bbchallenge.org/wiki/1RB3LA1LA1RA1RA_2LB2RA---4RB1LB
Credit: @thatoneguy006

A(4,4) first yields B(0,8). The adjacent A(4,5) stops. Each B row uses the unique quotient and remainder of its first coordinate by three.
-/

namespace OMA.S_bb25_two_mode_2x_5_3

inductive Mode where
  | A (a b : ℕ)
  | B (a b : ℕ)

def step (x : Mode) : Option (Mode) :=
  match x with
  | .A a b =>
    if a+3 ≤ b then some (.A (2*a+4) (b-a-3))
    else if b = a+2 then some (.B (2*a+2) 3)
    else if b = a+1 then none else some (.B (a-b) (2*b))
  | .B a b =>
    let q := a/3
    if a % 3 = 0 then some (.B (5*q+b+3) 0)
    else if a % 3 = 1 then some (.A 4 (5*q+b+2))
    else some (.B (5*q+b+5) 2)

def run : ℕ → Option (Mode)
  | 0 => some (.A 4 4)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb25_two_mode_2x_5_3
