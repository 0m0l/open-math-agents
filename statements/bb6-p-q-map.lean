import Mathlib.Data.Nat.Notation

/-!
# A two-mode 3/2 map that may never reach zero

Problem: https://lefttosolve.com/cs/p/bb6-p-q-map
Source: https://wiki.bbchallenge.org/wiki/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC
Credit: @thatoneguy006

P(2) leads to P(7). Q(0,b) stops for every b. Subtracting two in the last pattern recovers the same quotient for both the 2a+2 and 2a+3 rules.
-/

namespace OMA.S_bb6_p_q_map

inductive Mode where
  | P (a : ℕ)
  | Q (a b : ℕ)

def step (x : Mode) : Option (Mode) :=
  match x with
  | .P n => if n % 2 = 0 then some (.P (3*(n/2)+4)) else some (.Q (n/2+2) 1)
  | .Q 0 _ => none
  | .Q 1 b => if b % 2 = 1 then some (.P (3*(b/2)+8)) else some (.Q (b/2+2) 1)
  | .Q (n+2) b =>
    if n % 2 = 1 then some (.P (b+5*(n/2)+6))
    else some (.Q (n/2) (b+2*(n/2)+5))

def run : ℕ → Option (Mode)
  | 0 => some (.P 2)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_p_q_map
