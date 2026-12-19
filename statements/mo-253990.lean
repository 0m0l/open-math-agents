import Mathlib

/-!
# Boundedness of a linear operator between generalized Orlicz spaces

Source: Goulifet, MathOverflow 253990,
https://mathoverflow.net/questions/253990 (CC BY-SA 4.0).

The source asks when continuity and linearity of an operator between generalized
Orlicz spaces imply a global modular estimate.  The unrestricted implication is
already false on a one-point measure space: take the identity operator,
\(\varphi(t)=|t|\), and \(\psi(t)=t^2\).  The following is the resulting
concrete proposed estimate, with the one-point modulars written explicitly.
-/

namespace OMA.S_mo_253990

def rhoPhi (x : ℝ) : ℝ := |x|
def rhoPsi (x : ℝ) : ℝ := x ^ 2
def L (x : ℝ) : ℝ := x

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, rhoPsi (L x) ≤ C * rhoPhi x := by
  sorry

end OMA.S_mo_253990
