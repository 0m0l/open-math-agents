import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The Fermat-Catalan density heuristic with varying exponents

Source: https://mathoverflow.net/questions/107947 (Jonah Sinick)
Credit: @samuelkahessay

The question concerns the heuristic series. Use the condition α < 0
from the summation argument, which corrects the reversed inequality
in the introductory description. For the nontrivial powers in the
author's edit, the decade ending at 10^k can contribute only if it
reaches 2^max(d,e,f). The common positive factor C is arbitrary.

Compare the displayed uncorrected Q for d = e = 4, f ≥ 3 with the
corrected estimate over all ordered exponent triples and decades.
-/

namespace OMA.S_mo_107947

noncomputable section

def alpha (d e f : ℕ) : ℝ := 1 / (d : ℝ) + 1 / (e : ℝ) + 1 / (f : ℝ) - 1

def estimate (C : ℝ) (d e f k : ℕ) : ℝ :=
  if 0 < d ∧ 0 < e ∧ 0 < f ∧ alpha d e f < 0 ∧ 2 ^ max d (max e f) ≤ (10 : ℕ) ^ k
  then C * (10 : ℝ) ^ ((k : ℝ) * alpha d e f)
  else 0

theorem main :
    ∀ C : ℝ, 0 < C →
      (¬ Summable (fun n : ℕ => 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)))) ∧
      (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ d e f k : ℕ, estimate C d e f k ≤ C * r ^ (d + e + f + k)) ∧
      Summable (fun p : ℕ × ℕ × ℕ × ℕ => estimate C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  sorry

end

end OMA.S_mo_107947
