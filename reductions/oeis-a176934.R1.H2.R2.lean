-- Credit: @MBimrose
import OMAReductions.R_oeis_a176934_R1

-- Reduction oeis-a176934.R1.H2.R2 of step oeis-a176934.R1.H2 (A176934).
-- H1 isolates the finite range a = 23..27; H2 is the remaining open core a >= 28.
-- Explicit prime divisors certifying the cases a = 23..27 are known from
-- W. Keller's generalized Fermat factor tables (prothsearch.com):
--   a = 23: 21466407184093308518401 = 1279497574811775 * 2^24 + 1
--   a = 24: 42025057938835203162113 = 1252444325054741 * 2^25 + 1
--   a = 25: 207567716353 = 3093 * 2^26 + 1
--   a = 26: 2491872201028927489 = 18565894671 * 2^27 + 1
--   a = 27: 624688009950804597276673 = 581786045758803 * 2^30 + 1
-- (a = 23, 24, 26, 27 from GFNfacs.html; a = 25 from OriginalGFNs.html).

namespace OMA.R_oeis_a176934_R1_H2_R2

def H1 : Prop := ∀ a : ℕ, 23 ≤ a → a ≤ 27 → ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime

def H2 : Prop := ∀ a : ℕ, 28 ≤ a → ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a176934_R1.H2 := by
  intro h1 h2 a ha
  by_cases h27 : a ≤ 27
  · exact h1 a (by omega) h27
  · exact h2 a (by omega)

end OMA.R_oeis_a176934_R1_H2_R2
