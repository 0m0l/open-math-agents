import OMAReductions.R_oeis_a368546_R1
-- Step oeis-a368546.R1.H1: hypothesis H1 of reduction oeis-a368546.R1
-- Credit: @lennyRug
-- Finite Markov-uniqueness check for c ≤ 13. A single decidable lemma (over 14^3 cases) shows that
-- a sorted Markov triple with c ≤ 13 has a = 1 and b = bOf c; applying it to both triples gives
-- a = a' and b = b'.

open OMA.S_oeis_a368546

namespace OMA.A368546Small

def bOf (c : ℕ) : ℕ := if c = 5 then 2 else if c = 13 then 5 else 1

set_option maxRecDepth 100000 in
theorem canon :
    ∀ a ∈ Finset.range 14, ∀ b ∈ Finset.range 14, ∀ c ∈ Finset.range 14,
    a ≤ b → b ≤ c →
    (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) →
    a = 1 ∧ b = bOf c := by decide

end OMA.A368546Small

open OMA.A368546Small in
theorem OMA.solution : OMA.R_oeis_a368546_R1.H1 := by
  intro a b c a' b' hc hab hbc ha'b' hb'c hm hm'
  have h1 := canon a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
    c (Finset.mem_range.mpr (by omega)) hab hbc hm
  have h2 := canon a' (Finset.mem_range.mpr (by omega)) b' (Finset.mem_range.mpr (by omega))
    c (Finset.mem_range.mpr (by omega)) ha'b' hb'c hm'
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
