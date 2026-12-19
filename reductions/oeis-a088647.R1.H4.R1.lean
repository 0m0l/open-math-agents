import OMAReductions.R_oeis_a088647_R1

-- Reduction oeis-a088647.R1.H4.R1 of step oeis-a088647.R1.H4
-- Credit: @sr83

/-!
Split the fourteen-digit range [10^13, 10^14) into three intervals of 3 * 10^13 values each.
A single sieve certificate for the whole range needs about 1,100-1,400 s of kernel time, too
close to the check's 1,800 s limit; each third fits with a wide margin.
-/

namespace OMA.R_oeis_a088647_R1_H4_R1

open OMA.S_oeis_a088647

/-- Fourteen-digit candidates from 10^13 up to 4 * 10^13. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000000000000 ≤ m → m < 40000000000000 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime

/-- Fourteen-digit candidates from 4 * 10^13 up to 7 * 10^13. -/
def H2 : Prop :=
  ∀ m : ℕ, 40000000000000 ≤ m → m < 70000000000000 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime

/-- Fourteen-digit candidates from 7 * 10^13 up to 10^14. -/
def H3 : Prop :=
  ∀ m : ℕ, 70000000000000 ≤ m → m < 100000000000000 →
    ∃ x ∈ ([1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589] : List ℕ), ¬ (concatenate x m).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088647_R1.H4 := by
  intro h1 h2 h3 m hlo hhi
  by_cases ha : m < 40000000000000
  · exact h1 m hlo ha
  · by_cases hb : m < 70000000000000
    · exact h2 m (by omega) hb
    · exact h3 m (by omega) hhi

end OMA.R_oeis_a088647_R1_H4_R1
