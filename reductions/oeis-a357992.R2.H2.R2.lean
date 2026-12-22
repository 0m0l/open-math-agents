import OMAReductions.R_oeis_a357992_R2

-- Reduction oeis-a357992.R2.H2.R2 of step oeis-a357992.R2.H2 (A357992). Credit: @nunukim.
-- Builds on the reduction oeis-a357992.R2 by @loredan1994 and its lemmas. A second, sharper split than
-- oeis-a357992.R2.H2.R1: H1 (double fallback) holds for every sequence obeying the recurrence and has a
-- complete proof, to be filed as the proof of the step; H2 is the only part that needs the start 1, 2, 3
-- (it fails for perturbed starts). In 10^6 terms of the real sequence the hypotheses of H2 never occur.
/-! A357992: the composite-fallback hypothesis `OMA.R_oeis_a357992_R2.H2` is split into a
"double fallback" theorem (H1) and the absence of that double fallback at an isolated birth (H2).

Step `m+3` of the sequence has source `a (m+1)` and intermediate term `a (m+2)`; it is a
fallback step, with radical `rad (a (m+1))`, when `newPrimes (a (m+1)) (a (m+2)) = ∅`. -/
namespace OMA.R_oeis_a357992_R2_H2_R2
open OMA.S_oeis_a357992 Lag357992 OMA.R_oeis_a357992_R2

/-- Double fallback. Let the first multiple `a (n+3)` of a prime `p` be produced by a fallback
step whose radical `rad (a (n+1))` is not prime. Then either the step after next (source
`a (n+2)`) is again a fallback step, or the step two places earlier (source `a (n-1)`) is a
fallback step with the same radical and its output `a (n+1)` is large:
`p * rad (a (n+1)) < minFac (a (n+1)) * a (n+1)`. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) →
    newPrimes (a (n+1)) (a (n+2)) = ∅ → ¬(rad (a (n+1))).Prime →
    newPrimes (a (n+2)) (a (n+3)) = ∅ ∨
    ∃ k, 1 ≤ k ∧ k+1 = n ∧ newPrimes (a k) (a (k+1)) = ∅ ∧ rad (a k) = rad (a (n+1)) ∧
      p * rad (a (n+1)) < (a (n+1)).minFac * a (n+1)

/-- No double fallback at an isolated birth. Let the first multiple `a (k+4)` of a prime
`p ≥ 5` be produced by a fallback step (source `a (k+2)`), with `p ∤ a (k+5)`, the following
step (source `a (k+3)`) not a fallback step, and the step two places earlier (source `a k`) a
fallback step with the same radical and large output `a (k+2)`. Then the radical is prime. -/
def H2 : Prop := ∀ (a : ℕ → ℕ), IsSeq a → ∀ k p : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    (∀ j ≤ k+3, ¬p ∣ a j) → p ∣ a (k+4) → ¬p ∣ a (k+5) →
    newPrimes (a (k+2)) (a (k+3)) = ∅ → newPrimes (a (k+3)) (a (k+4)) ≠ ∅ →
    newPrimes (a k) (a (k+1)) = ∅ → rad (a k) = rad (a (k+2)) →
    p * rad (a (k+2)) < (a (k+2)).minFac * a (k+2) →
    (rad (a (k+2))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a357992_R2.H2 := by
  intro df ndf a h n p hp h5 fresh div miss empty notprime s hs sR _ sm
  exfalso
  by_cases nxt : newPrimes (a (n+2)) (a (n+3)) = ∅
  · have adm : (∃ q ∈ newPrimes (a (n+2)) (a (n+3)), q ∣ a (n+4)) ∨
        (newPrimes (a (n+2)) (a (n+3)) = ∅ ∧ rad (a (n+2)) ∣ a (n+4)) :=
      (h.2.2.2 (n+1)).1.2.2
    have x0 : a (n+1) ≠ 0 := (pos_term h _).ne'
    have y0 : a (n+2) ≠ 0 := (pos_term h _).ne'
    have sx : s ∣ a (n+1) := sR.trans (Nat.prod_primeFactors_dvd _)
    have sy : s ∣ a (n+2) := by
      by_contra no
      have mem : s ∈ newPrimes (a (n+1)) (a (n+2)) :=
        Finset.mem_filter.mpr ⟨hs.mem_primeFactors sx x0, no⟩
      rw [empty] at mem
      exact absurd mem (Finset.notMem_empty s)
    have sr : s ∣ rad (a (n+2)) := Finset.dvd_prod_of_mem id (hs.mem_primeFactors sy y0)
    rcases adm with ⟨q, mem, _⟩ | ⟨_, d⟩
    · rw [nxt] at mem; exact absurd mem (Finset.notMem_empty q)
    · exact sm (sr.trans d)
  · rcases df a h n p hp fresh div empty notprime with e | ⟨k, k1, rfl, ek, rk, big⟩
    · exact nxt e
    · exact notprime (ndf a h k p hp h5 k1 fresh div miss empty nxt ek rk big)

end OMA.R_oeis_a357992_R2_H2_R2
