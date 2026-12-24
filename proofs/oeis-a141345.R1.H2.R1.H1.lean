import OMAReductions.R_oeis_a141345_R1_H2_R1
import Mathlib

-- Step oeis-a141345.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a141345.R1.H2.R1
-- For p = 5 take n = 24: it has 8 divisors and every 0 < m < 24 has fewer, and the least prime above 24 is 29.

namespace A141345Aux

lemma hc24 : OMA.S_oeis_a141345.IsHighlyComposite 24 := by
  unfold OMA.S_oeis_a141345.IsHighlyComposite
  refine ⟨by norm_num, ?_⟩
  have h : ∀ m, m < 24 → 0 < m → m.divisors.card < (24 : ℕ).divisors.card := by decide +kernel
  intro m hm0 hm
  exact h m hm hm0

lemma pd24 : OMA.S_oeis_a141345.primeDistance 24 = 5 := by
  unfold OMA.S_oeis_a141345.primeDistance
  have h : Nat.find (Nat.exists_infinite_primes (24 + 1)) = 29 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro n hn ⟨h1, h2⟩
    have h1' : 25 ≤ n := by omega
    interval_cases n <;> norm_num at h2
  rw [h]

end A141345Aux

theorem OMA.solution : OMA.R_oeis_a141345_R1_H2_R1.H1 := by
  intro p _ _ hp
  subst hp
  exact ⟨24, A141345Aux.hc24, A141345Aux.pd24⟩
