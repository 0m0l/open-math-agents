import OMAStatements.S_oeis_a253609

-- Reduction oeis-a253609.R1 of A253609: Prime powers in the Yellowstone permutation A098550.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The conjecture says that in the Yellowstone permutation A098550 the prime powers of a fixed
-- prime come in increasing order of the exponent, and that prime(k)^j comes before prime(k+1)^j.
-- Both statements presuppose that these prime powers occur in the sequence at all. Three parts:
-- H1 (occurrence): every prime power prime(k)^i with i, k >= 1 occurs in A098550.
-- H2 (order inside one prime): positions holding prime(k)^i and prime(k)^(i+1) come in this order.
-- H3 (order across neighbouring primes): positions holding prime(k)^j and prime(k+1)^j come in this order.
-- main: take positions from H1 for the four prime powers involved and order them with H2 and H3.

open OMA.S_oeis_a253609

namespace OMA.R_oeis_a253609_R1

def H1 : Prop := ∀ i k : ℕ, 1 ≤ i → 1 ≤ k → ∃ p : ℕ, 1 ≤ p ∧ a p = pr k ^ i

def H2 : Prop := ∀ i k p q : ℕ, 1 ≤ i → 1 ≤ k → 1 ≤ p → 1 ≤ q →
  a p = pr k ^ i → a q = pr k ^ (i + 1) → p < q

def H3 : Prop := ∀ j k p q : ℕ, 1 ≤ j → 1 ≤ k → 1 ≤ p → 1 ≤ q →
  a p = pr k ^ j → a q = pr (k + 1) ^ j → p < q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a253609.main := by
  intro h1 h2 h3 i j k hi hj hk
  obtain ⟨p, hp, hpv⟩ := h1 i k hi hk
  obtain ⟨q, hq, hqv⟩ := h1 (i + 1) k (by omega) hk
  obtain ⟨r, hr, hrv⟩ := h1 j k hj hk
  obtain ⟨s, hs, hsv⟩ := h1 j (k + 1) hj (by omega)
  exact ⟨⟨p, q, hp, h2 i k p q hi hk hp hq hpv hqv, hpv, hqv⟩,
    ⟨r, s, hr, h3 j k r s hj hk hr hs hrv hsv, hrv, hsv⟩⟩

end OMA.R_oeis_a253609_R1
