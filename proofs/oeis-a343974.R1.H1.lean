import OMAReductions.R_oeis_a343974_R1

open OMA.S_oeis_a343974 in
theorem OMA.solution : OMA.R_oeis_a343974_R1.H1 := fun k hk ⟨r, hr⟩ => by
  have T {x : ℕ} (hx : x.Prime) (h : 3 ∣ x) : x = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).1 h).symm
  simp only [goldbachPrimes, Finset.disjoint_left, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hp hd => hd ⟨by omega, hp, Nat.odd_iff.2 (by omega), ?_⟩ ⟨by omega, hp, Nat.odd_iff.2 (by omega), ?_⟩, fun h6 hnp p ⟨_, pp, _, qp, _⟩ ⟨_, _, _, q2p, _⟩ => ?_⟩
  · rw [show k - (k - 3) = 3 by omega]; decide
  · rw [show k + 2 - (k - 3) = 5 by omega]; decide
  have := qp.two_le
  rcases (by omega : 3 ∣ k - p ∨ 3 ∣ k + 2 - p ∨ 3 ∣ p) with h | h | h
  · exact hnp (by rw [show k - 3 = p by have := T qp h; omega]; exact pp)
  · have := T q2p h; omega
  · exact hnp (by rw [show k - 3 = k - p by have := T pp h; omega]; exact qp)
