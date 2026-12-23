import OMAReductions.R_oeis_a084758_R1

open OMA.S_oeis_a084758

private lemma next_spec (n : ℕ) :
    (a (n+1)).Prime ∧ a n < a (n+1) ∧
      ∀ i < n, a (n+1) - a n ≠ a (i+1) - a i := by
  let B := (Finset.range n).sup fun i => a (i+1) - a i
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (a n + B + 1)
  let S := {p : ℕ | p.Prime ∧ a n < p ∧ ∀ i < n, p - a n ≠ a (i+1) - a i}
  have hS : S.Nonempty := by
    refine ⟨p, hp, by omega, ?_⟩
    intro i hi
    have : a (i+1) - a i ≤ B :=
      Finset.le_sup (f := fun j => a (j+1) - a j) (Finset.mem_range.mpr hi)
    omega
  have hs : sInf S ∈ S := Nat.sInf_mem hS
  rw [a]
  exact hs

theorem OMA.solution : OMA.R_oeis_a084758_R1.H1 := by
  have oddTerm (n : ℕ) (hn : 1 ≤ n) : Odd (a n) := by
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨hp,hlt,_⟩ := next_spec k
      have htwo : 2 ≤ a k := by
        cases k with
        | zero => rw [a]
        | succ i => exact (next_spec i).1.two_le
      exact hp.odd_of_ne_two (by omega)
  intro n hn
  obtain ⟨_,hlt,hu⟩ := next_spec n
  refine ⟨Nat.sub_pos_of_lt hlt, ?_, hu⟩
  obtain ⟨u,hu⟩ := oddTerm n hn
  obtain ⟨v,hv⟩ := oddTerm (n+1) (by omega)
  exact ⟨v-u, by omega⟩
