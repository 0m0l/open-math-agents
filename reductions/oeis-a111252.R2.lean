import OMAStatements.S_oeis_a111252

/-! Apply the exceptional-set bound of Bazzanella, Primes between consecutive
squares, Archiv der Mathematik 75 (2000), Theorem 1, to endpoint cutoff
`m^6` and exponent parameter `1/12`. This yields the first hypothesis,
since the endpoints of the intervals are never prime. The second
hypothesis follows from Chebyshev's lower bound for prime counting.
The counting argument was identified in desk note 548972. -/

namespace OMA.R_oeis_a111252_R2

open OMA.S_oeis_a111252 Finset

/-- The number of prime-free consecutive-square intervals with index below
`m^3` is bounded by a constant times `m^2`. -/
def H1 : Prop := ∃ C B : ℕ, ∀ m ≥ B,
  ((range (m^3)).filter fun k =>
    ((Ioo (k^2) ((k+1)^2)).filter Nat.Prime).card = 0).card ≤ C*m^2

/-- Prime widths outnumber any fixed multiple of `m^2` at sufficiently large
choices of the cubic index cutoff. -/
def H2 : Prop := ∀ C B : ℕ, ∃ m ≥ B,
  C*m^2 < ((range (m^3)).filter fun k => (2*k+1).Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111252.main := by
  intro hexceptions hwidths
  obtain ⟨C, B, hC⟩ := hexceptions
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨m, hm, hwidth⟩ := hwidths (C+a+1) (max B 1)
  let widths := (range (m^3)).filter fun k => (2*k+1).Prime
  let failures := (range (m^3)).filter fun k =>
    ((Ioo (k^2) ((k+1)^2)).filter Nat.Prime).card = 0
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hbound : failures.card ≤ C*m^2 := hC m ((le_max_left _ _).trans hm)
  by_contra! hn
  have hincl : widths ⊆ failures ∪ range (a+1) := by
    intro k hk
    obtain ⟨hkR, hkP⟩ := mem_filter.mp hk
    by_cases hkA : k ≤ a
    · exact mem_union_right _ (mem_range.mpr (by omega))
    apply mem_union_left
    refine mem_filter.mpr ⟨hkR, card_eq_zero.mpr ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hpI
    have hgap : (k+1)^2 - k^2 = 2*k+1 := by
      rw [show (k+1)^2 = (2*k+1) + k^2 by ring, Nat.add_sub_cancel]
    have hterm : SurroundingSquareGapPrime p := ⟨hpP, k, hlo, hhi, hgap ▸ hkP⟩
    have hak : a < k := by omega
    exact (not_lt_of_ge (hn p hterm)) (hak.trans_le ((Nat.le_pow (by decide)).trans hlo.le))
  have hcard : widths.card ≤ failures.card + (a+1) := by
    calc
      _ ≤ (failures ∪ range (a+1)).card := card_le_card hincl
      _ ≤ _ := by simpa using card_union_le failures (range (a+1))
  have hmul : a+1 ≤ (a+1)*m^2 := by
    have hm2 : 1 ≤ m^2 := by simpa using Nat.pow_le_pow_left hm1 2
    simpa using Nat.mul_le_mul_left (a+1) hm2
  change (C+a+1)*m^2 < widths.card at hwidth
  rw [show C+a+1 = C+(a+1) by omega, Nat.add_mul] at hwidth
  omega

end OMA.R_oeis_a111252_R2
