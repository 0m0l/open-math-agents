import OMAReductions.R_oeis_a300869_R1

-- Reduction oeis-a300869.R1.H1.R1 of step oeis-a300869.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a300869_R1_H1_R1

/-- Base two: the Mersenne/Ramanujan--Nagell core of the prime-value equation. -/
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → q ≠ 2 → 3 ≤ b →
    ∑ i ∈ Finset.range 3, q ^ i = ∑ i ∈ Finset.range (b + 1), 2 ^ i →
    (∑ i ∈ Finset.range 3, q ^ i).Prime → ∑ i ∈ Finset.range 3, q ^ i = 31

/-- Odd prime base: the corresponding equal-geometric-sum equation has no prime value. -/
def H2 : Prop :=
  ∀ q s b : ℕ, q.Prime → s.Prime → Odd s → q ≠ s → 3 ≤ b → Even b →
    ∑ i ∈ Finset.range 3, q ^ i = ∑ i ∈ Finset.range (b + 1), s ^ i →
    (∑ i ∈ Finset.range 3, q ^ i).Prime → False

lemma odd_three_terms {q : ℕ} (hq : q.Prime) : Odd (∑ i ∈ Finset.range 3, q ^ i) := by
  rcases hq.eq_two_or_odd' with rfl | hqo
  · norm_num [Finset.sum_range_succ]
  · rw [OMA.R_oeis_a300869_R1.S_two]
    have hqp : Odd (q ^ 2) := hqo.pow
    obtain ⟨a, ha⟩ := hqo
    obtain ⟨c, hc⟩ := hqp
    refine ⟨a + c + 1, ?_⟩
    rw [hc, ha]
    omega

lemma even_index_of_odd_base {q s b : ℕ} (hq : q.Prime) (hso : Odd s)
    (he : ∑ i ∈ Finset.range 3, q ^ i = ∑ i ∈ Finset.range (b + 1), s ^ i) : Even b := by
  rw [← Nat.not_odd_iff_even]
  intro hbo
  have hs_cong : (∑ i ∈ Finset.range (b + 1), s ^ i) ≡ b + 1 [MOD 2] := by
    have h := Nat.ModEq.sum (n := 2) (s := Finset.range (b + 1))
      (f := fun i => s ^ i) (g := fun _ => 1) (by
        intro i hi
        exact (Nat.odd_iff.mp (hso.pow)).trans (by decide))
    simpa using h
  have hcong : (∑ i ∈ Finset.range 3, q ^ i) ≡ b + 1 [MOD 2] := by
    rw [he]
    exact hs_cong
  change (∑ i ∈ Finset.range 3, q ^ i) % 2 = (b + 1) % 2 at hcong
  rw [Nat.odd_iff.mp (odd_three_terms hq)] at hcong
  have hb1 : b % 2 = 1 := Nat.odd_iff.mp hbo
  omega

theorem main : H1 → H2 → OMA.R_oeis_a300869_R1.H1 := by
  intro htwo hodd q s b hq hs hqs hb he hp
  rcases hs.eq_two_or_odd' with hs2 | hso
  · subst s
    exact htwo q b hq hqs hb he hp
  · exact (hodd q s b hq hs hso hqs hb (even_index_of_odd_base hq hso he) he hp).elim

end OMA.R_oeis_a300869_R1_H1_R1
