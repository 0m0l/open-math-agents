import OMAReductions.R_oeis_a235712_R1

-- Reduction oeis-a235712.R1.H2.R2 of step oeis-a235712.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a235712_R1_H2_R2

private lemma roots {q : ℕ} [Fact q.Prime] (h7 : 7 ≤ q)
    (a : ZMod q) (ha : IsSquare a) :
    2 ≤ (Finset.univ.filter fun x : ZMod q => x * x = a).card +
      (if a = 0 then 1 else 0) := by
  obtain ⟨x, rfl⟩ := ha
  let S := Finset.univ.filter fun y : ZMod q => y * y = x * x
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  by_cases hz : x * x = 0
  · rw [if_pos hz]
    exact Nat.add_le_add_right (Finset.card_pos.mpr ⟨x, hx⟩) 1
  have htwo : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hne : x ≠ -x := by
    intro he
    have h : (2 : ZMod q) * x = 0 := by
      rw [two_mul]
      exact (congrArg (fun t => x + t) he).trans (add_neg_cancel x)
    exact hz (by rw [((mul_eq_zero.mp h).resolve_left htwo), zero_mul])
  have hn : -x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_mul_neg x x⟩
  have hsub : ({x, -x} : Finset (ZMod q)) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy <;> subst y
    · exact hx
    · exact hn
  have hc : 2 ≤ S.card := by
    have hb := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (show x ∉ ({-x} : Finset (ZMod q)) by simpa using hne), Finset.card_singleton] at hb
    exact hb
  exact le_trans hc (Nat.le_add_right _ _)

-- A zero costs one root. Two distinct exceptional primes would force
-- the order of 2 to divide twice their gcd, impossible for q >= 7.
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q →
    (∑ p ∈ (Finset.range q).filter Nat.Prime,
      if ((2 ^ p + 1 : ℕ) : ZMod q) = 0 then 1 else 0) ≤ (1 : ℕ)

-- Count points on the family x^2 = 2^p + 1 over prime exponents.
-- The required deficit from the two-root maximum is two, not one.
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], q.Prime → 7 ≤ q → q % 5 = 4 →
    (∑ p ∈ (Finset.range q).filter Nat.Prime,
      (Finset.univ.filter fun x : ZMod q =>
        x * x = ((2 ^ p + 1 : ℕ) : ZMod q)).card) + 2 ≤
      2 * ((Finset.range q).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1.H2 := by
  intro hzero hcount q hq h7 hr
  letI : Fact q.Prime := ⟨hq⟩
  by_contra h
  let P := (Finset.range q).filter Nat.Prime
  let a := fun p : ℕ => ((2 ^ p + 1 : ℕ) : ZMod q)
  let R := fun p => (Finset.univ.filter fun x : ZMod q => x * x = a p).card
  let Z := fun p => if a p = 0 then (1 : ℕ) else 0
  have hl : (∑ _p ∈ P, (2 : ℕ)) ≤ ∑ p ∈ P, (R p + Z p) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hlt, hprime⟩ := Finset.mem_filter.mp hp
    apply roots h7 (a p)
    by_contra hn
    exact h ⟨p, hprime, Finset.mem_range.mp hlt, hn⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hl
  have hz : (∑ p ∈ P, Z p) ≤ 1 := hzero q hq h7
  have hu : (∑ p ∈ P, R p) + 2 ≤ 2 * P.card := hcount q hq h7 hr
  omega

end OMA.R_oeis_a235712_R1_H2_R2
