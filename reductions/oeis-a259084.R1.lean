import OMAStatements.S_oeis_a259084

/-!
For the 74 prime bases in A259084, separate attainment and the finite
range from a uniform bound that makes the remaining candidates sparse.

For a prime p, let q be the part of 10 coprime to p. Take blocks of four
decimal digits. In any interval of q^(4t-10) exponents starting at 14t
or later the final 4t digits are distinct. Their divisibility by the
remaining part of 10^(4t) leaves q^4 possibilities per four digits,
of which at least floor(q^4/10) start with zero.

Only the leading digits of the surviving exponents remain to be tested.
The case p=101 is complete without any restriction on the exponent.
-/

namespace OMA.R_oeis_a259084_R1
open OMA.S_oeis_a259084 Finset

/-- All 74 lower bounds, upper bounds through 55 and every exponent at 101. -/
def H1 : Prop :=
  ∀ i : Fin terms.length, Nat.nth Nat.Prime i.val ≤ 373 ∧ terms.get i ∈ zeroFreeExponents (i.val+1) ∧
    ∀ k ∈ zeroFreeExponents (i.val+1), (i.val = 25 ∨ k < 56) → k ≤ terms.get i

/-- Uniform count and coverage of the suffix candidates. -/
def H2 : Prop :=
  ∀ p t L : ℕ, p.Prime → p ≤ 373 → 14*t ≤ L →
    let q := if p = 2 then 5 else if p = 5 then 2 else 10
    let S := (Ico L (L+q^(4*t-10))).filter fun k =>
      0 ∉ Nat.digits 10 (p^k % 10000^t + 10000^t)
    S.card ≤ (q^4-q^4/10)^t ∧
    ∀ k ∈ Ico L (L+q^(4*t-10)), 0 ∉ Nat.digits 10 (p^k) →
      k ∈ S ∧ 0 ∉ Nat.digits 10 (p^k / 10000^t)

/-- A zero in the leading digits of each surviving power above the listed value. -/
def H3 : Prop :=
  ∀ i : Fin terms.length, i.val ≠ 25 → ∀ t : ℕ, 4 ≤ t →
    let p := Nat.nth Nat.Prime i.val
    let q := if p = 2 then 5 else if p = 5 then 2 else 10
    let S := (Ico (14*t) (14*t+q^(4*t-10))).filter fun k =>
      0 ∉ Nat.digits 10 (p^k % 10000^t + 10000^t)
    ∀ k ∈ (S.sort (· ≤ ·)).take ((q^4-q^4/10)^t), terms.get i < k →
      0 ∈ Nat.digits 10 (p^k / 10000^t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259084.main := by
  intro small count tailCheck i
  refine ⟨(small i).2.1,?_⟩
  intro k hk
  by_cases h : i.val = 25 ∨ k < 56
  · exact (small i).2.2 k hk h
  push Not at h
  let t := k / 14
  let p := Nat.nth Nat.Prime i.val
  have ht : 4 ≤ t := by unfold t; omega
  have hp : p.Prime := Nat.prime_nth_prime _
  have hb : p ≤ 373 := (small i).1
  let q := if p = 2 then 5 else if p = 5 then 2 else 10
  have hq : 2 ≤ q := by unfold q; split_ifs <;> decide
  have hlen : 16 ≤ q^(4*t-10) := calc
    _ = 2^4 := by decide
    _ ≤ q^4 := Nat.pow_le_pow_left hq _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : k ∈ Ico (14*t) (14*t+q^(4*t-10)) := by
    apply mem_Ico.mpr
    have : 14*t ≤ k ∧ k < 14*t+14 := by unfold t; omega
    omega
  have hz : 0 ∉ Nat.digits 10 (p^k) := hk
  obtain ⟨hcard,hcover⟩ := count p t (14*t) hp hb le_rfl
  obtain ⟨hmem,hfree⟩ := hcover _ hc hz
  have htail := tailCheck i h.1 t ht
  dsimp only at htail
  rw [List.take_of_length_le (by rw [Finset.length_sort]; exact hcard)] at htail
  by_contra! hlt
  exact hfree (htail k (by rw [Finset.mem_sort]; exact hmem) hlt)

end OMA.R_oeis_a259084_R1
