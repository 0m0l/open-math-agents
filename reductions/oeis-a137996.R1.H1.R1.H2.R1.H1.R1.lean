import OMAReductions.R_oeis_a137996_R1_H1_R1_H2_R1

-- Credit: @icypeppers
-- At n = 254166 and 614356 the pair budget alone fails, although total
-- losses still fit. Keep a finite initial interval for the combined test.
namespace OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

/-- A composite rough residual has at most three prime factors with multiplicity. -/
private lemma split_residual {n m : ℕ} (hm : 2 ≤ m) (hle : m ≤ n)
    (hrough : n.sqrt.sqrt < m.minFac) (hc : ¬ m.Prime) :
    (∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ m = m.minFac * q) ∨
    (∃ q u : ℕ, q.Prime ∧ u.Prime ∧ m.minFac ≤ q ∧ q ≤ u ∧
      m = m.minFac * (q * u)) := by
  let p := m.minFac
  let b := m / p
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hpb : p ≤ b := Nat.minFac_le_div (by omega) hc
  have hmb : p * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  by_cases hb : b.Prime
  · exact Or.inl ⟨b, hb, hpb, hmb.symm⟩
  let q := b.minFac
  let u := b / q
  have hq : q.Prime := Nat.minFac_prime (by omega : b ≠ 1)
  have hqu : q ≤ u := Nat.minFac_le_div (by omega) hb
  have hbu : q * u = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
  have hbm : b ∣ m := ⟨p, by rw [Nat.mul_comm, hmb]⟩
  have hpq : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd b).trans hbm)
  have hu : u.Prime := by
    by_contra hcomp
    have hum : u ∣ m := dvd_trans (show u ∣ b from ⟨q, by rw [Nat.mul_comm, hbu]⟩) hbm
    have hpu : p ≤ u.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : u ≠ 1)).two_le ((Nat.minFac_dvd u).trans hum)
    have hsq : p * p ≤ u := (Nat.mul_le_mul hpu hpu).trans
      (by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < u) hcomp)
    have hlt : n < (p * p) * (p * p) := Nat.sqrt_lt.mp (Nat.sqrt_lt.mp hrough)
    have hbound : (p * p) * (p * p) ≤ m := calc
      _ ≤ (p * q) * u := Nat.mul_le_mul (Nat.mul_le_mul_left p hpq) hsq
      _ = m := by rw [Nat.mul_assoc, hbu, hmb]
    exact (not_lt_of_ge (hbound.trans hle)) hlt
  exact Or.inr ⟨q, u, hq, hu, hpq, hqu, by rw [hbu, hmb]⟩

/-- Joint finite check, including the exceptional concentrations of pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 1000000 → Even n →
  let K := ((8 * n + 1).sqrt - 1) / 2
  let r := fun k : ℕ => n - k * (k + 1) / 2
  let z := Nat.nthRoot 3 n
  let I := Finset.range (K + 1)
  let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
  let A := I.filter fun k => 2 ≤ r k ∧ n.sqrt.sqrt < (r k).minFac
  ¬ (∃ k ≤ K, k * (k + 1) / 2 ≤ n ∧
    (k ≤ max 128 (2 * z) ∨ r k ≤ (z + 1) ^ 2) ∧ (r k = 0 ∨ (r k).Prime)) →
  A.card < 2 * B.card

/-- Count ordered two-prime representations with a medium smaller factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
  let K := ((8 * n + 1).sqrt - 1) / 2
  let r := fun k : ℕ => n - k * (k + 1) / 2
  let z := Nat.nthRoot 3 n
  let I := Finset.range (K + 1)
  let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
  let P := I.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    n.sqrt.sqrt < p ∧ p ≤ z ∧ p ≤ q ∧ r k = p * q
  ¬ (∃ k ≤ K, k * (k + 1) / 2 ≤ n ∧
    (k ≤ max 128 (2 * z) ∨ r k ≤ (z + 1) ^ 2) ∧ (r k = 0 ∨ (r k).Prime)) →
  3 * P.card < 2 * B.card

/-- The corresponding three-prime count, allowing repeated factors. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
  let K := ((8 * n + 1).sqrt - 1) / 2
  let r := fun k : ℕ => n - k * (k + 1) / 2
  let z := Nat.nthRoot 3 n
  let I := Finset.range (K + 1)
  let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
  let T := I.filter fun k => ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ u.Prime ∧
    n.sqrt.sqrt < p ∧ p ≤ z ∧ p ≤ q ∧ q ≤ u ∧ r k = p * (q * u)
  ¬ (∃ k ≤ K, k * (k + 1) / 2 ≤ n ∧
    (k ≤ max 128 (2 * z) ∨ r k ≤ (z + 1) ^ 2) ∧ (r k = 0 ∨ (r k).Prime)) →
  3 * T.card ≤ B.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a137996_R1_H1_R1_H2_R1.H1 := by
  intro hsmall hpairs htriples n hn he hedge
  by_cases hs : n ≤ 1000000
  · exact hsmall n hn hs he hedge
  let K := ((8 * n + 1).sqrt - 1) / 2
  let r := fun k : ℕ => n - k * (k + 1) / 2
  let z := Nat.nthRoot 3 n
  let I := Finset.range (K + 1)
  let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
  let A := I.filter fun k => 2 ≤ r k ∧ n.sqrt.sqrt < (r k).minFac
  let P := I.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    n.sqrt.sqrt < p ∧ p ≤ z ∧ p ≤ q ∧ r k = p * q
  let T := I.filter fun k => ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ u.Prime ∧
    n.sqrt.sqrt < p ∧ p ≤ z ∧ p ≤ q ∧ q ≤ u ∧ r k = p * (q * u)
  have hp : 3 * P.card < 2 * B.card := hpairs n (by omega) he hedge
  have ht : 3 * T.card ≤ B.card := htriples n (by omega) he hedge
  have cover : A ⊆ B ∪ (P ∪ T) := by
    intro k hk
    obtain ⟨hi, hm, hr⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_union.mpr
    by_cases hz : z < (r k).minFac
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hm, hz⟩)
    have hmid := le_of_not_gt hz
    have hprime : (r k).minFac.Prime := Nat.minFac_prime (by omega)
    have hle : r k ≤ n := Nat.sub_le _ _
    have hc : ¬ (r k).Prime := by
      intro h
      have hlow : r k ≤ z := by rwa [Nat.Prime.minFac_eq h] at hmid
      have htri : k * (k + 1) / 2 ≤ n := by
        change 2 ≤ n - k * (k + 1) / 2 at hm
        omega
      exact hedge ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hi), htri,
        Or.inr (show r k ≤ (z + 1) ^ 2 by nlinarith), Or.inr h⟩
    right
    apply Finset.mem_union.mpr
    rcases split_residual hm hle hr hc with ⟨q, hq, hpq, heq⟩ | ⟨q, u, hq, hu, hpq, hqu, heq⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, _, q, hprime, hq, hr, hmid, hpq, heq⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, _, q, u, hprime, hq, hu, hr, hmid, hpq, hqu, heq⟩)
  have hcard := (Finset.card_le_card cover).trans (Finset.card_union_le B (P ∪ T))
  have hsum := Finset.card_union_le P T
  change A.card < 2 * B.card
  omega

end OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1
