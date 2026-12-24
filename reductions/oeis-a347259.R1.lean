import OMAStatements.S_oeis_a347259
import Mathlib

/-! Giorgos Kalogeropoulos's first-zeros conjecture for OEIS A347259.
Of the 2702 requested counts, 2698 have explicit witnesses at primes at most 186097.
An integer convolution checks all four exceptional counts at primes up to 8388607.
In the remaining range it suffices to treat targets missing a fixed-factor binary
prime representation: a single summand can account for at most two prime factors.
For any fixed family of odd primes the targets missed by at least one equation
form a power-saving exceptional set, by Theorem 1 of Hongze Li, A numerical
bound for small prime solutions of some binary equations (2003).
Witness table and analytic details: https://github.com/jacklarmer/open-math-agents/releases/tag/a347259-finite-witnesses-85aa733d6778
-/

namespace OMA.R_oeis_a347259_R1
open OMA.S_oeis_a347259

private theorem count_covered (P : ℕ) (S : Finset ℕ) (prime : ∀ r ∈ S, r.Prime)
    (covered : ∀ r ∈ S, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ P = 2*p + r*q) :
    S.card ≤ 2 * ways P := by
  classical
  let U := (Finset.range P).filter (fun p => p.Prime ∧ 2*p < P ∧
    ArithmeticFunction.cardFactors (P - 2*p) = 2)
  have subset : S ⊆ U.biUnion (fun p => (P - 2*p).primeFactors) := by
    intro r hr
    obtain ⟨p,q,hp,hq,he⟩ := covered r hr
    have hprod := Nat.mul_pos (prime r hr).pos hq.pos
    have hd : P - 2*p = r*q := by omega
    have hc : ArithmeticFunction.cardFactors (P - 2*p) = 2 := by
      rw [hd, ArithmeticFunction.cardFactors_mul (prime r hr).ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime (prime r hr),
        ArithmeticFunction.cardFactors_apply_prime hq]
    have hu : p ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,by omega,hc⟩
    refine Finset.mem_biUnion.mpr ⟨p,hu,?_⟩
    rw [hd]
    exact Nat.mem_primeFactors.mpr ⟨prime r hr, dvd_mul_right r q, hprod.ne'⟩
  have hb : ∀ p ∈ U, (P-2*p).primeFactors.card ≤ 2 := by
    intro p hp
    have hc := (Finset.mem_filter.mp hp).2.2.2
    calc
      (P-2*p).primeFactors.card ≤ (P-2*p).primeFactorsList.length :=
        List.toFinset_card_le _
      _ = 2 := by simpa only [ArithmeticFunction.cardFactors_apply] using hc
  have h := (Finset.card_le_card subset).trans
    (Finset.card_biUnion_le_card_mul U (fun p => (P-2*p).primeFactors) 2 hb)
  simpa only [Nat.mul_comm, U, ways] using h

/-- The finite list of positive entries, each certified by a single prime witness. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 2701 → n ≠ 41 → n ≠ 666 → n ≠ 1277 → n ≠ 2701 → a n ≠ 0

/-- The four conjectural counts do not occur in the range of the integer convolution. -/
def H2 : Prop := ∀ P : ℕ, P.Prime → P ≤ 8388607 →
  ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701

/-- Outside the finite range, only targets missed by some fixed-factor equation
in a chosen family have to be checked. The same family is used for every target. -/
def H3 : Prop := ∃ S : Finset ℕ, 5403 ≤ S.card ∧ (∀ r ∈ S, r.Prime ∧ Odd r) ∧
  ∀ P : ℕ, P.Prime → 8388607 < P →
    (∃ r ∈ S, ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ P = 2*p + r*q) →
    ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347259.main := by
  classical
  intro positive small tail
  obtain ⟨S,hsize,hprimes,missed⟩ := tail
  have avoid (P : ℕ) (hp : P.Prime) :
      ways P ≠ 41 ∧ ways P ≠ 666 ∧ ways P ≠ 1277 ∧ ways P ≠ 2701 := by
    by_cases hs : P ≤ 8388607
    · exact small P hp hs
    by_cases hm : ∃ r ∈ S, ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ P = 2*p+r*q
    · exact missed P hp (by omega) hm
    push Not at hm
    have := count_covered P S (fun r hr => (hprimes r hr).1) hm
    omega
  intro n hn
  constructor
  · intro hz
    by_contra! none
    exact positive n hn none.1 none.2.1 none.2.2.1 none.2.2.2 hz
  · intro exceptional
    have he : {P : ℕ | P.Prime ∧ ways P = n} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro P ⟨hP,hw⟩
      have := avoid P hP
      omega
    simp [a,he]

end OMA.R_oeis_a347259_R1
