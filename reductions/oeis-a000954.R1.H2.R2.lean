import OMAReductions.R_oeis_a000954_R1
import Mathlib

/-!
# Goldbach via a short tail of prime reciprocals and a collision estimate
Credit: @NotAnonymous33

For an even n keep the largest primes up to the square root with total
reciprocal mass strictly below 1/3. Sieve both coordinates by all earlier
primes. The two analytic tasks left are nonemptiness of this initial sift
and one upper bound on weighted divisibility collisions between two samples
from it. Neither requires a lower bound on prime pairs. No distributional
estimate is asserted here. The finite task has a separate kernel certificate
in GoldbachRecords.full, LTS Wiki lemma 24d55d070e185df66ef8.
-/

namespace OMA.R_oeis_a000954_R1_H2_R2

open Finset

/-- Sharp finite threshold, attained at 60,119,912. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 100000000 → Even n →
    ∃ p : ℕ, p ≤ 1093 ∧ p.Prime ∧ (n-p).Prime

/-- At least one representation with both coordinates free of the early primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
  let P := (Icc 2 n.sqrt).filter Nat.Prime
  let A := P.filter fun p => (∑ d ∈ P.filter (p ≤ ·), (1:ℚ)/d) < 1/3
  let S := (Icc 2 (n-2)).filter fun a => ∀ d ∈ P, d ∉ A → ¬d ∣ a ∧ ¬d ∣ (n-a)
  S.Nonempty

/-- Draw two ordered elements of S independently. The mean weight of common
tail divisors p with both elements at least p² is at most 3/4, counting p
with weight p. Exceptional individual primes are allowed. -/
def H3 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
  let P := (Icc 2 n.sqrt).filter Nat.Prime
  let A := P.filter fun p => (∑ d ∈ P.filter (p ≤ ·), (1:ℚ)/d) < 1/3
  let S := (Icc 2 (n-2)).filter fun a => ∀ d ∈ P, d ∉ A → ¬d ∣ a ∧ ¬d ∣ (n-a)
  4 * (∑ p ∈ A, p * ((S.filter fun a => p ∣ a ∧ p*p ≤ a).card)^2) ≤ 3 * S.card^2

theorem reciprocal_tail (P : Finset ℕ) :
    let A := P.filter fun p => (∑ d ∈ P.filter (p ≤ ·), (1:ℚ)/d) < 1/3
    (∑ p ∈ A, (1:ℚ)/p) < 1/3 := by
  intro A
  by_cases h : A.Nonempty
  · let p := A.min' h
    have hm : p ∈ A := A.min'_mem h
    have hs : A ⊆ P.filter (p ≤ ·) := by
      intro q hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq).1, A.min'_le q hq⟩
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
      (mem_filter.mp hm).2
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    norm_num

/-- A purely numerical sieve bound. Complete a square for each modulus.
The strict margin comes from the choice of the terminal segment. -/
theorem collision_bound (A : Finset ℕ) (c : ℕ → ℕ) (R : ℕ) (hr : 0 < R)
    (ha : ∀ p ∈ A, 0 < p) (ht : (∑ p ∈ A, (1:ℚ)/p) < 1/3)
    (hc : 4 * (∑ p ∈ A, p * (c p)^2) ≤ 3 * R^2) :
    2 * (∑ p ∈ A, c p) < R := by
  have hhr : (0:ℚ) < R := by exact_mod_cast hr
  have hhc : 4 * (∑ p ∈ A, (p:ℚ) * (c p:ℚ)^2) ≤ 3 * (R:ℚ)^2 := by
    exact_mod_cast hc
  have hsum : 12 * (R:ℚ) * (∑ p ∈ A, (c p:ℚ)) ≤
      4 * (∑ p ∈ A, (p:ℚ) * (c p:ℚ)^2) + 9 * (R:ℚ)^2 * (∑ p ∈ A, (1:ℚ)/p) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpos : (0:ℚ) < p := by exact_mod_cast ha p hp
    field_simp
    nlinarith [sq_nonneg (2*(p:ℚ)*(c p:ℚ) - 3*R)]
  have hlt := mul_lt_mul_of_pos_left ht (show (0:ℚ) < 9 * (R:ℚ)^2 by positivity)
  have h : 2 * (∑ p ∈ A, (c p:ℚ)) < (R:ℚ) := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ 6*R by positivity)
    linarith
  exact_mod_cast h

/-- If the union of one-sided bad sets has density less than half,
reflection leaves a pair avoiding it on both sides. -/
theorem reflection (S T : Finset ℕ) (n : ℕ) (h : 2*T.card < S.card)
    (hs : ∀ a ∈ S, a ≤ n) :
    ∃ a ∈ S, a ∉ T ∧ n-a ∉ T := by
  by_contra! hh
  have hcard : (S \ T).card ≤ T.card := by
    apply card_le_card_of_injOn (fun a => n-a)
    · intro a ha
      obtain ⟨ha',hat⟩ := mem_sdiff.mp ha
      exact hh a ha' hat
    · intro a ha b hb he
      have h1 := hs a (mem_sdiff.mp ha).1
      have h2 := hs b (mem_sdiff.mp hb).1
      change n-a = n-b at he
      omega
  have hu : S.card ≤ (S ∪ T).card := card_le_card subset_union_left
  have := card_sdiff_add_card S T
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000954_R1.H2 := by
  intro h1 h2 h3 n _ he hn
  by_cases h : n ≤ 100000000
  · obtain ⟨p,_,hp,hq⟩ := h1 n (by omega) h he
    have := hq.two_le
    exact ⟨p,n-p,hp,hq,by omega⟩
  let P := (Icc 2 n.sqrt).filter Nat.Prime
  let A := P.filter fun p => (∑ d ∈ P.filter (p ≤ ·), (1:ℚ)/d) < 1/3
  let S := (Icc 2 (n-2)).filter fun a => ∀ d ∈ P, d ∉ A → ¬d ∣ a ∧ ¬d ∣ (n-a)
  let B := fun p => S.filter fun a => p ∣ a ∧ p*p ≤ a
  let T := A.biUnion B
  have hn' : 100000000 < n := by omega
  have hr : S.Nonempty := h2 n hn' he
  have ha : ∀ p ∈ A, 0 < p := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.pos
  have hc : 2 * (∑ p ∈ A, (B p).card) < S.card :=
    collision_bound A (fun p => (B p).card) _ (card_pos.mpr hr)
      ha (reciprocal_tail P) (h3 n hn' he)
  have ht : 2 * T.card < S.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_biUnion_le) hc
  have hs (a : ℕ) (ha : a ∈ S) : 2 ≤ a ∧ a ≤ n-2 := mem_Icc.mp (mem_filter.mp ha).1
  have good (a : ℕ) (ha : a ∈ S) (hg : a ∉ T) : a.Prime := by
    obtain ⟨hlo,hhi⟩ := hs a ha
    by_contra hnp
    let p := a.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : a ≠ 1)
    have hps : p*p ≤ a := by simpa only [p,pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hpP : p ∈ P := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_sqrt.mpr (by omega)⟩,hp⟩
    have hd : p ∣ a := Nat.minFac_dvd a
    have hpA : p ∈ A := by
      by_contra hh
      exact ((mem_filter.mp ha).2 p hpP hh).1 hd
    exact hg (mem_biUnion.mpr ⟨p,hpA,mem_filter.mpr ⟨ha,hd,hps⟩⟩)
  obtain ⟨a,ha,hat,hbt⟩ := reflection S T n ht (fun a h => by have := hs a h; omega)
  obtain ⟨hlo,hhi⟩ := hs a ha
  have hb : n-a ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro d hd hh
    rw [show n-(n-a) = a by omega]
    exact ((mem_filter.mp ha).2 d hd hh).symm
  exact ⟨a,n-a,good a ha hat,good (n-a) hb hbt,by omega⟩

end OMA.R_oeis_a000954_R1_H2_R2
